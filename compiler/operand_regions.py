"""Match block accounting to the handler installed for each stack and memory byte."""
import re

from .bytecode_regions import BYTECODE, definitions
from .capture import Unsupported, require
from .handler_regions import INPUTS
from .stackops_regions import FAMILIES
from .word_regions import Method, tokens

OPCODE = "src/opcodes/opcode.zig"
INFO = "src/opcodes/opcode_data.zig"
HANDLERS = "src/frame/frame_handlers.zig"
ACC = "Iterator.accumulate"
BIND = "getOpcodeHandlers"


class Source(Method):
    def read(self, text):
        try:
            return super().read(text)
        except Unsupported as exc:
            path = {ACC: BYTECODE, BIND: HANDLERS}.get(self.name, self.name)
            raise Unsupported(str(exc).replace("memory.zig:", path + ":")) from exc

    def ident(self):
        name, line = self.pop()
        require(re.fullmatch(r"[A-Za-z_]\w*", name), f"{self.name}:{line}: expected identifier")
        return name

    def hex(self):
        text, line = self.pop()
        require(re.fullmatch(r"0x[0-9a-fA-F]{1,4}", text), f"{self.name}:{line}: expected hex literal")
        return int(text, 16)

    def number(self):
        n, = self.read("NUMBER")
        return int(n)

    def tag(self, values):
        self.take("@backingInt(Opcode.")
        tag = self.ident()
        require(tag in values, f"{self.name}: unknown opcode {tag}")
        self.take(")")
        return values[tag]


def enums(raw):
    r = Source(OPCODE, list(tokens(raw.decode())))
    r.take('const std = @import("std"); const OpcodeSynthetic = @import("opcode_synthetic.zig").OpcodeSynthetic;')

    def enum(name, bits):
        r.take(f"pub const {name} = enum(u{bits}) {{")
        values = {}
        while r.peek() != "}":
            if r.peek() == "pub":
                r.function()
                continue
            tag = r.ident()
            r.take("=")
            value = r.hex()
            if r.peek() == "+":
                r.take("+")
                value += r.hex()
            r.take(",")
            require(value < 2**bits and tag not in values and value not in values.values(),
                    f"{OPCODE}: invalid {name}.{tag}")
            values[tag] = value
        r.take("};")
        return values

    return enum("Opcode", 8), enum("UnifiedOpcode", 16)


def metadata(raw, values):
    """Expand the actual writes. Reject aliases and unmodelled initializer statements."""
    r = Source(INFO, list(tokens(raw.decode())))
    r.take("""
        const std = @import("std");
        const primitives = @import("voltaire");
        const GasConstants = primitives.GasConstants;
        pub const Opcode = @import("opcode.zig").Opcode;
        pub const OpcodeInfo = struct { gas_cost: u16, stack_inputs: u4, stack_outputs: u4, };
        pub const OPCODE_INFO = blk: {
            var info: [256]OpcodeInfo = @as([256]OpcodeInfo,
                @splat(.{ .gas_cost = 0, .stack_inputs = 0, .stack_outputs = 0 }));
    """)
    table = {}

    def write(byte, inputs, outputs, line):
        require(byte < 256 and byte not in table, f"{INFO}:{line}: invalid or repeated index {byte}")
        require(max(inputs, outputs) < 16, f"{INFO}:{line}: stack metadata exceeds u4")
        table[byte] = inputs, outputs, line

    def assignment(loop=False):
        line = r.take("info[")
        base = r.tag(values) if r.peek() == "@" else r.hex()
        if loop:
            r.take("+ i")
        r.take("] = .{ .gas_cost =")
        if r.peek() == "GasConstants":
            r.take("GasConstants.")
            r.ident()
        else:
            r.number()
        if loop and r.peek() == "+":
            r.take("+ i * GasConstants.LogTopicGas")
        r.take(", .stack_inputs =")
        indexed = loop and r.peek() == "@"
        if indexed:
            r.take("@as(u8,")
        inputs = r.number()
        if indexed:
            r.take("+ i)")
        r.take(", .stack_outputs =")
        outputs = r.number()
        if r.peek() == ",":
            r.take(",")
        r.take("};")
        return base, inputs, outputs, indexed, line

    def direct():
        while r.peek() == "info":
            base, inputs, outputs, _, line = assignment()
            write(base, inputs, outputs, line)

    direct()
    r.take("var i: u8")
    for group in range(4):
        if group:
            r.take("i")
        r.take("= 0; while (i")
        rel, bound = r.read("ORDER NUMBER) : (i += 1) {")
        end = int(bound) + (rel == "<=")
        require(rel in ("<", "<=") and 0 < end <= 255, f"{INFO}: invalid initialization loop")
        base, inputs, outputs, indexed, line = assignment(True)
        r.take("}")
        for i in range(end):
            write(base + i, inputs + (i if indexed else 0), outputs, line)
    direct()
    r.take("break :blk info; };")
    return table


def contract(r, line, callee, requirement, start):
    return dict(caller=r.name, line=line, callee=callee, requirement=requirement,
                checks=[kind for _, _, kind, _, _ in r.claims[start:]])


def bindings(raw, values, unified, contracts):
    """Read the default table, including every assignment after the generated ranges."""
    r = Source(BIND, list(tokens(raw.decode())))
    r.take("""
        const std = @import("std");
        const opcode_data = @import("../opcodes/opcode_data.zig");
        const fork_gas = @import("fork_gas.zig");
        const Opcode = opcode_data.Opcode;
        const handler_abi = @import("../preprocessor/handler_abi.zig");
        const OpcodeSynthetic = @import("../opcodes/opcode_synthetic.zig").OpcodeSynthetic;
    """)
    modules = "arithmetic comparison bitwise stack memory storage jump system context keccak log frame".split()
    for mod in modules + [m + "_synthetic" for m in ("arithmetic", "bitwise", "memory", "jump", "advanced")]:
        r.take(f'const stack_frame_{mod} = @import("../instructions/handlers_{mod}.zig");')
    for expected in ("HandlerOverride", "invalidHandler", "undefinedHandler", "InvalidHandler"):
        name, _, _ = r.function()
        require(name == expected, f"{HANDLERS}: expected {expected}")
    r.take("pub")
    declaration = r.take("""fn getOpcodeHandlers(comptime FrameType: type,
        comptime overrides: []const HandlerOverride(FrameType),) [256]FrameType.OpcodeHandler {""")
    for mod in modules:
        owner = "FrameTx" if mod == "frame" else mod.capitalize()
        r.take(f"const {owner}Handlers = stack_frame_{mod}.Handlers(FrameType);")
    r.take("""
        const invalid = invalidHandler(FrameType);
        const undef = undefinedHandler(FrameType);
        var h: [256]FrameType.OpcodeHandler = undefined;
        @setEvalBranchQuota(10000);
        for (&h) |*handler| handler.* = undef;
    """)
    written, selected = set(), {}

    def install(byte, line, target, n=None):
        require(byte in values.values() and byte not in written,
                f"{HANDLERS}:{line}: invalid or repeated handler byte {byte}")
        written.add(byte)
        if target.startswith(("StackHandlers.", "MemoryHandlers.")):
            selected[byte] = line, target, n

    def direct():
        line = r.take("h[")
        byte = r.tag(values)
        r.take("] =")
        wrapped = r.peek() == "handler_abi"
        pointer = r.peek() == "&"
        if wrapped:
            r.take("handler_abi.wrap(FrameType,")
        if pointer:
            r.take("&")
        owner = r.ident()
        target = owner
        if owner not in ("undef", "invalid"):
            r.take(".")
            if r.peek() == "@":
                r.take("@")
                member, _ = r.pop()
                require(member in ('"and"', '"or"', '"return"'), f"{HANDLERS}: unexpected identifier")
            else:
                member = r.ident()
            target += "." + member
        if owner in ("MemoryHandlers", "StackHandlers"):
            require(pointer, f"{HANDLERS}:{line}: expected a native handler")
        if wrapped:
            r.take(")")
        r.take(";")
        install(byte, line, target)

    while r.peek() == "h":
        direct()
    for op, (first, count) in FAMILIES.items():
        tag = op.upper()
        lower, stop = map(int, r.read("inline for (NUMBER..NUMBER) |i| {"))
        require(1 <= lower < stop <= 256, f"{HANDLERS}: invalid {tag} factory range")
        r.take(f"""const {op}_n = @as(u8, @intCast(i));
                   const opcode = @as(Opcode, @fromBackingInt(@intCast(""")
        base = r.tag(values)
        r.take(f"+ {op}_n")
        bias = 0
        if r.peek() == "-":
            r.take("-")
            bias = r.number()
        r.take(")));")
        factory = f"StackHandlers.generate{op.capitalize()}Handler"
        line = r.take(f"h[@backingInt(opcode)] = {factory}({op}_n);")
        r.take("}")
        start = len(r.claims)
        facts = [f"n >= {lower}", f"n < {stop}"]
        for kind, goal in (("positive", "n >= 1"), ("width", f"n <= {count}"),
                           ("addition", f"{base} + n <= 255"), ("subtraction", f"{base} + n >= {bias}"),
                           ("index", f"{base} + n - {bias} == {first} + n - 1")):
            r.prove(line, f"{tag} factory {kind}", facts, goal)
        contracts.append(contract(r, line, factory,
                                  f"The {tag} width is in 1..{count} and selects byte {first} + n - 1.", start))
        for n in range(lower, stop):
            install(base + n - bias, line, factory, n)
    while r.peek() == "h":
        direct()
    r.take("""
        for (&h, 0..) |*handler, opcode| {
            if (!fork_gas.isOpcodeDefined(FrameType.config.hardfork, @intCast(opcode))) {
                handler.* = if (opcode == @backingInt(Opcode.INVALID)) invalid else undef;
            }
        }
        inline for (overrides) |override| { h[override.opcode] = override.handler; }
        return h;
    }""")
    expected = {op: ("MemoryHandlers." if op in INPUTS else "StackHandlers.") + op.lower()
                for op in (*INPUTS, "POP", "PUSH0")}
    for tag, target in expected.items():
        byte = values.get(tag)
        require(byte in selected and selected[byte][1:] == (target, None),
                f"{HANDLERS}: missing native binding for {tag}")
        line = selected[byte][0]
        r.prove(line, f"{tag} binding index", [], f"{byte} < 256")
        require(unified.get(tag) == byte, f"{OPCODE}: inconsistent {tag}")
    for op, (first, count) in FAMILIES.items():
        for n in range(1, count + 1):
            tag = op.upper() + str(n)
            byte = first + n - 1
            require(values.get(tag) == unified.get(tag) == byte, f"{OPCODE}: inconsistent {tag}")
            factory = f"StackHandlers.generate{op.capitalize()}Handler"
            require(byte in selected and selected[byte][1:] == (factory, n),
                    f"{HANDLERS}: missing factory binding for {tag}")
    require(len(selected) == len(expected) + sum(count for _, count in FAMILIES.values()),
            f"{HANDLERS}: extra stack or memory binding")
    return r, declaration, selected


def transfer(r, line, tag, facts, inputs, outputs, required, popped, pushed):
    """Instantiate the accepted block step, with no assumption about the handler's needs."""
    def check(kind, path, goal):
        r.prove(line, f"{tag} operand {kind}", path, goal)

    # Prove exact agreement independently of reachability. An overly restrictive
    # table entry must not be able to discharge a handler by rejecting the block.
    check("minimum", facts, f"{inputs} == {required}")
    check("effect", facts, f"{outputs} + {popped} == {inputs} + {pushed}")
    accepted = facts + [f"height >= {inputs}", f"height + {outputs} <= cap + {inputs}"]
    stack = accepted + ["sp <= cap", "height == cap - sp"]
    if required != 0:
        check("initialized", accepted, f"height >= {required}")
        check("last input", stack, f"sp + {required} <= cap")
    if tag == "MCOPY":
        for slot in (1, 2):
            check(f"materialized {slot}", stack, f"sp + {slot} < cap")
    if pushed > popped:
        check("room", accepted, "height < cap")
        check("spill", stack, "sp > 0")
    step = stack + [f"next + {inputs} == height + {outputs}"]
    check("continuation", step, f"next == height - {popped} + {pushed}")
    check("pointer", step, f"sp + {popped} - {pushed} + next == cap")
    check("bounded", step, "next <= cap")


def analyze(raw: bytes, emit, opcode: bytes, info: bytes, handlers: bytes) -> dict:
    values, unified = enums(opcode)
    table = metadata(info, values)
    contracts = []
    b, decl, selected = bindings(handlers, values, unified, contracts)
    require(selected.keys() <= table.keys(), f"{INFO}: missing stack or memory metadata")
    functions = definitions(raw)
    require(ACC in functions, f"{BYTECODE}: missing {ACC}")
    r = Source(ACC, functions[ACC])
    r.take("pub inline")
    acc_decl = r.take("""fn accumulate(acc: *verified_ops.BlockAccumulator, opcode: u8) void {
        const opcode_info = @import("../opcodes/opcode_data.zig").OPCODE_INFO;
        const cost: u64 = static_gas[opcode];
        switch (opcode) {""")
    records = []

    def record(tag, byte, line, step):
        at, target, n = selected[byte]
        inputs, outputs, row = table[byte]
        records.append(dict(opcode=tag, byte=byte, parameter=n, handler=target, binding_line=at,
                            inputs=inputs, outputs=outputs, metadata_line=row, step=step, step_line=line))

    # Factory loops were expanded above for every n. The switch must cover the
    # same byte interval. Prove one universal implication per uniform family.
    for op, (first, count) in FAMILIES.items():
        tag, step = op.upper(), "step" + op.capitalize()
        low = r.hex()
        r.take("...")
        high = r.hex()
        require((low, high) == (first, first + count - 1), f"{BYTECODE}: unexpected {tag} range")
        line = r.take(f"=> acc.{step}(")
        start = len(r.claims)
        facts = ["n >= 1", f"n <= {count}", f"opcode == {first} + n - 1"]
        if op == "push":
            inputs, outputs, required = 0, 1, 0
        else:
            r.take("opcode -")
            base = r.hex()
            bias, = r.read("+ NUMBER,")
            position = f"(opcode - {base} + {bias})"
            r.prove(line, f"{tag} operand subtraction", facts, f"opcode >= {base}")
            r.prove(line, f"{tag} operand position", facts, f"{position} == n")
            r.prove(line, f"{tag} operand cast", facts, f"{position} <= 255")
            inputs = position if op == "dup" else position + " + 1"
            outputs = position + " + 1"
            required = "n" if op == "dup" else "n + 1"
        r.take("cost),")
        # The generated static rows describe the net effect only. DUP and SWAP
        # get their read depth from the step argument, never from the row.
        pushed = int(op != "swap")
        for n in range(1, count + 1):
            byte = first + n - 1
            require(table[byte][:2] == (0, pushed), f"{INFO}: unexpected net effect for {tag}{n}")
            record(tag + str(n), byte, line, step)
        transfer(r, line, tag, facts, inputs, outputs, required, 0, pushed)
        needs = {"push": "one free slot", "dup": "n operands and one free slot", "swap": "n + 1 operands"}
        contracts.append(contract(r, line, "BlockAccumulator." + step,
                                  f"An accepted {tag} step provides {needs[op]} and tracks the handler's height.", start))

    line = r.take("else => acc.stepRegular(opcode_info[opcode].stack_inputs, opcode_info[opcode].stack_outputs, cost),")
    r.take("} }")
    require(not r.peek(), f"{BYTECODE}: extra accumulator statement")
    for tag, required in {"POP": 1, "PUSH0": 0, **INPUTS}.items():
        byte = values[tag]
        require(not any(first <= byte < first + count for first, count in FAMILIES.values()),
                f"{OPCODE}: {tag} does not use stepRegular")
        inputs, outputs, _ = table[byte]
        record(tag, byte, line, "stepRegular")
        # MLOAD replaces the top in place. Every other reader consumes its
        # operands. PUSH0 and MSIZE write one new word.
        popped = 0 if tag == "MLOAD" else required
        pushed = int(tag in ("PUSH0", "MSIZE"))
        start = len(r.claims)
        transfer(r, line, tag, [], inputs, outputs, required, popped, pushed)
        needs = "one free slot" if pushed else f"{required} operand" + ("s" if required != 1 else "")
        contracts.append(contract(r, line, "BlockAccumulator.stepRegular",
                                  f"An accepted {tag} step provides {needs} and tracks the handler's height.", start))

    for claim in b.claims + r.claims:
        emit(*claim)
    return {
        "methods": [BIND, ACC],
        "sources": {BIND: HANDLERS, ACC: BYTECODE},
        "declaration_lines": {BIND: decl, ACC: acc_decl},
        "partial_methods": [BIND],
        "caller_contracts": contracts,
        "operand_bindings": sorted(records, key=lambda row: row["byte"]),
        "external_preconditions": [
            "An accepted block covers this step's low and high prefix bounds. The incoming height "
            "matches the prefix. The accumulator's step equations hold without signed overflow.",
            "Dispatch executes the installed native handler for this byte on a fork defining it, "
            "without overrides or fusion. Returning predecessors preserve the accounted height.",
            "Stack initialization, backing, sentinel, metadata layout, hooks and the register ABI "
            "meet the stack and memory handler profiles' other preconditions.",
        ],
        "limits": [
            "Only stack and memory handler bindings and their successful stack transitions. "
            "No proof of opcode availability, dynamic schedule selection, gas or values.",
            "The enum and table expansion and source projection are trusted. The step implications "
            "depend on block acceptance and the accumulator invariant.",
        ],
    }
