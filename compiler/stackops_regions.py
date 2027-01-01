"""Region obligations for the native stack opcode handlers and their factories."""
from .capture import require
from .handler_regions import INIT, NATIVE
from .stack_regions import FRAME
from .view_regions import VIEW_NEED
from .word_regions import NEGATE, Reader, USIZE, tokens

# Imported UnifiedOpcode bases and the number of nonzero variants.
FAMILIES = {"push": (0x60, 32), "dup": (0x80, 16), "swap": (0x90, 16)}
LIMBS = ["limbs >= 1", "limbs <= 4"]


class StackOps(Reader):
    def __init__(self, raw):
        super().__init__(list(tokens(raw.decode())))
        self.lines, self.claims = {}, []
        self.contracts = []

    def begin(self, name, signature, parent=""):
        if name != "pushLimbsHandler":
            self.take("pub")
        self.name = parent + "." + name if parent else name
        self.lines[self.name] = self.take("fn")
        self.take(name + signature + " {")

    def parse(self, pattern):
        require(self.peek(), "handlers_stack.zig: incomplete handler")
        return self.source[self.pos][1], self.read(pattern)

    def goal(self, line, kind, facts, goal):
        self.claims.append((self.name, line, kind, facts.copy(), goal))

    def slot(self, line, kind, facts, index, sentinel=False):
        relation = "<=" if sentinel else "<"
        self.goal(line, kind + " slot", facts, f"{index} {relation} cap")
        self.goal(line, kind + " address", facts, f"base + 32 * ({index} + 1) <= {USIZE + 1}")


def metadata(r, facts, stride):
    # The schedule supplies one handler slot followed by 'limbs' inline items.
    path = facts + [f"cursor + {stride} * (1 + limbs) <= {USIZE + 1}"]

    def read(line, kind, branch, index):
        r.goal(line, kind + " after handler", branch, f"{index} > 0")
        r.goal(line, kind + " extent", branch, f"{index} <= limbs")
        r.goal(line, kind + " address", branch, f"cursor + {stride} * ({index} + 1) <= {USIZE + 1}")

    line, (first,) = r.parse("var value: u256 = cursor[NUMBER].push_inline.value;")
    read(line, "first limb", path, first)
    line, (start,) = r.parse("inline for (NUMBER..@as(usize, limbs)) |limb| {")
    r.goal(line, "loop range", facts, f"{start} <= limbs")
    branch = path + [f"limb >= {start}", "limb < limbs"]
    line, (offset, shift) = r.parse("""
        value |= @as(u256, cursor[NUMBER + limb].push_inline.value) << (NUMBER * limb);
    }""")
    read(line, "next limb", branch, f"{offset} + limb")
    r.goal(line, "shift fits u256", branch, f"{shift} * limb + 64 <= 256")


def native(r, op, facts, parent=""):
    name = op + "Handler" if parent else op
    opcode = "opcode" if parent else "." + op.upper()
    r.begin(name, NATIVE, parent)
    r.take(INIT)
    at = r.take(f"N.before(self, {opcode}, cursor, s, gas);")
    # Dispatch validates height once per block. StackView holds the top in
    # registers. Its sentinel is reserved for reloads and spills only.
    entry = facts + FRAME + ["height == cap - sp"]
    if op in ("push", "push0", "dup"):
        entry.append("height < cap")
    if op == "dup":
        entry.append("height >= n")
    if op == "swap":
        entry.append("height >= n + 1")
    if op == "pop":
        entry.append("height >= 1")
    traced = parent != "pushLimbsHandler"
    if traced:
        r.slot(at, "before hook spill", entry, "sp", sentinel=True)

    if op == "push":
        metadata(r, facts, 16 if traced else 8)
    call, stmt = {
        "pop": ("pop_unsafe", "_ = s.pop_unsafe();"),
        "push0": ("push_unsafe", "s.push_unsafe(0);"),
        "push": ("push_unsafe", "s.push_unsafe(@as(WordType, @truncate(value)));"),
        "dup": ("dup_n_unsafe", "s.dup_n_unsafe(dup_n);"),
        "swap": ("swap_n_unsafe", "s.swap_n_unsafe(swap_n);"),
    }[op]
    line = r.take(stmt)
    start = len(r.claims)
    for need in VIEW_NEED[call]:
        r.goal(line, "stack " + call, entry, need)
    if op == "dup":
        # DUP1 uses the cached top. Only deeper positions load a word.
        deeper = entry + ["n != 1"]
        r.goal(line, "materialized operand", deeper, "n - 1 > 0")
        r.slot(line, "duplicate read", deeper, "sp + (n - 1)")
    if op == "swap":
        # VIEW_NEED requires n > 0, so the target is materialized.
        r.slot(line, "swap read and write", entry, "sp + n")
        post, height = "sp", "height"
    elif op == "pop":
        r.slot(line, "reload", entry, "sp + 1", sentinel=True)
        post, height = "sp + 1", "height - 1"
    else:
        r.slot(line, "spill", entry, "sp", sentinel=True)
        post, height = "sp - 1", "height + 1"
    r.contracts.append(dict(caller=r.name, callee="StackView." + call, line=line, same_line=True,
                            checks=[claim[2] for claim in r.claims[start:]],
                            requirement=f"Entry height and operands meet {call} and cover the touched stack slots."))
    at = r.take(f"return N.next(self, {opcode}, cursor, s, gas); }}")
    r.goal(at, "outgoing pointer", entry, f"{post} <= cap")
    r.goal(at, "outgoing height", entry, f"cap - ({post}) == {height}")
    if traced:
        r.goal(at, "next hook spill address", entry, f"base + 32 * ({post} + 1) <= {USIZE + 1}")
    if parent:
        r.take(f"}}.{name}; }}")


def factory(r, op, shared=False):
    base, count = FAMILIES[op]
    name = "pushLimbsHandler" if shared else "generate" + op.capitalize() + "Handler"
    param = "limbs" if shared else op + "_n"
    r.begin(name, f"(comptime {param}: u8) FrameType.OpcodeHandler")
    if shared:
        # Proven at the return pushLimbsHandler(limbs) call below.
        facts = LIMBS
    else:
        tag = op.upper()
        line, (reject, maximum) = r.parse(
            f'if ({param} == 0 or {param} ORDER NUMBER) '
            f'@compileError("Only {tag}1 to {tag}{count} is supported");')
        facts = ["n <= 255", "n != 0", f"n {NEGATE[reject]} {maximum}"]
        r.goal(line, "positive parameter", facts, "n >= 1")
        r.goal(line, "parameter bound", facts, f"n <= {count}")
        r.goal(line, "all widths admitted", ["n >= 1", f"n <= {count}"], facts[-1])
        if op == "push":
            line = r.take("const limbs = comptime Dispatch.pushLimbCount(push_n);")
            r.goal(line, "limb count addition", facts, "n + 7 <= 255")
            facts += ["limbs == (n + 7) // 8"]
            line = r.take("if (comptime !N.traced) return pushLimbsHandler(limbs);")
            for bound in LIMBS:
                r.goal(line, "shared handler argument", facts, bound)
            r.contracts.append(dict(caller=r.name, callee="pushLimbsHandler", line=line, same_line=True,
                                    checks=["shared handler argument"],
                                    requirement="The selected shared PUSH factory receives one through four limbs."))

    r.take(f"const {op}_base = @backingInt(UnifiedOpcode.{op.upper()}1);")
    if shared:
        line, (skip, width, bias) = r.parse("const canonical_n: u8 = (limbs - NUMBER) * NUMBER + NUMBER;")
        number = f"((limbs - {skip}) * {width} + {bias})"
        r.goal(line, "canonical subtraction", facts, f"{skip} <= limbs")
        r.goal(line, "canonical width", facts, f"{number} <= 32")
        r.goal(line, "canonical limb count", facts, f"({number} + 7) // 8 == limbs")
        param = "canonical_n"
    else:
        number = "n"
    line, (delta,) = r.parse("const opcode: UnifiedOpcode = @fromBackingInt("
                             f"@intCast({op}_base + @as(u16, {param}) - NUMBER));")
    value = f"{base} + {number}"
    r.goal(line, "opcode addition", facts, f"{value} <= 65535")
    r.goal(line, "opcode subtraction", facts, f"{delta} <= {value}")
    r.goal(line, "first opcode", facts, f"{value} - {delta} >= {base}")
    r.goal(line, "last opcode", facts, f"{value} - {delta} < {base + count}")
    r.take("return &struct {")
    native(r, op, facts, name)


def analyze(raw: bytes, emit) -> dict:
    r = StackOps(raw)
    r.take("""
        const std = @import("std");
        const FrameConfig = @import("../frame/frame_config.zig").FrameConfig;
        const log = @import("../log.zig");
        const UnifiedOpcode = @import("../opcodes/opcode.zig").UnifiedOpcode;
        pub fn Handlers(FrameType: type) type {
            return struct {
                pub const Error = FrameType.Error;
                pub const Dispatch = FrameType.Dispatch;
                pub const WordType = FrameType.WordType;
                const handler_abi = @import("../preprocessor/handler_abi.zig");
                const N = handler_abi.Native(FrameType);
    """)
    native(r, "pop", [])
    native(r, "push0", [])
    factory(r, "push", shared=True)
    for op in FAMILIES:
        factory(r, op)
    r.take("""
        }; }
        const testing = std.testing;
        const primitives = @import("voltaire");
        const Opcode = @import("../opcodes/opcode.zig").Opcode;
        const TestEvm = @import("../evm.zig").Evm(.{ .enable_fusion = false });
        const TestProgram = struct
    """)
    r.group("{")
    r.take(";")
    while r.peek():
        r.take("test")
        title, line = r.pop()
        require(title.startswith('"'), f"handlers_stack.zig:{line}: expected test title")
        r.group("{")
    for claim in r.claims:
        emit(*claim)
    return {
        "methods": list(r.lines), "caller_contracts": r.contracts,
        "declaration_lines": r.lines,
        "uncovered": ["TestProgram", "test blocks"],
        "external_preconditions": [
            "64-bit addresses, u256 words, u12 capacity and a live aligned stack with initialized "
            "sentinel. StackView caches the top and implements the register ABI.",
            "Dispatch validates one operand for POP, a free slot for PUSH and DUP, n operands "
            "for DUPn and n + 1 for SWAPn. Hooks preserve the live frame, stack and schedule.",
            "UnifiedOpcode bases are 96, 128 and 144 for PUSH1, DUP1 and SWAP1. "
            "Dispatch.pushLimbCount(n) returns (n + 7) / 8. The private PUSH factory receives "
            "one through four limbs as established at its call site.",
            "The cursor covers the handler and its initialized push_inline items. Each item "
            "occupies 8 bytes untraced or 16 bytes traced. Dispatch supplies a valid continuation.",
        ],
        "limits": [
            "Conditional stack transitions, metadata bounds and comptime arithmetic only. "
            "The imported ABI, opcode table, schedule builder, block validator and hooks are trusted.",
            "No proof of value semantics, gas, tail calls, test helpers or machine code.",
        ],
    }
