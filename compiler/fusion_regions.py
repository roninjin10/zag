"""Source-linked region obligations for Guillotine's fused memory handlers."""
from .capture import require
from .handler_regions import ARGS, INIT, MEMORY, NATIVE, Handlers
from .stack_regions import FRAME
from .word_regions import LIMIT, NEGATE, U32, USIZE, WORD

LOAD = "push_mload_inline"
STORE = "push_mstore_inline"
BYTE = "push_mstore8_inline"
DUP = "dup2_mstore"
ADD = "add_mstore"
EXIT = "push_memory_out_of_bounds"
INLINE = (LOAD, STORE, BYTE)
# Logical operands required at dispatch and net number consumed on success.
EFFECT = {LOAD: (0, -1), STORE: (1, 1), BYTE: (1, 1), DUP: (2, 1), ADD: (3, 3), EXIT: (0, 0)}
CONFIG = LIMIT + [f"{WORD} <= limit"]
GENERAL = "(self: *FrameType, cursor: [*]const Dispatch.Item,) Error![*]const FrameType.Dispatch.Item"


class Fusion(Handlers):
    def begin(self, op, suffix="", signature=NATIVE):
        name = op + suffix
        if (not suffix and op in EFFECT) or (suffix == "_general" and op in INLINE):
            self.take("pub")
        self.opcode = op
        self.methods.append(name)
        self.lines[name] = self.take("fn")
        self.take(name + signature + " {")

    def entry(self):
        need, _ = EFFECT[self.opcode]
        bound = "height < cap" if self.opcode == LOAD else f"height >= {need}"
        return FRAME + ["height == cap - sp", bound]

    def metadata(self, line, index):
        # Slot 0 is the handler. Only slot 1 holds the admitted push metadata.
        self.goal(line, "inline metadata index", ["items >= 3"], f"{index} < items")
        self.goal(line, "inline metadata slot", [], f"{index} == 1")

    def successor(self, line):
        count = 2 if self.opcode in INLINE else 1
        self.goal(line, "next dispatch item", [f"items >= {count + 1}"], f"{count} < items")

    def slot(self, line, kind, index, sentinel=False):
        facts = self.entry()
        if not sentinel:
            # sp[0] is a spill slot. The logical top is in a register.
            self.goal(line, kind + " below cached top", facts, f"{index} > 0")
        test = "<=" if sentinel else "<"
        self.goal(line, kind + " slot", facts, f"sp + {index} {test} cap")
        self.goal(line, kind + " address", facts, f"base + 32 * (sp + {index} + 1) <= {USIZE+1}")

    def outgoing(self, line, delta):
        _, consumed = EFFECT[self.opcode]
        post = "sp - 1" if delta == -1 else f"sp + {delta}"
        height = "height + 1" if consumed == -1 else f"height - {consumed}"
        self.goal(line, "outgoing stack pointer", self.entry(), f"{post} <= cap")
        self.goal(line, "outgoing height", self.entry(), f"cap - ({post}) == {height}")
        self.goal(line, "outgoing spill address", self.entry(), f"base + 32 * (({post}) + 1) <= {USIZE+1}")

    def transfer(self, target):
        line = self.take(f"return @call(handler_abi.tail_mod, {target}, {ARGS}); }}")
        need, _ = EFFECT[self.opcode]
        bound = "sp > 0" if self.opcode == LOAD else f"sp + {need} <= cap"
        self.goal(line, "tail call preserves operands", self.entry(), bound)
        self.slot(line, "tail call spill", 0, sentinel=True)


def operand(r, op):
    # The wrapped sum is a Word. Treat the resulting offset as arbitrary
    # until the succeeding memory check, without assuming unbounded addition.
    prefix = "handler_abi.fromLimbs(WordType, t0, t1, t2, t3) +% " if op == ADD else ""
    at, (index,) = r.parse(f"const off = {prefix}sp[NUMBER];")
    r.slot(at, "offset operand", index)


def native_effect(r, op, pointer, gas):
    if op == LOAD:
        line = r.take(f"s.push_unsafe(@truncate(memory_mod.loadWordBigEndian({pointer})));")
        r.stack(line, "push_unsafe")
        delta = -1
    elif op in (STORE, BYTE):
        line = r.take("byte.* = @truncate(s.pop_unsafe());" if op == BYTE else
                      f"memory_mod.storeWordBigEndian({pointer}, s.pop_unsafe());")
        r.stack(line, "pop_unsafe")
        delta = 1
    elif op == DUP:
        line = r.take(f"memory_mod.storeWordBigEndian({pointer}, s.tos);")
        at, (delta,) = r.parse("s.sp += NUMBER; s.tos = off;")
        r.goal(at, "retained top", r.entry(), f"sp + {delta} < cap")
    else:
        line, (index,) = r.parse(f"memory_mod.storeWordBigEndian({pointer}, s.sp[NUMBER]);")
        r.slot(line, "store operand", index)
        at, (delta,) = r.parse("s.drop_unsafe(NUMBER);")
        r.stack(at, "drop_unsafe", count=delta)
        r.goal(at, "drop advances past spill slot", r.entry(), f"{delta} > 0")
        r.slot(at, "drop reload", delta, sentinel=True)
    at = r.take(f"return N.next(self, .{op.upper()}, cursor, s, {gas}); }}")
    r.successor(at)
    r.outgoing(at, delta)
    return line


def immediate(r, op):
    r.begin(op)
    region, width = ("byte", 1) if op == BYTE else ("word", WORD)
    if op in INLINE:
        off = "cursor[NUMBER].push_inline.value"
    else:
        operand(r, op)
        off = "off"
    for statement in (f"if (self.memory.{region}_in_bounds({off})) {{ @branchHint(.likely);",
                      f"const {region} = self.memory.{region}_ptr_unchecked({off});"):
        at, indices = r.parse(statement)
        if op in INLINE:
            r.metadata(at, indices[0])
    valid = MEMORY + [f"offset + {width} <= total - checkpoint"]
    r.goal(at, "accepted offset cast", valid, f"offset <= {USIZE}")
    r.take(INIT)
    hook = r.take(f"N.before(self, .{op.upper()}, cursor, s, gas);")
    r.slot(hook, "hook spill", 0, sentinel=True)
    line = native_effect(r, op, region, "gas")
    r.span(line, "read" if op == LOAD else "write", valid, f"checkpoint + offset + {width}")
    target = f"{op}_general_handler" if op == BYTE else f"&{op}_grow"
    r.transfer(f"N.outlined({target})")


def growth(r, op):
    r.begin(op, "_grow")
    r.take("if (comptime !N.traced) grown: {")
    if op in INLINE:
        at, (index,) = r.parse("const offset: u64 = cursor[NUMBER].push_inline.value;")
        r.metadata(at, index)
        at, (reject, width) = r.parse("if (offset ORDER MEMORY_LIMIT - NUMBER) break :grown;")
        r.goal(at, "limit subtraction", CONFIG, f"{width} <= limit")
        guard = CONFIG + [f"offset {NEGATE[reject]} limit - {width}"]
        off, cast = "offset", "@intCast"
    else:
        operand(r, op)
        width, = r.read("if (!verified_ops.checkMemoryBoundsFast(off, NUMBER, MEMORY_LIMIT)) break :grown;")
        # Success contract proved separately by bounds_regions.
        guard = LIMIT + [f"{width} <= limit", f"offset <= limit - {width}"]
        off, cast = "off", "@truncate"
    at = r.take(f"const offset_usize: usize = {cast}({off});")
    r.goal(at, "lossless offset", guard, f"offset <= {USIZE}")
    at, (delta,) = r.parse("const end = offset_usize + NUMBER;")
    r.goal(at, "growth end", guard, f"offset + {delta} <= limit")
    r.goal(at, "growth covers word", guard, f"offset + {WORD} <= offset + {delta}")
    r.take("""
        const cost = self.memory.get_expansion_cost(end);
        const gas_after = if (comptime FrameType.gas_checks_disabled) gas else
            verified_ops.chargeGasChecked(FrameType.GasType, gas, cost) orelse break :grown;
    """)
    grow = "growWithinCapacityZeroed(end)" if op == LOAD else "growWithinCapacityForWordWrite(offset_usize)"
    at = r.take(f"if (!self.memory.{grow}) {{")
    requested = delta if op == LOAD else WORD
    r.goal(at, "in-place request", guard, f"offset + {requested} <= {USIZE}")
    at = r.take("self.memory.ensure_capacity(self.getEvm().getCallArenaAllocator(), end) catch break :grown;")
    r.goal(at, "allocation request", guard, f"offset + {delta} <= {U32}")
    r.take(f"if (!self.memory.word_in_bounds({off})) break :grown; }}" + INIT)
    line = native_effect(r, op, f"self.memory.word_ptr_unchecked({off})", "gas_after")
    # Each branch refers to its own post-growth view. A successful
    # allocation alone supplies no unchecked pointer premise.
    end = f"checkpoint + offset + {WORD}"
    r.span(line, "in-place growth", MEMORY + ["checkpoint == 0", f"offset + {requested} <= total"], end)
    r.span(line, "rechecked growth", MEMORY + [f"offset + {WORD} <= total - checkpoint"], end)
    r.transfer(f"{op}_general_handler")


def expansion(r):
    r.take("""
        const MEMORY_LIMIT: u64 = @min(FrameType.Memory.MEMORY_LIMIT, std.math.maxInt(u32));
        inline fn chargeGas(self: *FrameType, cost: u64) bool { return self.chargeDynamicGas(cost); }
    """)
    r.begin("charge_memory_expansion", signature="""(self: *FrameType,
            comptime opcode: Dispatch.UnifiedOpcode, offset: usize, size: u8,) Error!void""")
    at, (reject,) = r.parse("if (offset ORDER MEMORY_LIMIT - size) {")
    args = CONFIG + [f"size <= {WORD}"]
    r.goal(at, "limit subtraction", args, "size <= limit")
    r.take("self.afterComplete(opcode); return Error.OutOfBounds; }")
    valid = args + [f"offset {NEGATE[reject]} limit - size"]
    # Establish this even on the gas-disabled success edge. General handlers
    # may use the result only *after* their try call returns successfully.
    at = r.take("if (comptime FrameType.gas_checks_disabled) return;")
    r.goal(at, "successful expansion", valid, "offset + size <= limit")
    at = r.take("const cost = self.memory.get_expansion_cost(@intCast(offset + size));")
    r.goal(at, "expansion cost argument", valid, f"offset + size <= {U32}")
    r.take("if (!chargeGas(self, cost)) { self.afterComplete(opcode); return Error.OutOfGas; } }")


def general(r, op):
    code = op.upper()
    r.begin(op, "_general", GENERAL)
    r.take(f"""self.beforeInstruction(.{code}, cursor);
        const dispatch_opcode_data = @import("../preprocessor/dispatch_opcode_data.zig");""")
    at = r.take(f"const op_data = dispatch_opcode_data.getOpData(.{code}, Dispatch, Dispatch.Item, cursor);")
    r.successor(at)
    if op in INLINE:
        r.metadata(at, 1)
        r.take("const offset = op_data.metadata.value;")
    delta = 0
    if op != LOAD:
        # Diagnostics are consumed, never assumed. The stack proof uses the
        # dispatch height and the preceding pops, including DUP2's peek.
        need = EFFECT[op][0]
        label = code.removesuffix("_INLINE")
        text = f"{label} requires {need} stack item" + ("s" if need > 1 else "")
        r.take(f'{{ (&self.getEvm().tracer).assert(self.stack.size() >= {need}, "{text}"); }}')
        for name in (("a", "b", "value") if op == ADD else ("value",)):
            r.stack(r.take(f"const {name} = self.stack.pop_unsafe();"), "pop_unsafe", delta, native=False)
            delta += 1
        if op == DUP:
            r.stack(r.take("const offset = self.stack.peek_unsafe();"), "peek_unsafe", delta, native=False)
        if op == ADD:
            r.take("const offset = a +% b;")
    failure = f"self.afterComplete(.{code}); return Error.OutOfBounds; }}"
    reject, = r.read("if (offset ORDER std.math.maxInt(usize)) { @branchHint(.unlikely);")
    r.take(failure)
    at = r.take("const offset_usize = @as(usize, @intCast(offset));" if op in INLINE else
                "const offset_usize: usize = @intCast(offset);")
    path = CONFIG + [f"offset {NEGATE[reject]} {USIZE}"]
    r.goal(at, "offset usize cast", path, f"offset <= {USIZE}")
    if op == BYTE:
        reject, = r.read("if (offset_usize ORDER MEMORY_LIMIT) {")
        r.take(failure)
        path.append(f"offset {NEGATE[reject]} limit")
    at, (size,) = r.parse(f"try charge_memory_expansion(self, .{code}, offset_usize, NUMBER);")
    r.goal(at, "expansion size", path, f"{size} <= {WORD}")
    path.append(f"offset + {size} <= limit")
    if op == STORE:
        r.take("const value_u256 = @as(u256, value);")
    if op == BYTE:
        r.take("const byte_value = @as(u8, @truncate(value));")
    else:
        at = r.take("const offset_u32 = std.math.cast(u32, offset_usize) orelse {")
        r.goal(at, "word offset cast", path, f"offset <= {U32}")
        r.take(failure + ";")
    call = {LOAD: "const value_u256 = self.memory.get_u256_evm",
            BYTE: "self.memory.set_byte_evm"}.get(op, "self.memory.set_u256_evm")
    at = r.take(call + "(self.getEvm().getCallArenaAllocator(),")
    if op == BYTE:
        cast = r.take("@as(u32, @intCast(offset_usize)), byte_value,")
        r.goal(cast, "byte offset cast", path, f"offset <= {U32}")
    else:
        r.take("offset_u32,")
        if op != LOAD:
            r.take("value_u256," if op == STORE else "@as(u256, value),")
    width = 1 if op == BYTE else WORD
    r.goal(at, "memory access covered", path, f"offset + {width} <= limit")
    r.goal(at, "memory access end", path, f"offset + {width} <= {U32}")
    r.take(") catch |err| switch (err) { memory_mod.MemoryError.OutOfBounds")
    if op in INLINE:
        r.take("=> {" + failure)
    r.take(",")
    r.take("memory_mod.MemoryError.MemoryOverflow => {" + failure + ",")
    r.take(f"else => {{ self.afterComplete(.{code}); return Error.AllocationError; }}, }};")
    if op == LOAD:
        r.take("""
            const value = @as(WordType, @truncate(value_u256));
            { (&self.getEvm().tracer).assert(self.stack.size() < @TypeOf(self.stack).stack_capacity,
                "PUSH_MLOAD requires stack space",); }
        """)
        r.stack(r.take("self.stack.push_unsafe(value);"), "push_unsafe", native=False)
        delta -= 1
    r.take(f"self.afterInstruction(.{code}, op_data.next_handler, op_data.next_cursor.cursor);")
    at = r.take("return op_data.next_cursor.cursor; }")
    r.outgoing(at, delta)


def test_section(r):
    r.take("""
        const testing = std.testing;
        const primitives = @import("voltaire");
        const Opcode = @import("../opcodes/opcode.zig").Opcode;
        const FusedEvm = @import("../evm.zig").Evm(.{});
        const PlainEvm = @import("../evm.zig").Evm(.{ .enable_fusion = false });
        const TestProgram = struct
    """)
    r.group("{")
    r.take("; fn memoryCost(bytes: u64) u64")
    r.group("{")
    r.take("fn wordBytes(value: u256) [32]u8")
    r.group("{")
    while r.peek():
        r.take("test")
        title, line = r.pop()
        require(title.startswith('"'), f"handlers_memory_synthetic.zig:{line}: expected test title")
        r.group("{")


def analyze(raw: bytes, emit) -> dict:
    r = Fusion(raw)
    r.take("""
        const std = @import("std");
        const verified_ops = @import("../core/verified_ops.zig");
        const FrameConfig = @import("../frame/frame_config.zig").FrameConfig;
        const log = @import("../log.zig");
        const memory_mod = @import("../memory/memory.zig");
        const GasConstants = @import("voltaire").GasConstants;
        const OpcodeSynthetic = @import("../opcodes/opcode_synthetic.zig").OpcodeSynthetic;
        pub fn Handlers(FrameType: type) type {
            return struct {
                pub const Error = FrameType.Error;
                pub const Dispatch = FrameType.Dispatch;
                pub const WordType = FrameType.WordType;
                const handler_abi = @import("../preprocessor/handler_abi.zig");
                const N = handler_abi.Native(FrameType);
    """)
    for op in (*INLINE, DUP, ADD):
        r.take(f"const {op}_general_handler = handler_abi.wrap(FrameType, {op}_general);")
    for op in INLINE:
        immediate(r, op)
        if op != BYTE:
            growth(r, op)
    r.begin(EXIT)
    r.take("const s = N.StackView.init(sp, t0, t1, t2, t3);")
    at = r.take("N.before(self, .PUSH_MEMORY_OUT_OF_BOUNDS, cursor, s, gas);")
    r.slot(at, "hook spill", 0, sentinel=True)
    at = r.take("return N.exit(self, .PUSH_MEMORY_OUT_OF_BOUNDS, s, gas, .out_of_bounds); }")
    r.outgoing(at, 0)
    for op in (DUP, ADD):
        immediate(r, op)
        growth(r, op)
    for op in (DUP, ADD):
        general(r, op)
    expansion(r)
    for op in INLINE:
        general(r, op)
    r.take("}; }")
    test_section(r)
    for claim in r.claims:
        emit(*claim)
    return {
        "methods": r.methods, "declaration_lines": r.lines, "caller_contracts": r.contracts,
        "forwarders": ["chargeGas"],
        "uncovered": ["TestProgram", "memoryCost", "wordBytes", "test blocks"],
        "external_preconditions": [
            "64-bit usize, u256 words, 32 <= capped memory limit <= maxInt(u32). "
            "Memory, Stack and StackView satisfy their region contracts, including a live sentinel.",
            "Dispatch supplies one free slot for PUSH_MLOAD_INLINE, one operand for PUSH stores, "
            "two for DUP2_MSTORE and three for ADD_MSTORE. The cached top and stored suffix agree.",
            "Valid initialized dispatch window with a successor after each continuing opcode, "
            "and one push metadata item between the opcode and successor for inline offsets.",
            "Hooks, gas calls, errors and tail transfers preserve live operands and backing. "
            "Growth yields a synchronized view or valid failure state. Fast word writes own the "
            "skipped word until the immediate overwrite.",
        ],
        "limits": [
            "Conditional bounds and stack effects, assuming block prevalidation, handler ABI, "
            "cursor layout and imported call contracts. No proof of opcode values, gas or lifetime.",
            "chargeGas is a forwarding call. Test helpers and machine code are outside the proof.",
        ],
    }
