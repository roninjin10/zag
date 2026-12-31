"""Source-directed range and initialization checks for Guillotine Bytecode."""
from .capture import require, Unsupported
from .word_regions import Reader, Method, NEGATE, USIZE, PAIRS, tokens

OPS = "src/core/verified_ops.zig"
BYTECODE = "src/bytecode/bytecode.zig"
FRAME = ["length + 33 <= maxpc", "maxpc <= 4294967295"]
PUSH = ["opcode >= 96", "opcode <= 127"]
PTR = "code: []const u8"


def definitions(raw):
    """Select complete methods only at their actual declaration depth."""
    r = Reader(list(tokens(raw.decode())))
    found = {}

    def prefix_of(size):
        return [t for t, _ in r.source[r.pos:r.pos+size]]

    def collect(prefix=""):
        start = r.pos
        if r.peek() == "pub":
            r.pop()
        if r.peek() in ("inline", "noinline"):
            r.pop()
        r.take("fn")
        name, _ = r.pop()
        key = prefix + name
        require(key not in found, f"bytecode.zig: duplicate {key}")
        r.group("(")
        while r.peek() != "{":
            word, line = r.pop()
            if word == "struct":  # anonymous result of staticJumpiAfter
                r.group("{")
            elif word == "@":
                r.take("Int")
                r.group("(")
            else:
                require(word not in (";", "fn", "}", "(", ")"), f"bytecode.zig:{line}: expected body")
        r.group("{")
        found[key] = r.source[start:r.pos]

    r.take("""
        const std = @import("std");
        const log = @import("../log.zig");
        const builtin = @import("builtin");
        const ArrayList = std.ArrayListAligned;
        const Opcode = @import("../opcodes/opcode.zig").Opcode;
        const bytecode_config = @import("bytecode_config.zig");
        const verified_ops = @import("../core/verified_ops.zig");
        const BytecodeConfig = bytecode_config.BytecodeConfig;
        const fork_gas = @import("../frame/fork_gas.zig");
        const invariant = @import("../internal/invariant.zig");
        const BITS_PER_BYTE = 8; const BITMAP_SHIFT = 3; const BITMAP_MASK = 7;
        const INITCODE_GAS_PER_WORD = 2; const BYTES_PER_WORD = 32; const MAX_PUSH_BYTES = 32;
        const OPCODE_TABLE_SIZE = 256; const CACHE_LINE_SIZE = 64; const PREFETCH_DISTANCE = 256;
        pub fn Bytecode(cfg: BytecodeConfig) type {
            cfg.validate(); return struct {
                const Self = @This();
                pub const profile = cfg.fusion_profile; const mask = profile.mask;
                pub const fusions_enabled = cfg.fusions_enabled and mask.bits != 0;
                pub const ValidationError = error{ InvalidOpcode, TruncatedPush, InvalidJumpDestination,
                                                  OutOfMemory, InitcodeTooLarge, };
                pub const IteratorError = error{AnalysisInvariant};
                pub const Stats = @import("bytecode_stats.zig").BytecodeStats;
                pub const PcType = cfg.PcType();
                const PackedBits = packed struct(u4) {
                    is_push_data: bool, is_op_start: bool, is_jumpdest: bool, is_fusion_candidate: bool,
                };
                comptime {
                    if (@sizeOf(PackedBits) != 1) @compileError("PackedBits must take one byte per code position");
                }
    """)
    for decl in ("BasicBlock = struct", "FusionInfo = union(enum)"):
        r.take("pub const " + decl)
        r.group("{")
        r.take(";")
    r.take("pub const Iterator = struct { bytecode: *const Self, pc: PcType, enable_fusion: bool = true,")
    collect("Iterator.")
    r.take("pub const BlockInfo = struct { gas: u32, min_stack: i16, max_stack: i16 };")
    for table in ("halts_as_invalid: [256]bool", "static_gas: [256]u32"):
        while prefix_of(2) != ["pub", "const"]:
            collect("Iterator.")
        r.take("pub const " + table + " = blk:")
        r.group("{")
        r.take(";")
    while r.peek() != "}":
        collect("Iterator.")
    r.take("}; pub const OpcodeData = union(enum)")
    r.group("{")
    r.take("""; full_code: []const u8, runtime_code: []const u8, allocator: std.mem.Allocator,
                packed_bitmap: []PackedBits, opcode_count: usize = 0, jumpdest_count: usize = 0,""")
    while r.peek() != "}":
        if prefix_of(2) == ["pub", "const"]:
            if prefix_of(3) == ["pub", "const", "push0_fusable"]:
                r.take("""pub const push0_fusable = fork_gas.isOpcodeDefined(cfg.hardfork, 0x5F);
                          pub const shift_fusable = fork_gas.isOpcodeDefined(cfg.hardfork, 0x1B) and
                                                    fork_gas.isOpcodeDefined(cfg.hardfork, 0x1C);""")
            else:
                r.take("pub const fusion_constituents = blk:")
                r.group("{")
                r.take("; comptime")
                r.group("{")
        else:
            collect()
    r.take("""}; }
              const default_config = BytecodeConfig{};
              pub const BytecodeDefault = Bytecode(default_config);
              pub const BytecodeValidationError = BytecodeDefault.ValidationError;
              pub const createBytecode = Bytecode;""")
    while r.peek():
        if r.peek() == "test":
            r.pop()
            title, line = r.pop()
            require(title.startswith('"'), f"bytecode.zig:{line}: expected test title")
            r.group("{")
        elif r.peek() == "const":
            r.take("const testing = std.testing;")
        else:
            collect()
    return found


def pc_guard(raw):
    """Inspect top-level declarations in the same verified_ops that Zig imports."""
    r = Reader(list(tokens(raw.decode())))
    headroom = guard = None
    while r.peek():
        if r.peek() in PAIRS:
            r.group(r.peek())
            continue
        if r.peek() in PAIRS.values():
            raise Unsupported("verified_ops.zig: unmatched delimiter")
        prefix = [t for t, _ in r.source[r.pos:r.pos+4]]
        if prefix[:3] == ["pub", "const", "pc_headroom"]:
            require(headroom is None, "verified_ops.zig: duplicate pc_headroom")
            headroom, = r.read("pub const pc_headroom: u32 = NUMBER;")
        elif prefix == ["pub", "inline", "fn", "codeFitsPc"]:
            require(guard is None, "verified_ops.zig: duplicate codeFitsPc")
            _, _, guard = r.function()
        else:
            r.pop()
    require(guard and headroom, "verified_ops.zig: missing codeFitsPc or pc_headroom")
    f = Method("codeFitsPc", guard)
    f.take("pub inline fn codeFitsPc(code_len: u64, pc_max: u64) bool {")
    line = f.take("if (pc_max")
    reject, = f.read("ORDER pc_headroom) return false;")
    ok = [f"maxpc {NEGATE[reject]} {headroom}"]
    f.prove(line, "guard-subtraction", ok, f"{headroom} <= maxpc")
    line = f.take("return code_len")
    rel, = f.read("ORDER pc_max - pc_headroom; }")
    f.prove(line, "pc-headroom", ok + [f"length {rel} maxpc - {headroom}"], "length + 33 <= maxpc")
    require(not f.peek(), "verified_ops.zig: unexpected trailing code")
    return f


class Body(Method):
    def access(self, line, kind, facts, index, extent="length"):
        self.prove(line, kind + "-index", facts, f"{index} < {extent}")
        self.address(line, kind, facts, f"{index} + 1", extent)

    def step(self, line, kind, facts, start, amount, limit):
        self.prove(line, kind + "-progress", facts, f"{start} < {start} + ({amount})")
        self.prove(line, kind + "-fits", facts, f"{start} + ({amount}) <= {limit}")


class Profile:
    def __init__(self, raw, guard):
        self.functions = definitions(raw)
        self.guard = guard
        self.checked = {}

    def method(self, name, signature):
        require(name in self.functions, f"bytecode.zig: missing {name}")
        require(name not in self.checked, f"bytecode.zig: duplicate analysis of {name}")
        f = Body(name, self.functions[name])
        f.take(signature + " {")
        self.checked[name] = f
        return f

    def finish(self, emit):
        for f in self.checked.values():
            f.take("}")
            require(not f.peek() and f.claims, f"bytecode.zig: incomplete analysis of {f.name}")
        for f in [self.guard, *self.checked.values()]:
            for claim in f.claims:
                emit(*claim)
        return {
            "methods": [self.guard.name, *self.checked],
            "sources": {self.guard.name: OPS},
            "uncovered": sorted(self.functions.keys() - self.checked.keys()),
            "external_preconditions": PRECONDITIONS,
            "limits": LIMITS,
        }


def accessors(p):
    f = p.method("len", "pub inline fn len(self: Self) PcType")
    line = f.take("return @intCast(self.runtime_code.len);")
    f.prove(line, "length-cast", FRAME, "length <= maxpc")
    for name, prefix in (("raw", "pub inline"), ("rawWithoutMetadata", "pub")):
        f = p.method(name, f"{prefix} fn {name}(self: Self) []const u8")
        line = f.take("return self.runtime_code;")
        f.address(line, "loan", ["index < length"], "index + 1", "length")

    f = p.method("get", "pub inline fn get(self: Self, index: PcType) ?u8")
    reject, = f.read("if (index ORDER self.runtime_code.len) return null;")
    line = f.take("return self.runtime_code[index];")
    accepted = [f"pc {NEGATE[reject]} length"]
    f.access(line, "code-read", accepted, "pc")
    f = p.method("get_unsafe", "pub inline fn get_unsafe(self: Self, index: PcType) u8")
    f.take('invariant.assert(index < self.runtime_code.len, "Bytecode.get_unsafe: index out of bounds");')
    line = f.take("return self.runtime_code[index];")
    f.access(line, "unchecked-code-read", ["pc < length"], "pc")

    for name, result, call, facts in (("getOpcode", "?u8", "get", accepted),
                                      ("getOpcodeUnsafe", "u8", "get_unsafe", ["pc < length"])):
        f = p.method(name, f"pub inline fn {name}(self: Self, pc: PcType) {result}")
        line = f.take(f"return self.{call}(pc);")
        f.prove(line, "opcode-read", facts, "pc + 1 <= length")

    f = p.method("isValidJumpDest", "pub fn isValidJumpDest(self: Self, pc: PcType) bool")
    reject, = f.read("if (pc ORDER self.len()) return false;")
    f.take('invariant.assert(pc < self.packed_bitmap.len, "Bytecode.isValidJumpDest: pc out of bitmap bounds");')
    line = f.take("return self.packed_bitmap[pc].is_jumpdest;")
    f.access(line, "jump-bitmap-read", [f"pc {NEGATE[reject]} length", "length <= initialized",
                                      "initialized <= bitmap"], "pc", "initialized")
    return accepted


def push(p):
    f = p.method("pushValuePadded", "pub fn pushValuePadded(self: Self, push_pc: usize, size: usize) u256")
    line = f.take("return pushValueIn(self.runtime_code, push_pc, size);")
    f.prove(line, "first-byte-fits", FRAME + ["pc <= length"], f"pc + 1 <= {USIZE}")

    f = p.method("pushValueIn", f"pub inline fn pushValueIn({PTR}, push_pc: usize, size: usize) u256")
    line = f.take("const first = push_pc + 1;")
    entry = FRAME + ["pc <= length", f"pc + size <= {USIZE}"]
    f.prove(line, "first-byte-fits", entry, f"pc + 1 <= {USIZE}")
    start = entry + ["first == pc + 1"]
    f.take("if (size == 1) {")
    line = f.take("return if (first")
    rel, = f.read("ORDER code.len) code[first] else 0; }")
    f.access(line, "push1", start + [f"first {rel} length"], "first")

    line = f.take("if (size == 2 and first +")
    ahead, rel = f.read("NUMBER ORDER code.len) {")
    f.prove(line, "push2-test", start, f"first + {ahead} <= {USIZE}")
    line = f.take("return std.mem.readInt(u16,")
    count, = f.read("code[first..][0..NUMBER], .big); }")
    f.prove(line, "push2-width", [], f"{count} == 2")
    f.span(line, "push2", start + [f"first + {ahead} {rel} length"], "first", f"first + {count}", "length")

    for width in (8, 32):
        bits = width * 8
        line = f.take("if (size")
        op, maximum, rel, minimum, test, back = f.read(
            "ORDER NUMBER and size != 0 and code.len ORDER NUMBER and first ORDER code.len - NUMBER) {")
        guard = [f"size {op} {maximum}", "size != 0", f"length {rel} {minimum}"]
        f.prove(line, "window-subtract", guard, f"{back} <= length")
        success = guard + [f"first {test} length - {back}"]
        line = f.take(("return" if width == 8 else "const word =") + f" std.mem.readInt(u{bits},")
        count, = f.read("code[first..][0..NUMBER], .big)")
        f.prove(line, "window-width", [], f"{count} == {width}")
        f.span(line, "push-window", success, "first", f"first + {count}", "length")
        if width == 32:
            f.take("; return word")
        full, shift = f.read(">> @intCast((NUMBER - size) * NUMBER); }")
        f.prove(line, "shift-subtract", guard, f"size <= {full}")
        f.prove(line, "shift-count", guard, f"({full} - size) * {shift} < {bits}")

    line = f.take("return pushValueSlow(code, first, size);")
    f.prove(line, "slow-call", start, f"first + size <= {USIZE + 1}")

    f = p.method("pushValueSlow", f"noinline fn pushValueSlow({PTR}, first: usize, size: usize) u256")
    f.take("if (size > 32) { var value: u256 = 0; var i: usize = 0;")
    op, step = f.read("while (i ORDER size) : (i += NUMBER) {")
    loop = [f"i {op} size", f"size <= {USIZE}", f"first + size <= {USIZE + 1}"]
    line = f.take("const index = first + i;")
    f.prove(line, "wide-index-add", loop, f"first + i <= {USIZE}")
    f.step(line, "wide-loop", loop, "i", step, "size")
    line = f.take("const byte: u8 = if (index")
    guard, = f.read("ORDER code.len) code[index] else 0;")
    f.access(line, "wide-read", loop + [f"first + i {guard} length"], "first + i")
    f.take("value = (value << 8) | byte; } return value; }")
    line = f.take("var bytes:")
    array_len, = f.read("[NUMBER]u8 = @splat(0);")
    f.prove(line, "zero-initialized-word", [], f"{array_len} == 32")
    line = f.take("const available = if (first")
    reject, = f.read("ORDER code.len) 0 else @min(size, code.len - first);")
    f.prove(line, "remaining-subtraction", [f"first {NEGATE[reject]} length"], "first <= length")
    f.take('invariant.assert(available <= size and available <= 32, "Bytecode.pushValueSlow: bad available count");')
    line = f.take("if (available > 0) @memcpy(bytes[")
    base, = f.read("NUMBER - size ..][0..available], code[first..][0..available]);")
    copy = ["size <= 32", "available > 0", "available <= size", f"first {NEGATE[reject]} length",
            "available <= length - first"]
    f.prove(line, "padded-start", copy, f"size <= {base}")
    f.span(line, "padded-destination", copy, f"{base} - size", f"{base} - size + available", array_len)
    f.span(line, "padded-source", copy, "first", "first + available", "length")
    line = f.take("return std.mem.readInt(u256, &bytes, .big);")
    f.prove(line, "padded-read", ["index < 32"], f"index < {array_len}")


def read_push(p, accepted, dynamic):
    if dynamic:
        name, tail = "readPushValueN", "size: u8) ?u256"
    else:
        name, tail = "readPushValue", "comptime size: comptime_int) ?@Int(.unsigned, size * 8)"
    f = p.method(name, f"pub fn {name}(self: Self, pc: PcType, {tail}")
    f.take("const opcode = self.get(pc) orelse return null;")
    if dynamic:
        f.take("if (size == 0) return if (opcode == 0x5F) 0 else null;")
        reject, maximum = f.read("if (size ORDER NUMBER) return null;")
        bounds = ["size != 0", f"size {NEGATE[reject]} {maximum}"]
    else:
        bounds = ["size >= 1", "size <= 32"]
    line = f.take("const expected_push = 0x60 + (size - 1);")
    f.prove(line, "size-subtraction", bounds, "1 <= size")
    f.prove(line, "opcode-fits", bounds, "96 + (size - 1) <= 255")
    if dynamic:
        f.take("if (opcode != expected_push and opcode != 0x5F) return null; if (opcode == 0x5F) return 0;")
    else:
        f.take("if (opcode != expected_push) return null;")
    line = f.take("const start: usize = @as(usize, pc) + 1; const end_pc = start + size;")
    before = FRAME + accepted + bounds
    f.prove(line, "push-end-add", before, f"pc + 1 + size <= {USIZE}")
    reject, = f.read("if (end_pc ORDER self.len()) return null;")
    if dynamic:
        f.take('invariant.assert(size >= 1 and size <= 32, "Bytecode.readPushValueN: push size out of 1..32 range");')
        f.take("var value: u256 = 0;")
    else:
        f.take('invariant.assert(end_pc <= self.runtime_code.len, "Bytecode.readPushValue: end_pc exceeds code len");')
        f.take("var value: @Int(.unsigned, size * 8) = 0;")
    f.take("for (start..end_pc) |i| {")
    line = f.take("value = std.math.shl(" + ("u256" if dynamic else "@TypeOf(value)") +
                  ", value, 8) | self.get_unsafe(@intCast(i)); } return value;")
    each = before + [f"pc + 1 + size {NEGATE[reject]} length", "pc + 1 <= i", "i < pc + 1 + size"]
    f.prove(line, "pc-cast", each, "i <= maxpc")
    f.access(line, "push-byte", each, "i")


def navigation(p):
    f = p.method("getInstructionSize", "pub fn getInstructionSize(self: Self, pc: PcType) PcType")
    f.take("""const opcode = self.get(pc) orelse return 1;
              if (opcode >= 0x60 and opcode <= 0x7F) { const push_size = opcode - 0x5F;""")
    line = f.take("return 1 + push_size; } return 1;")
    f.prove(line, "push-size-subtract", PUSH, "95 <= opcode")
    f.prove(line, "instruction-size", PUSH, "1 + (opcode - 95) <= 33")
    f = p.method("getNextPc", "pub fn getNextPc(self: Self, pc: PcType) ?PcType")
    f.take("const size = self.getInstructionSize(pc);")
    line = f.take("const next = pc + size;")
    valid = FRAME + ["pc <= length", "size >= 1", "size <= 33"]
    f.step(line, "next", valid, "pc", "size", "maxpc")
    reject, = f.read("if (next ORDER self.len()) return null;")
    line = f.take("return next;")
    f.prove(line, "successful-next", valid + [f"pc + size {NEGATE[reject]} length"], "pc + size < length")

    f = p.method("analyzeJumpDests", """pub fn analyzeJumpDests(
        self: Self, context: anytype, callback: fn (@TypeOf(context), pc: PcType) void,
    ) void""")
    rel, = f.read("var i: PcType = 0; while (i ORDER self.runtime_code.len) { @branchHint(.likely);")
    line = f.take("const op = self.runtime_code[i];")
    loop = FRAME + [f"i {rel} length"]
    f.access(line, "scan", loop, "i")
    f.take("""if (op >= @backingInt(Opcode.PUSH1) and op <= @backingInt(Opcode.PUSH32)) {
                  const n = op - (@backingInt(Opcode.PUSH1) - 1);""")
    line = f.take("i +=")
    delta, = f.read("NUMBER + n; } else {")
    f.step(line, "push-skip", loop + PUSH, "i", f"{delta} + (opcode - 95)", "maxpc")
    f.take("if (op == @backingInt(Opcode.JUMPDEST)) {")
    line = f.take("callback(context, i); }")
    f.prove(line, "callback-pc", loop, "i < length")
    line = f.take("i +=")
    step, = f.read("NUMBER; } }")
    f.step(line, "ordinary-skip", loop, "i", step, "maxpc")


def init(p):
    args = "allocator: std.mem.Allocator, code: []const u8"
    f = p.method("init", f"pub fn init({args}) ValidationError!Self")
    line = f.take("return initWithTracer(allocator, code, null);")
    f.prove(line, "returned-code-fits", FRAME, "length <= maxpc")
    f = p.method("initWithTracer", f"pub fn initWithTracer({args}, tracer: anytype) ValidationError!Self")
    f.take("""if (tracer) |t| { t.onBytecodeAnalysisStart(code.len); }
              if (!verified_ops.codeFitsPc(code.len, std.math.maxInt(PcType))) return error.InitcodeTooLarge;
              const runtime_code = code;
              var self = Self{ .full_code = code, .runtime_code = runtime_code, .allocator = allocator,
                               .packed_bitmap = &.{}, };""")
    line = f.take("try self.buildBitmapsAndValidateWithTracer(runtime_code.len, tracer);")
    f.prove(line, "lookahead", FRAME, "length + 32 <= maxpc")
    f.take("""invariant.assert(self.packed_bitmap.len == @max(runtime_code.len, 1), "Bytecode.init: bitmap len mismatch");
              invariant.assert(self.opcode_count <= runtime_code.len, "Bytecode.init: opcode_count exceeds code len");
              invariant.assert(self.jumpdest_count <= self.opcode_count, "Bytecode.init: jumpdests exceed opcodes");
              if (tracer) |t| { if (runtime_code.len == 0) { t.onBytecodeAnalysisComplete(0, 0, 0); } }""")
    line = f.take("return self;")
    # On the successful build a freshly initialized bitmap is handed off.
    f.prove(line, "nonempty-initialized", ["initialized == length", "pc < length"], "pc < initialized")
    f.prove(line, "empty-sentinel", ["length == 0", "initialized == 1"], "length < initialized")

    f = p.method("deinit", "pub fn deinit(self: *Self) void")
    line = f.take("self.allocator.free(self.packed_bitmap); self.* = undefined;")
    f.prove(line, "bitmap-release", ["issued == released + 1"], "released < issued")
    f.prove(line, "bitmap-closed", ["issued == released + 1"], "issued - (released + 1) == 0")

    f = p.method("createIterator", "pub fn createIterator(self: *const Self) Iterator")
    line = f.take("return Iterator{ .bytecode = self, .pc =")
    start, = f.read("NUMBER, };")
    f.prove(line, "initial-position", FRAME, f"{start} <= length")


def builder_calls(p):
    for name, args, body in (
        ("buildBitmapsAndValidate", "", "WithTracer(self.runtime_code.len, null)"),
        ("buildBitmapsAndValidateWithTracer", ", validation_length: usize, tracer: anytype,",
         "WithLengthAndTracer(validation_length, tracer)"),
        ("buildBitmapsAndValidateWithLength", ", validation_length: usize",
         "WithLengthAndTracer(validation_length, null)"),
    ):
        f = p.method(name, f"fn {name}(self: *Self{args}) ValidationError!void")
        line = f.take("return self.buildBitmapsAndValidate" + body + ";")
        f.prove(line, "validation-fits", FRAME + ["upto <= length"], "upto <= maxpc")

    f = p.method("tracePushJumpPatterns", """fn tracePushJumpPatterns(
        self: *const Self, tracer: anytype, i: PcType, push_end: PcType, validate_up_to: usize,
        push_value: u256, last_push_value: ?u256, last_push_end: PcType,
    ) void""")
    reject, = f.read("if (push_end ORDER validate_up_to) return;")
    line = f.take("const next_op = self.runtime_code[push_end];")
    f.access(line, "trace-next", ["upto <= length", f"nextpc {NEGATE[reject]} upto"], "nextpc")
    f.take("""if (next_op == @backingInt(Opcode.JUMP)) {
                  if (tracer) |tr| { tr.debug(
                      "Detected PUSH + JUMP fusion opportunity at pc={}, push_value={}, next_op={x}",
                      .{ i, push_value, next_op }, ); }
              } else if (next_op == @backingInt(Opcode.JUMPI) and last_push_value != null and last_push_end == i) {
                  if (tracer) |tr| { tr.debug(
                      "Detected PUSH + PUSH + JUMPI fusion opportunity at pc={}, jump_dest={}, next_op={x}",
                      .{ i, last_push_value.?, next_op }, ); }
              }""")

    f = p.method("startsFusionIn", f"pub fn startsFusionIn({PTR}, pc: usize, limit: usize) bool")
    line = f.take("return pc")
    op, = f.read("ORDER limit and fusionAt(code[0..limit], pc) != null;")
    f.prove(line, "fusion-slice", FRAME + ["upto <= length"], "upto + 33 <= maxpc")
    f.prove(line, "fusion-pc", [f"pc {op} upto"], "pc < upto")


def bitmap_builder(p):
    name = "buildBitmapsAndValidateWithLengthAndTracer"
    f = p.method(name, f"fn {name}(self: *Self, validation_length: usize, tracer: anytype,) ValidationError!void")
    f.take("""const N = self.runtime_code.len; const validate_up_to = @min(validation_length, N);
              const zero_bits = PackedBits{
                  .is_push_data = false, .is_op_start = false, .is_jumpdest = false, .is_fusion_candidate = false,
              };
              const push_data_bits = PackedBits{
                  .is_push_data = true, .is_op_start = false, .is_jumpdest = false, .is_fusion_candidate = false,
              };
              if (N == 0) {""")
    line = f.take("self.packed_bitmap = try self.allocator.alloc(PackedBits,")
    count, index = f.read("NUMBER); self.packed_bitmap[NUMBER] = zero_bits; return; }")
    f.prove(line, "sentinel-allocation", [], f"{count} == 1")
    f.prove(line, "sentinel-write", [], f"{index} < {count}")
    f.prove(line, "sentinel-initialized", [f"slot < {count}"], f"slot == {index}")
    f.take("""const bitmap = self.allocator.alloc(PackedBits, N) catch return error.OutOfMemory;
              self.packed_bitmap = bitmap;""")
    line = f.take("if (validate_up_to")
    guard, = f.read("ORDER N) @memset(bitmap[validate_up_to..N], zero_bits);")
    frame = FRAME + ["length > 0", "upto <= length"]
    f.prove(line, "suffix-ordered", frame, "upto <= length")
    f.prove(line, "suffix-initialized", frame + ["upto <= slot", "slot < length"], f"upto {guard} length")
    f.take("""const has_tracer = comptime @TypeOf(tracer) != @TypeOf(null);
              const describes_fusions = comptime fusions_enabled and has_tracer;
              var last_push_value: ?u256 = null; var last_push_end: PcType = 0;
              const code = self.runtime_code;""")
    line = f.take("var opcode_count: usize =")
    initial, found, start, rel = f.read("""NUMBER; var jumpdest_count: usize = NUMBER;
                                          var i: PcType = NUMBER; while (i ORDER validate_up_to) {""")
    f.prove(line, "initial-prefix", frame, f"{start} <= 0")
    f.prove(line, "initial-count", frame, f"{initial} <= {start}")
    f.prove(line, "initial-jumps", frame, f"{found} <= {initial}")
    # The initialized bitmap is [0,i) union [upto,length). Prove coverage
    # of each newly claimed prefix byte, even for a truncated final PUSH.
    head = frame + ["jumps <= ops", "ops <= i", "i <= upto"]
    body = head + [f"i {rel} upto"]
    line = f.take("const op = code[i];")
    f.access(line, "opcode", body, "i")
    f.prove(line, "fusion-call", body, "i < upto")
    line = f.take("opcode_count +=")
    inc, = f.read("NUMBER;")
    f.prove(line, "count-add", body, f"ops + {inc} <= {USIZE}")
    f.take("""if (comptime has_tracer) {
                  if (std.enums.fromInt(Opcode, op) == null) {
                      if (tracer) |tr| tr.onInvalidOpcode(@intCast(i), op);
                  }
              }
              if (op >= @backingInt(Opcode.PUSH1) and op <= @backingInt(Opcode.PUSH32)) {
                  const n: u8 = op - (@backingInt(Opcode.PUSH1) - 1);""")
    line = f.take("const available: PcType = @intCast(@min(@as(usize, n), validate_up_to - @as(usize, i) - 1));")
    f.prove(line, "push-remaining", body, "i + 1 <= upto")
    f.prove(line, "push-width", PUSH, "opcode - 95 <= 32")
    f.prove(line, "push-width-subtract", PUSH, "95 <= opcode")
    branch = body + PUSH + ["available <= opcode - 95", "available <= upto - i - 1"]
    f.prove(line, "available-cast", branch, "available <= maxpc")
    line = f.take("const push_end: PcType = i +")
    skip, = f.read("NUMBER + available;")
    push = branch + [f"nextpc == i + {skip} + available"]
    f.prove(line, "push-end-fits", push, "nextpc <= maxpc")
    f.take("const is_fusion = startsFusionIn(code, i, validate_up_to);")
    line = f.take("""bitmap[i] = .{ .is_push_data = false, .is_op_start = true,
                     .is_jumpdest = false, .is_fusion_candidate = is_fusion, };""")
    f.access(line, "push-bit-write", push, "i")
    line = f.take("if (available")
    pred, offset = f.read("ORDER 0) @memset(bitmap[i + NUMBER .. push_end], push_data_bits);")
    fill = push + [f"available {pred} 0"]
    f.span(line, "push-data", fill, f"i + {offset}", "nextpc", "length")
    missing = push + ["i <= slot", "slot < nextpc", "slot != i"]
    f.prove(line, "push-data-filled", missing, f"available {pred} 0")
    f.prove(line, "push-data-coverage", missing, f"i + {offset} <= slot")
    f.take("""if (comptime has_tracer) {
                  if (available < n) {
                      if (tracer) |tr| tr.onTruncatedPush(@intCast(i), @intCast(n), available);
                  }
                  if (comptime describes_fusions) {""")
    line = f.take("const push_value = self.pushValuePadded(i, n);")
    f.prove(line, "padded-call", push, f"i + (opcode - 95) <= {USIZE}")
    f.take("""self.tracePushJumpPatterns(tracer, i, push_end, validate_up_to, push_value,
                                          last_push_value, last_push_end, );
              last_push_value = push_value; last_push_end = push_end; } }""")
    line = f.take("i = push_end; } else {")
    f.prove(line, "push-progress", push, "i < nextpc")
    f.prove(line, "push-prefix", push, "nextpc <= upto")
    f.prove(line, "push-count", push, f"ops + {inc} <= nextpc")
    f.prove(line, "push-jumps", push, f"jumps <= ops + {inc}")
    f.take("""var bits = PackedBits{
                  .is_push_data = false, .is_op_start = true, .is_jumpdest = false, .is_fusion_candidate = false,
              };
              if (op == @backingInt(Opcode.JUMPDEST)) { bits.is_jumpdest = true;""")
    line = f.take("jumpdest_count +=")
    jumps, = f.read("NUMBER;")
    f.prove(line, "jump-count", body, f"jumps + {jumps} <= ops + {inc}")
    f.prove(line, "jump-count-fits", body, f"jumps + {jumps} <= {USIZE}")
    f.take("""if (comptime has_tracer) {
                  if (tracer) |tr| tr.onJumpdestFound(@intCast(i), 1);
              }
              } else if (comptime fusions_enabled) {
                  bits.is_fusion_candidate = startsFusionIn(code, i, validate_up_to);
                  if (comptime has_tracer) {
                      if (bits.is_fusion_candidate and op == @backingInt(Opcode.ISZERO)) {
                          if (tracer) |tr| tr.debug("Marked ISZERO at PC {} as ISZERO+PUSH+JUMPI fusion candidate",
                                                   .{i}, );
                      }
                  }
              }""")
    line = f.take("bitmap[i] = bits;")
    f.access(line, "ordinary-bit-write", body, "i")
    f.take("""if (comptime describes_fusions) {
                  if (op != @backingInt(Opcode.JUMPI) and op != @backingInt(Opcode.JUMP)) {
                      last_push_value = null; last_push_end = 0;
                  }
              }""")
    line = f.take("i +=")
    step, = f.read("NUMBER; } }")
    f.step(line, "ordinary", body, "i", step, "upto")
    f.prove(line, "ordinary-count", body, f"ops + {inc} <= i + {step}")
    f.prove(line, "ordinary-coverage", body + ["i <= slot", f"slot < i + {step}"], "slot == i")
    line = f.take("self.opcode_count = opcode_count; self.jumpdest_count = jumpdest_count;")
    exit_path = head + [f"i {NEGATE[rel]} upto"]
    f.prove(line, "initialized-prefix", exit_path + ["slot < upto"], "slot < i")
    f.prove(line, "opcode-bound", exit_path, "ops <= length")
    f.prove(line, "jump-bound", exit_path, "jumps <= length")
    f.take("""if (comptime has_tracer) {
                  if (tracer) |tr| tr.onBytecodeAnalysisComplete(validate_up_to, opcode_count, jumpdest_count);
              }""")


def bit_scans(p):
    f = p.method("countBitsInRange", "pub fn countBitsInRange(bitmap: []const u8, start: usize, end: usize) usize")
    f.take("""if (start >= end) return 0; var count: usize = 0;
              const start_byte = start / 8;""")
    line = f.take("const end_byte = end / 8 + @intFromBool(end % 8 != 0);")
    f.prove(line, "rounded-index", [f"stop <= {USIZE}"], f"stop // 8 + 1 <= {USIZE}")
    f.take("""const last_byte = @min(end_byte, bitmap.len); if (start_byte >= last_byte) return 0;
              for (start_byte..last_byte) |i| {""")
    line = f.take("const byte = bitmap[i];")
    outer = ["start < stop", "last <= length", "last <= (stop + 7) // 8",
             "start // 8 <= i", "i < last", f"8 * length <= {USIZE}"]
    f.access(line, "count-byte", outer, "i")
    f.take("const start_bit = if (i == start_byte) start % 8 else 0;")
    line = f.take("const end_bit = if (i == end_byte - 1 and end % 8 != 0) end % 8 else 8;")
    f.prove(line, "last-subtract", outer, "1 <= (stop + 7) // 8")
    f.prove(line, "first-remainder", outer, "start - (start // 8) * 8 < 8")
    f.prove(line, "last-remainder", outer, "stop - (stop // 8) * 8 < 8")
    # If both endpoints are partial in the same byte, end % 8 != 0
    # implies end_byte - 1 = end / 8. All other ranges start at 0 or end at 8.
    f.prove(line, "partial-byte-order", outer + ["i == start // 8", "i == stop // 8"],
            "start - (start // 8) * 8 <= stop - (stop // 8) * 8")
    line = f.take("for (start_bit..end_bit) |bit| {")
    f.prove(line, "inner-count-entry", ["count <= i * 8"], "count <= i * 8 + firstbit")
    line = f.take("if ((byte >> @intCast(bit)) & 1 == 1) {")
    inner = outer + ["count <= i * 8 + bit", "bit < endbit", "endbit <= 8"]
    f.prove(line, "count-shift", inner, "bit < 8")
    line = f.take("count +=")
    inc, = f.read("NUMBER; } } } return count;")
    f.prove(line, "count-step", inner, f"count + {inc} <= i * 8 + bit + 1")
    f.prove(line, "count-fits", inner, f"count + {inc} <= {USIZE}")
    f.prove(line, "outer-count-step", ["count <= i * 8 + endbit", "endbit <= 8"],
            "count <= (i + 1) * 8")

    f = p.method("findNextSetBit", "pub fn findNextSetBit(bitmap: []const u8, start: usize) ?usize")
    f.take("""const start_byte = start / 8; const start_bit = start % 8;
              if (start_byte >= bitmap.len) return null;
              for (start_byte..bitmap.len) |i| {""")
    line = f.take("const byte = bitmap[i];")
    body = ["start // 8 <= i", "i < length", f"8 * length <= {USIZE}"]
    f.access(line, "search-byte", body, "i")
    f.take("const first_bit = if (i == start_byte) start_bit else 0;")
    line = f.take("for (first_bit..")
    limit, = f.read("NUMBER) |bit| { if ((byte >> @intCast(bit)) & 1 == 1) {")
    f.prove(line, "first-bit-order", body, f"start - (start // 8) * 8 <= {limit}")
    line = f.take("return i *")
    stride, = f.read("NUMBER + bit; } } } return null;")
    f.prove(line, "search-shift", body + [f"bit < {limit}"], "bit < 8")
    f.prove(line, "result-fits", body + [f"bit < {limit}"], f"i * {stride} + bit <= {USIZE}")


def block_scan(p):
    f = p.method("Iterator.calculateBlockInfoAtJumpdest",
                 "pub fn calculateBlockInfoAtJumpdest(iterator: *Iterator) BlockInfo")
    f.take('invariant.assert(iterator.pc < iterator.bytecode.runtime_code.len, "Bytecode.Iterator: bad pc");')
    line = f.take('invariant.assert(iterator.bytecode.runtime_code[iterator.pc] == 0x5B, "Bytecode.Iterator: !JUMPDEST");')
    f.access(line, "jumpdest-assertion", ["pc < length"], "pc")
    line = f.take("return calculateBlockInfo(iterator.bytecode, iterator.pc +")
    delta, = f.read("NUMBER, 1);")
    f.prove(line, "block-start", FRAME + ["pc < length"], f"pc + {delta} <= length")

    f = p.method("Iterator.calculateBlockInfo",
                 "pub fn calculateBlockInfo(bytecode: *const Self, start_pc: PcType, initial_gas: u32) BlockInfo")
    line = f.take("return blockInfoIn(bytecode.runtime_code, start_pc, initial_gas);")
    f.prove(line, "block-headroom", FRAME + ["start <= length"], f"start + 33 <= {USIZE}")

    f = p.method("Iterator.instructionLen", "pub inline fn instructionLen(opcode: u8) usize")
    line = f.take("return if (opcode >= 0x60 and opcode <= 0x7F) @as(usize, opcode - 0x5F) +")
    inc, fallback = f.read("NUMBER else NUMBER;")
    f.prove(line, "push-subtract", PUSH, "opcode >= 95")
    for fact, value in ((PUSH, f"(opcode - 95) + {inc}"), ([], fallback)):
        f.prove(line, "width-positive", fact, f"1 <= {value}")
        f.prove(line, "width-bounded", fact, f"{value} <= 33")

    f = p.method("Iterator.blockInfoIn",
                 "pub fn blockInfoIn(code: []const u8, start_pc: usize, initial_gas: u32) BlockInfo")
    f.take("""invariant.assert(start_pc <= code.len, "Bytecode.Iterator.blockInfoIn: start_pc exceeds code len");
              var acc = verified_ops.BlockAccumulator{ .gas = initial_gas }; var pc: usize = start_pc;""")
    guard, = f.read("while (pc ORDER code.len) {")
    loop = FRAME + [f"pc {guard} length"]
    line = f.take("const opcode = code[pc];")
    f.access(line, "block-code", loop, "pc")
    line = f.take("if (opcode == 0x5B) break; if (halts_as_invalid[opcode]) break;")
    f.access(line, "halt-table", ["opcode <= 255"], "opcode", "256")
    f.take("accumulate(&acc, opcode);")
    line = f.take("pc += instructionLen(opcode);")
    f.step(line, "scan", loop + ["width >= 1", "width <= 33"], "pc", "width", str(USIZE))
    f.take("if (endsBlockWithFallthrough(opcode) or endsBlockWithoutFallthrough(opcode)) break; } return blockInfoOf(acc);")

    f = p.method("Iterator.accumulate", "pub inline fn accumulate(acc: *verified_ops.BlockAccumulator, opcode: u8) void")
    f.take('const opcode_info = @import("../opcodes/opcode_data.zig").OPCODE_INFO;')
    line = f.take("const cost: u64 = static_gas[opcode];")
    f.prove(line, "gas-index", ["opcode <= 255"], "opcode < 256")
    f.address(line, "gas-byte", ["opcode <= 255"], "opcode * 4 + 4", "1024")
    f.take("""switch (opcode) {
                  0x60...0x7F => acc.stepPush(cost),
                  0x80...0x8F => acc.stepDup(opcode - 0x80 + 1, cost),
                  0x90...0x9F => acc.stepSwap(opcode - 0x90 + 1, cost),""")
    line = f.take("else => acc.stepRegular(opcode_info[opcode].stack_inputs, opcode_info[opcode].stack_outputs, cost), }")
    f.prove(line, "metadata-index", ["opcode <= 255", "table >= 256"], "opcode < table")


def fusion_calls(p):
    f = p.method("fusablePushSize", "pub fn fusablePushSize(opcode: u8) ?u8")
    line = f.take("if (opcode >= 0x60 and opcode <= 0x7F) return opcode - 0x5F;")
    f.prove(line, "push-subtraction", PUSH, "opcode >= 95")
    f.prove(line, "width", PUSH, "opcode - 95 <= 32")
    f.take("if (comptime push0_fusable) { if (opcode == 0x5F) return 0; } return null;")

    f = p.method("getFusionData", "pub fn getFusionData(self: *const Self, pc: PcType) OpcodeData")
    reject, = f.read("if (pc ORDER self.len()) { return OpcodeData{ .regular = .{ .opcode = 0x00 } }; }")
    line = f.take("return fusionDataIn(self.runtime_code, pc);")
    f.prove(line, "fusion-offset", [f"pc {NEGATE[reject]} length"], "pc < length")

    f = p.method("fusionDataIn", f"pub fn fusionDataIn({PTR}, pc: usize) OpcodeData")
    f.take("""invariant.assert(pc < code.len, "Bytecode.fusionDataIn: pc out of bounds");
              if (fusionAt(code, pc)) |fusion| return fusion;""")
    line = f.take("const first_op = code[pc];")
    f.access(line, "first-op", ["pc < length"], "pc")
    f.take("const push_size = fusablePushSize(first_op) orelse return .{ .regular = .{ .opcode = first_op } };")
    line = f.take("const value = pushValueIn(code, pc, push_size);")
    f.prove(line, "push-call", FRAME + ["pc < length", "size <= 32"], f"pc + size <= {USIZE}")
    f.take("""if (push_size == 0) return OpcodeData{ .regular = .{ .opcode = first_op } };
              return OpcodeData{ .push = .{ .value = value, .size = push_size } };""")

    f = p.method("staticJumpiAfter", "fn staticJumpiAfter(code: []const u8, pc: usize) ?struct { target: u256, end_pc: usize }")
    f.take('invariant.assert(pc < code.len, "Bytecode.staticJumpiAfter: pc out of bounds");')
    line = f.take("const push_pc = pc + 1;")
    direct = FRAME + ["pc < length"]
    f.prove(line, "lookahead", direct, f"pc + 1 <= {USIZE}")
    reject, = f.read("if (push_pc ORDER code.len) return null;")
    entry = direct + [f"pc + 1 {NEGATE[reject]} length"]
    line = f.take("const push_size = fusablePushSize(code[push_pc]) orelse return null;")
    f.access(line, "push-op", entry, "pc + 1")
    line = f.take("const jumpi_pc = push_pc + 1 + @as(usize, push_size);")
    width = entry + ["size <= 32", "jump == pc + 2 + size"]
    f.prove(line, "jump-add", width, f"jump <= {USIZE}")
    line = f.take("if (jumpi_pc")
    reject, = f.read("ORDER code.len or code[jumpi_pc] != 0x57) return null;")
    checked = width + [f"jump {NEGATE[reject]} length"]
    f.access(line, "jump-op", checked, "jump")
    line = f.take("return .{ .target = pushValueIn(code, push_pc, push_size), .end_pc = jumpi_pc + 1 };")
    f.prove(line, "jump-end", checked, "jump + 1 <= length")
    f.prove(line, "jump-distance", checked, "jump + 1 <= pc + 35")

    f = p.method("checkIszeroJumpiPattern", f"fn checkIszeroJumpiPattern({PTR}, pc: usize) ?OpcodeData")
    line = f.take("if (code[pc] != 0x15) return null;")
    f.access(line, "iszero", direct, "pc")
    f.take("const jumpi = staticJumpiAfter(code, pc) orelse return null;")
    line = f.take("return OpcodeData{ .iszero_jumpi = .{ .target = jumpi.target, .original_length = @intCast(jumpi.end_pc - pc), } };")
    f.prove(line, "length-cast", ["pc <= nextpc", "nextpc <= pc + 35"], "nextpc - pc <= 255")

    f = p.method("checkCompareJumpiPattern", f"fn checkCompareJumpiPattern({PTR}, pc: usize) ?OpcodeData")
    line = f.take("const compare = code[pc];")
    f.access(line, "compare", direct, "pc")
    f.take("if (!isBranchCompare(compare)) return null;")
    line = f.take("if (compareInvertEnabled(compare) and pc + 1")
    rel, = f.read("ORDER code.len and code[pc + 1] == 0x15) {")
    f.access(line, "compare-next", direct + [f"pc + 1 {rel} length"], "pc + 1")
    for invert, call, offset in (("true", "if (staticJumpiAfter(code, pc + 1)) |jumpi| {", 1),
                                 ("false", "const jumpi = staticJumpiAfter(code, pc) orelse return null;", 0)):
        if not offset:
            f.take("} } if (!branchEnabled(compare)) return null;")
        f.take(call)
        line = f.take("return OpcodeData{ .compare_jumpi = .{ .compare = compare, .invert = " + invert +
                      ", .target = jumpi.target, .original_length = @intCast(jumpi.end_pc - pc), } };")
        ok = [f"pc + {offset} <= nextpc", f"nextpc <= pc + {offset} + 35"]
        f.prove(line, "distance-subtract", ok, "pc <= nextpc")
        f.prove(line, "distance-cast", ok, "nextpc - pc <= 255")


def second_push(p):
    f = p.method("secondPushStartsHigherFusion",
                 "inline fn secondPushStartsHigherFusion(code: []const u8, push2_pc: usize, push2_size: u8) bool")
    line = f.take("const after2 = push2_pc + 1 + @as(usize, push2_size);")
    frame = FRAME + ["pc < length", "size <= 255", "second == pc + 1 + size"]
    f.prove(line, "second-end", frame, f"second <= {USIZE}")
    reject, = f.read("if (after2 ORDER code.len) return false;")
    body = frame + [f"second {NEGATE[reject]} length"]
    line = f.take("const op3 = code[after2];")
    f.access(line, "third-op", body, "second")
    guard, = f.read("if (fusesAfterPush(push2_size, op3)) return true; if (op3 == 0x90 and after2 + 1 ORDER code.len) {")
    line = f.take("const op4 = code[after2 + 1];")
    f.access(line, "swap-next", body + [f"second + 1 {guard} length"], "second + 1")
    f.take("""if ((op4 == 0x03 and (profile.has(.PUSH_SWAP1_SUB_INLINE) or profile.has(.COUNTDOWN_JUMPI))) or
                  (op4 == 0x04 and profile.has(.PUSH_SWAP1_DIV_INLINE)) or
                  (op4 == 0x06 and profile.has(.PUSH_SWAP1_MOD_INLINE))) { return true; }
              }
              if (comptime shift_fusable) {
                  const fold3_on = profile.has(.CONST_FOLD3_INLINE) or profile.has(.CONST_FOLD3_WIDE);
                  const fold5_on = profile.has(.CONST_FOLD5_WIDE) or profile.has(.CONST_FOLD5_AND_MASK160);
                  if (fold3_on or fold5_on) { if (fusablePushSize(op3)) |p3| {""")
    line = f.take("const after3 = after2 + 1 + @as(usize, p3);")
    third = body + ["p3 <= 32", "third == second + 1 + p3"]
    f.prove(line, "third-end", third, f"third <= {USIZE}")
    line = f.take("if (fold3_on and after3")
    rel, = f.read("ORDER code.len and (code[after3] == 0x1B or code[after3] == 0x1C)) return true;")
    f.access(line, "fold3-shift", third + [f"third {rel} length"], "third")
    rel, = f.read("if (fold5_on and after3 ORDER code.len) {")
    line = f.take("if (fusablePushSize(code[after3])) |p4| {")
    fourth = third + [f"third {rel} length"]
    f.access(line, "fold5-next", fourth, "third")
    line = f.take("const after4 = after3 + 1 + @as(usize, p4);")
    fourth += ["p4 <= 32", "fourth == third + 1 + p4"]
    f.prove(line, "fourth-lookahead", fourth, f"fourth + 1 <= {USIZE}")
    line = f.take("if (after4 + 1")
    rel, = f.read("""ORDER code.len and (code[after4] == 0x1B or code[after4] == 0x1C)
                     and code[after4 + 1] == 0x03) { return true; } } } } } } return false;""")
    fourth += [f"fourth + 1 {rel} length"]
    f.access(line, "fold5-shift", fourth, "fourth")
    f.access(line, "fold5-sub", fourth, "fourth + 1")


def next_instruction(p):
    f = p.method("Iterator.next", "pub fn next(iterator: *Iterator) IteratorError!?OpcodeData")
    reject, = f.read("if (iterator.pc ORDER iterator.bytecode.len()) return null;")
    current = FRAME + [f"pc {NEGATE[reject]} length"]
    line = f.take("const opcode = iterator.bytecode.get_unsafe(iterator.pc);")
    f.access(line, "iterator-code", current, "pc")
    short, = f.read("if (iterator.pc ORDER iterator.bytecode.packed_bitmap.len) return error.AnalysisInvariant;")
    line = f.take("const packed_bits = iterator.bytecode.packed_bitmap[iterator.pc];")
    f.access(line, "iterator-bitmap", [f"pc {NEGATE[short]} bitmap"], "pc", "bitmap")
    f.take("""if (fusions_enabled and iterator.enable_fusion and packed_bits.is_fusion_candidate) {
                  const fusion_data = iterator.bytecode.getFusionData(iterator.pc);
                  switch (fusion_data) {
                      .push_add_fusion, .push_mul_fusion, .push_sub_fusion, .push_div_fusion,
                      .push_and_fusion, .push_or_fusion, .push_xor_fusion, .push_shl_fusion,
                      .push_shr_fusion, .push_sar_fusion, .push_jump_fusion, .push_jumpi_fusion,
                      .push_mload_fusion, .push_mstore_fusion, .push_mstore8_fusion, => {""")
    line = f.take("const push_size = opcode - 0x5F;")
    push = current + ["95 <= opcode", "opcode <= 127"]
    f.prove(line, "fusion-subtraction", push, "95 <= opcode")
    a, b = f.read("iterator.pc += NUMBER + push_size + NUMBER; },")
    amount = f"{a} + (opcode - 95) + {b}"
    f.prove(line, "fused-amount", push, f"{amount} <= 255")
    f.step(line, "fused-push", push, "pc", amount, "maxpc")
    f.take(""".swap1_pop, .swap2_pop, .swap2_swap1, .pop2, .dup_add, .dup_and,
              .dup2_mstore, .add_mstore, .iszero_iszero => {""")
    for tag in ("pair", "triple"):
        if tag == "triple":
            f.take(".pop3 => {")
        line = f.take("iterator.pc +=")
        width, = f.read("NUMBER; },")
        f.step(line, tag, current, "pc", width, "maxpc")
    # The fusion selector supplies a positive original_length whose extent
    # is contained in the code. Check the actual increment in each arm.
    for tag, payload in (
        ("iszero_jumpi", "ij"), ("compare_jumpi", "cj"), ("countdown_jumpi", "cd"),
        ("dup_iszero_jumpi", "dj"), ("dup1_push_eq_jumpi", "dp"), ("push_add_dup1", "pad"),
        ("push_swap1_sub", "ps"), ("push_swap1_div", "ps"), ("push_swap1_mod", "ps"),
        ("push_push_inline", "pp"), ("push_dup2_inline", "pd"), ("push_dup1_inline", "pd"),
        ("const_fold3", "cf"), ("const_fold5", "cf"), ("const_fold5_and_mask160", "cf"),
    ):
        f.take(f".{tag} => |{payload}| {{")
        line = f.take(f"iterator.pc += {payload}.original_length; }},")
        f.step(line, tag, current + ["width > 0", "pc + width <= length"], "pc", "width", "maxpc")
    line = f.take(".push => |push_data| { iterator.pc += 1 + push_data.size; },")
    f.step(line, "fallback-push", current + ["size <= 32"], "pc", "1 + size", "maxpc")
    line = f.take("else => { iterator.pc += 1; }, } return fusion_data; }")
    f.step(line, "fallback", current, "pc", "1", "maxpc")

    f.take("switch (opcode) { 0x60...0x7F => { const push_size = opcode - 0x5F;")
    line = f.take("const value = iterator.bytecode.pushValuePadded(iterator.pc, push_size);")
    f.prove(line, "iterator-push-call", current + PUSH, f"pc + (opcode - 95) <= {USIZE}")
    line = f.take("""const end_pc: usize = @min(@as(usize, iterator.pc) + 1 + push_size, iterator.bytecode.runtime_code.len);
                     iterator.pc = @intCast(end_pc);""")
    f.prove(line, "iterator-push-end", current + PUSH, f"pc + 1 + (opcode - 95) <= {USIZE}")
    f.prove(line, "iterator-push-cast", current + ["nextpc <= length"], "nextpc <= maxpc")
    f.take("return OpcodeData{ .push = .{ .value = value, .size = push_size } }; },")
    for tag, key in (("0x5B", "jumpdest"), ("0x56", "jump"), ("0x57", "jumpi"),
                     ("0x58", "pc"), ("0x00", "stop"), ("0xFE", "invalid"), ("else", "regular")):
        f.take(tag + " => {")
        if key == "jumpdest":
            f.take("const block_info = iterator.calculateBlockInfoAtJumpdest();")
        elif key == "pc":
            f.take("const current_pc = iterator.pc;")
        line = f.take("iterator.pc +=")
        step, = f.read("NUMBER;")
        f.step(line, key, current, "pc", step, "length")
        fields = {
            "jumpdest": ".{ .gas_cost = block_info.gas, .min_stack = block_info.min_stack, .max_stack = block_info.max_stack, }",
            "pc": ".{ .value = current_pc }", "regular": ".{ .opcode = opcode }",
        }
        f.take("return OpcodeData{ ." + key + " = " + fields.get(key, "{}") + " }; },")
    f.take("}")


PRECONDITIONS = [
    "64-bit usize and an unsigned PcType no wider than u32. Code, bitmap and table slices are live, "
    "initialized when read, stable, disjoint from writes and have representable end addresses. "
    "An initialized Bytecode has code length plus 33 within PcType and a fully initialized "
    "max(length,1)-entry bitmap. The configured opcode values of PUSH1 and PUSH32 are 96 and 127.",
    "Keep borrowed code alive through the last view or iterator access. Build the bitmap on a "
    "fresh header. The allocator supplies the requested extent or returns failure. One exclusive "
    "owner calls deinit once, with no outstanding bitmap borrows. Do not reuse the invalidated header.",
    "Direct get_unsafe and getOpcodeUnsafe calls require pc < length. Direct getNextPc and padded "
    "PUSH calls require pc <= length. Raw code has the same 33-byte PC headroom. pushValueIn and "
    "pushValuePadded require pc + size to fit usize. pushValueSlow requires first + size <= 2^64. "
    "The comptime readPushValue size is in 1..32. Validation and fusion subviews fit the code.",
    "For bit scans 8 * bitmap.len fits usize. Block scans take start_pc <= length. Jumpdest, "
    "fusionDataIn, secondPushStartsHigherFusion and pattern helpers take an in-bounds PC. "
    "Opcode tables have at least 256 "
    "initialized entries. The jumpdest block helper is called at JUMPDEST.",
    "For iterator fusion arms the selector reports a valid PUSH opcode and size, or a positive "
    "original_length contained in the remaining code. Iterator and header loans stay live.",
    "Imported functions, trace hooks, callbacks and unselected routines preserve all live regions. "
    "Fusion selection respects the supplied slice and returns valid instruction widths.",
]
LIMITS = [
    "Direct byte bounds, bitmap initialization and selected arithmetic only. No proof of opcode "
    "semantics, metadata interpretation, gas, fusion detection, allocator correctness or external lifetimes.",
    "The Zig reader, source-to-obligation translation and loop induction rules are trusted. "
    "An invariant assertion is never used to justify a read.",
]


def analyze(raw: bytes, emit, verified_ops: bytes) -> dict:
    try:
        guard = pc_guard(verified_ops)
    except Unsupported as exc:
        raise Unsupported(str(exc).replace("memory.zig:", "verified_ops.zig:")) from exc
    try:
        profile = Profile(raw, guard)
        accepted = accessors(profile)
        push(profile)
        for dynamic in (True, False):
            read_push(profile, accepted, dynamic)
        navigation(profile)
        init(profile)
        builder_calls(profile)
        bitmap_builder(profile)
        bit_scans(profile)
        block_scan(profile)
        fusion_calls(profile)
        second_push(profile)
        next_instruction(profile)
        return profile.finish(emit)
    except Unsupported as exc:
        raise Unsupported(str(exc).replace("memory.zig:", "bytecode.zig:")) from exc
