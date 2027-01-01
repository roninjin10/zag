"""Source-linked bounds for the Tier 0 helpers in baseline_interpreter.zig."""
from .capture import require
from .stack_regions import FRAME
from .word_regions import LIMIT, NEGATE, Reader, USIZE, VIEW, WORD, tokens

MEMORY = VIEW + LIMIT + ["total <= limit", f"memory + capacity <= {USIZE}"]
FLAT = MEMORY + ["mem_len == total - checkpoint"]
COPY_ARGS = "dest_off: Word, src_off: Word, len: Word"


class Baseline(Reader):
    def __init__(self, raw):
        super().__init__(list(tokens(raw.decode())))
        self.lines, self.claims = {}, []

    def parse(self, text):
        require(self.peek(), "baseline_interpreter.zig: incomplete declaration")
        return self.source[self.pos][1], self.read(text)

    def begin(self, name, signature, prefix="pub inline", scope=""):
        self.take(prefix)
        self.name = scope + name
        self.lines[self.name] = self.take("fn")
        self.take(name + signature + " {")

    def goal(self, line, kind, facts, goal):
        self.claims.append((self.name, line, kind, facts.copy(), goal))

    def span(self, line, kind, facts, end, size, address):
        self.goal(line, kind + " extent", facts, f"{end} <= {size}")
        self.goal(line, kind + " address", facts, f"{address} + {end} <= {USIZE}")

    def remaining(self):
        # Skip unselected declarations only at the current container depth.
        while self.peek() != "}":
            if self.peek() in ("(", "[", "{"):
                self.group(self.peek())
            else:
                word, line = self.pop()
                require(word not in (")", "]"), f"baseline_interpreter.zig:{line}: unmatched delimiter")


def bitmap(r):
    r.take("""
        pub const JumpDests = struct {
            bits: []u8, scanned: usize = 0,
            pub const sync_search_limit = 64;
    """)
    r.begin("bitmapLen", "(code_len: usize) usize", "pub", "JumpDests.")
    line, (unit, extra) = r.parse("return code_len / NUMBER + NUMBER; }")
    require(int(unit) > 0, "baseline_interpreter.zig: expected positive bitmap divisor")
    size = f"length // {unit} + {extra}"
    r.goal(line, "bitmap size", [f"length <= {USIZE}"], f"{size} <= {USIZE}")
    r.begin("init", "(code_len: usize, bits: []u8) JumpDests", "pub", "JumpDests.")
    r.take('invariant.assert(bits.len >= bitmapLen(code_len), "JumpDests.init: bitmap buffer too small for code_len");')
    line = r.take("const used = bits[0..bitmapLen(code_len)];")
    # Caller provides capacity. The diagnostic assertion is not a guard.
    storage = [f"{size} <= capacity", f"base + capacity <= {USIZE}"]
    r.span(line, "bitmap slice", storage, size, "capacity", "base")
    line = r.take("@memset(used, 0); return .{ .bits = used }; }")
    r.goal(line, "initialize bitmap", storage + [f"i < {size}"], "i < capacity")
    for read in (True, False):
        args = "(self: *const JumpDests, pc: usize) bool" if read else "(self: *JumpDests, pc: usize) void"
        r.begin("isMarked" if read else "mark", args, "inline", "JumpDests.")
        line, (shift,) = r.parse(("return " if read else "") + "self.bits[pc >> NUMBER]")
        require(int(shift) < 64, "baseline_interpreter.zig: invalid bitmap shift")
        r.take((" & (" if read else " |= ") + "@as(u8, 1) << @as(u3, @intCast(pc & 7))"
               + (") != 0; }" if read else "; }"))
        index = f"pc // {1 << int(shift)}"
        r.span(line, "read bit" if read else "write bit", storage + ["pc < length"],
               f"{index} + 1", size, "base")
    r.remaining()
    r.take("};")


def landing(r):
    r.begin("landing", """(frame: *FrameType, cursor: [*]const Item, sp: [*]Word, gas: Gas,
            t0: u64, t1: u64, t2: u64, t3: u64,) callconv(handler_abi.handler_cc) ExitCode""", "")
    line, (index,) = r.parse("handler_abi.spill(Word, &sp[NUMBER], handler_abi.fromLimbs(Word, t0, t1, t2, t3));")
    r.goal(line, "spill through sentinel", FRAME, f"sp + {index} <= cap")
    r.goal(line, "spill address", FRAME, f"base + 32 * (sp + {index} + 1) <= {USIZE+1}")
    r.take("""frame.stack.stack_ptr = sp; frame.gas_remaining = gas;
              frame.dispatch = .{ .cursor = cursor }; return .stop; }""")


def push(r):
    r.begin("pushValue", "(code: []const u8, pc: usize, size: usize) Word")
    entry = ["size > 0", "size <= 32", "pc < length", f"base + length <= {USIZE}"]
    line, (minimum, lookahead) = r.parse("if (code.len >= NUMBER and pc < code.len - NUMBER) {")
    r.goal(line, "lookahead subtraction", entry + [f"length >= {minimum}"], f"{lookahead} <= length")
    full = entry + [f"length >= {minimum}", f"pc < length - {lookahead}"]
    line, (skip,) = r.parse("const word = memory_mod.loadWordBigEndian(code[pc + NUMBER ..][0..32]);")
    r.span(line, "read push word", full, f"pc + {skip} + 32", "length", "base")
    at = r.take("return word >> @intCast((32 - size) * 8); }")
    r.goal(at, "push shift", full, "(32 - size) * 8 < 256")
    r.take("var bytes: [32]u8 = @splat(0);")
    at, (bias,) = r.parse("const available = @min(size, code.len - pc - NUMBER);")
    r.goal(at, "remaining code", entry, f"pc + {bias} <= length")
    line, (start,) = r.parse("@memcpy(bytes[32 - size ..][0..available], code[pc + NUMBER ..][0..available]);")
    partial = entry + ["available <= size", f"available <= length - pc - {bias}"]
    r.goal(line, "buffer subtraction", partial, "size <= 32")
    r.goal(line, "write padded prefix", partial, "32 - size + available <= 32")
    r.span(line, "read immediate", partial, f"pc + {start} + available", "length", "base")
    r.take("return memory_mod.loadWordBigEndian(&bytes); }")

    r.begin("finish", "(frame: *FrameType, sp: [*]Word, gas: Gas, code: ExitCode) Outcome", "inline")
    at = r.take("frame.stack.stack_ptr = sp; frame.gas_remaining = gas; return .{ .exit = code }; }")
    r.goal(at, "retained stack address", FRAME, f"base + 32 * (sp + 1) <= {USIZE+1}")


def calldata(r):
    r.begin("calldataLoadWord", "(cd: []const u8, offset: Word) Word")
    width, = r.read("const full_end = cd.len -| NUMBER;")
    minimum, rel = r.read("if (cd.len >= NUMBER and offset ORDER full_end) { @branchHint(.likely);")
    at = r.take("return memory_mod.loadWordBigEndian(cd[@as(usize, @intCast(offset))..][0..32]); }")
    entry = [f"base + length <= {USIZE}"]
    fits = entry + [f"length >= {minimum}", f"offset {rel} length - {width}"]
    r.span(at, "read calldata word", fits, "offset + 32", "length", "base")
    reject, = r.read("if (offset ORDER cd.len) return 0;")
    r.take("var buf: [32]u8 = @splat(0);")
    cast = r.take("const start: usize = @intCast(offset);")
    valid = entry + [f"offset {NEGATE[reject]} length"]
    r.goal(cast, "start cast", valid, f"offset <= {USIZE}")
    line = r.take("@memcpy(buf[0 .. cd.len - start], cd[start..]);")
    r.goal(line, "suffix subtraction", valid, "offset <= length")
    # Split the complement of the full-word conjunction.
    for miss in (f"length < {minimum}", f"offset {NEGATE[rel]} length - {width}"):
        r.goal(line, "write padded suffix", valid + [miss], "length - offset <= 32")
    r.take("return memory_mod.loadWordBigEndian(&buf); }")


def word(r, load):
    name = "mloadInline" if load else "mstoreInline"
    r.begin(name, "(frame: *FrameType, gas: *Gas, offset: Word" + (") ?Word" if load else ", value: Word) bool"))
    access = ("return memory_mod.loadWordBigEndian(frame.memory.word_ptr_unchecked(offset));" if load else
              "memory_mod.storeWordBigEndian(frame.memory.word_ptr_unchecked(offset), value); return true;")
    effect = "read" if load else "write"
    fail = "null" if load else "false"
    r.take("if (frame.memory.word_in_bounds(offset)) { @branchHint(.likely);")
    line = r.take(access + " }")
    accepted = MEMORY + [f"offset + {WORD} <= total - checkpoint"]
    r.span(line, effect + " existing", accepted, f"checkpoint + offset + {WORD}", "total", "memory")
    checked, = r.read(f"if (!verified_ops.checkMemoryBoundsFast(offset, NUMBER, memory_limit)) return {fail};")
    guard = LIMIT + [f"{checked} <= limit", f"offset <= limit - {checked}"]
    line = r.take("const off_usize: usize = @truncate(offset);")
    r.goal(line, "lossless offset", guard, f"offset <= {USIZE}")
    if load:
        line, (delta,) = r.parse("const end = off_usize + NUMBER;")
        r.take("const cost = frame.memory.get_expansion_cost(end);")
    else:
        line, (delta,) = r.parse("const cost = frame.memory.get_expansion_cost(off_usize + NUMBER);")
    r.goal(line, "expansion within limit", guard, f"offset + {delta} <= limit")
    r.goal(line, "word covered by request", guard, f"offset + {WORD} <= offset + {delta}")
    r.take(f"const gas_after = verified_ops.chargeGasChecked(Gas, gas.*, cost) orelse return {fail};")
    grow = "growWithinCapacityZeroed(end)" if load else "growWithinCapacityForWordWrite(off_usize)"
    at = r.take(f"if (!frame.memory.{grow}) return {fail}; gas.* = gas_after;")
    requested = delta if load else str(WORD)
    r.goal(at, "growth argument", guard, f"offset + {requested} <= {USIZE}")
    line = r.take(access + " }")
    grown = MEMORY + ["checkpoint == 0", f"offset + {requested} <= total"]
    r.span(line, effect + " grown", grown, f"checkpoint + offset + {WORD}", "total", "memory")


def copy(r, source):
    ret, move = source == "ret", source == "data"
    name = {"ret": "returndatacopyInline", "cd": "calldatacopyInline", "data": "mcopyInline"}[source]
    extra = "evm: *FrameType.Evm," if ret else ""
    r.begin(name, f"(frame: *FrameType, {extra} gas: *Gas, {COPY_ARGS}" + (",) bool" if ret else ") bool"))
    source_len = "mem_len" if move else "length"
    expr = "mem_len" if move else source + ".len"
    path = [] if move else [f"input + length <= {USIZE}"]
    if ret:
        r.take("const ret = evm.get_return_data() orelse &[_]u8{};")
        rel, = r.read("if (src_off ORDER ret.len) return false;")
        path.append(f"s {NEGATE[rel]} length")
        at = r.take("const s: usize = @intCast(src_off);")
        r.goal(at, "source cast", path, f"s <= {USIZE}")
        at, (test,) = r.parse("if (len ORDER ret.len - s) return false;")
        r.goal(at, "source subtraction", path, "s <= length")
        path.append(f"n {NEGATE[test]} length - s")
    r.take("""if (len == 0) return true;
              if (comptime !FrameType.Memory.is_flat) return false;
              const mem_len = frame.memory.flat.len;""")
    path += FLAT + ["n != 0"]
    if source == "cd":
        r.take("const cd = frame.calldata_slice;")
    if ret:
        drel, = r.read("if (dest_off ORDER mem_len) return false;")
    else:
        drel, srel = r.read(f"if (dest_off ORDER mem_len or src_off ORDER {expr}) return false;")
        path.append(f"s {NEGATE[srel]} {source_len}")
    path.append(f"d {NEGATE[drel]} mem_len")
    at = r.take("const d: usize = @intCast(dest_off);")
    r.goal(at, "destination cast", path, f"d <= {USIZE}")
    if ret:
        at = r.take("const l: usize = @intCast(len);")
        r.goal(at, "length cast before destination check", path, f"n <= {USIZE}")
        at, (dest,) = r.parse("if (l ORDER mem_len - d) return false;")
    else:
        at = r.take("const s: usize = @intCast(src_off);")
        r.goal(at, "source cast", path, f"s <= {USIZE}")
        at, (dest, src) = r.parse(f"if (len ORDER mem_len - d or len ORDER {expr} - s) return false;")
        r.goal(at, "source subtraction", path, f"s <= {source_len}")
        path.append(f"n {NEGATE[src]} {source_len} - s")
    r.goal(at, "destination subtraction", path, "d <= mem_len")
    path.append(f"n {NEGATE[dest]} mem_len - d")
    if not ret:
        at = r.take("const l: usize = @intCast(len);")
        r.goal(at, "length cast", path, f"n <= {USIZE}")
    line, (bias, shift) = r.parse("const words: u64 = (@as(u64, l) + NUMBER) >> NUMBER;")
    require(int(shift) < 64, "baseline_interpreter.zig: shift width")
    r.goal(line, "word count", path, f"n + {bias} <= {USIZE}")
    at, (rate,) = r.parse("const gas_after = verified_ops.chargeGasChecked(Gas, gas.*, words * NUMBER) orelse return false;")
    r.goal(at, "copy cost", path, f"((n + {bias}) // {1 << int(shift)}) * {rate} <= {USIZE}")
    r.take("gas.* = gas_after;")
    if move:
        r.take("const data = frame.memory.flat.data; if (d != s) {")
        at = r.take("@memmove(data[d .. d + l], data[s .. s + l]); }")
        path.append("d != s")
    else:
        at = r.take(f"@memcpy(frame.memory.flat.data[d .. d + l], {source}[s .. s + l]);")
    r.span(at, "read " + source, path, "s + n", source_len, "memory + checkpoint" if move else "input")
    r.span(at, "write memory", path, "d + n", "mem_len", "memory + checkpoint")
    r.take("return true; }")


def other(r):
    r.begin("sloadInline", "(frame: *FrameType, evm: *FrameType.Evm, gas: *Gas, slot_ptr: *Word) ?ExitCode")
    read = r.take("const slot = slot_ptr.*;")
    r.take("""
        const contract_addr = frame.contract_address;
        const hash = slot_hash.hash(contract_addr.bytes, slot);
        const access_cost = evm.access_storage_slot_hashed(contract_addr, slot, hash) catch return .allocation_error;
        const surcharge: u64 = if (comptime fork_gas.hasAccessLists(hardfork))
            access_cost -| sload_base_gas else 0;
        if (surcharge != 0) {
            const gas_after = verified_ops.chargeGasChecked(Gas, gas.*, surcharge) orelse {
                gas.* = 0; return .out_of_gas;
            };
            gas.* = gas_after;
        }
        const loaded = frame.getDatabase().read_storage_hashed(contract_addr.bytes, slot, hash);
    """)
    write = r.take("slot_ptr.* = if (comptime read_can_fail) loaded catch return .allocation_error else loaded; return null; }")
    for line, kind in ((read, "read slot"), (write, "write slot")):
        r.goal(line, kind, [f"slot + 32 <= {USIZE}", "i < 32"], f"slot + i < {USIZE}")

    r.begin("haltInline", "(frame: *FrameType, offset: Word, len: Word, exit_code: ExitCode) ?ExitCode")
    r.take("""if (len == 0) { frame.output_data = &.{}; return exit_code; }
              if (comptime FrameType.Memory.is_flat) { const mem_len = frame.memory.flat.len;""")
    first, = r.read("if (offset ORDER mem_len) {")
    line = r.take("const off_usize: usize = @intCast(offset);")
    path = FLAT + ["n != 0", f"offset {first} mem_len"]
    r.goal(line, "offset cast", path, f"offset <= {USIZE}")
    line, (last,) = r.parse("if (len ORDER mem_len - off_usize) {")
    r.goal(line, "room subtraction", path, "offset <= mem_len")
    path.append(f"n {last} mem_len - offset")
    at = r.take("const len_usize: usize = @intCast(len);")
    r.goal(at, "length cast", path, f"n <= {USIZE}")
    at = r.take("frame.output_data = frame.memory.flat.data[off_usize .. off_usize + len_usize];")
    r.span(at, "borrow output", path, "offset + n", "mem_len", "memory + checkpoint")
    r.take("return exit_code; } } } return null; }")

    r.begin("delegateOp", "(frame: *FrameType, bridge: *[2]Item, opcode: u8, sp: *[*]Word, gas: *Gas,) ?ExitCode")
    r.take("const bridge_cursor: [*]const Item = bridge;")
    line, (index,) = r.parse("bridge[NUMBER] = .{ .opcode_handler = FrameType.opcode_handlers[opcode] };")
    r.goal(line, "bridge write", [], f"{index} < 2")
    r.goal(line, "handler lookup", ["opcode <= 255", "table_len >= 256"], "opcode < table_len")
    r.take("""frame.stack.stack_ptr = sp.*; frame.gas_remaining = gas.*;
              frame.dispatch = .{ .cursor = bridge_cursor };
              const code_exit = handler_abi.enter(FrameType, frame, bridge_cursor);""")
    at, (advance,) = r.parse("if (frame.dispatch.cursor != bridge_cursor + NUMBER) return code_exit;")
    r.goal(at, "bridge continuation", [], f"{advance} < 2")
    r.take("sp.* = frame.stack.stack_ptr; gas.* = frame.gas_remaining; return null; }")


def opcode_table(r):
    # The tier-zero reader uses the stack_inputs field for MCOPY (0x5e),
    # outside all three families whose required height is overridden here.
    r.take("""
        pub const op_table: [256]OpInfo = table: {
            @setEvalBranchQuota(200_000);
            var entries: [256]OpInfo = undefined;
            for (&entries, 0..) |*entry, byte| {
                const opcode: u8 = @intCast(byte);
                const info = opcode_data.OPCODE_INFO[opcode];
                const invalid = std.enums.fromInt(Opcode, opcode) == null or
                    !fork_gas.isOpcodeDefined(hardfork, opcode) or
                    opcode == 0xF6 or opcode == 0xF7 or opcode == 0xFE;
                const inputs: u8 = info.stack_inputs;
                const outputs: u8 = info.stack_outputs;
                var need: u8 = inputs;
                var grow: u8 = if (outputs > inputs) outputs - inputs else 0;
                if (opcode >= 0x60 and opcode <= 0x7F) {
                    need = 0;
                    grow = 1;
                } else if (opcode >= 0x80 and opcode <= 0x8F) {
                    need = opcode - 0x80 + 1;
                    grow = 1;
                } else if (opcode >= 0x90 and opcode <= 0x9F) {
                    need = opcode - 0x90 + 2;
                    grow = 0;
                }
                const static_gas = fork_gas.staticGas(hardfork, opcode, info.gas_cost);
                if (static_gas > std.math.maxInt(u16)) @compileError("static gas exceeds u16");
                if (grow > 1) @compileError("an EVM instruction grows the stack by at most one item");
                entry.* = .{
                    .gas = @intCast(static_gas),
                    .need = @intCast(need),
                    .grow = @intCast(grow),
                    .boundary = invalid or opcode == 0x5B,
                    .invalid = invalid,
                    .ends_block = Iterator.endsBlockWithFallthrough(opcode),
                };
            }
            break :table entries;
        }
    """)


def analyze(raw: bytes, emit) -> dict:
    r = Baseline(raw)
    r.take("""
        const std = @import("std");
        const builtin = @import("builtin");
        const invariant = @import("../internal/invariant.zig");
        const opcode_data = @import("../opcodes/opcode_data.zig");
        const Opcode = opcode_data.Opcode;
        const fork_gas = @import("fork_gas.zig");
        const handler_abi = @import("../preprocessor/handler_abi.zig");
        const block_schedule = @import("block_schedule.zig");
        const verified_ops = @import("../core/verified_ops.zig");
        const memory_mod = @import("../memory/memory.zig");
        const slot_hash = @import("../storage/slot_hash.zig");
        const code_pad = @import("../storage/code_pad.zig");
        const tco_tier0 = @import("tco_tier0.zig");
        pub const inline_bitmap_code_len = 24576;
        pub const inline_bitmap_bytes = inline_bitmap_code_len / 8;
        const instruction_len: [256]u8 = table:
    """)
    r.group("{")
    r.take(";")
    bitmap(r)
    r.take("""
        pub fn BaselineInterpreter(comptime FrameType: type, comptime BytecodeType: type) type {
            return struct {
                const Self = @This();
                const Item = FrameType.Dispatch.Item;
                const Word = FrameType.WordType;
                const Gas = FrameType.GasType;
                const ExitCode = handler_abi.ExitCode;
                const hardfork = FrameType.config.hardfork;
                const stack_capacity: usize = FrameType.Stack.stack_capacity;
                const Iterator = BytecodeType.Iterator;
                pub const inline_bitmap_bytes = @import("baseline_interpreter.zig").inline_bitmap_bytes;
                pub const Blocks = block_schedule.BlockSchedule(FrameType, BytecodeType);
                const Tco = tco_tier0.TcoTier0(FrameType, Self, false);
                const TcoBlock = tco_tier0.TcoTier0(FrameType, Self, true);
                pub const supported = Word == u256 and !FrameType.gas_checks_disabled;
                pub const Outcome = union(enum)
    """)
    r.group("{")
    r.take("""; pub const OpInfo = packed struct(u32) {
        gas: u16, need: u5, grow: u1, boundary: bool, invalid: bool, ends_block: bool, _pad: u7 = 0,
    }""")
    r.take("""
        ; const hashed_storage = @hasDecl(FrameType.Evm, "access_storage_slot_hashed") and
            @hasDecl(FrameType.config.DatabaseType, "read_storage_hashed");
        pub const read_can_fail = hashed_storage and slot_hash.readCanFail(FrameType.config.DatabaseType);
        const memory_limit: u64 = @min(FrameType.Memory.MEMORY_LIMIT, std.math.maxInt(u32));
        const sload_base_gas: u64 = opcode_data.OPCODE_INFO[@backingInt(Opcode.SLOAD)].gas_cost;
        pub const ColdTarget = struct
    """)
    r.group("{")
    r.take("""; const db_has_sentinel: bool = @hasDecl(FrameType.config.DatabaseType, "code_has_stop_sentinel") and
               FrameType.config.DatabaseType.code_has_stop_sentinel; inline fn ensureSentinel""")
    r.group("(")
    r.take("Blocks.Error![]const u8")
    r.group("{")
    opcode_table(r)
    r.take("; comptime")
    r.group("{")
    landing(r)
    push(r)
    calldata(r)
    word(r, True)
    word(r, False)
    for source in ("data", "cd", "ret"):
        copy(r, source)
    other(r)
    r.remaining()
    r.take("}; }")
    for claim in r.claims:
        emit(*claim)
    return {
        "methods": list(r.lines),
        "declaration_lines": r.lines,
        "external_preconditions": [
            "64-bit usize, u256 words, initialized live aligned inputs, writable exclusive outputs. "
            "Backing ranges and their exclusive ends fit usize. The stack includes its sentinel.",
            "bitmap capacity >= bitmapLen(code.len), initialized bits for lookups, pc < code.len "
            "for bitmap operations and PUSH, PUSH size in 1..32.",
            "Synchronized Memory views and successful growth obey the memory contract.",
            "Calldata and return data are disjoint from the destination. Keep borrowed output live. "
            "The frame, gas, slot, stack and two-entry bridge remain valid across external calls. "
            "The handler table has at least 256 entries.",
        ],
        "limits": [
            "Selected helper bounds only. TCO, schedule and bitmap scanning callers are outside scope.",
            "Trusted dispatch, database, gas and allocation effects. No opcode semantics, lifetime "
            "after return, or machine-code correspondence.",
        ],
    }
