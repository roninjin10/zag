"""Source-directed obligations for producing Guillotine's stack metadata.

Use the same signed-prefix model as accum_regions and the same schedule
layout as entry_regions. No invariant.assert contributes a hypothesis.
"""
from .accum_regions import BIAS, PREFIX, ROOM, U32
from .bytecode_regions import FRAME, PUSH, pc_guard
from .capture import require
from .entry_regions import Dispatch
from .stack_regions import MAX, NEGATE

DISPATCH = "src/preprocessor/dispatch.zig"
BUDGET = f"255 * length <= {BIAS - 1}"
# The narrow case follows from codeFitsPc alone. Wider PCs require a code bound.
MAX_LENGTH = (BIAS - 1) // 255
BUILD = """allocator: std.mem.Allocator, bytecode: anytype,
           opcode_handlers: *const [256]OpcodeHandler, tracer: anytype,"""
LOOP = ["count <= pc", "pc < length", BUDGET]
HEAD = ["header < opened", "opened <= items"]
STOP = "try schedule_items.append(allocator, .{ .opcode_handler = opcode_handlers.*[@backingInt(Opcode.STOP)] });"


class Schedule(Dispatch):
    def __init__(self, raw):
        self.sources, self.lines, self.claims, self.contracts = {}, {}, [], []
        super().__init__(DISPATCH, raw, self)
        for key, path in (("verified_ops", "../core/verified_ops.zig"),
                          ("dispatch_metadata", "dispatch_metadata.zig")):
            self.seek("const " + key + " =")
            self.take(f'const {key} = @import("{path}");')
        self.scope("pub fn Preprocessor(FrameType: type) type { return struct")
        self.take("const Self = @This();")
        for binding in ("const Metadata = dispatch_metadata.DispatchMetadata(FrameType);",
                        "pub const FirstBlockMetadata = Metadata.FirstBlockMetadata;",
                        "const zero_block: Metadata.JumpDestMetadata = .{};"):
            self.seek(binding)
        self.seek("const schedule_trailer_items =")
        self.trailer, = self.take("const schedule_trailer_items = $num;")
        self.seek("const max_instruction_items =")
        self.reserve, = self.take("const max_instruction_items = $num;")
        self.seek("pub const jumpdest_items =")
        self.stride, = self.take("pub const jumpdest_items = $num;")

    def method(self, name, signature, prefix="fn"):
        self.seek(prefix + " " + name + "(")
        self.begin("Preprocessor." + name, signature, prefix[:-2])

    def edge(self, callee, text, *checks):
        self.contract(callee, text, *checks)
        self.contracts[-1]["same_line"] = True

    def scan(self, callee, start, facts):
        self.check("scan starts in code or at end", facts, f"{start} <= length")
        self.check("scan PC cast", facts, f"{start} <= maxpc")
        self.check("scan signed budget", facts + [f"length <= {MAX_LENGTH}"], BUDGET)
        self.edge(callee, "The raw scan starts within the code or at its end and fits the signed "
                  "prefix budget.", "scan starts in code or at end", "scan PC cast", "scan signed budget")

    def step(self, callee, facts=LOOP):
        self.check("raw opcode index", facts, "pc + 1 <= length")
        self.check("accumulator step budget", facts, ROOM)
        self.edge(callee, "The raw opcode is in range and one more prefix step fits i32.",
                  "raw opcode index", "accumulator step budget")

    def totals(self):
        facts = PREFIX + [f"255 * count <= {BIAS - 1}"]
        self.check("negatable minimum", facts, "low >= 1")
        self.check("representable peak", facts, f"high <= {U32}")
        self.edge("Iterator.blockInfoOf", "The signed extrema admit conversion to stack requirements.",
                  "negatable minimum", "representable peak")

    def install(self, index, facts):
        self.take("init(info.gas, info.min_stack, info.max_stack) };")
        self.check("metadata write", facts, f"{index} < items")
        self.check("metadata follows handler", facts, f"0 < {index}")
        self.edge("JumpDestMetadata.init", "Both blockInfoOf fields feed the initializer in the "
                  "reserved noninitial slot.", "metadata write", "metadata follows handler")


def first(s, raw):
    if raw:
        s.take("const first = Iterator.")
        start, = s.take("blockInfoIn(code, $num, 0);")
        s.scan("Iterator.blockInfoIn", start, FRAME)
        s.check("first raw instruction", [], f"{start} == 0")
        source = "first"
    else:
        s.take("const first_block_info =")
        s.take("calculateFirstBlockInfo(bytecode);")
        s.scan("calculateFirstBlockInfo", "0", FRAME)
        source = "first_block_info"

    cmp, a, cm, b, cx, c = s.take(f"""const has_first_block = {source}.gas $cmp $num or
        {source}.min_stack $cmp $num or {source}.max_stack $cmp $num;""")
    # Both i16 requirements returned by blockInfoOf are nonnegative. On
    # omission use the *negation* of every disjunct, including the gas test.
    absent = [f"gas {NEGATE[cmp]} {a}", f"minimum {NEGATE[cm]} {b}", f"growth {NEGATE[cx]} {c}"]
    s.check("omitted gas", absent, "gas == 0")
    for field in ("minimum", "growth"):
        s.check("omitted " + field, absent, field + " == 0")
    # Discharge the same signed-prefix entry conditions as the guarded case.
    # Each getter returns min(amount, 32767), even on the exact-zero arm.
    for value, amount, goal in (("minimum", f"({BIAS} - low)", f"entry + low >= {BIAS}"),
                                ("growth", f"(high - {BIAS})", f"entry + high <= cap + {BIAS}")):
        # Nat subtraction truncates, so x - (x - limit) is min(x, limit).
        clamp = f"{value} == {amount} - ({amount} - 32767)"
        s.check("unguarded " + value, absent + [clamp, "entry <= cap"], goal)
    s.take("if (has_first_block) {")
    if raw:
        s.take("""schedule_items.appendAssumeCapacity(.{ .first_block_gas = .{
                  .gas = first.gas, .min_stack = first.min_stack, .max_stack = first.max_stack, } });""")
        s.check("first slot reserved", [f"length + length // 2 + {s.trailer} <= capacity"], "0 < capacity")
        s.edge("schedule_items.appendAssumeCapacity", "The empty list has room for item zero.",
               "first slot reserved")
    else:
        s.take("try schedule_items.append(allocator, .{ .first_block_gas = first_block_info });")
    s.take("}")


def finish_call(s, tracer):
    s.take("return")
    s.take(f"""finishSchedule(allocator, &schedule_items, jumpdest_entries.items,
              unresolved_jumps.items, has_first_block, opcode_handlers, {tracer}, ); }}""")
    # Append-only induction, either prefix starts with zero or one items.
    for prefix in (0, 1):
        s.check("first prefix retained", [f"body == {prefix} + appended"], f"{prefix} <= body")
    s.edge("finishSchedule", "The body retains the optional first item before the trailer.",
           "first prefix retained")


def iterator_build(s):
    s.method("calculateFirstBlockInfo", "(bytecode: anytype) FirstBlockMetadata", "pub fn")
    s.take("const iter = bytecode.createIterator(); const info = @TypeOf(iter).")
    start, = s.take("calculateBlockInfo(iter.bytecode, $num, 0);")
    s.scan("Iterator.calculateBlockInfo", start, FRAME)
    s.check("first raw instruction", [], f"{start} == 0")
    s.take("return .{ .gas = info.gas, .min_stack = info.min_stack, .max_stack = info.max_stack }; }")

    s.method("init", "(" + BUILD + ") !DispatchSchedule", "pub fn")
    s.take("""const log = @import("../log.zig"); log.debug($str, .{});
              if (tracer) |t| t.onScheduleBuildStart(bytecode.len());
              const ScheduleList = ArrayList(Self.Item, null);
              var schedule_items = ScheduleList.empty; errdefer schedule_items.deinit(allocator);
              var jumpdest_entries = ArrayList(JumpDestEntry, null).empty;
              defer jumpdest_entries.deinit(allocator);
              var unresolved_jumps = ArrayList(UnresolvedJump, null).empty; defer unresolved_jumps.deinit(allocator);
              const BytecodeType = switch (@typeInfo(@TypeOf(bytecode))) {
                  .pointer => |pointer| pointer.child, else => @TypeOf(bytecode), };
              if (comptime @hasField(BytecodeType, "opcode_count") and @hasField(BytecodeType, "jumpdest_count")) {
                  const doubled = std.math.mul(usize, bytecode.opcode_count, 2) catch return error.OutOfMemory;
                  const cap = std.math.add(usize, doubled, 8) catch return error.OutOfMemory;
                  try schedule_items.ensureTotalCapacity(allocator, cap);
                  try jumpdest_entries.ensureTotalCapacityPrecise(allocator, bytecode.jumpdest_count);
              }
              var iter = bytecode.createIterator(); const Iterator = @TypeOf(iter);""")
    first(s, False)
    s.take("""while (true) { const instr_pc = iter.pc; const op_data = try iter.next() orelse break;
              switch (op_data) {
                .regular => |data| { try schedule_items.append(allocator, .{ .opcode_handler = opcode_handlers.*[data.opcode] }); },
                .pc => |data| {
                  try schedule_items.append(allocator, .{ .opcode_handler = opcode_handlers.*[@backingInt(Opcode.PC)] }, );
                  try schedule_items.append(allocator, .{ .pc = .{ .value = data.value } });
                },""")
    for op in ("jump", "jumpi"):
        s.take("." + op + " => { try schedule_items.append(allocator, .{ .opcode_handler = "
               + "opcode_handlers.*[@backingInt(Opcode." + op.upper() + ")] }, ); },")
    s.take(""".push => |data| { try processPushOpcode(&schedule_items, allocator, opcode_handlers, data); },
              .jumpdest => |data| { if (jumpdest_entries.items.len > 0) {""")
    back, = s.take("const previous = jumpdest_entries.items[jumpdest_entries.items.len - $num].pc;")
    s.check("previous jump record", ["records > 0"], f"records - {back} < records")
    s.check("last jump record", ["records > 0"], f"records - {back} + 1 == records")
    s.take("""if (instr_pc <= previous) return error.JumpDestsNotMonotonic; }
              try jumpdest_entries.append(allocator, .{ .pc = @intCast(instr_pc),
                   .schedule_index = schedule_items.items.len, });
              try schedule_items.append(allocator, .{ .opcode_handler = opcode_handlers.*[@backingInt(Opcode.JUMPDEST)] }, );
              try schedule_items.append(allocator, .{ .jump_dest = .""")
    s.take("init(data.gas_cost, data.min_stack, data.max_stack), });")
    s.check("jump header extent", ["body >= dest + 2"], f"dest + {s.stride} <= body")
    s.edge("JumpDestMetadata.init", "The iterator's JUMPDEST bounds follow its handler in the body.",
           "jump header extent")
    s.take("""}, .stop => { try schedule_items.append(allocator, .{ .opcode_handler = opcode_handlers.*[@backingInt(Opcode.STOP)] }, ); },
              .invalid => { const raw_op = iter.bytecode.get_unsafe(@intCast(instr_pc));
                  try schedule_items.append(allocator, .{ .opcode_handler = opcode_handlers.*[raw_op] }, ); },
              else => try Self.emitFused(&schedule_items, &unresolved_jumps, allocator, op_data, instr_pc, tracer, ), }
              const block_end = blockEndOf(Iterator, op_data); if (block_end == .none) continue;
              const next_pc: usize = iter.pc;""")
    guard, = s.take("const headless = next_pc $cmp bytecode.len() and iter.bytecode.")
    s.take("get_unsafe(@intCast(next_pc)) != @backingInt(Opcode.JUMPDEST);")
    path = FRAME + [f"nextpc {guard} length"]
    s.check("headless lookahead", path, "nextpc + 1 <= length")
    s.edge("get_unsafe", "The next byte exists.", "headless lookahead")
    s.take("const block: Metadata.JumpDestMetadata = if (headless) info: { const block_info = Iterator.")
    s.take("calculateBlockInfo(iter.bytecode, @intCast(next_pc), 0);")
    s.scan("Iterator.calculateBlockInfo", "nextpc", path)
    s.take("""break :info .init(block_info.gas, block_info.min_stack, block_info.max_stack);
              } else zero_block; switch (block_end) { .none => {},
                .folded => try schedule_items.append(allocator, .{ .jump_dest = block }),
                .fallthrough => if (headless) {
                    const frame_handlers = @import("../frame/frame_handlers.zig");
                    const handler = frame_handlers.getSyntheticHandler(FrameType, .BLOCK_BEGIN);
                    try schedule_items.append(allocator, .{ .opcode_handler = handler });
                    try schedule_items.append(allocator, .{ .jump_dest = block }); }, } }""")
    finish_call(s, "tracer")


def fast(s, single):
    s.take("const opcode = code[pc]; const need = quick.first_need[opcode];")
    s.check("opcode table", ["opcode <= 255"], "opcode < 256")
    look, guard, slot = s.take("""if (need == 0 or (need != 0xFF and
        (pc + $num $cmp code.len or (need & quick.second_mask[code[pc + $num]]) == 0))) {""")
    s.check("second byte", FRAME + ["pc < length", f"pc + {look} {NEGATE[guard]} length"],
            f"pc + {slot} < length")
    if single:
        s.take("items.appendAssumeCapacity(.{ .opcode_handler = opcode_handlers.*[opcode] }); Iterator.")
        s.take("accumulate(&acc, opcode);")
    else:
        s.take("""schedule_items.appendAssumeCapacity(.{ .opcode_handler = opcode_handlers.*[opcode] });
                  if (block.open) Iterator.""")
        s.take("accumulate(&block.acc, opcode);")
    s.step("Iterator.accumulate")
    advance, = s.take("pc += $num; continue; }")
    s.check("plain prefix progress", LOOP, f"count + 1 <= pc + {advance}")
    s.check("plain next byte", LOOP, f"pc + {advance} == pc + 1")


def fused(s, single):
    s.take("if (BytecodeType.fusionAt(code, pc)) |fused| {")
    if single:
        s.take("""try Self.emitFused(items, jumps, allocator, fused, pc, null);
                  const end = pc + fusedOriginalLength(fused, opcode);""")
        guard, = s.take("while (pc $cmp end) : (pc += Iterator.instructionLen(code[pc])) Iterator.")
        s.take("accumulate(&acc, code[pc]);")
    else:
        s.take("""try Self.emitFused(&schedule_items, &unresolved_jumps, allocator, fused, instr_pc, null);
                  pc += fusedOriginalLength(fused, opcode); block_end = blockEndOf(Iterator, fused);
                  var part = instr_pc;""")
        guard, = s.take("while (part $cmp pc) : (part += Iterator.instructionLen(code[part])) { block.")
        s.take("step(schedule_items.items, code[part]);")
    # pc here denotes the *inner* cursor (part in the whole-schedule pass).
    path = [f"pc {guard} end", "end <= length", "count <= pc", BUDGET]
    s.step("Iterator.accumulate" if single else "BlockBuilder.step", path)
    s.check("fusion instruction index", path, "pc < length")
    s.check("fusion prefix progress", path + ["width >= 1"], "count + 1 <= pc + width")
    s.check("fusion cursor addition", path + ["width <= 33"], f"pc + width <= {MAX}")


def push(s, single):
    s.take("0x60...0x7F => { const push_size = opcode - 0x5F;")
    if single:
        s.take("""const value = BytecodeType.pushValueIn(code, pc, push_size);
                  const pushes_target = push_size <= push_target_sizes and value < code.len and
                     code[@intCast(value)] == @backingInt(Opcode.JUMPDEST);
                  const handler = if (pushes_target) jump_handlers.prefetch_target[push_size - 1]
                                  else opcode_handlers.*[opcode];
                  items.appendAssumeCapacity(.{ .opcode_handler = handler });
                  try appendLimbs(items, allocator, value, pushLimbCount(push_size));""")
    else:
        s.take("""try schedule_items.append(allocator, .{ .opcode_handler = opcode_handlers.*[opcode] });
                  try appendLimbs(&schedule_items, allocator, BytecodeType.pushValueIn(code, pc, push_size),
                                  pushLimbCount(push_size), );""")
    one, = s.take("pc = @min(pc + $num + push_size, code.len); },")
    path = LOOP + PUSH
    end = f"pc + {one} + (opcode - 95)"
    s.check("push cursor addition", path, f"{end} <= {MAX}")
    for case, result in (("<=", end), (">", "length")):
        s.check("push prefix progress", path + [f"{end} {case} length"], f"count + 1 <= {result}")


def opening(s, jump):
    if jump:
        s.take("enterJumpdest(schedule_items.items, schedule_items.items.len -")
    else:
        s.take("begin(schedule_items.items.len -")
    line = s.line
    back, = s.take("$num);")
    s.line = line
    # JUMPDEST and BLOCK_BEGIN append two slots. A folded jump appends
    # one slot after at least its handler and target metadata.
    for added in ((2,) if jump else (1, 2)):
        path = [f"items == before + {added}", f"before + {added} >= 2"]
        s.check("header subtraction", path, f"{back} <= items")
        s.check("header in list", path, f"items - {back} < items")
        s.check("header last slot", path, f"items - {back} == before + {added - 1}")
        s.check("header after first slot", path, f"0 < items - {back}")
    s.edge("BlockBuilder." + ("enterJumpdest" if jump else "begin"),
           "The header is the just-appended metadata item after a handler.",
           "header subtraction", "header in list", "header last slot", "header after first slot")


def close_call(s, text):
    s.take(text)
    s.check("retained header", HEAD, "header < items")
    s.edge("BlockBuilder.close", "A non-null open header survives appends.", "retained header")


def raw_build(s, shared):
    s.method("initFromCode", """(comptime BytecodeType: type, allocator: std.mem.Allocator,
             code: []const u8, opcode_handlers: *const [256]OpcodeHandler, ) !DispatchSchedule""", "pub fn")
    s.take("const Iterator = BytecodeType.Iterator; if (!verified_ops.")
    s.take("codeFitsPc(code.len, std.math.maxInt(BytecodeType.PcType))) return error.CodeTooLarge;")
    success, = [f for _, _, kind, f, _ in pc_guard(shared).claims if kind == "pc-headroom"]
    s.check("accepted PC headroom", success, "length + 33 <= maxpc")
    s.check("narrow PC signed budget", success + [f"maxpc <= {MAX_LENGTH + 33}"], BUDGET)
    s.take("""const ScheduleList = ArrayList(Self.Item, null); var schedule_items = ScheduleList.empty;
              errdefer schedule_items.deinit(allocator);
              const base_cap = std.math.add(usize, code.len, code.len / 2) catch return error.OutOfMemory;
              const cap = std.math.add(usize, base_cap, schedule_trailer_items) catch return error.OutOfMemory;
              try schedule_items.ensureTotalCapacityPrecise(allocator, cap);
              var jumpdest_entries = ArrayList(JumpDestEntry, null).empty;
              defer jumpdest_entries.deinit(allocator);
              try jumpdest_entries.ensureTotalCapacityPrecise(allocator, std.mem.count(u8, code, &.{0x5B}));
              var unresolved_jumps = ArrayList(UnresolvedJump, null).empty; defer unresolved_jumps.deinit(allocator);""")
    first(s, True)
    s.take("""const quick = comptime quickPlainTables(BytecodeType);
              var block = BlockBuilder(Iterator){ .open = true, .header = null };
              const frame_handlers = @import("../frame/frame_handlers.zig");
              var pc: usize = 0; while (pc < code.len) {
              try schedule_items.ensureUnusedCapacity(allocator, max_instruction_items);
              const instr_pc = pc;""")
    s.check("plain slot reserved", [f"items + {s.reserve} <= capacity"], "items < capacity")
    fast(s, False)
    s.take("var block_end: BlockEnd = .none;")
    fused(s, False)
    s.take("} } else { switch (opcode) {")
    push(s, False)
    s.take("""0x5B => { jumpdest_entries.appendAssumeCapacity(.{
                .pc = @intCast(pc), .schedule_index = schedule_items.items.len, });""")
    s.check("jump PC cast", FRAME + ["pc < length"], "pc <= maxpc")
    s.check("jump record reserved", ["records <= seen", "seen + 1 <= matches", "matches <= capacity"],
            "records < capacity")
    s.take("""try schedule_items.append(allocator, .{ .opcode_handler = opcode_handlers.*[opcode] });
              try schedule_items.append(allocator, .{ .jump_dest = zero_block }); pc += 1; },
              0x58 => { try schedule_items.append(allocator, .{ .opcode_handler = opcode_handlers.*[opcode] });
                  try schedule_items.append(allocator, .{ .pc = .{ .value = @intCast(pc) } }); pc += 1; },
              else => { try schedule_items.append(allocator, .{ .opcode_handler = opcode_handlers.*[opcode] });
                 pc += 1; if (Iterator.endsBlockWithFallthrough(opcode)) block_end = .fallthrough; }, }
              if (opcode == 0x5B) { block.""")
    opening(s, True)
    s.take("} else { block.")
    s.take("step(schedule_items.items, opcode);")
    s.step("BlockBuilder.step")
    s.take("} } if (block_end == .none) continue;")
    guard, = s.take("const headless = pc $cmp code.len and code[pc] != @backingInt(Opcode.JUMPDEST);")
    s.check("headless lookahead", [f"pc {guard} length"], "pc + 1 <= length")
    s.take("""switch (block_end) { .none => {},
                .folded => try schedule_items.append(allocator, .{ .jump_dest = zero_block }),
                .fallthrough => if (headless) {
                  try schedule_items.append(allocator,
                      .{ .opcode_handler = frame_handlers.getSyntheticHandler(FrameType, .BLOCK_BEGIN) }, );
                  try schedule_items.append(allocator, .{ .jump_dest = zero_block }); }, }
              if (headless) block.""")
    opening(s, False)
    s.take("} block.")
    close_call(s, "close(schedule_items.items);")
    finish_call(s, "null")


def builder(s):
    s.scope("fn BlockBuilder(comptime Iterator: type) type { return struct")
    s.take("open: bool, header: ?usize, acc: verified_ops.BlockAccumulator = .{},")
    s.begin("BlockBuilder.begin", "(self: *@This(), header: usize) void", "")
    s.take("self.* = .{ .open = true, .header = header }; }")
    for goal in PREFIX:
        s.check("reset prefix", [f"low == {BIAS}", f"effect == {BIAS}", f"high == {BIAS}", "count == 0"], goal)
    s.begin("BlockBuilder.close", "(self: *@This(), items: []Item) void", "")
    s.take("""if (!self.open) return; self.open = false; const header = self.header orelse return;
              invariant.assert(header < items.len, $str); const info = Iterator.""")
    s.take("blockInfoOf(self.acc);")
    s.totals()
    s.take("items[header] = .{ .jump_dest = .")
    s.install("header", HEAD + ["header > 0"])
    s.take("}")
    s.begin("BlockBuilder.enterJumpdest", "(self: *@This(), items: []Item, header: usize) void", "")
    s.take("invariant.assert(header < items.len, $str); self.")
    close_call(s, "close(items);")
    s.take("self.")
    s.take("begin(header);")
    s.check("distinct destination", ["old < before", "header == before + 1"], "old < header")
    s.edge("BlockBuilder.begin", "The next header is distinct from the preceding one.", "distinct destination")
    gas, = s.take("self.acc.gas = $num; }")
    s.check("jump initial gas", [], f"{gas} == 1")
    s.begin("BlockBuilder.step", "(self: *@This(), items: []Item, opcode: u8) void", "")
    s.take("if (!self.open) return; if (Iterator.halts_as_invalid[opcode]) return self.")
    close_call(s, "close(items);")
    s.take("Iterator.")
    s.take("accumulate(&self.acc, opcode);")
    s.step("Iterator.accumulate")
    s.take("if (Iterator.endsBlockWithFallthrough(opcode) or Iterator.endsBlockWithoutFallthrough(opcode)) self.")
    close_call(s, "close(items);")
    s.take("}")
    require(s.pos == len(s.ts), f"{DISPATCH}: unexpected BlockBuilder member")


def single_block(s):
    s.method("emitBlock", """(comptime BytecodeType: type, allocator: std.mem.Allocator,
             items: *ArrayList(Item, null), jumps: *ArrayList(UnresolvedJump, null), code: []const u8,
             start_pc: usize, opcode_handlers: *const [256]OpcodeHandler, jump_handlers: JumpHandlers,
             ) !BlockExit""", "pub fn")
    s.take("""const Iterator = BytecodeType.Iterator;
              const frame_handlers = @import("../frame/frame_handlers.zig");""")
    reject, = s.take("if (start_pc $cmp code.len) return error.BlockStartOutOfRange;")
    start = [f"pc {NEGATE[reject]} length"]
    room, = s.take("try items.ensureUnusedCapacity(allocator, $num);")
    s.take("var acc = verified_ops.BlockAccumulator{}; var pc = start_pc;")
    offset, = s.take("const header = items.items.len + $num;")
    header = f"before + {offset}"
    reserved = [f"before + {room} <= capacity", f"capacity <= {MAX}"]
    s.check("handler and header reserved", reserved, "before + 2 <= capacity")
    s.check("header addition", reserved, f"{header} <= {MAX}")
    s.check("header slot", [], f"{header} == before + 1")
    s.take("if (code[pc] == @backingInt(Opcode.JUMPDEST)) {")
    s.check("block start index", start, "pc < length")
    s.take("items.appendAssumeCapacity(.{ .opcode_handler = opcode_handlers.*[code[pc]] });")
    gas, = s.take("acc.gas = $num;")
    s.check("jump initial gas", [], f"{gas} == 1")
    delta, = s.take("pc += $num;")
    s.check("jump start", start, f"pc + {delta} <= length")
    s.check("jump consumed", start, f"pc + {delta} == pc + 1")
    s.take("""} else {
                  items.appendAssumeCapacity(.{ .opcode_handler = frame_handlers.getSyntheticHandler(FrameType, .BLOCK_BEGIN) });
              } items.appendAssumeCapacity(.{ .jump_dest = zero_block });
              const quick = comptime quickPlainTables(BytecodeType);
              const exit: BlockExit = exit: while (true) {""")
    guard, = s.take("if (items.capacity - items.items.len $cmp max_instruction_items) {")
    room, = s.take("@branchHint(.cold); try items.ensureUnusedCapacity(allocator, $num); }")
    for case in ([f"items + {room} <= capacity"],
                 ["items <= capacity", f"capacity - items {NEGATE[guard]} {s.reserve}"]):
        s.check("inline pair reserved", case, "items + 2 <= capacity")
    reject, = s.take("if (pc $cmp code.len) {")
    s.take("""items.appendAssumeCapacity(.{ .opcode_handler = opcode_handlers.*[@backingInt(Opcode.STOP)] });
              break :exit .{ .closed = pc }; }""")
    s.check("next opcode index", [f"pc {NEGATE[reject]} length"], "pc < length")
    fast(s, True)
    s.take("if (opcode == @backingInt(Opcode.JUMPDEST)) break :exit .{ .fallthrough = .{ .pc = pc, .folded = false } };")
    fused(s, True)
    s.take("""switch (fused) { .push_jump_fusion => break :exit .{ .closed = pc },
                .push_jumpi_fusion, .iszero_jumpi, .compare_jumpi, .countdown_jumpi,
                .dup_iszero_jumpi, .dup1_push_eq_jumpi => {
                    try items.append(allocator, .{ .jump_dest = zero_block });
                    break :exit .{ .fallthrough = .{ .pc = pc, .folded = true } };
                }, else => continue, } }
              if (Iterator.halts_as_invalid[opcode]) {
                  items.appendAssumeCapacity(.{ .opcode_handler = opcode_handlers.*[opcode] });
                  break :exit .{ .closed = pc + 1 }; } Iterator.""")
    s.take("accumulate(&acc, opcode);")
    s.step("Iterator.accumulate")
    s.take("switch (opcode) {")
    push(s, True)
    s.take("""0x58 => { items.appendAssumeCapacity(.{ .opcode_handler = opcode_handlers.*[opcode] });
                  items.appendAssumeCapacity(.{ .pc = .{ .value = @intCast(pc) } }); pc += 1; },
              0x56 => { items.appendAssumeCapacity(.{ .opcode_handler = jump_handlers.jump });
                  break :exit .{ .closed = pc + 1 }; },
              0x57 => { items.appendAssumeCapacity(.{ .opcode_handler = jump_handlers.jumpi });
                  break :exit .{ .fallthrough = .{ .pc = pc + 1, .folded = false } }; },
              else => { items.appendAssumeCapacity(.{ .opcode_handler = opcode_handlers.*[opcode] });
                  pc += 1; if (Iterator.endsBlockWithoutFallthrough(opcode)) break :exit .{ .closed = pc };
                  if (Iterator.endsBlockWithFallthrough(opcode)) break :exit .{ .fallthrough = .{ .pc = pc, .folded = false } };
              }, } }; const info = Iterator.""")
    s.take("blockInfoOf(acc);")
    s.totals()
    s.take("items.items[header] = .{ .jump_dest = .")
    s.install(header, ["items == before + 2 + appended"])
    s.take("return exit; }")


def finish(s):
    s.method("finishSchedule", """(allocator: std.mem.Allocator, schedule_items: anytype,
             jumpdest_entries: []const JumpDestEntry, unresolved_jumps: []const UnresolvedJump,
             has_first_block: bool, opcode_handlers: *const [256]OpcodeHandler, tracer: anytype,
             ) !DispatchSchedule""")
    s.take(STOP)
    s.take("""const invalid_jump_index = schedule_items.items.len;
              { const frame_handlers = @import("../frame/frame_handlers.zig");
                try schedule_items.append(allocator,
                    .{ .opcode_handler = frame_handlers.getSyntheticHandler(FrameType, .INVALID_JUMP_TARGET) }, ); }""")
    s.take(STOP)
    s.take(STOP)
    s.take("const final_schedule = try schedule_items.toOwnedSlice(allocator);")
    s.check("trailer extent", ["items == body + 4"], "items >= 4")
    s.take("""errdefer allocator.free(final_schedule);
              invariant.assert(final_schedule.len >= 4, $str);
              invariant.assert(invalid_jump_index + 2 < final_schedule.len, $str);
              var jump_table = try JumpTable.create(allocator, jumpdest_entries.len, final_schedule.ptr);
              errdefer jump_table.deinit(allocator);
              for (jumpdest_entries) |entry| try jump_table.insert(entry.pc, entry.schedule_index);
              invariant.assert(jump_table.count() == jumpdest_entries.len, $str);""")
    s.take("resolveStaticJumps(final_schedule, unresolved_jumps, jump_table, invalid_jump_index, tracer);")
    end = ["items == body + 4"]
    s.check("invalid cursor", end, "body + 1 < items")
    s.check("two trailing stops", end, "body + 1 + 2 < items")
    s.check("jump cursor extent", end + ["dest + 2 <= body"], "dest + 3 <= items")
    s.edge("resolveStaticJumps", "The invalid cursor and both trailing STOPs fit. A recorded "
           "handler/metadata pair has a successor.", "invalid cursor", "two trailing stops", "jump cursor extent")
    s.take("""if (tracer) |t| { t.onScheduleBuildComplete(final_schedule.len, 0);
                 t.onJumpTableCreated(jump_table.count()); }
              return DispatchSchedule{ .items = final_schedule, .has_first_block = has_first_block,
                 .jump_table = jump_table, .allocator = allocator, }; }""")
    for prefix in (0, 1):
        path = end + [f"{prefix} <= body"]
        s.check("first handler index", path, f"{prefix} < items")
        s.check("first handler before invalid", path, f"{prefix} < body + 1")


def placeholder(s, param):
    name = "handleParamStaticJumpFusion" if param else "handleStaticJumpFusion"
    extra = "param: u64," if param else ""
    s.method(name, f"""(schedule_items: anytype, unresolved_jumps: *ArrayList(UnresolvedJump, null),
             allocator: std.mem.Allocator, {extra} value: FrameType.WordType, static_opcode: OpcodeSynthetic,
             tracer: anytype, jump_pc: u32, ) !void""")
    s.take("""const dest_pc: ?FrameType.PcType = if (value > std.math.maxInt(FrameType.PcType)) blk: {
                  if (tracer) |t| t.onInvalidStaticJump(jump_pc, @intCast(value & 0xFFFFFFFF));
                  break :blk null; } else @intCast(value);
              const frame_handlers = @import("../frame/frame_handlers.zig");
              const static_handler = frame_handlers.getSyntheticHandler(FrameType, static_opcode);
              try schedule_items.append(allocator, .{ .opcode_handler = static_handler });""")
    if param:
        s.take("try schedule_items.append(allocator, .{ .push_inline = .{ .value = param } });")
    s.take("""const meta_index = schedule_items.items.len;
              const placeholder: *const anyopaque = @as(*const anyopaque, @ptrFromInt(1));
              try schedule_items.append(allocator, .{ .jump_static = .{ .dispatch = placeholder } });
              try schedule_items.append(allocator, .{ .jump_dest = zero_block });""")
    if not param:
        s.take("invariant.assert(meta_index + 2 == schedule_items.items.len, $str);")
    s.take("try unresolved_jumps.")
    s.take("append(allocator, .{ .schedule_index = meta_index, .target_pc = dest_pc }); }")
    index = "before + 2" if param else "before + 1"
    path = [f"patch == {index}", f"items == {index} + 2", "items <= body"]
    s.check("patch after handler", path, "before < patch")
    s.check("patch pair", path, "patch + 2 <= body")
    s.edge("unresolved_jumps.append", "The recorded pair follows its handler and lies before the trailer.",
           "patch after handler", "patch pair")


def resolve(s):
    s.method("resolveStaticJumps", """(schedule: []Item, unresolved_jumps: []const UnresolvedJump,
             jump_table: JumpTable, invalid_jump_index: usize, tracer: anytype, ) void""")
    s.take("""for (unresolved_jumps) |unresolved| {
                  invariant.assert(unresolved.schedule_index + 1 < schedule.len, $str);
                  const resolved: ?u32 = if (unresolved.target_pc) |target_pc| jump_table.findOffset(target_pc) else null;
                  const jumpdest_index = resolved orelse { @branchHint(.cold);
                      if (unresolved.target_pc) |target_pc| {
                          if (tracer) |t| t.onInvalidStaticJump(0, target_pc); }""")
    path = ["patch + 2 <= body", "items == body + 4"]
    s.take("""schedule[unresolved.schedule_index] = .{ .jump_static = .{
                 .dispatch = @as(*const anyopaque, @ptrCast(schedule.ptr + invalid_jump_index)), } };""")
    s.check("invalid dispatch write", path, "patch < items")
    s.check("invalid dispatch cursor", path + ["invalid == body + 1"], "invalid < items")
    zero, = s.take("schedule[unresolved.schedule_index + $num] = .{ .jump_dest = zero_block };")
    s.check("empty destination slot", path, f"patch + {zero} < body")
    s.check("empty destination adjacency", path, f"patch + {zero} == patch + 1")
    s.take("""continue; };
              invariant.assert(@as(usize, jumpdest_index) + jumpdest_items < schedule.len, $str, );""")
    s.take("""schedule[unresolved.schedule_index] = .{ .jump_static = .{
                 .dispatch = @as(*const anyopaque, @ptrCast(schedule.ptr + jumpdest_index + jumpdest_items)), } };""")
    target = path + ["dest + 2 <= body"]
    s.check("resolved dispatch write", target, "patch < items")
    s.check("resolved cursor", target, f"dest + {s.stride} < items")
    write, read = s.take("schedule[unresolved.schedule_index + $num] = .{ .jump_dest = schedule[jumpdest_index + $num].jump_dest };")
    s.check("copy from destination", target, f"dest + {read} < body")
    s.check("copy to patch", target, f"patch + {write} < body")
    s.check("copy follows handler", target, f"dest + {read} == dest + 1")
    s.check("copy follows patch", target, f"patch + {write} == patch + 1")
    s.check("cursor follows copied record", target, f"dest + {read} + 1 == dest + {s.stride}")
    s.take("if (tracer) |t| t.onStaticJumpResolved(0, unresolved.target_pc.?); } }")


def analyze(raw: bytes, emit, shared: bytes) -> dict:
    s = Schedule(raw)
    iterator_build(s)
    raw_build(s, shared)
    single_block(s)
    finish(s)
    placeholder(s, False)
    placeholder(s, True)
    resolve(s)
    builder(s)
    for claim in s.claims:
        emit(*claim)
    return {
        "methods": list(s.lines), "sources": s.sources, "declaration_lines": s.lines,
        "partial_methods": ["Preprocessor." + name for name in (
            "init", "initFromCode", "emitBlock", "finishSchedule", "handleStaticJumpFusion",
            "handleParamStaticJumpFusion", "resolveStaticJumps")],
        "caller_contracts": s.contracts,
        "external_preconditions": [
            "Use the bytecode, accumulator and entry profiles on the same frame, code, tables and "
            "iterator. Code length is at most 8421504 for the signed step budget. For initialized "
            "bytecode use its PC headroom. For emitBlock use a representable code length and start.",
            "Quick selection identifies only nonterminating one-byte instructions. Each selected fusion "
            "covers complete consecutive instructions within the code and only its last can end a block. "
            "JUMPDEST bytes visited by the scanner are distinct occurrences in the counted slice.",
            "Successful list operations preserve prior elements and supply requested space. Helpers "
            "append the declared handler and payload layout. Records are disjoint, jump lookup returns "
            "the recorded destination or failure, and pointers remain valid. Hooks preserve the schedule.",
        ],
        "limits": [
            "Local scan, installation and item-index obligations. Linking the prefix induction, "
            "append counts and method contracts is trusted. No proof of quick tables, fusion selection, "
            "jump-table implementation, handler identity, address arithmetic, gas semantics or execution.",
            "A separately emitted block may end at the next JUMPDEST without appending its successor. "
            "The trailer and successor results apply to completed whole schedules only.",
        ],
    }
