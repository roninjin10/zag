"""Follow Guillotine's block guards from signed metadata to dispatch.

The guard reader supplies the *branch conditions* for returning .ok.
No guard postcondition or tracer assertion is an input to the dispatch proof.
"""
import re

from .capture import require
from .guard_regions import Guards, U16, U32
from .stack_regions import FRAME, LEX, MAX, Source, tokens

METADATA = "src/preprocessor/dispatch_metadata.zig"
HANDLERS = "src/instructions/handlers_jump.zig"
FRAME_FILE = "src/frame/frame.zig"
HEIGHT = FRAME + ["size == cap - sp"]  # stack.size_internal and StackView.size
# The frame's diagnostic printer uses escaped strings and a space character.
LEXICAL = re.compile(r'''@?"(?:[^"\n\\]|\\[^\n])*"|' '|''' + LEX.pattern)


class Admission(Guards):
    """Collect the paths ending in the actual .ok enum tag, before classification."""

    def status(self, kind, facts, code, span=False):
        if code == "0":
            self.accepted.append(facts)

    def paths(self, variant, spans=None):
        self.accepted = []
        self.ranged(span=spans is not None)
        self.wrapper(variant, spans)
        require(self.accepted, f"blockStackGuard{variant}: missing success path")
        return [list(dict.fromkeys(HEIGHT + interval + case))
                for interval in spans or [[]] for case in self.accepted]


class Dispatch(Source):
    def __init__(self, path, raw, proof):
        self.path, self.proof = path, proof
        text = raw.decode().replace("\r\n", "\n")
        require("\r" not in text and "\0" not in text, f"{path}: invalid character")
        self.ts = []
        self.pos = self.line = pos = 0
        line = 1
        while pos < len(text):
            m = LEXICAL.match(text, pos)
            require(m, f"{path}:{line}: unsupported token")
            if not m[0].isspace() and not m[0].startswith("//"):
                self.ts.append((m[0], line))
            pos = m.end()
            line += m[0].count("\n")

    def seek(self, prefix):
        words = [t for t, _ in tokens(prefix, "pattern")]
        hits = [i for i, t in self.balanced() if t == words[0]
                and [x for x, _ in self.ts[i:i+len(words)]] == words]
        require(len(hits) == 1, f"{self.path}: expected one direct member {prefix}")
        self.pos = hits[0]

    def scope(self, header):
        self.seek(header)
        self.take(header + " {")
        groups = self.balanced(self.pos - 1)
        next(groups)
        end, _ = next(groups)
        self.ts = self.ts[self.pos:end]
        self.pos = 0

    def begin(self, name, signature, prefix="pub inline"):
        self.name = name
        self.take(prefix)
        self.take("fn " + name.split(".")[-1] + signature + " {")
        self.proof.sources[name] = self.path
        self.proof.lines[name] = self.line

    def check(self, kind, facts, goal):
        self.proof.claims.append((self.name, self.line, kind, facts, goal))

    def contract(self, callee, requirement, *checks):
        self.proof.contracts.append(dict(caller=self.name, callee=callee, line=self.line,
                                         requirement=requirement, checks=list(checks)))

    def clamp(self, local, signed, value):
        # Represent signed i16 x as the natural x + 32768. Nat subtraction
        # saturates at zero, so the clamped mathematical value is x' - 32768.
        zero, = self.take(f"const {local}: u16 = if ({signed} > 0) @intCast({signed}) else $num;")
        raw = "biased_" + value
        positive = [f"{raw} <= {U16}", f"{raw} > 32768"]
        self.check(value + " cast", positive, f"{raw} - 32768 <= {U16}")
        self.check(value + " clamp", [f"{raw} <= 32768"], f"{zero} == {raw} - 32768")

    def success(self, paths):
        for path in paths:
            self.check("required inputs", path, "sp + minimum <= cap")
            self.check("peak growth", path, "growth <= sp")

    def dispatch(self, callee, paths, condition):
        self.success(paths)
        for path in paths:
            self.check("live operand", path + ["i < minimum"], "sp + i < cap")
            self.check("room for pushes", path + ["peak <= growth"], "peak <= sp")
        self.contract(callee, condition + " every required operand is below the sentinel and "
                      "every declared growth prefix fits the free stack slots.",
                      "required inputs", "peak growth", "live operand", "room for pushes")


class Proof:
    def __init__(self, shared):
        self.sources, self.lines, self.claims, self.contracts = {}, {}, [], []
        guard = Admission(shared)
        self.spans = guard.entry_span()
        self.jump = guard.paths("Span", self.spans)
        self.first = guard.paths("Fast")


def metadata(s):
    s.take('const std = @import("std"); const verified_ops = @import("../core/verified_ops.zig");')
    s.take("""pub fn DispatchMetadata(comptime FrameType: type) type { return struct {
              pub const JumpDestMetadata = packed struct(u64) {
              gas: u32 = 0, min_stack: u16 = 0,
              entry_span: u16 = verified_ops.blockEntrySpan(0, 0, stack_capacity),
              const stack_capacity = FrameType.Stack.stack_capacity;""")
    s.begin("JumpDestMetadata.init", "(gas: u32, min_stack: i16, max_stack: i16) JumpDestMetadata", "pub")
    s.clamp("min_u", "min_stack", "minimum")
    s.clamp("max_u", "max_stack", "growth")
    s.take("return .{ .gas = gas, .min_stack = min_u,")
    s.take(".entry_span = verified_ops.blockEntrySpan(min_u, max_u, stack_capacity), };")
    s.check("span capacity", ["cap <= 4095"], f"cap < {U16}")
    s.contract("verified_ops.blockEntrySpan", "Both clamped bounds fit u16 and capacity is below 65535.",
               "minimum cast", "minimum clamp", "growth cast", "growth clamp", "span capacity")
    for interval in s.proof.spans:
        # The guard reader also attaches a size bound for its own clients.
        facts = ["cap <= 4095"] + [f for f in interval if f != f"size <= {U32}"]
        s.check("stored span", facts, f"span <= {U16}")
        s.check("impossible block", facts + ["minimum + growth > cap"], "span == 0")
        s.check("inclusive endpoints", facts + ["minimum + growth <= cap"],
                "minimum + growth + span == cap + 1")
    s.take("""} };
              pub const FirstBlockMetadata = packed struct(u64) {
                  gas: u32 = 0, min_stack: i16 = 0, max_stack: i16 = 0,
              };""")


def check_block(s):
    s.take("""pub const BlockCheck = union(enum) {
                ok: FrameType.GasType,
                halt: struct { gas: FrameType.GasType, code: handler_abi.ExitCode },
              };""")
    s.begin("Handlers.checkBlock", """(self: *FrameType, meta: Dispatch.JumpDestMetadata,
            s: N.StackView, gas_before: FrameType.GasType,) BlockCheck""")
    s.take("""const gas = if (comptime FrameType.gas_checks_disabled) gas_before
              else if (@bitSizeOf(FrameType.GasType) > @bitSizeOf(@TypeOf(meta.gas))) blk: {
                  const remaining = gas_before - @as(FrameType.GasType, meta.gas);
                  if (remaining < 0) {
                      @branchHint(.unlikely);
                      return .{ .halt = .{ .gas = remaining, .code = .out_of_gas } };
                  }
                  break :blk remaining;
              } else verified_ops.chargeGasChecked(FrameType.GasType, gas_before, meta.gas) orelse {
                  @branchHint(.unlikely);
                  return .{ .halt = .{ .gas = 0, .code = .out_of_gas } };
              };""")
    s.take("const size: u32 = @intCast(s.size(self));")
    s.check("view height cast", HEIGHT, f"size <= {U32}")
    s.take("switch (verified_ops.blockStackGuardSpan(size, meta.min_stack, meta.entry_span)) {")
    s.check("span capacity", FRAME, f"cap < {U16}")
    s.contract("verified_ops.blockStackGuardSpan", "The live view height fits u32 and the stack capacity "
               "is below 65535.", "view height cast", "span capacity")
    s.take(".ok => {},")
    for failure in ("underflow", "overflow"):
        s.take("." + failure + """ => { @branchHint(.unlikely);
                  return .{ .halt = .{ .gas = gas, .code = .stack_""" + failure + " } }; },")
    s.take("}")
    s.take("return .{ .ok = gas }; }")
    s.success(s.proof.jump)


def handlers(s):
    s.seek("const verified_ops =")
    s.take('const verified_ops = @import("../core/verified_ops.zig");')
    s.scope("pub fn Handlers(FrameType: type) type { return struct")
    s.take("""pub const Error = FrameType.Error;
              pub const Dispatch = FrameType.Dispatch;
              pub const WordType = FrameType.WordType;
              const handler_abi = @import("../preprocessor/handler_abi.zig");
              const N = handler_abi.Native(FrameType);
              const dispatch_opcode_data = @import("../preprocessor/dispatch_opcode_data.zig");""")
    s.seek("pub const BlockCheck =")
    check_block(s)
    args = "(self: *FrameType, comptime opcode: Dispatch.UnifiedOpcode,"
    tail = "s: N.StackView, gas_before: FrameType.GasType,) handler_abi.ExitCode"
    meta = "meta: Dispatch.JumpDestMetadata,"
    cursor = "cursor: [*]const Dispatch.Item,"
    halt = ".halt => |halt| return N.exit(self, opcode, s, halt.gas, halt.code),"
    s.begin("Handlers.enterBlock", args + cursor + tail)
    s.take("N.before(self, opcode, cursor, s, gas_before);")
    index, = s.take("switch (checkBlock(self, cursor[$num].jump_dest, s, gas_before)) {")
    s.check("metadata index", ["items >= 3"], f"{index} < items")
    s.check("metadata slot", [], f"{index} == 1")
    s.contract("checkBlock", "The metadata read is the in-range item immediately after the handler.",
               "metadata index", "metadata slot")
    s.take(halt)
    s.take(".ok => |gas| return N.next(self, opcode, cursor, s, gas), } }")
    s.dispatch("N.next", s.proof.jump, "After checkBlock succeeds,")

    s.begin("Handlers.takeStaticJump", args + "target: [*]const Dispatch.Item," + meta + tail)
    # This proof covers the untraced dispatch. The traced arm has its own
    # transfer to invalid-jump handling without a guard.
    s.take("""if (comptime N.traced) {
                  if ((target - 1)[0] != .jump_dest) return N.jump(self, opcode, target, s, gas_before);
                  const landing = target - Dispatch.jumpdest_items;
                  (&self.getEvm().tracer).assert(
                      @as(u64, @bitCast(landing[1].jump_dest)) == @as(u64, @bitCast(meta)), $str,);
                  N.flush(self, s, gas_before);
                  self.afterInstruction(opcode, landing[0].opcode_handler, landing);
                  return enterBlock(self, .JUMPDEST, landing, s, gas_before);
              }
              switch (checkBlock(self, meta, s, gas_before)) {""")
    s.take(halt)
    s.take(".ok => |gas| return N.jump(self, opcode, target, s, gas), } }")
    s.dispatch("N.jump", s.proof.jump, "On the untraced checked jump,")

    s.begin("Handlers.fallThroughStaticJump", args + cursor + meta + tail)
    s.take("""const count = comptime dispatch_opcode_data.itemCount(opcode);
              const next_cursor = cursor + count;
              const next_handler = next_cursor[0].opcode_handler;
              if (comptime N.traced) {
                  N.flush(self, s, gas_before);
                  self.afterInstruction(opcode, next_handler, next_cursor);
                  (&self.getEvm().tracer).before_instruction(self, .BLOCK_BEGIN, cursor + count - 2);
              }
              const gas = switch (checkBlock(self, meta, s, gas_before)) {
                  .halt => |halt| return N.exit(self, if (comptime N.traced) .BLOCK_BEGIN else opcode,
                                                s, halt.gas, halt.code,),
                  .ok => |gas| gas,
              };
              if (comptime N.traced) {
                  N.flush(self, s, gas);
                  self.afterInstruction(.BLOCK_BEGIN, next_handler, next_cursor);
              }
              const tos = handler_abi.toLimbs(WordType, s.tos);""")
    s.take("return @call(handler_abi.tail_mod,")
    s.take("next_handler, .{ self, next_cursor, s.sp, gas, tos[0], tos[1], tos[2], tos[3] }, ); }")
    s.dispatch("next_handler", s.proof.jump, "On the checked fall-through,")


def interpret(s):
    for name, path in (("stack_mod", "../stack/stack.zig"),
                       ("handler_abi", "../preprocessor/handler_abi.zig"),
                       ("verified_ops", "../core/verified_ops.zig")):
        s.seek(f"const {name} =")
        s.take(f'const {name} = @import("{path}");')
    s.scope("""pub fn Frame(_config: FrameConfig, comptime EvmType: type) type {
               _config.validate(); return struct""")
    s.take("const Self = @This(); pub const config = _config;")
    s.seek("pub const Stack =")
    s.take("pub const Stack = stack_mod.Stack(.{ .stack_size = config.stack_size, .WordType = config.WordType, });")
    s.seek("stack: Stack,")
    s.seek("pub fn interpret(")
    s.begin("Frame.interpret", """(self: *Self, dispatch_schedule: *const Dispatch.DispatchSchedule,
            jump_table: *const Dispatch.JumpTable, bytecode_raw: []const u8,) Error!void""", "pub")
    s.take("""@branchHint(.likely);
              const evm = self.getEvm();
              self.database = @as(*anyopaque, @ptrCast(evm.database));
              if (comptime handler_abi.hooksEnabled(Self)) {
                  (&evm.tracer).onInterpret(self, bytecode_raw, @as(i64, @intCast(self.gas_remaining)));
                  (&evm.tracer).onFrameBytecodeInit(bytecode_raw.len, true, null);
                  (&evm.tracer).initPcTracker(bytecode_raw);
              }
              self.code = bytecode_raw;
              self.jump_table = jump_table;
              const schedule = dispatch_schedule.items;""")
    start, = s.take("var start_index: usize = $num;")
    # These validation calls are optional. They supply no proof premises.
    s.take("""if (comptime handler_abi.hooksEnabled(Self)) {
                  (&evm.tracer).assert(dispatch_schedule.endsWithStops(), $str,);
              }
              if (comptime (builtin.mode == .debug or builtin.mode == .safe)) {
                  (&self.getEvm().tracer).assert(dispatch_schedule.validate(), $str,);
              }
              if (dispatch_schedule.has_first_block) {""")
    index, = s.take("const meta = schedule[$num].first_block_gas;")
    s.check("metadata slot", [], f"{index} == 0")
    s.check("metadata index", ["items >= 2"], f"{index} < items")
    s.take("if (meta.gas > 0) { try self.consumeGasChecked(@intCast(meta.gas)); }")
    s.take("const current_stack_size: u32 = @intCast(self.stack.size());")
    s.check("frame height cast", HEIGHT, f"size <= {U32}")
    s.clamp("min_u16", "meta.min_stack", "minimum")
    s.clamp("max_u16", "meta.max_stack", "growth")
    s.take("""switch (verified_ops.blockStackGuardFast(
                  current_stack_size, min_u16, max_u16, @TypeOf(self.stack).stack_capacity,)) {""")
    s.check("fast capacity", FRAME, f"cap <= {U32}")
    s.contract("verified_ops.blockStackGuardFast", "The live frame height and capacity fit u32 and "
               "both clamped first-block bounds fit u16.", "frame height cast", "fast capacity",
               "minimum cast", "minimum clamp", "growth cast", "growth clamp")
    s.take(""".ok => {},
              .underflow => {
                  (&self.getEvm().tracer).debug($str, .{ meta.min_stack, current_stack_size },);
                  return Error.StackUnderflow;
              },
              .overflow => {
                  (&self.getEvm().tracer).debug(
                      $str, .{ current_stack_size, meta.max_stack, @TypeOf(self.stack).stack_capacity },);
                  return Error.StackOverflow;
              },
              }""")
    next_index, = s.take("start_index = $num; }")
    s.take("self.dispatch = Dispatch{ .cursor = schedule.ptr + start_index, };")
    for present, offset in enumerate((start, next_index)):
        s.check("first handler slot", [], f"{offset} == {present}")
        s.check("first handler index", [f"items > {present}"], f"{offset} < items")
    s.take("const status = handler_abi.errorFromExit(Error, handler_abi.enter(Self, self, self.dispatch.cursor));")
    s.check("entry reload address", FRAME, f"base + 32 * (sp + 1) <= {MAX+1}")
    s.contract("handler_abi.enter", "With or without first-block metadata the cursor selects the "
               "first handler in range and the stack reload fits the buffer address space.",
               "first handler slot", "first handler index", "entry reload address")
    s.dispatch("handler_abi.enter", s.proof.first, "With first-block metadata,")
    s.take("""if (comptime handler_abi.hooksEnabled(Self)) (&evm.tracer).onInterpretExit(self, status);
              return status; }""")


def analyze(raw: bytes, emit, handlers_raw: bytes, frame: bytes, shared: bytes) -> dict:
    proof = Proof(shared)
    metadata(Dispatch(METADATA, raw, proof))
    handlers(Dispatch(HANDLERS, handlers_raw, proof))
    interpret(Dispatch(FRAME_FILE, frame, proof))
    for claim in proof.claims:
        emit(*claim)
    return {
        "methods": list(proof.lines),
        "sources": proof.sources,
        "declaration_lines": proof.lines,
        "partial_methods": ["Handlers.takeStaticJump"],
        "caller_contracts": proof.contracts,
        "external_preconditions": [
            "Use the stack and view profiles' live u256 stack with u12 capacity, initialized sentinel "
            "and valid sp. Hooks and gas accounting preserve the stack and schedule.",
            "Each jump record reaches its caller unchanged from JumpDestMetadata.init or the empty "
            "default on the same stack type. The declared bounds must describe the scheduled block.",
            "Schedule pointers and tags are valid. A frame has a first handler after any metadata. "
            "An enterBlock cursor has a handler, metadata and successor. Static targets, item counts "
            "and cursor arithmetic are valid.",
        ],
        "limits": [
            "Stack admission at the checked transfers only. No stack requirement is inferred for "
            "a first block without metadata or the traced arm of takeStaticJump.",
            "The proof does not validate bytecode analysis, metadata transport, schedule construction, "
            "gas semantics, hooks, or execution of the successor block.",
        ],
    }
