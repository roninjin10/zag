"""Check allocation and dispatch arguments on the Baseline → TcoTier0 paths."""
from . import pad_regions
from .handler_regions import Handlers
from .stack_regions import FRAME
from .tier0_regions import Tier, run_entry
from .word_regions import NEGATE, U32, USIZE

PATH = "src/frame/baseline_interpreter.zig"
READY = ["code_len != 0"]
DOMAIN = [f"code_len <= {U32}"]
SUPPORTED = 'comptime if (!supported) @compileError("this frame configuration cannot run in Tier 0");'


def ensure(r):
    r.declaration("ensureSentinel", """(code: []const u8, has_sentinel: bool,
        scratch: std.mem.Allocator,) Blocks.Error![]const u8""", "inline fn")
    at = r.take("if (has_sentinel or code.len == 0) return code;")
    r.goal(at, "advertised nonempty pad", READY + [f"code + code_len + {r.pad} <= {USIZE}"],
           f"code + code_len + 1 <= {USIZE}")
    at = r.take("return code_pad.dupe(scratch, code) catch return error.AllocationError; }")
    start = len(r.claims)
    r.goal(at, "allocation request", DOMAIN + READY, pad_regions.request("code_len", r.pad))
    r.contract(start, at, "code_pad.dupe", "The nonempty unpadded input fits the padded allocation request.")
    # Instantiate the exact successful result checked in the pad reader.
    copied = DOMAIN + READY + r.copy.result("code_len")
    r.goal(at, "copied length preserved", copied, "length == code_len")
    r.goal(at, "copied initialized suffix", copied, f"length + {r.pad} <= extent")
    r.goal(at, "copied padded address", copied, f"base + length + {r.pad} <= {USIZE}")


def context(r, block=False, cold=False):
    if block:
        r.declaration("executeWithSchedule", """(frame: *FrameType, code: []const u8, schedule: *Blocks,
            emit: *Blocks.Scratch, scratch: std.mem.Allocator, initial_exit: ?Blocks.Exit, start_pc: usize,
            eager_publish: bool, has_sentinel: bool,) Outcome""")
    elif cold:
        r.declaration("executeColdWithSchedule", """(frame: *FrameType, code: []const u8, schedule: *Blocks,
            emit: *Blocks.Scratch, scratch: std.mem.Allocator, has_sentinel: bool,) Outcome""", "pub fn")
    else:
        r.declaration("executePureTier0", """(frame: *FrameType, code: []const u8, cold_target: ColdTarget,
            emit: *Blocks.Scratch, scratch: std.mem.Allocator,) Outcome""")
    r.take(SUPPORTED)
    flag = "has_sentinel" if cold or block else "cold_target.has_sentinel"
    at = r.take(f"const safe_code = ensureSentinel(code, {flag}, scratch) catch |err| return .{{ .fault = err }};")
    start = len(r.claims)
    r.goal(at, "forward input length", DOMAIN, DOMAIN[0])
    r.goal(at, "space if copied", DOMAIN + READY, pad_regions.request("code_len", r.pad))
    r.contract(start, at, "ensureSentinel", "The input length leaves room for padding if copying succeeds.")
    r.take("const evm = frame.getEvm();")
    if cold:
        r.take("""(&evm.tracer).assert(safe_code.len == schedule.code_len,
            "BaselineInterpreter.executeColdWithSchedule: code length mismatch",);""")
    r.take("frame.database = @ptrCast(evm.database); frame.code = safe_code;")
    r.take("frame.blocks = @ptrCast(schedule);" if cold or block else "frame.blocks = null;")
    if block:
        r.take("const code_len = safe_code.len; var block_ctx = TcoBlock.Context{")
    else:
        r.take("var ctx = Tco.Context{")
    at = r.take(".stack_base = @as([*]Word, frame.stack.buf_ptr) + stack_capacity,")
    r.goal(at, "sentinel position", FRAME, f"base + 32 * cap <= {USIZE}")
    r.goal(at, "sentinel covers word", FRAME, f"base + 32 * cap + 32 <= {USIZE+1}")
    r.take(".stack_limit = frame.stack.buf_ptr, .frame = frame, .evm = evm, .code_ptr = safe_code.ptr,")
    if block:
        r.take(".code_len = code_len, .schedule_jd = &schedule.jumpdests, .blocks = schedule, .scratch = scratch,")
    else:
        r.take(".code_len = safe_code.len,")
        if cold:
            r.take(""".jd_bits = schedule.jumpdests.bits.ptr, .shared_jd = &schedule.jumpdests,
                .scratch = scratch, .allow_promote = true,""")
        else:
            r.take(".scratch = scratch, .allow_promote = cold_target.allow_promote,")
    r.take(".bridge = .{ .{ .opcode_handler = &landing }, .{ .opcode_handler = &landing } }, };")


def call(r, at, conditions=None):
    block = conditions is not None
    start = len(r.claims)
    # On the nonempty successful continuation, the copied bytes and
    # the advertised pre-padded case supply the same readable interval.
    # No address or padding is required for run's empty early return.
    for label, branch in conditions or [("nonempty", READY)]:
        facts = FRAME + DOMAIN + branch + [f"code + code_len + {r.pad} <= {USIZE}"]
        for goal in run_entry(block):
            r.goal(at, "dispatch " + label, facts, goal)
        r.goal(at, "first opcode " + label, facts, "pc < code_len" if block else "0 < code_len")
        r.goal(at, "top address " + label, facts, f"base + 32 * (sp + 1) <= {USIZE+1}")
    target = "TcoBlock.runBlock" if block else "Tco.run"
    r.contract(start, at, target, "Every path reaching the first read supplies a valid pc, padded code and a stack slot.")


def direct(r, cold):
    context(r, cold=cold)
    at = r.take("const exit = Tco.run(&ctx);")
    call(r, at)
    r.take("if (ctx.promoted) { @branchHint(.unlikely);")
    if cold:
        r.take("""(&evm.tracer).assert(ctx.promote_pc < safe_code.len,
            "BaselineInterpreter.executeColdWithSchedule: promote_pc out of bounds",);
            return executeWithSchedule(frame, safe_code, schedule, emit, scratch, null, ctx.promote_pc, true, true);""")
    else:
        r.take("""return promoteAndRun(frame, evm, safe_code, cold_target, emit, scratch,
            frame.stack.stack_ptr, frame.gas_remaining, ctx.promote_pc,);""")
    r.take("} return .{ .exit = exit }; }")


def scheduled(r):
    context(r, block=True)
    r.take("""var pc: usize = start_pc; var pending_exit = initial_exit; var eager = eager_publish;
        entry: while (true) {
            var ready: ?[*]const Item = null;
            if (pending_exit) |left| { pending_exit = null;""")
    paths = []

    def guard(label):
        rel, = r.read("if (pc ORDER code_len) return .{ .exit = .stop };")
        paths.append((label, [f"pc {NEGATE[rel]} code_len"]))

    def from_exit(label):
        r.take("""if (left.kind != .fall) {
            const target = std.math.cast(usize, left.pc) orelse code_len;
            if (!schedule.jumpdests.contains(safe_code, target)) return .{ .exit = .invalid_jump };
        }
        pc = @intCast(left.pc);""")
        guard(label)
        r.take("""ready = schedule.visit(emit, safe_code, pc) catch |err| return .{ .fault = err };
            if (ready) |target_head| schedule.link(left, target_head);""")

    from_exit("pending exit")
    r.take("} else {")
    guard("fresh or resumed")
    r.take("""if (eager) {
                eager = false;
                ready = schedule.visitEager(emit, safe_code, pc) catch |err| return .{ .fault = err };
            } else {
                ready = schedule.visit(emit, safe_code, pc) catch |err| return .{ .fault = err };
            }
        }
        while (ready) |head| {
            const code_exit = handler_abi.enter(FrameType, frame, head);
            const left = schedule.takeExit() orelse return .{ .exit = code_exit };""")
    from_exit("last ready block")
    r.take("}")
    at = r.take("const block_exit = TcoBlock.runBlock(&block_ctx, pc);")
    call(r, at, paths)
    r.take("""if (!block_ctx.yielded) return .{ .exit = block_exit };
        pc = block_ctx.next_pc; continue :entry; } }""")


def analyze(raw, emit, pad):
    r = Tier(raw)
    helper = Handlers(pad)
    r.pad = pad_regions.header(helper)
    r.copy = pad_regions.constructor(helper, "dupe", r.pad)
    r.factory("pub fn BaselineInterpreter(comptime FrameType: type, comptime BytecodeType: type) type")
    ensure(r)
    direct(r, False)
    direct(r, True)
    scheduled(r)
    for claim in r.claims:
        emit(*claim)
    return dict(methods=r.methods, declaration_lines=r.lines, caller_contracts=r.contracts,
                partial_methods=[m for m in r.methods if m.startswith("execute")],
                external_preconditions=[
                    "64-bit usize, code length fits u32. A true sentinel flag on nonempty code guarantees the full live zero pad.",
                    "A successful fresh allocation has a representable end and remains live through dispatch.",
                    "The live aligned stack has capacity at most 4095, an initialized suffix and sentinel, and a valid current pointer.",
                    "Frame accessors, schedule visits, callbacks and preceding blocks preserve stack, context and code invariants."],
                limits=["Only code padding, stack placement and the Tier 0 entry calls are checked. Other calls, casts, "
                        "promotions, scratch lifetime and instruction effects remain open. No tracer assertion supplies a premise."])
