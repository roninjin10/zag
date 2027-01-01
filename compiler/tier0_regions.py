"""Connect the Tier 0 MCOPY guard and both continuations to their callees."""
from . import baseline_regions as baseline, operand_regions as operands
from .capture import require
from .handler_regions import Handlers, copy_policy, flat_windows
from .stack_regions import FRAME
from .word_regions import NEGATE, PAIRS, U32, USIZE, pattern

PATH = "src/frame/tco_tier0.zig"
ARGS = """(ctx: *Context, pc: [*]const u8, sp: [*]Word, gas_in: Gas,
           t0: u64, t1: u64, t2: u64, t3: u64,) callconv(handler_abi.handler_cc) ExitCode"""
TAIL = ".{ ctx, pc, sp, gas, t0, t1, t2, t3 }"
CODE = ["pc < code_len", f"code + code_len + 1 <= {USIZE}"]
STACK_END = "base + 32 * cap"
SP = "base + 32 * sp"
SLOW = FRAME + ["sp + 3 <= cap"]


class Tier(Handlers):
    def factory(self, signature):
        self.seek(signature)
        self.take(signature + " { return struct")
        begin = self.pos
        self.group("{")
        body = self.source[begin+1:self.pos-1]
        self.take("; }")
        self.source, self.pos = body, 0

    def seek(self, prefix):
        # Only accept a single declaration at the current lexical level.
        words = pattern(prefix)
        self.pos = 0
        hits = []
        while self.peek():
            if self.peek() == words[0] and tuple(w for w, _ in self.source[self.pos:self.pos+len(words)]) == words:
                hits.append(self.pos)
            if self.peek() in PAIRS:
                self.group(self.peek())
            else:
                require(self.peek() not in PAIRS.values(), "unbalanced Tier 0 declaration")
                self.pop()
        require(len(hits) == 1, f"{PATH}: expected one {prefix}")
        self.pos = hits[0]

    def declaration(self, name, args=ARGS, prefix="fn"):
        start = f"{prefix} {name}"
        self.seek(start)
        self.method(name, start + args)

    def word(self, line, path, index, label, sentinel=False):
        relation = "<=" if sentinel else "<"
        if not sentinel:
            self.goal(line, label + " past cached top", path, f"{index} > 0")
        self.goal(line, label + " extent", path, f"sp + {index} {relation} cap")
        self.goal(line, label + " address", path, f"base + 32 * (sp + {index} + 1) <= {USIZE+1}")

    def advance(self, facts, gas):
        at, (advance,) = self.parse("const new_sp = sp + NUMBER;")
        self.goal(at, "consume three operands", facts, f"{advance} == 3")
        self.goal(at, "stack advance", facts, f"sp + {advance} <= cap")
        at, (step, slot) = self.parse(f"return next(ctx, pc + NUMBER, new_sp, {gas}, new_sp[NUMBER]); }}")
        start = len(self.claims)
        self.word(at, facts, f"{advance} + {slot}", "reload", sentinel=True)
        self.goal(at, "reload current top", facts, f"{slot} == 0")
        self.goal(at, "next byte in padded code", CODE, f"pc + {step} <= code_len")
        self.goal(at, "next byte address", CODE, f"code + pc + {step} + 1 <= {USIZE}")
        self.contract(start, at, "next", "The new top can reload through the sentinel and pc points into padded code.")


def interpreter(raw):
    r = Tier(raw)
    r.seek("const handlers_memory =")
    r.take('const handlers_memory = @import("../instructions/handlers_memory.zig");')
    r.factory("pub fn TcoTier0(comptime FrameType: type, comptime Baseline: type, comptime single_block: bool) type")
    r.take("""const Word = FrameType.WordType; const Gas = FrameType.GasType;
        const Item = FrameType.Dispatch.Item; const ExitCode = handler_abi.ExitCode;
        const ColdJumpState = Baseline.ColdJumpState; const hardfork = FrameType.config.hardfork;
        const op_table = Baseline.op_table;""")
    r.seek("const table:")
    r.take("const table: [256]Handler = blk:")
    r.group("{")
    r.take(";")
    r.declaration("next", "(ctx: *Context, pc: [*]const u8, sp: [*]Word, gas: Gas, tos: Word) ExitCode", "inline fn")
    r.take("const limbs = handler_abi.toLimbs(Word, tos); return @call(handler_abi.tail_mod,")
    at = r.take("table[pc[0]], .{ ctx, pc, sp, gas, limbs[0], limbs[1], limbs[2], limbs[3] }, ); }")
    r.goal(at, "opcode byte", ["pc <= code_len", *CODE[1:]], f"code + pc + 1 <= {USIZE}")
    r.goal(at, "dispatch table index", ["byte <= 255"], "byte < 256")
    initial(r, False)
    initial(r, True)
    return r


def run_entry(block):
    # These are the exact predicates instantiated at baseline callers.
    # run exits without reading empty code. runBlock reads before testing.
    return FRAME + (CODE if block else ["code_len != 0", *CODE[1:]])


def initial(r, block):
    name = "runBlock" if block else "run"
    args = "(ctx: *Context, start_pc: usize) ExitCode" if block else "(ctx: *Context) ExitCode"
    r.declaration(name, args, "pub fn")
    path = run_entry(block)
    if block:
        r.take("ctx.yielded = false; var pc_off = start_pc; var gas = ctx.frame.gas_remaining;")
        at = r.take("if (ctx.code_ptr[pc_off] == 0x5B) {")
        r.goal(at, "block byte before stop test", path, f"code + pc + 1 <= {USIZE}")
        r.take("""gas -= jumpdest_gas;
            if (gas < 0) { ctx.frame.gas_remaining = 0; return .out_of_gas; }""")
        at, (delta,) = r.parse("pc_off += NUMBER; }")
        r.goal(at, "after jump destination", path, f"pc + {delta} <= code_len")
        reject, = r.read("if (pc_off ORDER ctx.code_len) { ctx.frame.gas_remaining = gas; return .stop; }")
        paths = [(x, path + [f"{x} {NEGATE[reject]} code_len"]) for x in ("pc", f"pc + {delta}")]
        index, ptr, gas = "pc_off", "ctx.code_ptr + pc_off", "gas"
    else:
        r.take("if (ctx.code_len == 0) return .stop;")
        paths = [("0", path)]
        index, ptr, gas = "0", "ctx.code_ptr", "ctx.frame.gas_remaining"
    r.take("const sp = ctx.frame.stack.stack_ptr;")
    at, (slot,) = r.parse("const tos = handler_abi.toLimbs(Word, sp[NUMBER]);")
    r.word(at, path, slot, "initial top", sentinel=True)
    r.goal(at, "top identity", path, f"{slot} == 0")
    r.take("return @call(.never_inline,")
    at = r.take(f"""table[ctx.code_ptr[{index}]],
        .{{ ctx, {ptr}, sp, {gas}, tos[0], tos[1], tos[2], tos[3] }}, ); }}""")
    for i, facts in paths:
        r.goal(at, "entry opcode", facts, f"{i} < code_len")
        r.goal(at, "entry address", facts, f"code + {i} + 1 <= {USIZE}")
    r.goal(at, "initial table index", ["byte <= 255"], "byte < 256")


def guard(r, need):
    r.declaration("underflows", "(comptime op: u8, ctx: *Context, sp: [*]Word) bool", "inline fn")
    at = r.take("const need_bytes = comptime @as(usize, op_table[op].need) * @sizeOf(Word);")
    r.goal(at, "table index", ["op <= 255"], "op < 256")
    r.goal(at, "five bit count", ["need <= 31"], f"32 * need <= {USIZE}")
    r.take("if (comptime need_bytes == 0) return false;")
    at, (rel,) = r.parse("return @intFromPtr(ctx.stack_base) - @intFromPtr(sp) ORDER need_bytes; }")
    r.goal(at, "stack byte subtraction", FRAME, f"{SP} <= {STACK_END}")
    r.goal(at, "sentinel representable", FRAME, f"{STACK_END} <= {USIZE}")
    # Preserve the early return on a zero need. Insufficient metadata must
    # make the caller obligation fail, never make its hypothesis impossible.
    return FRAME + ([] if not need else [f"{STACK_END} - ({SP}) {NEGATE[rel]} {need} * 32"])


def slow(r):
    r.declaration("opMcopySlow")
    r.take("""@branchHint(.cold); var gas = gas_in;
        const tos = handler_abi.fromLimbs(Word, t0, t1, t2, t3);""")
    at, (src, length) = r.parse("if (Baseline.mcopyInline(ctx.frame, &gas, tos, sp[NUMBER], sp[NUMBER])) {")
    start = len(r.claims)
    r.word(at, SLOW, src, "source argument")
    r.word(at, SLOW, length, "size argument")
    r.contract(start, at, "Baseline.mcopyInline", "Both materialized arguments are readable. The helper guards arbitrary word values.")
    r.advance(SLOW, "gas")
    r.take(f"return @call(handler_abi.tail_mod, outlined(&delegateCharged), {TAIL}); }}")


def fast(r, facts):
    r.declaration("opMcopy")
    r.take(f"""const gas = checkGas(0x5E, gas_in);
        if (gas < 0) {{ @branchHint(.cold); return @call(handler_abi.tail_mod, outlined(exitOog), {TAIL}); }}""")
    at = r.take(f"""if (underflows(0x5E, ctx, sp)) {{
        @branchHint(.cold); return @call(handler_abi.tail_mod, outlined(exitUnderflow), {TAIL}); }}""")
    start = len(r.claims)
    r.goal(at, "guard argument", FRAME, f"{SP} <= {STACK_END}")
    r.goal(at, "accepted MCOPY operands", facts, "sp + 3 <= cap")
    r.contract(start, at, "underflows", "Stack byte subtraction is defined and guard success provides three operands.")
    at, (slot,) = r.parse("const len_word = sp[NUMBER];")
    r.word(at, facts, slot, "length")
    r.take("if (len_word == 0) {")
    r.advance(facts, "gas")
    r.take("if (comptime FrameType.Memory.is_flat) {")
    at, (slot,) = r.parse("const sl = handler_abi.toLimbs(Word, sp[NUMBER]);")
    r.word(at, facts, slot, "source")
    r.take("""const ll = handler_abi.toLimbs(Word, len_word);
        if ((t1 | t2 | t3 | (t0 >> 32) | sl[1] | sl[2] | sl[3] | (sl[0] >> 32) |
        ll[1] | ll[2] | ll[3]) == 0 and""")
    rel, = r.read("ll[0] ORDER handlers_memory.small_copy_max) {")
    r.take("const mem_len: u64 = ctx.frame.memory.flat.len;")
    at = r.take("const l: usize = @intCast(ll[0]);")
    # t0, sl[0] and ll[0] are the actual low limbs. No assumption
    # about high limbs being zero is needed before the bitwise test.
    path = baseline.FLAT + [f"dest <= {U32}", f"src <= {U32}", f"count {rel} {r.small}"]
    r.goal(at, "length cast", path, f"count <= {USIZE}")
    at, (d, s) = r.parse("if (t0 + ll[0] ORDER mem_len and sl[0] + ll[0] ORDER mem_len) {")
    for x in ("src", "dest"):
        r.goal(at, x + " before length test", path, f"{x} + count <= {USIZE}")
    path += [f"dest + count {d} mem_len", f"src + count {s} mem_len"]
    r.take("@branchHint(.likely);")
    at = r.take("const copy_gas: u64 = ((ll[0] + 31) >> 5) * 3;")
    r.goal(at, "rounded count", path, f"count + 31 <= {USIZE}")
    r.goal(at, "gas product", path, f"((count + 31) // 32) * 3 <= {USIZE}")
    r.take(f"""const gas_after = verified_ops.chargeGasChecked(Gas, gas, copy_gas) orelse {{
         @branchHint(.cold); return @call(handler_abi.tail_mod, outlined(exitOog), {TAIL}, ); }};
         const data = ctx.frame.memory.flat.data;""")
    at = r.take("const d: usize = @intCast(t0);")
    r.goal(at, "dest cast", path, f"dest <= {USIZE}")
    at = r.take("const s_off: usize = @intCast(sl[0]);")
    r.goal(at, "src cast", path, f"src <= {USIZE}")
    at = r.take("if (d != s_off) handlers_memory.copySmall(data + d, data + s_off, l);")
    start = len(r.claims)
    path += ["dest != src"]
    r.goal(at, "small count", path, f"count <= {r.small}")
    for operand in ("src", "dest"):
        r.span(at, operand, path, f"checkpoint + {operand} + count")
    flat_windows(r, at, path, start)
    r.advance(facts, "gas_after")
    r.take("} }")
    at = r.take(f"return @call(handler_abi.tail_mod, outlined(&opMcopySlow), {TAIL}); }}")
    start = len(r.claims)
    for condition in SLOW + CODE:
        r.goal(at, "slow entry", facts + CODE, condition)
    r.contract(start, at, "opMcopySlow", "The fallback keeps the frame and all three checked operands.")


def analyze(raw, emit, handlers, opcode, info):
    # baseline_regions admits the complete op_table initializer and both
    # TcoTier0 instantiations on the same snapshot before this reader runs.
    tags, _ = operands.enums(opcode)
    require(tags["MCOPY"] == 0x5E, "unexpected MCOPY opcode")
    need, _, _ = operands.metadata(info, tags)[0x5E]
    selector = copy_policy(handlers)
    r = interpreter(raw)
    r.small, r.windows = selector.small, selector.windows
    facts = guard(r, need)
    slow(r)
    fast(r, facts)
    for claim in r.claims:
        emit(*claim)
    return dict(methods=r.methods, declaration_lines=r.lines, caller_contracts=r.contracts,
                external_preconditions=[
                    "64-bit usize, u256 stack, cap ≤ 4095. The live stack includes an initialized suffix and sentinel at base + 32 * cap.",
                    "Code has an initialized padding byte. The current MCOPY byte belongs to code before the padding.",
                    "A synchronized, live flat view has checkpoint ≤ total ≤ capacity, total ≤ limit ≤ u32 max and representable end. Helpers preserve initialized backing and the register ABI.",
                    "The table contains callable entries. Gas, limb, exit, outlined and delegate helpers obey their contracts."],
                limits=["Coverage stops at indirect dispatch, error exits and delegation. Other Tier 0 handlers are out of scope."])
