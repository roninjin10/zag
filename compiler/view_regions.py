"""Check the register-cached stack and its spill boundaries in handler_abi.zig."""
from contextlib import contextmanager

from .capture import Unsupported, require
from .stack_regions import ADDRESS, BUFFER, END, FRAME, NEED, OPERAND
from .word_regions import Reader, USIZE, tokens

LIMBS = "t0: u64, t1: u64, t2: u64, t3: u64"
VIEW_NEED = {name: NEED[name] for name in (
    "push_unsafe", "pop_unsafe", "peek_unsafe", "set_top_unsafe",
    "binary_op_unsafe", "dup_n_unsafe", "swap_n_unsafe",
)}
# The current spill slot may be stale. A reload must advance past it.
VIEW_NEED["drop_unsafe"] = ["count > 0", "sp + count <= cap"]
VIEW_NEED["swap_n_unsafe"] = ["n > 0", *NEED["swap_n_unsafe"]]


def word_fits(address):
    return f"{address} + 32 <= {USIZE+1}"


def source(raw):
    # A Zig multiline string line is opaque, including any delimiters in it.
    # Check the two assembler lines verbatim at the only admitted use.
    for line, text in enumerate(raw.decode().replace("\r\n", "\n").split("\n"), 1):
        stripped = text.lstrip(" \t")
        if stripped.startswith(r"\\"):
            yield stripped, line
        else:
            for word, _ in tokens(text):
                yield word, line


class View(Reader):
    def __init__(self, raw):
        super().__init__(list(source(raw)))
        self.lines, self.claims, self.contracts = {}, [], []

    def begin(self, name, signature, prefix="pub inline"):
        self.take(prefix)
        self.name = name
        self.lines[name] = self.take("fn")
        self.take(name.split(".")[-1] + signature + " {")

    def method(self, name, signature):
        self.begin("StackView." + name, signature)
        return FRAME + VIEW_NEED.get(name, [])

    def parse(self, pattern):
        require(self.peek(), "handler_abi.zig: incomplete statement")
        return self.source[self.pos][1], self.read(pattern)

    def goal(self, line, kind, facts, goal):
        self.claims.append((self.name, line, kind, list(facts), goal))

    @contextmanager
    def call(self, line, callee, requirement):
        start = len(self.claims)
        yield
        checks = self.claims[start:]
        require(checks and all((m, at) == (self.name, line) for m, at, *_ in checks),
                f"handler_abi.zig:{line}: missing call-site checks for {callee}")
        self.contracts.append(dict(caller=self.name, callee=callee, line=line, same_line=True,
                                   requirement=requirement, checks=[c[2] for c in checks]))

    def slot(self, line, kind, facts, index, sentinel=True):
        rel = "<=" if sentinel else "<"
        self.goal(line, kind + " extent", facts, f"{index} {rel} cap")
        self.goal(line, kind + " address", facts, word_fits(f"base + 32 * ({index})"))

    def store_interval(self, line, facts, address):
        # slot.* writes one Word and the two matched stp ranges partition it.
        # The volatile loop writes one consecutive u64 for each returned limb.
        self.goal(line, "volatile first byte", facts, f"{address} + 8 * {self.volatile_start} == {address}")
        self.goal(line, "volatile byte end", facts,
                  f"{address} + 8 * ({self.volatile_start} + {self.width}) == {address} + 32")

    def write(self, line, kind, facts, index, sentinel=True):
        self.slot(line, kind, facts, index, sentinel)
        self.store_interval(line, facts, f"base + 32 * ({index})")

    def push_write(self, line, facts, spill):
        self.write(line, "spill", facts, f"sp + {spill}")
        self.goal(line, "spill current top", facts, f"sp + {spill} == sp")

    def push_move(self, line, facts, spill, push):
        self.goal(line, "pointer subtraction", facts, f"{push} <= sp")
        self.transition(line, facts, f"sp - {push}", "cap - sp + 1", f"sp + {spill}")
        self.goal(line, "old top follows new top", facts, f"sp + {spill} == sp - {push} + 1")

    def transition(self, line, facts, post, height, written=None):
        self.slot(line, "outgoing pointer", facts, post)
        self.goal(line, "outgoing height", facts, f"cap - ({post}) == {height}")
        # Every word below the next cached top is either the spill just
        # performed or part of the previous initialized suffix.
        retained = facts + [f"i > {post}", "i <= cap"]
        if written is not None:
            retained.append(f"i != {written}")
        self.goal(line, "retain initialized suffix", retained, "i > sp")

    def materialize(self, line, kind, index):
        # A frame without the register cache also needs the slot at sp.
        self.write(line, kind, FRAME, f"sp + {index}")
        retained = FRAME + ["i >= sp", "i <= cap", f"i != sp + {index}"]
        self.goal(line, "materialized frame", retained, "i > sp")

    def flush(self, index, kind):
        line = self.take("flush(frame, s, gas);")
        with self.call(line, "Native.flush", "Publish s.sp with every slot from s.sp through the sentinel initialized."):
            self.materialize(line, kind, index)
            self.goal(line, "flush retained slot", FRAME, f"sp + {index} == sp")

    def reload(self, pointer, kind, facts):
        self.take("const tos =")
        at, (index,) = self.parse(f"toLimbs(FrameType.WordType, {pointer}[NUMBER]);")
        with self.call(at, "toLimbs", f"Read the current initialized frame word at {pointer}, including the sentinel."):
            self.slot(at, kind, facts, f"{pointer} + {index}")
            self.goal(at, kind + " current slot", facts, f"{pointer} + {index} == {pointer}")

    def limbs(self, line, array, facts):
        for i in range(4):
            self.take(f"{array}[{i}]" + ("," if i < 3 else ""))
        self.goal(line, array + " indices", facts, f"3 < {self.width}")


def registers(r):
    r.width, = r.read("pub const tos_limb_count = NUMBER;")
    limit = """comptime if (@bitSizeOf(Word) > 64 * tos_limb_count) {
        @compileError("the handler ABI carries stack words of at most 256 bits");
    };"""
    r.begin("toLimbs", "(comptime Word: type, word: Word) [tos_limb_count]u64")
    r.take(limit + "const wide: u256 = word;")
    line, shifts = r.parse("return .{ @truncate(wide), @truncate(wide >> NUMBER),"
                           " @truncate(wide >> NUMBER), @truncate(wide >> NUMBER) }; }")
    r.goal(line, "register count", [], f"{r.width} == 4")
    for i, shift in enumerate(shifts, 1):
        r.goal(line, f"extract limb {i}", [], f"{shift} + 64 == {64*(i+1)}")
    r.begin("fromLimbs", f"(comptime Word: type, {LIMBS}) Word")
    r.take(limit)
    line, shifts = r.parse("const wide = @as(u256, t0) | (@as(u256, t1) << NUMBER) |"
                           " (@as(u256, t2) << NUMBER) | (@as(u256, t3) << NUMBER);")
    for i, shift in enumerate(shifts, 1):
        r.goal(line, f"insert limb {i}", [], f"{shift} + 64 == {64*(i+1)}")
    r.take("return @truncate(wide); }")

    r.begin("spill", "(comptime Word: type, slot: *Word, value: Word) void")
    r.take("if (comptime (Word != u256 or builtin.cpu.arch.endian() != .little)) {")
    at = r.take("slot.* = value; return; }")
    slot = [word_fits("slot")]
    r.goal(at, "store whole word", slot + ["i < 32"], f"slot + i <= {USIZE}")
    r.take("""const limbs = toLimbs(Word, value);
              if (comptime builtin.cpu.arch == .aarch64) { asm volatile (""")
    for offset, instruction in ((0, r"\\stp %[l0], %[l1], [%[p]]"),
                                (16, r"\\stp %[l2], %[l3], [%[p], #16]")):
        word, line = r.pop()
        require(word == instruction, f"handler_abi.zig:{line}: expected {instruction}")
        r.goal(line, "paired store extent", slot, f"{offset} + 16 <= 32")
        r.goal(line, "paired store address", slot, f"slot + {offset} + 16 <= {USIZE+1}")
    r.take(": :")
    for i in range(4):
        at = r.take(f'[l{i}] "r" (limbs[{i}]),')
        r.goal(at, "store operand", [], f"{i} < {r.width}")
    r.take("""[p] "r" (slot), : .{ .memory = true }); return; }
              const dst: *volatile [tos_limb_count]u64 = @ptrCast(slot);""")
    at, (start,) = r.parse("inline for (limbs, NUMBER..) |limb, index| dst[index] = limb; }")
    r.volatile_start = start
    r.store_interval(at, slot, "slot")
    writing = slot + [f"i < {r.width}"]
    r.goal(at, "volatile limb index", writing, f"{start} + i < {r.width}")
    r.goal(at, "volatile store extent", writing, f"8 * ({start} + i + 1) <= 32")
    r.goal(at, "volatile store address", writing, f"slot + 8 * ({start} + i + 1) <= {USIZE+1}")


def stack(r):
    r.take("pub const StackView = struct { sp: [*]Word, tos: Word,")
    facts = r.method("init", f"(sp: [*]Word, {LIMBS}) StackView")
    at = r.take("return .{ .sp = sp, .tos = fromLimbs(Word, t0, t1, t2, t3) }; }")
    r.slot(at, "initial pointer", facts, "sp")

    facts = r.method("push_unsafe", "(self: *StackView, value: Word) void")
    at, (spill,) = r.parse("spill(Word, &self.sp[NUMBER], self.tos);")
    with r.call(at, "spill", "Write the current top to its entire slot before moving the stack pointer."):
        r.push_write(at, facts, spill)
    line, (push,) = r.parse("self.sp -= NUMBER;")
    r.push_move(line, facts, spill, push)
    r.take("self.tos = value; }")

    for drop in (False, True):
        if drop:
            facts = r.method("drop_unsafe", "(self: *StackView, comptime count: usize) void")
            line = r.take("self.sp += count;")
            delta = consumed = "count"
        else:
            facts = r.method("pop_unsafe", "(self: *StackView) Word")
            r.take("const value = self.tos;")
            line, (delta,) = r.parse("self.sp += NUMBER;")
            consumed = "1"
        r.transition(line, facts, f"sp + {delta}", f"cap - sp - {consumed}")
        at, (offset,) = r.parse("self.tos = self.sp[NUMBER];")
        index = f"sp + {delta} + {offset}"
        r.slot(at, "reload", facts, index)
        r.goal(at, "past cached slot", facts, f"sp < {index}")
        r.goal(at, "reload new top", facts, f"{index} == sp + {consumed}")
        r.take("}" if drop else "return value; }")

    for name, signature, body in (
        ("peek_unsafe", "(self: *const StackView) Word", "return self.tos; }"),
        ("set_top_unsafe", "(self: *StackView, value: Word) void", "self.tos = value; }"),
    ):
        facts = r.method(name, signature)
        at = r.take(body)
        r.goal(at, "live register top", facts, "cap - sp > 0")

    facts = r.method("binary_op_unsafe", "(self: *StackView, comptime op: fn (a: Word, b: Word) Word) void")
    at, (offset,) = r.parse("const second = self.sp[NUMBER];")
    r.slot(at, "second operand", facts, f"sp + {offset}", sentinel=False)
    r.goal(at, "second below register", facts, f"sp + {offset} == sp + 1")
    line, (delta,) = r.parse("self.sp += NUMBER;")
    r.transition(line, facts, f"sp + {delta}", "cap - sp - 1")
    r.goal(line, "result below sentinel", facts, f"sp + {delta} < cap")
    r.take("self.tos = op(self.tos, second); }")

    facts = r.method("dup_n_unsafe", "(self: *StackView, n: u8) void") + OPERAND
    at, (top, bias) = r.parse("const value = if (n == NUMBER) self.tos else self.sp[n - NUMBER];")
    r.goal(at, "register selection", facts + [f"n == {top}"], "n == 1")
    read = facts + [f"n != {top}"]
    index = f"sp + (n - {bias})"
    r.goal(at, "index subtraction", read, f"{bias} <= n")
    r.goal(at, "past cached slot", read, f"sp < {index}")
    r.goal(at, "one-based operand", read, f"{index} + 1 == sp + n")
    r.slot(at, "duplicate operand", read, index, sentinel=False)
    r.take("self.")
    at = r.take("push_unsafe(value); }")
    with r.call(at, "StackView.push_unsafe", "One free slot permits a push preserving the initialized suffix."):
        for need in VIEW_NEED["push_unsafe"]:
            r.goal(at, "push precondition", facts, need)
        r.push_write(at, facts, spill)
        r.push_move(at, facts, spill, push)

    facts = r.method("swap_n_unsafe", "(self: *StackView, n: u8) void") + OPERAND
    at = r.take("const tmp = self.sp[n];")
    r.goal(at, "past cached slot", facts, "sp < sp + n")
    r.slot(at, "read swap operand", facts, "sp + n", sentinel=False)
    at = r.take("spill(Word, &self.sp[n], self.tos);")
    with r.call(at, "spill", "Replace the initialized word at depth n, strictly below the top and before the sentinel."):
        r.goal(at, "past cached slot", facts, "sp < sp + n")
        r.write(at, "write swap operand", facts, "sp + n", sentinel=False)
    r.take("self.tos = tmp; }")

    facts = r.method("size", "(self: *const StackView, frame: *const FrameType) usize")
    at = r.take("const cap_bytes = @as(usize, FrameType.Stack.stack_capacity) * @sizeOf(Word);")
    r.goal(at, "capacity bytes", facts, f"32 * cap <= {USIZE}")
    at = r.take("const base = @intFromPtr(frame.stack.buf_ptr) + cap_bytes;")
    r.goal(at, "sentinel address", facts, f"{END} <= {USIZE}")
    at = r.take("return (base - @intFromPtr(self.sp)) / @sizeOf(Word); } };")
    r.goal(at, "byte subtraction", facts, f"{ADDRESS} <= {END}")
    r.goal(at, "height", facts, f"(({END}) - ({ADDRESS})) // 32 == cap - sp")


def adapter(r):
    r.take("""pub fn wrap(comptime FrameType: type, comptime step: anytype) FrameType.OpcodeHandler {
              return &struct {""")
    r.begin("wrap.handler", f"""(frame: *FrameType, cursor: [*]const FrameType.Dispatch.Item,
              sp: [*]FrameType.WordType, gas: FrameType.GasType, {LIMBS},)
              callconv(handler_cc) ExitCode""", "")
    at, (slot,) = r.parse("spill(FrameType.WordType, &sp[NUMBER], fromLimbs(FrameType.WordType, t0, t1, t2, t3));")
    with r.call(at, "spill", "Initialize the frame from sp through the sentinel before step runs."):
        r.materialize(at, "spill before step", slot)
    r.take("""frame.stack.stack_ptr = sp; frame.gas_remaining = gas;
              const next = @call(.always_inline, step, .{ frame, cursor }) catch |err| {
                  return exitFromError(FrameType.Error, err);
              };
              const next_sp = frame.stack.stack_ptr;""")
    # The successful step supplies a fresh valid pointer and continuation.
    post = BUFFER + ["next_sp <= cap"]
    r.reload("next_sp", "reload after step", post)
    r.take("return @call(tail_mod,")
    at, (item,) = r.parse("next[NUMBER].opcode_handler,")
    r.goal(at, "continuation", ["items > 0"], f"{item} < items")
    line = r.take(".{ frame, next, next_sp, frame.gas_remaining,")
    r.limbs(line, "tos", post)
    r.take("}, ); } }.handler; }")


def native(r):
    r.begin("Native.inlineOperand", "(comptime limbs: u8, cursor: [*]const Item) Word")
    r.take("""comptime if (limbs < 1 or limbs > tos_limb_count) {
                  @compileError("a fused operand occupies 1 to 4 inline limbs");
              };
              var parts: [tos_limb_count]u64 = @splat(0);""")
    at, (start, bias) = r.parse("inline for (NUMBER..limbs) |index| parts[index] = cursor[NUMBER + index].push_inline.value;")
    valid = ["limbs >= 1", f"limbs <= {r.width}", "limbs < items"]
    r.goal(at, "iteration lower bound", valid, f"{start} <= limbs")
    iteration = valid + [f"i >= {start}", "i < limbs"]
    r.goal(at, "parts write", iteration, f"i < {r.width}")
    r.goal(at, "operand read", iteration, f"{bias} + i < items")
    r.goal(at, "past opcode", iteration, f"{bias} + i > 0")
    r.goal(at, "inside inline operands", iteration, f"{bias} + i <= limbs")
    r.take("return")
    at = r.take("fromLimbs(Word,")
    with r.call(at, "fromLimbs", "Read four in-bounds parts after copying every supplied limb into the zeroed array."):
        r.limbs(at, "parts", valid)
        supplied = valid + ["i < limbs"]
        r.goal(at, "all supplied limbs copied", supplied, f"{start} <= i")
        r.goal(at, "supplied limb position", supplied, f"{bias} + i == 1 + i")
    r.take("); }")

    r.begin("Native.flush", "(frame: *FrameType, s: StackView, gas: Gas) void")
    line, (flush_index,) = r.parse("spill(Word, &s.sp[NUMBER], s.tos);")
    with r.call(line, "spill", "Fill the current slot before publishing the stack pointer in the frame."):
        r.materialize(line, "flush", flush_index)
    at = r.take("frame.stack.stack_ptr = s.sp; frame.gas_remaining = gas; }")
    r.goal(at, "flush retained slot", FRAME, f"sp + {flush_index} == sp")

    prefix = "(frame: *FrameType, comptime opcode: UnifiedOpcode,"
    for name in ("before", "next", "jump"):
        pointer = "target" if name == "jump" else "cursor"
        result = "void" if name == "before" else "ExitCode"
        r.begin("Native." + name, prefix + f"{pointer}: [*]const Item, s: StackView, gas: Gas,) {result}")
        if name == "before":
            r.take("if (comptime !traced) return;")
        elif name == "next":
            r.take("""const op_data = dispatch_opcode_data.getOpData(opcode, FrameType.Dispatch, Item, cursor);
                      const target = op_data.next_cursor.cursor; if (comptime traced) {""")
        else:
            at, (item,) = r.parse("const handler = target[NUMBER].opcode_handler;")
            r.goal(at, "jump target", ["items > 0"], f"{item} < items")
            r.take("if (comptime traced) {")
        r.flush(flush_index, "traced flush")
        if name == "before":
            r.take("frame.beforeInstruction(opcode, cursor); }")
            continue
        handler = "handler" if name == "jump" else "op_data.next_handler"
        r.take(f"frame.afterInstruction(opcode, {handler}, target); }} const tos = toLimbs(Word, s.tos);")
        r.take(f"return @call(tail_mod, {handler},")
        line = r.take(".{ frame, target, s.sp, gas,")
        r.slot(line, "tail call", FRAME, "sp")
        r.limbs(line, "tos", FRAME)
        r.take("}," if name == "next" else "}")
        r.take("); }")

    r.take("pub inline fn outlined(comptime handler: FrameType.OpcodeHandler) FrameType.OpcodeHandler")
    r.group("{")
    r.begin("Native.exit", prefix + "s: StackView, gas: Gas, code: ExitCode,) ExitCode")
    r.take('invariant.assert(@intFromPtr(s.sp) >= @intFromPtr(frame.stack.buf_ptr), "handler_abi.exit: sp < buf");')
    r.flush(flush_index, "exit flush")
    r.take("frame.afterComplete(opcode); return code; }")
    r.take("}; }")


def enter(r):
    r.begin("enter", "(comptime FrameType: type, frame: *FrameType, cursor: [*]const FrameType.Dispatch.Item) ExitCode", "pub")
    r.take("const sp = frame.stack.stack_ptr; const buf = @intFromPtr(frame.stack.buf_ptr);")
    at = r.take("const base = buf + @as(usize, FrameType.Stack.stack_capacity) * @sizeOf(FrameType.WordType);")
    r.goal(at, "sentinel address", FRAME, f"{END} <= {USIZE}")
    r.take("""invariant.assert(@intFromPtr(sp) >= buf, "handler_abi.enter: stack_ptr below buffer");
              invariant.assert(@intFromPtr(sp) <= base, "handler_abi.enter: stack_ptr above stack base");""")
    r.reload("sp", "entry reload", FRAME)
    r.take("return @call(.never_inline,")
    at, (item,) = r.parse("cursor[NUMBER].opcode_handler,")
    r.goal(at, "entry handler", ["items > 0"], f"{item} < items")
    line = r.take(".{ frame, cursor, sp, frame.gas_remaining,")
    r.limbs(line, "tos", FRAME)
    r.take("}, ); }")


def declarations(raw):
    r = View(raw)
    r.take("""const std = @import("std"); const builtin = @import("builtin");
              const invariant = @import("../internal/invariant.zig");
              const CallingConvention = std.builtin.CallingConvention;
              pub const has_preserve_none: bool = blk:""")
    r.group("{")
    r.take("; pub const handler_cc: CallingConvention = if (!has_preserve_none) .c else switch (builtin.cpu.arch)")
    r.group("{")
    r.take("; pub const tail_mod: std.builtin.CallModifier =")
    while r.peek() != ";":
        if r.peek() == "(":
            r.group("(")
        else:
            token, line = r.pop()
            require(token not in ("{", "}", "fn"), f"handler_abi.zig:{line}: unexpected token")
    r.take("; pub const ExitCode = enum(u8)")
    r.group("{")
    r.take("; pub inline fn exitFromError(comptime Error: type, err: Error) ExitCode")
    r.group("{")
    r.take("pub fn errorFromExit(comptime Error: type, code: ExitCode) Error")
    r.group("{")
    registers(r)
    adapter(r)
    r.take("pub fn hooksEnabled(comptime FrameType: type) bool")
    r.group("{")
    r.take("""pub fn Native(comptime FrameType: type) type { return struct {
              const Item = FrameType.Dispatch.Item; const Word = FrameType.WordType;
              const Gas = FrameType.GasType; const UnifiedOpcode = FrameType.Dispatch.UnifiedOpcode;
              const dispatch_opcode_data = @import("dispatch_opcode_data.zig");
              pub const traced = hooksEnabled(FrameType);""")
    stack(r)
    native(r)
    enter(r)
    while r.peek():
        r.take("test")
        if r.peek().startswith('"'):
            r.pop()
        r.group("{")
    return r


def analyze(raw: bytes, emit) -> dict:
    try:
        r = declarations(raw)
    except Unsupported as error:
        # The shared Zig token reader names its original input module.
        raise Unsupported(str(error).replace("memory.zig:", "handler_abi.zig:")) from None
    for claim in r.claims:
        emit(*claim)
    return {
        "methods": list(r.lines),
        "declaration_lines": r.lines,
        "caller_contracts": r.contracts,
        "requirements": {name: list(facts) for name, facts in VIEW_NEED.items()},
        "external_preconditions": [
            "64-bit usize, u256 words, u12 capacity cap. An exclusive aligned buffer contains cap + 1 "
            "words including an initialized sentinel. The live pointer is at index sp <= cap.",
            "The register top is defined and represents the top when nonempty. Words strictly after sp "
            "through cap are initialized. Entry and successful step also supply initialized sp[0].",
            "Dispatch establishes each method's requirements. Input values, frame and cursor are live. "
            "Each cursor or target has items valid entries with the required tags, including each inline limb.",
            "A successful step returns a valid stack and continuation. Hooks and binary callbacks preserve "
            "the live state. Spill receives an aligned writable word.",
        ],
        "limits": [
            "Conditional stack, register and schedule index bounds. No verification of the block validator, "
            "hook or dispatch implementations, value semantics, allocation lifetimes or native code.",
            "The reader trusts Zig semantics and models the two exact AArch64 stp instructions as "
            "16-byte stores. Calling conventions, error translation and outlined are outside the proof.",
        ],
    }
