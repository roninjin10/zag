"""Region obligations at Guillotine's production memory opcode call sites.

The accepted handlers consume complete sequences of Zig statements. Helper
calls use the Memory and Stack region contracts. The register ABI is a
separate boundary with explicit spill, reload and sentinel obligations.
"""
import re

from .capture import require
from .stack_regions import FRAME, NEED
from .view_regions import VIEW_NEED
from .word_regions import LIMIT, NEGATE, Reader, U32, USIZE, VIEW, WORD, tokens

MEMORY = VIEW + LIMIT + ["total <= limit", f"memory + capacity <= {USIZE}"]
NATIVE = """(self: *FrameType, cursor: [*]const Dispatch.Item, sp: [*]WordType,
             gas: FrameType.GasType, t0: u64, t1: u64, t2: u64, t3: u64,)
             callconv(handler_abi.handler_cc) handler_abi.ExitCode"""
ARGS = ".{ self, cursor, sp, gas, t0, t1, t2, t3 }"
INIT = "var s = N.StackView.init(sp, t0, t1, t2, t3);"
INPUTS = {"MLOAD": 1, "MSTORE": 2, "MSTORE8": 2, "MCOPY": 3, "MSIZE": 0}


class Handlers(Reader):
    def __init__(self, raw):
        super().__init__(list(tokens(raw.decode("utf-8"))))
        self.methods, self.claims = [], []
        self.lines = {}
        self.contracts = []

    def parse(self, pattern):
        require(self.peek(), "handlers_memory.zig: incomplete handler")
        return self.source[self.pos][1], self.read(pattern)

    def method(self, name, signature, opcode=None):
        self.lines[name] = self.source[self.pos][1]
        self.methods.append(name)
        self.opcode = opcode
        return self.take(signature + " {")

    def goal(self, line, kind, facts, goal):
        self.claims.append((self.methods[-1], line, kind, list(facts), goal))

    def native(self, name, opcode):
        prefix = "pub " if name == opcode.lower() else ""
        self.method(name, prefix + "fn " + name + NATIVE, opcode)

    def general(self, opcode):
        name = opcode.lower() + "_general"
        prefix = "" if opcode == "MCOPY" else "pub "
        comma = "," if opcode == "MSTORE8" else ""
        self.method(name, f"{prefix}fn {name}(self: *FrameType, cursor: [*]const Dispatch.Item{comma})"
                          " Error![*]const FrameType.Dispatch.Item", opcode)
        self.take(f"self.beforeInstruction(.{opcode}, cursor); self.validateOpcodeHandler(.{opcode}, cursor);")

    def entry(self):
        # The verified stack grows down toward lower addresses. The dispatch
        # schedule checks logical height, not an address in the spill buffer.
        height = "height < cap" if self.opcode == "MSIZE" else f"height >= {INPUTS[self.opcode]}"
        return FRAME + ["height == cap - sp", height]

    def contract(self, start, line, target, requirement):
        checks = self.claims[start:]
        require(checks and all(m == self.methods[-1] and at == line for m, at, *_ in checks),
                "missing or misattributed handler call obligations")
        self.contracts.append(dict(caller=self.methods[-1], callee=target, line=line,
                                   same_line=True, checks=[c[2] for c in checks], requirement=requirement))

    def stack(self, line, method, consumed=0, native=True, count=None):
        start = len(self.claims)
        facts = self.entry()
        # Preserve the frame of the actual stack argument, including the
        # sentinel, after all earlier pops on this continuation.
        self.goal(line, "advanced position", facts, f"sp + {consumed} <= cap")
        self.goal(line, "advanced address", facts, f"base + 32 * (sp + {consumed} + 1) <= {USIZE+1}")
        require((method == "drop_unsafe") == (count is not None), "missing or unexpected drop count")
        for need in (VIEW_NEED if native else NEED)[method]:
            if count is not None:
                need = re.sub(r"\bcount\b", count, need)
            self.goal(line, "stack " + method, facts, re.sub(r"\bsp\b", f"(sp + {consumed})", need))
        if native and method in ("pop_unsafe", "push_unsafe"):
            # Pop reloads the next slot, possibly the sentinel. Push first
            # spills the old top at the current slot, even on an empty stack.
            slot = consumed + int(method == "pop_unsafe")
            kind = "reload" if method == "pop_unsafe" else "spill"
            self.goal(line, kind + " through sentinel", facts, f"sp + {slot} <= cap")
            self.goal(line, kind + " address", facts, f"base + 32 * (sp + {slot} + 1) <= {USIZE+1}")

        callee = ("StackView." if native else "Stack.") + method
        self.contract(start, line, callee,
                      f"After consuming {consumed} words, the stack position, sentinel and operand bounds satisfy {callee}.")

    def finish(self, gas=None):
        op = self.opcode
        if gas is None:
            at = self.take(f"return dispatch_next.nextInstruction(FrameType, self, cursor, .{op});")
        else:
            at = self.take(f"return N.next(self, .{op}, cursor, s, {gas});")
        delta = {"MSIZE": -1, "MLOAD": 0, "MSTORE": 2, "MSTORE8": 2, "MCOPY": 3}[op]
        post = "sp - 1" if delta == -1 else f"sp + {delta}"
        output = "height + 1" if delta == -1 else f"height - {delta}"
        self.goal(at, "outgoing stack pointer", self.entry(), f"{post} <= cap")
        self.goal(at, "outgoing height", self.entry(), f"cap - ({post}) == {output}")

    def fallback(self, handler):
        at = self.take(f"return @call(handler_abi.tail_mod, {handler}, {ARGS}); }}")
        self.goal(at, "tail call keeps operands", self.entry(), f"sp + {INPUTS[self.opcode]} <= cap")

    def span(self, line, kind, facts, end):
        self.goal(line, kind + " extent", facts, f"{end} <= total")
        self.goal(line, kind + " address", facts, f"memory + {end} <= {USIZE}")


def vector_entry(width, src, dest):
    # One definition for the body, immediate caller, and concrete offsets
    # supplied by the native handler after its successful guards.
    return {"positive": f"{width} > 0", "lower": f"{width} <= count",
            "upper": f"count <= 2 * {width}", "read end": f"{src} + count <= {USIZE}",
            "write end": f"{dest} + count <= {USIZE}"}


def copies(r):
    r.method("copyEnds", """inline fn copyEnds(comptime width: comptime_int, dest: [*]u8,
              src: [*]const u8, count: usize) void""")
    r.take("const Chunk = @Vector(width, u8);")
    at = r.take("const tail = count - width;")
    frame = list(vector_entry("width", "src", "dest").values())
    r.goal(at, "tail subtraction", frame, "width <= count")
    facts = frame + ["tail == count - width"]
    r.goal(at, "windows cover middle", facts, "tail <= width")
    r.goal(at, "windows end at count", facts, "tail + width == count")
    # Exact statement order keeps both loads before either potentially
    # overlapping store. Each fixed-size vector must span a full width.
    for pointer, effect in (("src", "read"), ("dest", "write")):
        for window, start in (("head", "0"), ("tail", "tail")):
            address = pointer + ("[tail..]" if window == "tail" else "") + "[NUMBER..width].*"
            pattern = (f"const {window}_value: Chunk = {address};" if pointer == "src"
                       else f"{address} = {window}_value;")
            line, (lower,) = r.parse(pattern)
            r.goal(line, f"{effect} {window} vector size", facts, f"{lower} + width == width")
            r.goal(line, f"{effect} {window} extent", facts, f"{start} + width <= count")
            r.goal(line, f"{effect} {window} address", facts, f"{pointer} + {start} + width <= {USIZE}")
    r.take("}")

    r.method("copySmall", "pub inline fn copySmall(dest: [*]u8, src: [*]const u8, count: usize) void")
    _, (reject,) = r.parse("if (count ORDER small_copy_max) return;")
    r.windows = []
    guards = [f"count {NEGATE[reject]} {r.small}"]
    bounds = [f"src + count <= {USIZE}", f"dest + count <= {USIZE}"]
    while True:
        line = r.take("if (count")
        if r.peek() == "==":
            break
        rel, threshold, width = r.read("ORDER NUMBER) return copyEnds(NUMBER, dest, src, count);")
        require(int(width) in (2, 4, 8, 16, 32), "handlers_memory.zig: unknown vector width")
        branch = guards + [f"count {rel} {threshold}"]
        r.windows.append((width, branch))
        start = len(r.claims)
        for kind, need in vector_entry(width, "src", "dest").items():
            r.goal(line, "copyEnds " + kind, bounds + branch, need)
        r.contract(start, line, "copyEnds",
                   f"Both buffers span count bytes and {width} ≤ count ≤ 2 × {width} for the vector pair.")
        guards.append(f"count {NEGATE[rel]} {threshold}")
    path = bounds + guards
    single, dst, src = r.read("== NUMBER) dest[NUMBER] = src[NUMBER];")
    for kind, index in (("read", src), ("write", dst)):
        r.goal(line, kind + " byte", path + [f"count == {single}"], f"{index} < count")
    r.goal(line, "zero count fallthrough", path + [f"count != {single}"], "count == 0")
    r.take("}")


def immediate(r, op):
    name = op.lower()
    byte = op == "MSTORE8"
    region, width = ("byte", 1) if byte else ("word", WORD)
    r.native(name, op)
    r.take(INIT)
    test = r.take(f"if (self.memory.{region}_in_bounds(s.peek_unsafe())) {{ @branchHint(.likely);")
    r.stack(test, "peek_unsafe")
    pointer = r.take(f"const {region} = self.memory.{region}_ptr_unchecked(s.peek_unsafe());")
    r.stack(pointer, "peek_unsafe")
    # These are the accepted-offset postconditions of word_regions.pointers.
    valid = MEMORY + [f"offset + {width} <= total - checkpoint"]
    r.goal(pointer, "accepted offset cast", valid, f"offset <= {USIZE}")
    r.take(f"N.before(self, .{op}, cursor, s, gas);")
    if op == "MLOAD":
        line = r.take("s.set_top_unsafe(@truncate(memory_mod.loadWordBigEndian(word)));")
        r.stack(line, "set_top_unsafe")
    else:
        r.stack(r.take("_ = s.pop_unsafe();"), "pop_unsafe")
        line = r.take("byte.* = @truncate(s.pop_unsafe());" if byte
                      else "memory_mod.storeWordBigEndian(word, s.pop_unsafe());")
        r.stack(line, "pop_unsafe", 1)
    r.span(line, "read" if op == "MLOAD" else "write", valid, f"checkpoint + offset + {width}")
    r.finish("gas")
    r.take("}")
    r.fallback("N.outlined(mstore8_general_handler)" if byte else f"N.outlined(&{name}_grow)")


def growth(r, op):
    name = op.lower()
    r.native(name + "_grow", op)
    r.take("if (comptime !N.traced) grown: {" + INIT)
    r.stack(r.take("const offset = s.peek_unsafe();"), "peek_unsafe")
    r.take("if (!verified_ops.checkMemoryBoundsFast(offset, word_size, MEMORY_LIMIT)) break :grown;")
    line = r.take("const end: usize = @as(usize, @truncate(offset)) + word_size;")
    # Discharged by bounds_regions on the same snapshot. Success implies size <= limit and offset <= limit - size.
    guard = LIMIT + [f"{r.word} <= limit", f"offset <= limit - {r.word}"]
    r.goal(line, "lossless truncate", guard, f"offset <= {USIZE}")
    r.goal(line, "growth end", guard, f"offset + {r.word} <= limit")
    r.goal(line, "growth word covered", guard, f"offset + {WORD} <= offset + {r.word}")
    r.take("""
        const cost = self.memory.get_expansion_cost(end);
        const gas_after = if (comptime FrameType.gas_checks_disabled) gas else
            verified_ops.chargeGasChecked(FrameType.GasType, gas, cost) orelse break :grown;
    """)
    if op == "MLOAD":
        r.take("if (!self.memory.growWithinCapacityZeroed(end)) {")
        requested = f"offset + {r.word}"
    else:
        r.take("""const offset_usize: usize = @truncate(offset);
                  if (!self.memory.growWithinCapacityForWordWrite(offset_usize)) {""")
        requested = f"offset + {WORD}"
    r.take("""
        self.memory.ensure_capacity(self.getEvm().getCallArenaAllocator(), end) catch break :grown;
        if (!self.memory.word_in_bounds(offset)) break :grown;
    }""")
    if op == "MLOAD":
        at = r.take("s.set_top_unsafe(@truncate(memory_mod.loadWordBigEndian(self.memory.word_ptr_unchecked(offset))));")
        r.stack(at, "set_top_unsafe")
    else:
        r.stack(r.take("_ = s.pop_unsafe();"), "pop_unsafe")
        at = r.take("memory_mod.storeWordBigEndian(self.memory.word_ptr_unchecked(offset), s.pop_unsafe());")
        r.stack(at, "pop_unsafe", 1)
    # Fresh view after growth. Fast growth only succeeds at checkpoint zero.
    r.span(at, "fast growth", MEMORY + ["checkpoint == 0", f"{requested} <= total"],
           f"checkpoint + offset + {WORD}")
    r.span(at, "rechecked growth", MEMORY + [f"offset + {WORD} <= total - checkpoint"],
           f"checkpoint + offset + {WORD}")
    r.finish("gas_after")
    r.take("}")
    r.fallback(name + "_general_handler")


def helpers(r):
    r.take("""
        const MEMORY_LIMIT: u64 = @min(FrameType.Memory.MEMORY_LIMIT, std.math.maxInt(u32));
        inline fn chargeGas(self: *FrameType, cost: u64) bool { return self.chargeDynamicGas(cost); }
    """)
    r.method("checkMemoryBounds", "inline fn checkMemoryBounds(offset: usize, size: usize) bool")
    r.take("const end = @addWithOverflow(offset, size); if (end[1] != 0) return false;")
    line, (r.bounds,) = r.parse("return end[0] ORDER MEMORY_LIMIT; }")
    ok = LIMIT + [f"offset + size <= {USIZE}", f"offset + size {r.bounds} limit"]
    r.goal(line, "successful range", ok, f"offset + size <= {U32}")
    r.method("checkMemoryLimit", "inline fn checkMemoryLimit(value: anytype) bool")
    line, (r.limit,) = r.parse("return value ORDER MEMORY_LIMIT; }")
    r.goal(line, "successful scalar", LIMIT + [f"value {r.limit} limit"], f"value <= {U32}")


def general_word(r, op):
    r.general(op)
    loading = op == "MLOAD"
    byte = op == "MSTORE8"
    width = 1 if byte else WORD
    stack_method = "peek_unsafe" if loading else "pop_unsafe"
    r.stack(r.take(f"const offset = self.stack.{stack_method}();"), stack_method, native=False)
    if not loading:
        r.stack(r.take("const value = self.stack.pop_unsafe();"), "pop_unsafe", 1, native=False)
    _, (reject,) = r.parse("if (offset ORDER std.math.maxInt(usize)) {")
    bounds = f"self.afterComplete(.{op}); return Error.OutOfBounds; }}"
    r.take(bounds)
    at = r.take("const offset_usize = @as(usize, @intCast(offset));")
    valid = [f"offset {NEGATE[reject]} {USIZE}"]
    r.goal(at, "offset usize cast", valid, f"offset <= {USIZE}")
    checked, = r.read("if (!checkMemoryBounds(offset_usize, NUMBER)) {")
    r.take(bounds)
    valid += LIMIT + [f"offset + {checked} <= {USIZE}", f"offset + {checked} {r.bounds} limit"]
    line, (delta,) = r.parse("const end_offset = offset_usize + NUMBER;")
    r.goal(line, "end addition", valid, f"offset + {delta} <= {USIZE}")
    at = r.take("const memory_expansion_cost = self.memory.get_expansion_cost(@as(u32, @intCast(end_offset)));")
    r.goal(at, "end u32 cast", valid, f"offset + {delta} <= {U32}")
    r.take(f"""if (!chargeGas(self, memory_expansion_cost)) {{
                    @branchHint(.unlikely); self.afterComplete(.{op}); return Error.OutOfGas;
               }}""")
    if not loading:
        r.take("const byte_value = @as(u8, @truncate(value));" if byte
               else "const value_u256 = @as(u256, value);")
    r.take("const call_alloc = self.getEvm().getCallArenaAllocator();")
    at = r.take("const offset_u32: u32 = @intCast(offset_usize);")
    r.goal(at, "offset u32 cast", valid, f"offset <= {U32}")
    call = {"MLOAD": "const value_u256 = self.memory.get_u256_evm(call_alloc, offset_u32)",
            "MSTORE": "self.memory.set_u256_evm(call_alloc, offset_u32, value_u256)",
            "MSTORE8": "self.memory.set_byte_evm(call_alloc, offset_u32, byte_value)"}[op]
    at = r.take(call)
    r.goal(at, "access within checked limit", valid, f"offset + {width} <= limit")
    r.goal(at, "access covered by expansion request", valid, f"offset + {width} <= offset + {delta}")
    r.goal(at, "absolute end representable", valid + VIEW, f"checkpoint + offset + {width} <= {USIZE}")
    r.take("catch |err| switch (err) {")
    for err in ("OutOfBounds", "MemoryOverflow"):
        r.take(f"memory_mod.MemoryError.{err} => {{ {bounds},")
    r.take(f"else => {{ self.afterComplete(.{op}); return Error.AllocationError; }}, }};")
    if loading:
        r.take("const value = @as(WordType, @truncate(value_u256));")
        r.stack(r.take("self.stack.set_top_unsafe(value);"), "set_top_unsafe", native=False)
    r.finish()
    r.take("}")


def msize(r):
    r.native("msize", "MSIZE")
    r.take(INIT + "N.before(self, .MSIZE, cursor, s, gas);")
    at = r.take("s.push_unsafe(@as(WordType, @intCast(self.memory.size())));")
    r.goal(at, "memory size fits word", MEMORY, f"total - checkpoint <= {USIZE}")
    r.stack(at, "push_unsafe")
    r.finish("gas")
    r.take("}")


def copy_operands(r):
    r.take(INIT)
    r.stack(r.take("const dest_word = s.peek_unsafe();"), "peek_unsafe")
    for name in ("src", "size"):
        at, (slot,) = r.parse(f"const {name}_word = s.sp[NUMBER];")
        r.goal(at, "read materialized operand", r.entry(), f"{slot} > 0")
        r.goal(at, "read below sentinel", r.entry(), f"sp + {slot} < cap")
        r.goal(at, "operand address", r.entry(), f"base + 32 * (sp + {slot} + 1) <= {USIZE+1}")


def consume_copy(r):
    r.take("N.before(self, .MCOPY, cursor, s, gas);")
    for i in range(3):
        r.stack(r.take("_ = s.pop_unsafe();"), "pop_unsafe", i)


def flat_windows(r, at, path, start):
    # Compose with the actual selector guards, including the failed
    # earlier branches. The handler knows offsets, not absolute pointers.
    for width, guards in r.windows:
        facts = path + guards
        kind = f"vector {width} "
        entry = vector_entry(width, "memory + checkpoint + src", "memory + checkpoint + dest")
        for label, need in entry.items():
            r.goal(at, kind + label, facts, need)
        for operand in ("src", "dest"):
            for label, index in (("head", "0"), ("tail", f"(count - {width})")):
                end = f"checkpoint + {operand} + {index} + {width}"
                r.span(at, f"{kind}{operand} {label}", facts, end)
    r.contract(start, at, "copySmall",
               "Both flat ranges fit. Each selected copyEnds width has valid head and tail windows at these offsets.")


def native_copy(r, small):
    name, label = ("mcopy", "small") if small else ("mcopy_large", "large")
    r.native(name, "MCOPY")
    if small:
        copy_operands(r)
        r.take("if (size_word == 0) {")
        consume_copy(r)
        r.finish("gas")
        r.take("}")
    r.take(f"if (comptime FrameType.Memory.is_flat) {label}: {{")
    if not small:
        copy_operands(r)
    r.take("const mem_len = self.memory.flat.len;")
    path = MEMORY + ["count != 0", "mem_len == total - checkpoint"]
    if small:
        bound, = r.read("if (size_word ORDER small_copy_max or")
        path.append(f"count {NEGATE[bound]} {r.small}")
    else:
        r.take("if (size_word == 0 or")
    reject, = r.read(f"size_word ORDER mem_len) break :{label};")
    path.append(f"count {NEGATE[reject]} mem_len")
    cast = r.take("const count: usize = @intCast(size_word);")
    r.goal(cast, "count cast", path, f"count <= {USIZE}")
    at = r.take("const max_off = mem_len - count;")
    r.goal(at, "room subtraction", path, "count <= mem_len")
    d, s = r.read(f"if (dest_word ORDER max_off or src_word ORDER max_off) break :{label};")
    path.extend([f"dest {NEGATE[d]} mem_len - count", f"src {NEGATE[s]} mem_len - count"])
    if not small:
        for operand in ("dest", "src"):
            at = r.take(f"const {operand}: usize = @intCast({operand}_word);")
            r.goal(at, "offset cast", path, f"{operand} <= {USIZE}")
    at, (bias, shift) = r.parse(
        "const copy_gas: u64 = ((@as(u64, count) + NUMBER) >> NUMBER) * GasConstants.CopyGas;")
    require(int(shift) < 64, "handlers_memory.zig: copy shift exceeds u64")
    r.goal(at, "word count addition", path, f"count + {bias} <= {USIZE}")
    r.goal(at, "copy gas product", path, f"((count + {bias}) // {1 << int(shift)}) * 3 <= {USIZE}")
    r.take(f"""const gas_after = if (comptime FrameType.gas_checks_disabled) gas else
               verified_ops.chargeGasChecked(FrameType.GasType, gas, copy_gas) orelse break :{label};""")
    consume_copy(r)
    r.take("const bytes = self.memory.flat.data;")
    start = len(r.claims)
    if small:
        at = r.take("""copySmall(bytes + @as(usize, @intCast(dest_word)),
                                 bytes + @as(usize, @intCast(src_word)), count);""")
        r.goal(at, "copySmall count", path, f"count <= {r.small}")
        for operand in ("dest", "src"):
            r.goal(at, "offset cast", path, f"{operand} <= {USIZE}")
    else:
        at = r.take("@memmove(bytes[dest..][0..count], bytes[src..][0..count]);")
    for operand, kind in (("src", "read"), ("dest", "write")):
        r.goal(at, kind + " flat range", path, f"{operand} + count <= mem_len")
        r.span(at, kind, path, f"checkpoint + {operand} + count")
    if small:
        flat_windows(r, at, path, start)
    r.finish("gas_after")
    r.take("}")
    r.fallback("N.outlined(&mcopy_large)" if small else "mcopy_general_handler")


def general_copy(r):
    r.general("MCOPY")
    for i, name in enumerate(("dest_offset", "src_offset", "size")):
        line = r.take(f"const {name} = self.stack.pop_unsafe();")
        r.stack(line, "pop_unsafe", i, native=False)
    r.take("if (size == 0) {")
    r.finish()
    r.take("}")
    error = "{ self.afterComplete(.MCOPY); return Error.OutOfBounds; }"
    r.take("""if (!checkMemoryLimit(dest_offset) or !checkMemoryLimit(src_offset) or
                  !checkMemoryLimit(size))""" + error)
    valid = LIMIT + ["count != 0"] + [f"{x} {r.limit} limit" for x in ("dest", "src", "count")]
    for name, arg, var in (("dest", "dest_offset", "dest"), ("src", "src_offset", "src"),
                           ("len", "size", "count")):
        at = r.take(f"const {name}: u64 = @intCast({arg});")
        r.goal(at, "operand cast", valid, f"{var} <= {USIZE}")
    for operand in ("src", "dest"):
        at = r.take(f"const {operand}_end = {operand} + len;")
        r.goal(at, "end before limit check", valid, f"{operand} + count <= {USIZE}")
    r.take("if (!checkMemoryLimit(src_end) or !checkMemoryLimit(dest_end))" + error)
    valid.extend([f"{x} + count {r.limit} limit" for x in ("src", "dest")])
    at, (bias, shift) = r.parse("const words = (len + NUMBER) >> NUMBER;")
    require(int(shift) < 64, "handlers_memory.zig: copy shift exceeds u64")
    r.goal(at, "word count addition", valid, f"count + {bias} <= {USIZE}")
    r.take("const copy_gas_cost = words *| GasConstants.CopyGas;")
    line = r.take("const memory_end: u32 = @intCast(@max(src_end, dest_end));")
    # max(a,b) = a + (b - a) with Nat subtraction.
    end = "src + count + ((dest + count) - (src + count))"
    r.goal(line, "expansion u32 cast", valid, f"{end} <= {U32}")
    r.take("""
        const memory_expansion_cost = self.memory.get_expansion_cost(memory_end);
        if (!chargeGas(self, verified_ops.saturatingGasSum(copy_gas_cost, memory_expansion_cost))) {
            self.afterComplete(.MCOPY);
            return Error.OutOfGas;
        }
    """)
    ensure = r.take("""self.memory.ensure_capacity(self.getEvm().getCallArenaAllocator(), memory_end)
                       catch |err| { self.afterComplete(.MCOPY); return FrameType.memoryHalt(err); };""")
    for x in ("src", "dest"):
        r.goal(ensure, "expansion covers " + x, valid, f"{x} + count <= {end}")
    # Acquire the backing after growth. The explicit last check dominates
    # the slices. No hypothesis relates this pointer to the old allocation.
    r.take("""const base: usize = self.memory.checkpoint;
              const bytes = self.memory.get_buffer_ref().items;""")
    current = valid + MEMORY
    for x in ("src", "dest"):
        at = r.take(f"const {x}_start = base + @as(usize, @intCast({x}));")
        r.goal(at, "start after growth", current, f"checkpoint + {x} <= {USIZE}")
    r.take("const count: usize = @intCast(len);")
    line, (s, d) = r.parse("if (src_start + count ORDER bytes.len or dest_start + count ORDER bytes.len)")
    for x in ("src", "dest"):
        r.goal(line, "checked end after growth", current, f"checkpoint + {x} + count <= {USIZE}")
    r.take(error)
    current += [f"checkpoint + src + count {NEGATE[s]} total",
                f"checkpoint + dest + count {NEGATE[d]} total"]
    at = r.take("@memmove(bytes[dest_start..][0..count], bytes[src_start..][0..count]);")
    for x, kind in (("src", "read"), ("dest", "write")):
        r.span(at, kind + " after growth", current, f"checkpoint + {x} + count")
    r.finish()
    r.take("}")


def test_section(r):
    r.take("""
        const testing = std.testing;
        const primitives = @import("voltaire");
        const OpcodeEnum = @import("../opcodes/opcode.zig").Opcode;
        const TestEvm = @import("../evm.zig").Evm(.{ .enable_fusion = false });
        const TestProgram = struct
    """)
    r.group("{")
    r.take("; fn memoryCost(bytes: u64) u64")
    r.group("{")
    r.take("fn wordBytes(value: u256) [32]u8")
    r.group("{")
    while r.peek():
        if r.peek() == "fn":
            r.take("fn mcopyExtraGas(dest: u256, src: u256, len: u256) !u64")
        else:
            r.take("test")
            title, line = r.pop()
            require(title.startswith('"'), f"handlers_memory.zig:{line}: expected test title")
        r.group("{")


def copy_policy(raw):
    r = Handlers(raw)
    r.take("""
        const std = @import("std");
        const verified_ops = @import("../core/verified_ops.zig");
        const FrameConfig = @import("../frame/frame_config.zig").FrameConfig;
        const log = @import("../log.zig");
        const memory_mod = @import("../memory/memory.zig");
        const GasConstants = @import("voltaire").GasConstants;
        const Opcode = @import("../opcodes/opcode_data.zig").Opcode;
    """)
    r.small, = r.read("pub const small_copy_max = NUMBER;")
    copies(r)
    return r


def analyze(raw: bytes, emit) -> dict:
    r = copy_policy(raw)
    r.take("""
        pub fn Handlers(FrameType: type) type {
            return struct {
                pub const Error = FrameType.Error;
                pub const Dispatch = FrameType.Dispatch;
                pub const WordType = FrameType.WordType;
                const dispatch_next = @import("dispatch_next.zig");
                const handler_abi = @import("../preprocessor/handler_abi.zig");
                const N = handler_abi.Native(FrameType);
    """)
    r.word, = r.read("const word_size = NUMBER;")
    for name in ("mload", "mstore", "mstore8", "mcopy"):
        r.take(f"const {name}_general_handler = handler_abi.wrap(FrameType, {name}_general);")
    for op in ("MLOAD", "MSTORE", "MSTORE8"):
        immediate(r, op)
        if op != "MSTORE8":
            growth(r, op)
    helpers(r)
    for op in ("MLOAD", "MSTORE", "MSTORE8"):
        general_word(r, op)
    msize(r)
    native_copy(r, True)
    native_copy(r, False)
    general_copy(r)
    r.take("}; }")
    test_section(r)
    for claim in r.claims:
        emit(*claim)
    return {
        "methods": r.methods, "declaration_lines": r.lines, "caller_contracts": r.contracts,
        "forwarders": ["chargeGas"],
        "vector_trace": {"method": "copyEnds", "line": r.lines["copyEnds"], "theorem": "CopyEnds"},
        "uncovered": ["TestProgram", "memoryCost", "wordBytes", "mcopyExtraGas", "test blocks"],
        "external_preconditions": [
            "64-bit usize, u256 words and u12 stack capacity. Dispatch supplies MLOAD one item, "
            "MSTORE and MSTORE8 two, MCOPY three, MSIZE one free slot. Live stack with a sentinel.",
            "Memory and Stack satisfy their region contracts. StackView caches the top, spills "
            "on push and reloads on pop. Its logical top and materialized suffix agree at dispatch.",
            "The frame, cursor, opcode schedule and allocator are valid. Hooks preserve live "
            "operands and backing. Tail calls, dispatch and errors obey the handler ABI.",
            "Memory growth returns a synchronized initialized view or a valid failure state. "
            "The skipped word on fast store growth is writable and immediately overwritten.",
            "CopyGas is 3. Scalar gas helpers, ABI and instrumentation calls are memory safe.",
            "Copy buffers cover count bytes with initialized source and writable destination. "
            "Overlaps are allowed. Vector loads and stores support unaligned byte arrays.",
        ],
        "limits": [
            "Conditional spatial and stack bounds. External contracts include the imported implementations "
            "and block prevalidation. No proof of gas, opcode results, allocation lifetime or dispatch.",
            "chargeGas is an exact forwarding call. Test helpers, other handler files and native code "
            "are outside this reader.",
        ],
    }
