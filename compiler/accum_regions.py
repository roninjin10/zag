"""Block prefix induction for Guillotine's stack metadata and its bytecode callers."""
from .bytecode_regions import BYTECODE, OPS, definitions
from .capture import Unsupported, require
from .word_regions import Method, NEGATE, PAIRS, Reader, tokens

# Nat encodes signed v as BIAS + v. Keep the most negative i32 out of
# the invariant because the minimum getters negate before widening.
BIAS = 1 << 31
U32, U64 = 2**32 - 1, 2**64 - 1
PREFIX = [f"low <= {BIAS}", f"high >= {BIAS}", "low <= effect", "effect <= high",
          f"low + 255 * count >= {BIAS}", f"high <= {BIAS} + 255 * count"]
ROOM = f"255 * (count + 1) <= {BIAS - 1}"
DEPTH = ["n >= 1", "n <= 16"]
ARITY = ["inputs <= 255", "outputs <= 255"]
# Keep these abstract arities independent of the source increments. DUP
# and SWAP preserve the operands they inspect, so include them on both sides.
EFFECTS = {"Regular": (ARITY, "inputs", "outputs"), "Dup": (DEPTH, "n", "n + 1"),
           "Swap": (DEPTH, "n + 1", "n + 1"), "Push": ([], "0", "1")}


def accumulator(raw):
    r = Reader(list(tokens(raw.decode())))
    r.take('const std = @import("std"); pub const BlockStackResult = enum(u8)')
    r.group("{")
    r.take("""; pub const BlockAccumulator = struct {
              gas: u64 = 0, stack_effect: i32 = 0, min_stack: i32 = 0, max_stack: i32 = 0,""")
    functions = {}
    while r.peek() != "}":
        name, _, body = r.function()
        require(name not in functions, f"{OPS}: duplicate accumulator method {name}")
        functions[name] = body
    r.take("};")
    while r.peek():
        if r.peek() in PAIRS:
            r.group(r.peek())
        else:
            token, line = r.pop()
            require(token not in PAIRS.values() and not (token == "const" and r.peek() == "BlockAccumulator"),
                    f"{OPS}:{line}: unexpected top-level declaration or delimiter")
    return functions


def gas(f, cost):
    line = f.take(f"self.gas +|= {cost};")
    facts = [f"gas <= {U64}", f"cost <= {U64}"]
    for edge, result in ((f"gas + cost <= {U64}", "gas + cost"), (f"gas + cost > {U64}", U64)):
        path = facts + [edge, f"total == {result}"]
        f.prove(line, "saturating gas monotone", path, "gas <= total")
        f.prove(line, "saturating gas fits", path, f"total <= {U64}")


def choices(old, candidate, order):
    if order is None:
        return [(old, [])]
    return [(candidate, [f"{candidate} {order} {old}"]),
            (old, [f"{candidate} {NEGATE[order]} {old}"])]


def step(f, op):
    """Prove the two extrema separately, avoiding a product of branch cases."""
    regular, indexed = op == "Regular", op in ("Dup", "Swap")
    args = "inputs: u8, outputs: u8, " if regular else "n: u8, " if indexed else ""
    f.take(f"pub inline fn step{op}(self: *BlockAccumulator, {args}gas: u64) void {{")
    gas(f, "gas")
    domain, need, give = EFFECTS[op]
    pre = PREFIX + [ROOM] + domain
    floor_order = peak_order = None
    candidate = after = "effect"
    if regular:
        at = f.take("self.stack_effect -= @as(i32, inputs);")
        f.prove(at, "pop fits signed effect", pre, "inputs < effect")
        candidate = after = "(effect - inputs)"
    if indexed:
        at = f.take("const min_req = self.stack_effect - @as(i32, n)")
        f.prove(at, "depth fits signed effect", pre, "n < effect")
        candidate = "(effect - n)"
        if op == "Swap":
            extra, = f.read("- NUMBER")
            f.prove(at, "swap fits signed effect", pre, f"n + {extra} < effect")
            candidate = f"(effect - n - {extra})"
        f.take(";")
    if op != "Push":
        value = "min_req" if indexed else "self.stack_effect"
        at = f.take(f"if ({value}")
        floor_order, = f.read(f"ORDER self.min_stack) self.min_stack = {value};")
    if op != "Swap":
        change = f.take("self.stack_effect +=")
        if regular:
            f.take("@as(i32, outputs);")
            increment = "outputs"
        else:
            increment, = f.read("NUMBER;")
        after = f"({after} + {increment})"
        f.prove(change, "increase fits signed effect", pre, f"{after} <= {U32}")
        peak_at = f.take("if (self.stack_effect")
        peak_order, = f.read("ORDER self.max_stack) self.max_stack = self.stack_effect;")
    else:
        change = peak_at = at
    if op == "Push":
        at = change
    f.prove(change, "opcode effect", pre, f"{after} + {need} == effect + {give}")
    # 'taken' and 'given' are the two volumes before the instruction in
    # RegionTrace.StackPrefixes. A maximum bounds both arguments and is
    # bounded by every common upper bound. Move subtractions across <= so
    # these checks work even when a trace difference truncates to zero.
    trace = [f"effect + taken == {BIAS} + given"]
    f.prove(change, "trace balance", pre + trace,
            f"{after} + taken + {need} == {BIAS} + given + {give}")
    for low, guard in choices("low", candidate, floor_order):
        path = pre + guard + [f"floor == {low}"]
        f.prove(at, "minimum retained", path, "floor <= low")
        f.prove(at, "minimum sign", path, f"floor <= {BIAS}")
        f.prove(at, "minimum representable", path, f"floor + 255 * (count + 1) >= {BIAS}")
        f.prove(at, "minimum bounds effect", path, f"floor <= {after}")
        f.prove(at, "minimum covers operands", path, f"floor + {need} <= effect")
        f.prove(at, "trace demand", path + trace, f"floor + taken + {need} <= {BIAS} + given")
        ceiling = [f"low + bound >= {BIAS}", f"taken + {need} <= given + bound"]
        f.prove(at, "least demand", path + trace + ceiling, f"floor + bound >= {BIAS}")
        f.prove(at, "earlier inputs", path + [f"entry + floor >= {BIAS}"], f"entry + low >= {BIAS}")
    for high, guard in choices("high", after, peak_order):
        path = pre + guard + [f"peak == {high}"]
        f.prove(peak_at, "peak retained", path, "peak >= high")
        f.prove(peak_at, "peak sign", path, f"peak >= {BIAS}")
        f.prove(peak_at, "peak before instruction", path, "effect <= peak")
        f.prove(peak_at, "peak representable", path, f"peak <= {BIAS} + 255 * (count + 1)")
        f.prove(peak_at, "peak bounds effect", path, f"peak >= {after}")
        f.prove(peak_at, "trace growth", path + trace,
                f"{BIAS} + given + {give} <= peak + taken + {need}")
        ceiling = [f"high <= {BIAS} + bound", f"given + {give} <= taken + {need} + bound"]
        f.prove(peak_at, "least growth", path + trace + ceiling, f"peak <= {BIAS} + bound")
        f.prove(peak_at, "earlier capacity", path + [f"entry + peak <= cap + {BIAS}"],
                f"entry + high <= cap + {BIAS}")


def requirement(f, minimum, signed):
    member, field, scalar = ("Min", "min", "low") if minimum else ("Max", "max", "high")
    width, limit = ("i16", 32767) if signed else ("u16", 65535)
    name = f"required{member}Stack" + ("I16" if signed else "")
    f.take(f"pub inline fn {name}(self: BlockAccumulator) {width} {{")
    empty_at = f.take(f"if (self.{field}_stack")
    order, zero = f.read("ORDER 0) return NUMBER;")
    pre = ["1 <= low", f"low <= {BIAS}"] if minimum else [f"{BIAS} <= high", f"high <= {U32}"]
    amount = f"({BIAS} - low)" if minimum else f"(high - {BIAS})"
    empty = pre + [f"{scalar} {order} {BIAS}"]
    f.prove(empty_at, "empty requirement", empty, f"{zero} == {amount}")
    active = pre + [f"{scalar} {NEGATE[order]} {BIAS}"]
    variable, expr = ("needed", "-self.min_stack") if minimum else ("headroom", "self.max_stack")
    at = f.take(f"const {variable}: u32 = @intCast({expr});")
    f.prove(at, "signed magnitude", active, f"{amount} <= {BIAS - 1}")
    bound = "@as(u32, std.math.maxInt(i16))" if signed else "std.math.maxInt(u16)"
    at = f.take(f"return @intCast(@min({variable}, {bound}));")
    exact = active + [f"{amount} <= {limit}"]
    f.prove(at, "exact cast", exact, f"{amount} < {limit + 1}")
    saturated = active + [f"{amount} > {limit}", f"cap < {limit}"]
    if minimum:
        f.prove(at, "saturated minimum rejects", saturated + ["entry <= cap"], f"entry < {limit}")
    else:
        f.prove(at, "saturated peak rejects", saturated, f"entry + {limit} > cap")
    # The remaining two branches return the true, unclamped requirement.
    for check_at, edge, result in ((empty_at, empty, zero), (at, exact, amount)):
        accepted = f"entry >= {result}" if minimum else f"entry + {result} <= cap"
        raw = f"entry + low >= {BIAS}" if minimum else f"entry + high <= cap + {BIAS}"
        f.prove(check_at, "accepted raw requirement", edge + [accepted], raw)


def core(method):
    f = method("addGas")
    f.take("pub inline fn addGas(self: *BlockAccumulator, cost: u64) void {")
    gas(f, "cost")
    for op in ("Regular", "Dup", "Swap", "Push"):
        step(method("step" + op), op)
    for signed in (False, True):
        for minimum in (True, False):
            name = "required" + ("Min" if minimum else "Max") + "Stack" + ("I16" if signed else "")
            requirement(method(name), minimum, signed)
    f = method("clampedGasU32")
    f.take("pub inline fn clampedGasU32(self: BlockAccumulator) u32 {")
    at = f.take("return @intCast(@min(self.gas, @as(u64, std.math.maxInt(u32))));")
    f.prove(at, "gas exact cast", [f"gas <= {U32}"], f"gas < {U32 + 1}")
    f.prove(at, "gas saturated cast", [f"gas > {U32}"], f"{U32} < gas")


def operands(f, line, op):
    # Instantiate both postconditions proved by step at the same call.
    # The two entry bounds are propagated backwards from the final guard.
    domain, need, give = EFFECTS[op]
    op = op.lower()
    facts = domain + [f"floor + {need} <= effect", "effect <= peak", "floor <= updated",
                      "updated <= peak", f"updated + {need} == effect + {give}",
                      f"entry + floor >= {BIAS}", f"entry + peak <= cap + {BIAS}"]
    f.prove(line, op + " incoming nonnegative", facts, f"entry + effect >= {BIAS}")
    f.prove(line, op + " outgoing nonnegative", facts, f"entry + updated >= {BIAS}")
    heights = facts + [f"height == entry + effect - {BIAS}", f"next == entry + updated - {BIAS}"]
    f.prove(line, op + " incoming capacity", heights, "height <= cap")
    f.prove(line, op + " operands", heights, f"height >= {need}")
    f.prove(line, op + " output space", heights, f"height + {give} <= cap + {need}")
    f.prove(line, op + " outgoing height", heights, f"next + {need} == height + {give}")
    f.prove(line, op + " outgoing capacity", heights, "next <= cap")
    if op in ("push", "dup"):
        f.prove(line, op + " free slot", heights, "height < cap")
    if op in ("dup", "swap"):
        f.prove(line, op + " stack index", heights + ["sp + height == cap"],
                "sp + n <= cap" if op == "dup" else "sp + n < cap")


def iterator(method, contracts):
    def contract(callee, line, text, *checks):
        contracts.append(dict(caller=f.name, callee=callee, line=line, requirement=text, checks=list(checks)))

    f = method("blockInfoIn")
    f.take("""pub fn blockInfoIn(code: []const u8, start_pc: usize, initial_gas: u32) BlockInfo {
              invariant.assert(start_pc <= code.len, "Bytecode.Iterator.blockInfoIn: start_pc exceeds code len");""")
    at = f.take("var acc = verified_ops.BlockAccumulator{ .gas = initial_gas };")
    initial = [f"low == {BIAS}", f"high == {BIAS}", f"effect == {BIAS}", "count == 0",
               "taken == 0", "given == 0"]
    budget = f"255 * count <= {BIAS - 1}"
    for goal in PREFIX + ["count <= pc", budget]:
        f.prove(at, "empty prefix", initial, goal)
    f.prove(at, "empty trace balance", initial, f"effect + taken == {BIAS} + given")
    f.take("""var pc: usize = start_pc;
              while (pc < code.len) { const opcode = code[pc];
                  if (opcode == 0x5B) break; if (halts_as_invalid[opcode]) break;""")
    at = f.take("accumulate(&acc, opcode);")
    path = ["count <= pc", "pc < length", f"255 * length <= {BIAS - 1}"]
    f.prove(at, "next step budget", path, ROOM)
    contract("Iterator.accumulate", at, "One more opcode fits the signed prefix budget.", "next step budget")
    at = f.take("pc += instructionLen(opcode);")
    f.prove(at, "prefix progress", path + ["width >= 1"], "count + 1 <= pc + width")
    f.take("if (endsBlockWithFallthrough(opcode) or endsBlockWithoutFallthrough(opcode)) break; }")
    at = f.take("return blockInfoOf(acc);")
    final = PREFIX + [budget]
    f.prove(at, "negatable minimum", final, "low >= 1")
    f.prove(at, "representable peak", final, f"high <= {U32}")
    contract("Iterator.blockInfoOf", at, "The signed minimum can be negated and the peak fits i32.",
             "negatable minimum", "representable peak")

    f = method("accumulate")
    f.take("""pub inline fn accumulate(acc: *verified_ops.BlockAccumulator, opcode: u8) void {
              const opcode_info = @import("../opcodes/opcode_data.zig").OPCODE_INFO;
              const cost: u64 = static_gas[opcode]; switch (opcode) {""")
    at = f.take("0x60...0x7F => acc.stepPush(cost),")
    operands(f, at, "Push")
    for op, first in (("Dup", 128), ("Swap", 144)):
        at = f.take(f"0x{first:X}...0x{first+15:X} => acc.step{op}(opcode - 0x{first:X} +")
        unit, = f.read("NUMBER, cost),")
        path = [f"opcode >= {first}", f"opcode <= {first+15}"]
        depth = f"opcode - {first} + {unit}"
        f.prove(at, op + " positive depth", path, f"{depth} >= 1")
        f.prove(at, op + " depth limit", path, f"{depth} <= 16")
        contract("BlockAccumulator.step" + op, at, f"The {op.upper()} depth is in 1 through 16.",
                 op + " positive depth", op + " depth limit")
        operands(f, at, op)
    at = f.take("else => acc.stepRegular(opcode_info[opcode].stack_inputs, opcode_info[opcode].stack_outputs, cost), }")
    operands(f, at, "Regular")

    f = method("blockInfoOf")
    f.take("""pub inline fn blockInfoOf(acc: verified_ops.BlockAccumulator) BlockInfo {
              return .{ .gas = acc.clampedGasU32(),""")
    at = f.take(".min_stack = acc.requiredMinStackI16(),")
    f.prove(at, "minimum magnitude", ["low >= 1", f"low <= {BIAS}"], f"{BIAS} - low < {BIAS}")
    at = f.take(".max_stack = acc.requiredMaxStackI16(),")
    f.prove(at, "peak magnitude", [f"high >= {BIAS}", f"high <= {U32}"], f"high - {BIAS} < {BIAS}")
    f.prove(at, "accepted entry within capacity", ["entry + growth <= cap"], "entry <= cap")
    f.take("};")


def analyze(raw: bytes, emit, bytecode: bytes) -> dict:
    methods, sources, lines, contracts = {}, {}, {}, []

    def method(name):
        key = prefix + name
        require(key in bodies, f"{path}: missing {key}")
        source = bodies[key]
        lines[key] = next(line for word, line in source if word == "fn")
        sources[key] = path
        methods[key] = Method(key, source)
        return methods[key]

    try:
        path, prefix = OPS, "BlockAccumulator."
        bodies = {prefix + name: body for name, body in accumulator(raw).items()}
        core(method)
        require(methods.keys() == bodies.keys(), f"{OPS}: unexpected accumulator method")
        path, prefix = BYTECODE, "Iterator."
        bodies = definitions(bytecode)
        iterator(method, contracts)
        for f in methods.values():
            path = sources[f.name]
            f.take("}")
            require(not f.peek() and f.claims, f"{path}: incomplete analysis of {f.name}")
    except Unsupported as exc:
        raise Unsupported(str(exc).replace("memory.zig:", path + ":")) from exc
    for f in methods.values():
        for claim in f.claims:
            emit(*claim)
    return {
        "methods": list(methods), "sources": sources, "declaration_lines": lines,
        "caller_contracts": contracts,
        "external_preconditions": [
            "For blockInfoIn, 255 times code length fits positive i32. Each accumulated instruction "
            "advances by at least one byte as checked in the bytecode profile.",
            "A successful entry check uses both returned requirements, with capacity below 32767 "
            "for i16 or 65535 for u16. Entry height describes a valid initialized stack.",
            "Table arities and selected instruction effects describe the executed prefix. "
            "Stack operations consume their inputs before producing outputs.",
        ],
        "limits": [
            "Arithmetic induction steps for the scanned prefix. Source translation and chaining "
            "the steps are trusted. No whole-schedule correspondence, handler execution, dynamic "
            "gas, pointer validity or proof that every dispatch path performs the entry check.",
        ],
    }
