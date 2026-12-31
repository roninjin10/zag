"""Return-path obligations for Guillotine's scalar stack and extent guards."""
from .capture import require
from .stack_regions import NEGATE, OPS, Source

U16, U32, U64 = (2**n - 1 for n in (16, 32, 64))
SIZE = [f"size <= {U32}", f"minimum <= {U16}"]
BLOCK = SIZE + [f"growth <= {U16}", f"cap <= {U32}"]
ARGS = "size: u32, min_stack: u16, max_stack: u16, comptime stack_capacity: u32,"
SPAN = "size: u32, min_stack: u16, span: u16"


class Guards:
    def __init__(self, raw):
        self.s = Source(OPS, raw)
        self.functions = self.s.functions()
        self.methods, self.claims = [], []
        enum = [i for i, t in self.s.balanced() if t == "BlockStackResult"
                and i >= 2 and self.s.ts[i-1][0] == "const"]
        require(len(enum) == 1, f"{OPS}: expected one BlockStackResult declaration")
        self.s.pos = enum[0] - 2
        self.s.take("pub const BlockStackResult = enum(u8) { ok = 0, underflow = 1, overflow = 2, };")

    def begin(self, name, args, result):
        require(name in self.functions, f"{OPS}: missing {name}")
        self.s.pos = self.functions[name]
        self.s.take(f"pub inline fn {name}({args}) {result} {{")
        self.methods.append(name)

    def check(self, kind, facts, goal):
        self.claims.append((self.methods[-1], self.s.line, kind, facts.copy(), goal))

    def status(self, kind, facts, code, span=False):
        """Classify the actual returned tag. Overflow must lose to underflow."""
        require(code in ("0", "1", "2"), f"{OPS}:{self.s.line}: unknown BlockStackResult")
        if code == "1":
            self.check(kind + "_underflow", facts, "size < minimum")
            return
        self.check(kind + "_enough", facts, "size >= minimum")
        if span:
            goal = "size - minimum < span" if code == "0" else "size - minimum >= span"
        else:
            goal = "size + growth <= cap" if code == "0" else "size + growth > cap"
        self.check(kind + "_upper", facts, goal)

    def wrapper(self, variant, spans=None):
        name = "blockStackGuard" + variant
        args = "size, min_stack, span" if spans else "size, min_stack, max_stack, stack_capacity"
        self.begin(name, SPAN if spans else ARGS, "BlockStackResult")
        self.s.take(f"return @fromBackingInt(@intCast({name}Code({args})));")
        # All code returns have been classified against the exact enum.
        # Instantiate the successful result at an arbitrary stack access.
        successes = [BLOCK + ["size >= minimum", "size + growth <= cap"]]
        if spans:
            successes = []
            for path in spans:
                enough = path + ["size >= minimum"]
                accepted = enough + ["size - minimum < span"]
                self.check("span_accepts", accepted, "size + growth <= cap")
                self.check("span_rejects", enough + ["size - minimum >= span"], "size + growth > cap")
                successes.append(accepted)
        for facts in successes:
            self.check("initialized_input", facts + ["index < minimum"], "index < size")
            self.check("peak_capacity", facts + ["peak <= growth"], "size + peak <= cap")
        self.s.take("}")

    def reference(self):
        self.begin("blockStackGuardRefCode", ARGS, "u8")
        cmp, tag = self.s.take("if (size $cmp @as(u32, min_stack)) return $num;")
        self.status("first", BLOCK + [f"size {cmp} minimum"], tag)
        rest = BLOCK + [f"size {NEGATE[cmp]} minimum"]
        cmp, tag = self.s.take("if (@as(u64, size) + @as(u64, max_stack) $cmp @as(u64, stack_capacity)) return $num;")
        self.check("wide_add", rest, f"size + growth <= {U64}")
        self.status("second", rest + [f"size + growth {cmp} cap"], tag)
        tag, = self.s.take("return $num;")
        self.status("final", rest + [f"size + growth {NEGATE[cmp]} cap"], tag)
        self.s.take("}")
        self.wrapper("Ref")

    def ranged(self, span=False):
        s = self.s
        cold = []
        if span:
            self.begin("blockStackGuardSpanCode", SPAN, "u8")
            path = SIZE + [f"span <= {U16}"]
            cmp, = s.take("if (size -% @as(u32, min_stack) $cmp @as(u32, span)) {")
            bound, lower = "span", "min_stack"
        else:
            self.begin("blockStackGuardFastCode", ARGS, "u8")
            s.take("const min_u: u32 = min_stack; const max_u: u32 = max_stack;")
            s.take("const needed: u32 = min_u + max_u;")
            self.check("needed_fits", BLOCK, f"minimum + growth <= {U32}")
            outer, = s.take("if (needed $cmp stack_capacity) {")
            needed = BLOCK + ["needed == minimum + growth"]
            cold.append(("no_room", needed + [f"needed {NEGATE[outer]} cap"]))
            path = needed + [f"needed {outer} cap"]
            cmp, = s.take("if (size -% min_u $cmp stack_capacity - needed) {")
            self.check("normal_subtraction", path, "needed <= cap")
            bound, lower = "cap - needed", "min_u"

        # Two disjoint, exhaustive cases of Zig u32 wrapping subtraction.
        # In the wrapped case add the modulus *before* natural subtraction.
        cases = [
            ("direct", path + ["size >= minimum", "delta == size - minimum"]),
            ("wrapped", path + ["size < minimum", f"delta == size + {U32 + 1} - minimum"]),
        ]
        for kind, facts in cases:
            self.check(kind + "_u32", facts, f"delta <= {U32}")
        s.take("@branchHint(.likely);")
        tag, = s.take("return $num;")
        for kind, facts in cases:
            self.status(kind, facts + [f"delta {cmp} {bound}"], tag, span)
            cold.append((kind, facts + [f"delta {NEGATE[cmp]} {bound}"]))
        s.take("}" if span else "} }")
        cmp, yes, no = s.take(f"return if (size $cmp {lower}) $num else $num;")
        for kind, facts in cold:
            self.status(kind + "_then", facts + [f"size {cmp} minimum"], yes, span)
            self.status(kind + "_else", facts + [f"size {NEGATE[cmp]} minimum"], no, span)
        s.take("}")

    def entry_span(self):
        self.begin("blockEntrySpan", "min_stack: u16, max_stack: u16, comptime stack_capacity: u32", "u16")
        self.s.take("comptime { if (stack_capacity >= std.math.maxInt(u16)) @compileError($str); }")
        self.s.take("const needed: u32 = @as(u32, min_stack) + @as(u32, max_stack);")
        pre = [f"minimum <= {U16}", f"growth <= {U16}", f"cap < {U16}", "needed == minimum + growth"]
        self.check("needed_fits", pre, f"needed <= {U32}")
        cmp, empty = self.s.take("if (needed $cmp stack_capacity) return $num;")
        no_room = pre + [f"needed {cmp} cap", f"span == {empty}"]
        self.check("empty_interval", no_room, "span == 0")
        step, = self.s.take("return @intCast(stack_capacity - needed + $num);")
        room = pre + [f"needed {NEGATE[cmp]} cap", f"span == cap - needed + {step}"]
        self.check("span_subtraction", room, "needed <= cap")
        self.check("span_cast", room, f"span <= {U16}")
        self.s.take("}")
        return [p + [f"size <= {U32}"] for p in (no_room, room)]

    def capacity(self):
        s = self.s
        self.begin("checkedCapacityAdd", "used: usize, len: usize, limit: usize", "?usize")
        s.take("const sum = @addWithOverflow(used, len);")
        pre = [f"used <= {U64}", f"length <= {U64}", f"limit <= {U64}"]
        cases = [
            ("exact", pre + [f"used + length <= {U64}", "carry == 0", "low == used + length"]),
            ("carry", pre + [f"used + length > {U64}", "carry == 1", f"low == used + length - {U64+1}"]),
        ]
        first, = s.take("if (sum[1] $cmp 0) return null;")
        for kind, path in cases:
            self.check(kind + "_low", path, f"low <= {U64}")
            self.check(kind + "_reject_carry", path + [f"carry {first} 0"], "used + length > limit")
        second, = s.take("if (sum[0] $cmp limit) return null;")
        for kind, path in cases:
            path.append(f"carry {NEGATE[first]} 0")
            self.check(kind + "_reject_limit", path + [f"low {second} limit"], "used + length > limit")
        s.take("return sum[0];")
        for kind, path in cases:
            accepted = path + [f"low {NEGATE[second]} limit"]
            self.check(kind + "_sum", accepted, "low == used + length")
            self.check(kind + "_end", accepted, "used + length <= limit")
        s.take("}")

    def dense(self):
        s = self.s
        args = "dest: u256, dense_len: u32"
        pre = [f"dest <= {2**256-1}", f"length <= {U32}"]
        pc = [f"pcmax <= {U32}", "length <= pcmax + 1"]
        self.begin("denseJumpInBoundsRef", args + ", comptime PcType: type", "bool")
        first, = s.take("if (dest $cmp std.math.maxInt(PcType)) return false;")
        self.check("pc_reject", pre + pc + [f"dest {first} pcmax"], "dest >= length")
        s.take("const dest_pc: u32 = @intCast(dest);")
        narrow = pre + [f"pcmax <= {U32}", f"dest {NEGATE[first]} pcmax"]
        self.check("cast", narrow, f"dest <= {U32}")
        cmp, = s.take("return dest_pc $cmp dense_len;")
        self.check("index", narrow + [f"dest {cmp} length"], "dest < length")
        self.check("reject", narrow + [f"dest {NEGATE[cmp]} length"], "dest >= length")
        s.take("}")
        self.begin("denseJumpInBoundsFast", args, "bool")
        cmp, = s.take("return dest $cmp @as(u256, dense_len);")
        ok = pre + [f"dest {cmp} length"]
        self.check("index", ok, "dest < length")
        self.check("fits_pc", ok + pc, "dest <= pcmax")
        self.check("reject", pre + [f"dest {NEGATE[cmp]} length"], "dest >= length")
        s.take("}")


def analyze(raw: bytes, emit) -> dict:
    g = Guards(raw)
    g.reference()
    g.ranged()
    g.wrapper("Fast")
    spans = g.entry_span()
    g.ranged(span=True)
    g.wrapper("Span", spans)
    g.capacity()
    g.dense()
    for claim in g.claims:
        emit(*claim)
    return {
        "methods": g.methods,
        "external_preconditions": [
            "Stack metadata must bound the block's actual input requirement and peak growth. "
            "Span callers must use blockEntrySpan for the same minimum, growth and capacity below 65535.",
            "Capacity addition specializes usize to 64 bits. Dense jump compatibility assumes an unsigned "
            "PcType of at most 32 bits and dense_len <= maxInt(PcType) + 1.",
        ],
        "limits": [
            "Scalar guard results only. Block metadata construction, actual caller checks, pointer "
            "validity, initialization of the declared input stack and table contents remain external.",
        ],
    }
