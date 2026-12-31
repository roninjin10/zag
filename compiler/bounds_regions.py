"""Discharge the memory-bound predicates used by both opcode paths."""
from .capture import require
from .stack_regions import Source, OPS, NEGATE

U32, U64, U256 = (2 ** k - 1 for k in (32, 64, 256))
INPUT = [f"offset <= {U256}", f"size <= {U64}", f"limit <= {U64}"]


def analyze(raw, emit):
    s = Source(OPS, raw)
    functions = s.functions()
    checked = []

    def begin(name, signature):
        require(name in functions, f"missing {name}")
        s.pos = functions[name]
        s.take(f"pub inline fn {name}{signature} {{")
        checked.append(name)

    def prove(kind, facts, result):
        emit(checked[-1], s.line, kind, facts, result)

    # Both implementations must implement the same exact unbounded sum
    # predicate. Prove both success and rejection on each control path.
    sig = "(offset: u256, size: u64, comptime memory_limit: u64) bool"
    begin("checkMemoryBoundsFast", sig)
    reject, = s.take("if (size $cmp memory_limit) return false;")
    prove("width rejected", INPUT + [f"size {reject} limit"], "offset + size > limit")
    fits = INPUT + [f"size {NEGATE[reject]} limit"]
    prove("limit subtraction", fits, "size <= limit")
    cmp, = s.take("return offset $cmp @as(u256, memory_limit - size); }")
    success = fits + [f"offset {cmp} limit - size"]
    prove("handler usable width", success, "size <= limit")
    prove("handler usable offset", success, "offset <= limit - size")
    prove("success", success, "offset + size <= limit")
    prove("rejection", fits + [f"offset {NEGATE[cmp]} limit - size"], "offset + size > limit")

    begin("checkMemoryBoundsRef", sig)
    s.take("const max_usize: u256 = std.math.maxInt(u64);")
    reject, = s.take("if (offset $cmp max_usize) return false;")
    prove("narrowing rejected", INPUT + [f"offset {reject} {U64}"], "offset + size > limit")
    fits = INPUT + [f"offset {NEGATE[reject]} {U64}"]
    s.take("const off_u: u64 = @intCast(offset);")
    prove("narrowing", fits, f"offset <= {U64}")
    s.take("const res = @addWithOverflow(off_u, size); if (res[1] != 0) return false;")
    prove("carry rejected", fits + [f"offset + size > {U64}"], "offset + size > limit")
    cmp, = s.take("return res[0] $cmp memory_limit; }")
    fits += [f"offset + size <= {U64}"]
    prove("success", fits + [f"offset + size {cmp} limit"], "offset + size <= limit")
    prove("rejection", fits + [f"offset + size {NEGATE[cmp]} limit"], "offset + size > limit")

    # These are the expressions used by frame_regions.Checker.invoke. A
    # rounded exclusive end must cover every byte with < 32 bytes of slack.
    begin("alignUp32", "(n: u32) u32")
    pad, = s.take("return (n + $num) & ~@as(u32, 31); }")
    inp = [f"n <= {U32 - 31}"]
    rounded = f"((n + {pad}) // 32) * 32"
    prove("sum fits", inp, f"n + {pad} <= {U32}")
    prove("covers input", inp, f"{rounded} >= n")
    prove("minimal rounded end", inp, f"{rounded} < n + 32")
    prove("frame alignment expression", inp, f"{rounded} == ((n + 31) // 32) * 32")

    for mode in ("Fast", "Ref"):
        begin("memoryWordCount" + mode, "(byte_size: u32) u64")
        facts = [f"n <= {U32}"]
        if mode == "Fast":
            pad, = s.take("return (@as(u64, byte_size) + $num) >> 5; }")
            prove("sum fits", facts, f"n + {pad} <= {U64}")
            words = f"((n + {pad}) // 32)"
        else:
            s.take("const b: u64 = byte_size; return if (b == 0) 0 else ((b - 1) / 32) + 1; }")
            prove("empty", facts + ["n == 0"], "0 == (n + 31) // 32")
            facts += ["n != 0"]
            prove("preceding byte exists", facts, "n >= 1")
            words = "(((n - 1) // 32) + 1)"
        prove("word count", facts, f"{words} == (n + 31) // 32")
        prove("word count fits", facts, f"{words} <= {U64}")
        prove("whole region", facts, f"{words} * 32 >= n")
        prove("padding bound", facts, f"{words} * 32 < n + 32")

    return {
        "methods": checked,
        "external_preconditions": ["alignUp32 requires n <= 2^32 - 32, proved at the flat-frame call."],
        "limits": ["Unsigned carry, zero-extension, right shift and low-bit masking use Zig integer semantics.",
                   "These helper contracts do not establish the actual allocation extent of the caller."],
    }
