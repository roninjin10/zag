"""Check the two concrete local-array callers in Guillotine's overlap test."""

from .capture import require
from .handler_regions import copy_policy
from .word_regions import PAIRS, USIZE

TITLE = 'test "copySmall matches memmove for every length and overlap"'


def offsets(r, name):
    r.take("for ([_]usize{")
    values = []
    while r.peek() != "}":
        value, = r.read("NUMBER")
        values.append(int(value))
        if r.peek() != ",":
            break
        r.take(",")
    require(values, "empty copy offset array")
    r.take(f"}}) |{name}| {{")
    # The convex hull is conservative for any enumeration order.
    return [f"{min(values)} <= {name}", f"{name} <= {max(values)}"]


def analyze(raw, emit):
    r = copy_policy(raw)
    # Skip the factory as a group. Never attach an inner test with the
    # same title to the top-level declaration.
    found = []
    while r.peek():
        if r.peek() in PAIRS:
            r.group(r.peek())
        else:
            require(r.peek() not in PAIRS.values(), "unexpected closing delimiter")
            if r.peek() == "test" and r.pos + 1 < len(r.source) and "test " + r.source[r.pos+1][0] == TITLE:
                found.append(r.pos)
            r.pop()
    require(len(found) == 1, "expected one top-level overlap test")
    r.pos, = found
    r.claims.clear()
    r.contracts.clear()
    r.method(TITLE, TITLE)
    size, = r.read("var seed: [NUMBER]u8 = undefined;")
    at, (step, bias) = r.parse("for (&seed, 0..) |*b, index| b.* = @truncate(index * NUMBER + NUMBER);")
    r.goal(at, "initialize each seed byte", [f"index < {size}"], f"index * {step} + {bias} <= {USIZE}")
    at, (extra,) = r.parse("for (0..small_copy_max + NUMBER) |count| {")
    r.goal(at, "outer limit", [], f"{r.small} + {extra} <= {USIZE}")
    path = [f"count < {r.small} + {extra}"] + offsets(r, "src") + offsets(r, "dest")
    r.take("var expected = seed;")
    at = r.take("@memmove(expected[dest..][0..count], expected[src..][0..count]);")
    for param in ("src", "dest"):
        r.goal(at, "reference " + param, path, f"{param} + count <= {size}")
    r.take("var actual = seed;")
    at = r.take("copySmall(actual[dest..].ptr, actual[src..].ptr, count);")
    start = len(r.claims)
    for param in ("src", "dest"):
        r.goal(at, "initialized " + param, path, f"{param} + count <= {size}")
    r.contract(start, at, "copySmall", "Both slices fit the initialized local copy on every iteration.")
    r.take("try testing.expectEqualSlices(u8, &expected, &actual); } } } var untouched = seed;")
    at, (dst, src, delta) = r.parse(
        "copySmall(untouched[NUMBER..].ptr, untouched[NUMBER..].ptr, small_copy_max + NUMBER);")
    start = len(r.claims)
    count = f"{r.small} + {delta}"
    r.goal(at, "count addition", [], f"{count} <= {USIZE}")
    r.goal(at, "initialized destination", [], f"{dst} + {count} <= {size}")
    r.goal(at, "initialized source", [], f"{src} + {count} <= {size}")
    r.contract(start, at, "copySmall", "The second caller covers even the oversized request, before any callee check.")
    r.take("try testing.expectEqualSlices(u8, &seed, &untouched); }")
    for claim in r.claims:
        emit(*claim)
    return dict(methods=[TITLE], declaration_lines={TITLE:r.lines[TITLE]}, caller_contracts=r.contracts,
                external_preconditions=[],
                limits=["Relies on Zig local array, iteration and memmove semantics and the standard test library. "
                        "Bounds are independent of the expected result. No test assertion is a premise."])
