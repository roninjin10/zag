"""Specialize pure AIR along one direct call with literal word arguments.

A checked call is a local operation of its caller. It never adds the target
to the universal subgraph. Only exact unsigned words and Booleans choose
branches. Other defined registers may flow through scalar operations but
cannot supply a guard. No opaque call, allocation, or memory effect is a
scalar operation. Every concrete calculation is replayed in Zag.
"""
from typing import NamedTuple

from .access_body import kind, literal, parameter_positions
from .air_graph import DIRECT_CALLS
from .capture import require

WORDS = {(9, "int"), (15, "int")}
BOOL = (33, "bool")
RESULTS = {"void", "int", "enum", "bool"}
PURE = DIRECT_CALLS | {
    "arg", "block", "br", "ret", "unreach", "cond_br", "bit_cast", "int_cast", "ctz",
    "not", "add", "sub", "bit_and", "cmp_eq", "cmp_lt", "cmp_gt", "cmp_lte", "cmp_gte",
}
LIMIT = 1 << 64


class Value(NamedTuple):
    value: int | bool | None
    source: int = 0  # 1-based step, or zero for an immediate


class Open(Exception):
    pass


def check(test):
    if not test:
        raise Open


def program(r, b):
    """Retain a small, closed instruction alphabet for contextual analysis."""
    if (not b.static_extents or r["varargs"] or len(r["instructions"]) > 96 or
            any(t not in WORDS and t != BOOL for t in b.params) or
            kind(r["result"])[1] not in RESULTS or
            any(n and n[0] not in PURE for n in r["instructions"])):
        return None
    tab, main = r["instructions"], r["body"]
    args = parameter_positions(tab, main, b.params)
    if args is None or len(args) != len(b.params) or len({tab[i][2] for i in args}) != len(args):
        return None
    return args, tab, main, kind(r["result"])


def evaluate(bodies, target, inputs):
    """Build a finite trace for a single invocation. Unknown is never false."""
    calls, tests, steps = [], [], []
    fuel = 256
    guarded = False

    def invoke(k, actual, stack):
        nonlocal guarded
        check(k not in stack and len(stack) < 12 and k in bodies)
        fn = bodies[k]
        check(fn.scalar_code is not None and len(actual) == len(fn.params))
        args, tab, main, output = fn.scalar_code
        for t, (a, _) in zip(fn.params, actual):
            check(a is None or (type(a) is bool if t == BOOL else type(a) is int and 0 <= a < LIMIT))
        values = {}

        def get(i):
            if i >= 0:
                check(i in values)
                return values[i]
            check(i <= -3)
            n = literal(i)
            check(n is None or n < LIMIT)
            return Value(n)

        def record(pc, op, x, y, z):
            # The interpreter records the selected operands. The kernel
            # checks the arithmetic, including subtraction's lower bound.
            steps.append((k, pc, op, int(x.value), int(y.value), int(z), x.source, y.source))
            return Value(z, len(steps))

        def execute(seq):
            nonlocal fuel, guarded
            for offset, pc in enumerate(seq):
                fuel -= 1
                check(fuel >= 0)
                n = tab[pc]
                op = n[0]
                if op in {"br", "ret", "cond_br"}:
                    check(offset == len(seq)-1)
                if op == "arg":
                    values[pc] = actual[args[pc]]
                elif op == "block":
                    dst, value = execute(n[1])
                    if dst != pc:
                        return dst, value
                    values[pc] = value
                elif op == "br":
                    value = get(n[2])
                    # A block literal has no type in this projection.
                    return n[1], value if n[2] >= 0 else Value(None)
                elif op == "ret":
                    return None, get(n[1])
                elif op == "cond_br":
                    condition = get(n[1])
                    truth = condition.value
                    check(type(truth) is bool and condition.source)
                    selected = record(pc, "choose", condition, Value(0), truth)
                    tests.append((k, pc, n[1], truth, selected.source))
                    untaken = n[3 if truth else 2]
                    if len(untaken) == 1 and tab[untaken[0]] == ["unreach"]:
                        guarded = True
                    return execute(n[2 if truth else 3])
                elif op in DIRECT_CALLS:
                    check(n[1] is not None and n[3] == -1)
                    argv = tuple(get(i) for i in n[2])
                    calls.append((k, pc, n[1]))
                    values[pc] = invoke(n[1], argv, stack + (k,))
                elif op in {"bit_cast", "ctz", "int_cast", "not"}:
                    left, ty = get(n[1]), kind(n[2])
                    x = left.value
                    check(ty[1] in {"int", "bool", "enum"})
                    if op == "not" and ty == BOOL and type(x) is bool:
                        values[pc] = record(pc, "invert", left, Value(0), not x)
                    elif op == "bit_cast" and ty in WORDS and type(x) is int and n[1] >= 0:
                        # Exact computed integers only come from unsigned
                        # word inputs and their same-width operations.
                        values[pc] = left
                    else:
                        values[pc] = Value(None)
                elif op in {"cmp_eq", "cmp_gt", "cmp_lt", "cmp_gte", "cmp_lte", "bit_and", "sub", "add"}:
                    left, right = get(n[1]), get(n[2])
                    x, y = left.value, right.value
                    # Require at least one known SSA word to establish
                    # unsigned operand type, including for comparisons.
                    if (type(x) is not int or type(y) is not int or
                            max(n[1], n[2]) < 0 or op == "add"):
                        values[pc] = Value(None)
                    elif op == "sub":
                        check(y <= x)
                        values[pc] = record(pc, "minus", left, right, x-y)
                    elif op == "bit_and":
                        values[pc] = record(pc, "mask", left, right, x & y)
                    elif op == "cmp_eq":
                        values[pc] = record(pc, "equal", left, right, x == y)
                    else:
                        if op in {"cmp_gt", "cmp_gte"}:
                            left, right = right, left
                            x, y = y, x
                        if op in {"cmp_lt", "cmp_gt"}:
                            values[pc] = record(pc, "less", left, right, x < y)
                        else:
                            values[pc] = record(pc, "atMost", left, right, x <= y)
                else:
                    raise Open
            raise Open

        dst, result = execute(main)
        check(dst is None)
        if ((output == BOOL and type(result.value) is bool) or
                (output in WORDS and type(result.value) is int)):
            return result
        return Value(None)

    try:
        check(any(a is not None for a in inputs))
        invoke(target, tuple(map(Value, inputs)), ())
        check(guarded and tests and 0 < len(steps) <= 48)
    except Open:
        return None
    return dict(target=target, inputs=inputs, calls=calls, branches=tests, steps=steps,
                resultKind=bodies[target].scalar_code[3][1])


def specialize(bodies):
    memo = {}
    for b in bodies.values():
        for e in b.calls:
            if not e.literals or e.target not in bodies or bodies[e.target].scalar_code is None:
                continue
            key = e.target, e.literals
            if key not in memo:
                memo[key] = evaluate(bodies, *key)
            if memo[key]:
                b.scalar_sites[e.pc] = memo[key]


def audit(bodies, b):
    """Re-evaluate independently of scheduling and memoized successes."""
    pending = dict(b.scalar_sites)
    for e in b.calls:
        if e.pc not in pending:
            continue
        trace = pending.pop(e.pc)
        require(e.target in bodies and len(e.actual) == len(e.literals) and trace and
                trace == evaluate(bodies, e.target, e.literals), "unproved scalar invocation")
    require(not pending, "unmatched scalar invocation")
