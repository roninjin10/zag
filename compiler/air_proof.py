"""Modular safety conditions for resolved, structured Zig AIR.

Scalar expressions are exact on defined executions or replaced by arbitrary
values of their type. No aliasing between distinct mutable root regions.
Recursive summaries require strict descent on every intra-component call.
All exits and loop backedges are checked. All resulting implications are mandatory in a single replay.
"""
import ast
from dataclasses import dataclass, replace
from itertools import count
import re

from .air_graph import DEBUG_ONLY, DIRECT_CALLS, _signature, _type
from .capture import require, Unsupported
from .regions import Obligation, comparison, term, variables

CMP = dict(cmp_eq="==", cmp_neq="!=", cmp_lt="<", cmp_lte="<=", cmp_gt=">", cmp_gte=">=")
NEG = {"==": "!=", "!=": "==", "<": ">=", ">=": "<", ">": "<=", "<=": ">"}
MAX = 2**64 - 1


def bits(t):
    return 1 if t == "bool" else int(t[1:])


def scalar_max(t):
    # Logical encoding of ?u8. This is never used to read or write its ABI bytes.
    return 256 if t == "?u8" else 2**bits(t) - 1


def subst(expr, env, predicate=True):
    require(isinstance(expr, str) and re.fullmatch(r"[a-z0-9_ +*/()=!<>-]+", expr),
            "expected an ASCII arithmetic formula")
    parsed = comparison(expr) if predicate else term(ast.parse(expr, mode="eval").body)
    require(variables(parsed) <= env.keys(), f"unbound contract variable in {expr}")
    return re.sub(r"\b[a-z][a-z_0-9]*\b", lambda m: "(" + env[m[0]] + ")", expr)


@dataclass(frozen=True)
class Ptr:
    origin: int
    offset: str = "0"
    local: bool = False
    length: str | None = None
    length_cell: bool = False
    buffer_size: int | None = None


@dataclass(frozen=True)
class ByteArray:
    # Only initialization is tracked. No byte value is reused after a write.
    count: int


@dataclass
class State:
    facts: tuple
    values: dict
    cells: dict
    slots: dict
    prefix: dict
    last_square: tuple | None = None

    def fork(self, *facts):
        return State(self.facts + facts, self.values.copy(), self.cells.copy(), self.slots.copy(),
                     self.prefix.copy(), self.last_square)


@dataclass(frozen=True)
class Predicate:
    yes: str
    no: str


def branch(v):
    return v if isinstance(v, Predicate) else Predicate(f"{v} != 0", f"{v} == 0")


def same_expression(x, y):
    return ast.dump(ast.parse(x, mode="eval")) == ast.dump(ast.parse(y, mode="eval"))


def plus(a, b):
    if a.isdecimal() and b.isdecimal():
        return str(int(a) + int(b))
    return b if a == "0" else a if b == "0" else f"({a} + {b})"


class Contract:
    def __init__(self, rec, spec):
        self.params, self.ret = _signature(rec)
        require(not isinstance(self.ret, tuple), "pointer escape is unsupported")
        require(isinstance(spec, dict) and not spec.keys() - {
            "track", "slots", "writes", "requires", "either", "ensures", "when", "sizes", "loops",
            "initial", "initialized", "decreases"},
            "unknown AIR contract field")
        self.decreases = spec.get("decreases")
        self.track = spec.get("track")
        n = spec.get("slots", 0)
        self.slots = range(n)
        self.writes = spec.get("writes", [])
        self.requires = spec.get("requires", [])
        self.either = spec.get("either", [])
        self.ensures = spec.get("ensures", [])
        self.when = spec.get("when", [])
        self.loops = spec.get("loops", {})
        require(type(n) is int and 0 <= n <= 256 and
                (self.track is None if not n else type(self.track) is int and
                 0 <= self.track < len(self.params) and isinstance(self.params[self.track], tuple)
                 and self.params[self.track][0] == "many"), "invalid tracked region")
        require(all(isinstance(a, list) for a in (self.writes, self.requires, self.either,
                self.ensures, self.when)) and all(type(i) is int and i in self.slots for i in self.writes)
                and len(set(self.writes)) == len(self.writes), "invalid contract or writes")
        require(not self.either or (len(self.either) >= 2 and all(isinstance(x, str) for x in self.either)),
                "either must be a disjunction of comparisons")
        require(all(isinstance(a, list) and len(a) == 2 and isinstance(a[0], list)
                    and a[0] and isinstance(a[1], list) and a[1] for a in self.when), "invalid conditional postcondition")
        require(isinstance(self.loops, dict) and self.loops.keys() <= {
            str(i["index"]) for i in rec["instructions"] if i["tag"] == "loop" and i["payloadVisited"]
        }, "unmatched loop spec")
        sizes = spec.get("sizes", {})
        self.sizes = {}
        self.names = {f"r{j}" for j in self.slots}
        for i, t in enumerate(self.params):
            if isinstance(t, tuple):
                require(isinstance(t[2], str), "nested pointer parameter")
                if t[0] == "one":
                    self.sizes[i] = "1"
                elif i == self.track:
                    self.sizes[i] = str(n)
                else:
                    self.sizes[i] = sizes.get(str(i), f"n{i}")
                    if str(i) not in sizes:
                        self.names.add(f"n{i}")
            else:
                self.names.add(f"p{i}")
        require(isinstance(sizes, dict) and all(str(i) not in sizes or
                (i != self.track and self.params[i][0] == "many") for i in self.sizes)
                and sizes.keys() <= set(map(str, self.sizes)), "invalid region size binding")

        self.initial = self.prefixes(spec.get("initial", {}))
        self.initialized = self.prefixes(spec.get("initialized", {}))

    def prefixes(self, clauses):
        require(isinstance(clauses, dict) and clauses.keys() <= {
            str(i) for i in self.sizes if i != self.track
        }, "invalid initialized region")
        return {int(i): value for i, value in clauses.items()}


def components(records):
    """Tarjan's algorithm. Yield callees before callers modulo mutual recursion."""
    stack, active, index, low = [], set(), {}, {}

    def visit(name):
        index[name] = low[name] = len(index)
        active.add(name)
        stack.append(name)
        for i in records[name]["instructions"]:
            if not i["payloadVisited"] or i["tag"] not in DIRECT_CALLS:
                continue
            child = i["callee"]["identity"]["name"]
            if child not in index:
                yield from visit(child)
                low[name] = min(low[name], low[child])
            elif child in active:
                low[name] = min(low[name], index[child])
        if index[name] == low[name]:
            group = []
            while name in active:
                child = stack.pop()
                active.remove(child)
                group.append(child)
            yield group

    for name in records:
        if name not in index:
            yield from visit(name)


class Proof:
    def __init__(self, *, check_arithmetic=False):
        self.check_arithmetic = check_arithmetic
        self.goals = {}
        self.sites = []
        self.serial = count()
        self.contracts = {}
        self.calls = {}
        self.loops = {}
        self.budget = 250000

    def graph(self, records, contracts):
        require(isinstance(contracts, dict) and contracts.keys() <= records.keys(),
                "unused AIR contract")
        self.contracts = {}
        try:
            for group in components(records):
                self.group = set(group)
                for name in group:
                    self.name, self.idx = name, 0
                    self.contracts[name] = Contract(records[name], contracts.get(name, {}))
                for name in group:
                    self.name, self.idx, self.rec = name, 0, records[name]
                    self.c = self.contracts[name]
                    self.verify()
        except (KeyError, ValueError, TypeError, IndexError, SyntaxError, AttributeError, RecursionError) as e:
            raise Unsupported(f"{getattr(self, 'name', 'graph')} AIR %{getattr(self, 'idx', 0)}: {e}") from e

    def need(self, s, label, goal, *extra):
        facts = s.facts + extra
        vc = Obligation.make(facts, goal)
        idx = self.goals.setdefault(vc, len(self.goals))
        self.sites.append(dict(file=self.rec["sourceFile"], method=self.name, line=self.idx,
                               kind=label, goal=goal, goals=[idx]))
        return idx

    def fresh(self, s, t):
        v = f"x{next(self.serial)}"
        s.facts += (f"{v} <= {scalar_max(t)}",)
        return v

    def verify(self):
        c = self.c
        env = self.entry = {k: k for k in sorted(c.names)}
        if c.decreases is not None:
            subst(c.decreases, env, False)
        self.sizes = {i: subst(v, env, False) for i, v in c.sizes.items()}
        self.args = {}
        s = State((), {}, {}, {i: f"r{i}" for i in c.slots}, self.sizes.copy())
        for i, t in enumerate(c.params):
            if isinstance(t, tuple):
                cap = self.sizes[i]
                self.args[i] = Ptr(i, length=cap if t[0] == "slice" else None)
                s.facts += (f"({cap}) * {bits(t[2])//8} <= {MAX}",)
            else:
                self.args[i] = f"p{i}"
                s.facts += (f"p{i} <= {scalar_max(t)}",)
        for i in c.slots:
            s.facts += (f"r{i} <= {2**bits(c.params[c.track][2])-1}",)
        s.facts += tuple(subst(f, env) for f in c.requires)
        paths = [s.fork(subst(f, env)) for f in c.either] if c.either else [s]
        for path in paths:
            for i, expr in c.initial.items():
                bound = path.prefix[i] = subst(expr, env, False)
                self.need(path, f"initial extent p{i}", f"({bound}) <= ({self.sizes[i]})")
        for target, val, path, idx in self.body(paths, self.rec["body"]):
            self.idx = idx
            require(target == "ret", "unresolved control transfer")
            out = {**env, **{f"o{i}": v for i, v in path.slots.items()}}
            if val is not None:
                out["result"] = self.scalar(path, val)
            self.prefix_goals(path, "initialized return", c.initialized, out)
            for formula in c.ensures:
                self.need(path, "return", subst(formula, out))
            for guards, goals in c.when:
                for goal in goals:
                    self.need(path, "conditional return", subst(goal, out), *(subst(g, out) for g in guards))

    def prefix_goals(self, s, label, clauses, env):
        for i, expr in clauses.items():
            self.need(s, f"{label} p{i}", f"({subst(expr, env, False)}) <= ({s.prefix[i]})")

    def scalar(self, s, val):
        if isinstance(val, Predicate):
            return self.fresh(s, "bool")
        require(isinstance(val, str), "expected scalar")
        return val

    def value(self, s, ref):
        if ref["kind"] == "optionalValue":
            return "256" if ref["payload"] is None else self.value(s, ref["payload"])
        if ref["kind"] == "bytes":
            return ByteArray(len(ref["data"]))
        if ref["kind"] == "unit":
            return None
        if ref["kind"] == "constant":
            return str(ref["value"] % (2**bits(_type(ref["type"]))))
        return s.values[ref["index"]]

    def address(self, s, p, label, count="1"):
        i = p.origin
        if p.local:
            require(p.buffer_size is not None, "cannot index scalar local storage")
            self.need(s, label + f" local %{i}", f"{p.offset} + ({count}) <= {p.buffer_size}")
            return
        self.need(s, label + f" p{i}", f"{p.offset} + ({count}) <= ({self.sizes[i]})")

    def access(self, s, p, t, writing=False, value=None):
        if p.local:
            if p.length_cell:
                require(not writing and p.origin in s.cells, "uninitialized slice length")
                return s.cells[p.origin].length
            if p.buffer_size is not None:
                self.address(s, p, "write" if writing else "read")
                self.check_buffer(s, p)
                return None if writing else self.fresh(s, "u8")
            if writing:
                s.cells[p.origin] = value
                return
            require(p.origin in s.cells, "local load without initialization")
            return s.cells[p.origin]
        self.address(s, p, "write" if writing else "read")
        prefix = s.prefix[p.origin]
        if not writing and prefix != self.sizes[p.origin]:
            self.need(s, f"initialized read p{p.origin}", f"{p.offset} < ({prefix})")
        if writing and same_expression(p.offset, prefix):
            # Writing exactly the first uninitialized element extends the prefix.
            # All other stores at least preserve it, even for overlapping copies.
            s.prefix[p.origin] = plus(p.offset, "1")
        if p.origin == self.c.track:
            require(p.offset.isdecimal() and int(p.offset) in self.c.slots, "dynamic tracked index")
            k = int(p.offset)
            if writing:
                require(k in self.c.writes, f"undeclared effect on slot {k}")
                s.slots[k] = self.scalar(s, value)
            else:
                return s.slots[k]
        elif not writing:
            return self.fresh(s, t)


    def check_buffer(self, s, p):
        require(p.buffer_size is not None and s.cells.get(p.origin) == ByteArray(p.buffer_size),
                "byte buffer must be initialized before use")

    def copy(self, s, i, dst, src):
        # Graph validation binds slice_len operands to the exact slice
        # values. Check both extents independently before granting writes.
        lengths = i["copyLengths"]
        n = self.value(s, lengths["destination"])
        m = self.value(s, lengths["source"])
        self.need(s, "copy lengths", f"{n} == {m}")
        self.address(s, dst, "copy destination", n)
        self.address(s, src, "copy source", n)
        if src.local:
            self.check_buffer(s, src)
        else:
            self.need(s, "copy initialized source", f"{src.offset} + ({n}) <= ({s.prefix[src.origin]})",
                      f"({n}) != 0")
        if i["tag"] == "memcpy" and (src.local, src.origin) == (dst.local, dst.origin):
            self.need(s, "copy disjoint", f"{src.offset} + ({n}) <= {dst.offset}",
                      f"{dst.offset} + ({n}) > {src.offset}", f"({n}) != 0")
        if dst.local:
            self.check_buffer(s, dst)
        else:
            require(dst.origin != self.c.track, "bulk write to tracked memory")
            if same_expression(dst.offset, s.prefix[dst.origin]):
                s.prefix[dst.origin] = plus(dst.offset, n)

    def call(self, s, ins):
        name = ins["callee"]["identity"]["name"]
        c = self.contracts[name]
        args = [self.value(s, v) for v in ins["arguments"]]
        env, owners = {}, {}
        first = len(self.sites)
        for i, (arg, ty) in enumerate(zip(args, c.params, strict=True)):
            if isinstance(arg, Ptr):
                j = arg.origin
                owners.setdefault((arg.local, j), []).append(i)
                if arg.local:
                    # This graph cannot retain the address. It admits no
                    # global stores, returning pointers or indirect calls.
                    require(ty[0] == "one" and isinstance(ty[2], str) and arg.offset == "0"
                            and not arg.length_cell and arg.buffer_size is None,
                            "expected a nonescaping scalar stack cell")
                    continue
                if i == c.track:
                    require(j == self.c.track and arg.offset == "0" and
                            len(c.slots) <= len(self.c.slots) and set(c.writes) <= set(self.c.writes),
                            "unmatched tracked argument or effect")
                    env.update({f"r{k}": s.slots[k] for k in c.slots})
                elif j == self.c.track:
                    require(ty[1], "untracked write through call")
                if f"n{i}" in c.names:
                    env[f"n{i}"] = arg.length or f"(({self.sizes[j]}) - {arg.offset})"
            else:
                env[f"p{i}"] = self.scalar(s, arg)
        for i, size in c.sizes.items():
            p = args[i]
            if p.local:
                available = int(p.origin in s.cells)
                needed = subst(c.initial.get(i, size), env, False)
                self.need(s, f"requires {name} initialized local {i}", f"({needed}) <= {available}")
                continue
            self.address(s, p, f"requires {name} capacity {i}", subst(size, env, False))
            if s.prefix[p.origin] != self.sizes[p.origin]:
                needed = subst(c.initial.get(i, size), env, False)
                nonempty = () if p.offset == "0" else (f"({needed}) != 0",)
                self.need(s, f"requires {name} initialized {i}",
                          f"{p.offset} + ({needed}) <= ({s.prefix[p.origin]})", *nonempty)
        # Different incoming mutable regions are disjoint by the entry
        # contract. For subregions sharing provenance we need a separate
        # arithmetic separation proof for every pair with a writer.
        for indices in owners.values():
            for pos, i in enumerate(indices):
                for j in indices[:pos]:
                    if c.params[i][1] and c.params[j][1]:
                        continue
                    x, y = args[i].offset, args[j].offset
                    a, b = subst(c.sizes[i], env, False), subst(c.sizes[j], env, False)
                    self.need(s, f"requires {name} disjoint {j} {i}",
                              f"{x} + ({a}) <= {y}", f"{y} + ({b}) > {x}",
                              f"({a}) != 0", f"({b}) != 0")
        for goal in c.requires:
            self.need(s, f"requires {name}", subst(goal, env))
        if c.either:
            self.need(s, f"requires {name} alternative", subst(c.either[-1], env),
                      *(negate(subst(f, env)) for f in c.either[:-1]))
        for i, t in enumerate(c.params):
            if not isinstance(t, tuple):
                self.need(s, f"requires {name} argument {i}", f"{env[f'p{i}']} < {scalar_max(t)+1}")
        if name in self.group:
            require(c.decreases is not None and self.c.decreases is not None,
                    "recursive AIR calls require a decreases measure for each function")
            caller = subst(self.c.decreases, self.entry, False)
            callee = subst(c.decreases, env, False)
            self.need(s, f"decreases {name}", f"({callee}) < ({caller})")
        key = (self.name, self.idx, name)
        self.calls.setdefault(key, set()).update(x["goals"][0] for x in self.sites[first:])
        # No post-state symbols or hypotheses exist until all input obligations
        # above have been emitted. Keep only the explicitly framed cells.
        for k in c.writes:
            s.slots[k] = self.fresh(s, c.params[c.track][2])
        env.update({f"o{k}": s.slots[k] for k in c.slots})
        if c.ret != "void":
            env["result"] = self.fresh(s, c.ret)
        for i, ty in enumerate(c.params):
            p = args[i]
            if isinstance(p, Ptr) and p.local and not ty[1]:
                # A mutable borrow may overwrite any existing scalar.
                # Only a guaranteed full write can define a fresh cell.
                if p.origin in s.cells or c.initialized.get(i) == "1":
                    s.cells[p.origin] = self.fresh(s, ty[2])
        for i, expr in c.initialized.items():
            p = args[i]
            if not p.local and p.offset == "0" and s.prefix[p.origin] != self.sizes[p.origin]:
                s.prefix[p.origin] = subst(expr, env, False)
        s.facts += tuple(subst(g, env) for g in c.ensures)
        paths = [s]
        for guards, conclusions in c.when:
            xs = []
            for path in paths:
                for guard in guards:
                    f = subst(guard, env)
                    xs.append(path.fork(negate(f)))
                    path = path.fork(f)
                xs.append(path.fork(*(subst(g, env) for g in conclusions)))
            paths = xs
        return [(p, env.get("result")) for p in paths]

    def loop(self, s, ins):
        k = self.idx
        spec = self.c.loops.get(str(k), {})
        require(isinstance(spec, dict) and spec.keys() <= {"locals", "writes", "invariant", "initialized"},
                "invalid loop contract")
        touched = spec.get("locals", [j for j, v in s.cells.items() if not isinstance(v, (Ptr, ByteArray))])
        writes = spec.get("writes", [])
        invariants = spec.get("invariant", [])
        require(isinstance(invariants, list) and all(type(j) is int and j in s.cells and
                not isinstance(s.cells[j], (Ptr, ByteArray)) for j in touched) and
                all(type(j) is int and j in self.c.writes for j in writes), "invalid loop frame")

        prefixes = self.c.prefixes(spec.get("initialized", {}))

        def bindings(path):
            # SSA values at entry to the loop are immutable. Refer to
            # these exact values at entry and at every repeat.
            return {**self.entry, **{f"o{j}": v for j, v in path.slots.items()},
                   **{f"v{j}": v for j, v in s.values.items() if isinstance(v, str)},
                   **{f"l{j}": v for j, v in path.cells.items() if isinstance(v, str)}}

        def predicates(path):
            return [subst(g, bindings(path)) for g in invariants]

        for pred in predicates(s):
            self.need(s, "loop entry", pred)
        self.prefix_goals(s, "initialized loop entry", prefixes, bindings(s))
        head = s.fork()
        for j in touched:
            head.cells[j] = self.fresh(head, _type(self.rec["instructions"][j]["type"])[2])
        for j in writes:
            head.slots[j] = self.fresh(head, self.c.params[self.c.track][2])
        for i, expr in prefixes.items():
            head.prefix[i] = subst(expr, bindings(head), False)
        head.facts += tuple(predicates(head))
        counts = self.loops.setdefault((self.name, k), [0, 0])
        counts[0] += 1
        for target, val, p, idx in self.body([head], ins["body"]):
            if target != k:
                yield target, val, p, idx
                continue
            counts[1] += 1
            self.idx = idx
            require(s.cells.keys() <= p.cells.keys(), f"loop %{k} lost local initialization")
            for j in s.cells.keys() - set(touched):
                require(p.cells[j] == s.cells[j], f"loop %{k} changed framed local {j}")
            for j in s.slots.keys() - set(writes):
                require(p.slots[j] == s.slots[j], f"loop %{k} changed framed register {j}")
            self.prefix_goals(p, f"initialized loop %{k} preservation", prefixes, bindings(p))
            for pred in predicates(p):
                self.need(p, f"loop %{k} preservation", pred)

    def body(self, paths, body):
        for idx in body:
            i = self.rec["instructions"][idx]
            tag = i["tag"]
            more = []
            for s in paths:
                self.idx = idx
                self.budget -= 1
                require(self.budget >= 0, "AIR symbolic execution path limit")
                if tag in ("br", "repeat", "ret"):
                    val = self.value(s, i["operand"]) if tag != "repeat" else None
                    yield i.get("target", "ret"), val, s, idx
                elif tag == "block":
                    for target, val, p, end in self.body([s], i["body"]):
                        if target == idx:
                            p.values[idx] = val
                            more.append(p)
                        else:
                            yield target, val, p, end
                elif tag == "loop":
                    yield from self.loop(s, i)
                elif tag == "cond_br":
                    value = self.value(s, i["condition"])
                    test = branch(value)
                    if value != "0":
                        yield from self.body([s.fork(test.yes)], i["thenBody"])
                    if value != "1":
                        yield from self.body([s.fork(test.no)], i["elseBody"])
                elif tag == "switch_br":
                    x = self.value(s, i["operand"])
                    for case in i["cases"]:
                        for lo, hi in case["ranges"]:
                            a, b = lo["value"], hi["value"]
                            require(a >= 0 and b >= 0, "negative switch range")
                            cond = [f"{x} == {a}"] if a == b else [f"{x} >= {a}", f"{x} <= {b}"]
                            yield from self.body([s.fork(*cond)], case["body"])
                    # Weakening. Even inputs matched above must be safe here.
                    yield from self.body([s.fork()], i["elseBody"])
                elif tag in DIRECT_CALLS:
                    for p, v in self.call(s, i):
                        p.values[idx] = v
                        more.append(p)
                else:
                    s.values[idx] = self.eval(s, i)
                    if self.check_arithmetic and tag == "mul" and i["lhs"] == i["rhs"]:
                        operand, square = self.value(s, i["lhs"]), s.values[idx]
                        earlier = s.last_square
                        s.last_square = (operand, square)
                        if earlier is not None:
                            # Unsigned, non-wrapping squares are monotone.
                            # Preserve both orders without guessing which holds.
                            x, y = earlier
                            more.append(s.fork(f"{x} <= {operand}", f"{y} <= {square}"))
                            more.append(s.fork(f"{x} > {operand}", f"{y} > {square}"))
                            continue
                    more.append(s)
            paths = more
        require(not paths, "control fell through AIR body")

    def eval(self, s, i):
        tag, t = i["tag"], _type(i["type"])
        if tag in DEBUG_ONLY:
            return None
        if tag == "arg":
            return self.args[i["zirParameterIndex"]]
        if tag == "alloc":
            s.cells.pop(i["index"], None)
            return Ptr(i["index"], local=True)
        if "operand" in i:
            a = self.value(s, i["operand"])
            if tag in ("is_non_null", "is_null"):
                some, none = f"{a} < 256", f"{a} == 256"
                return Predicate(some, none) if tag == "is_non_null" else Predicate(none, some)
            if tag == "optional_payload":
                self.need(s, "optional payload present", f"{a} < 256")
                return a
            if tag == "wrap_optional":
                return a
            if tag == "load":
                return self.access(s, a, t)
            if tag == "ptr_slice_len_ptr":
                require(a.local and not a.length_cell, "only local slice descriptors")
                return replace(a, length_cell=True)
            if tag == "slice_ptr":
                return replace(a, length=None)
            if tag == "ptr_cast" and t[0] == "many" and a.local and a.buffer_size is None:
                # Only a *[N]u8 can yield a local many-pointer.
                require(isinstance(s.cells.get(a.origin), ByteArray), "uninitialized byte array")
                return replace(a, buffer_size=s.cells[a.origin].count)
            if tag == "byte_swap" or (tag == "bit_cast" and isinstance(a, ByteArray)):
                return self.fresh(s, t)
            if tag == "int_cast" and self.check_arithmetic:
                self.need(s, "integer cast", f"{a} < {2**bits(t)}")
            if tag in ("ptr_cast", "bit_cast", "int_cast"):
                return a
            if tag == "slice_len":
                return a.length
            if tag == "not":
                p = branch(a)
                return Predicate(p.no, p.yes)
            raise Unsupported(f"unmodeled unary {tag}")
        if tag == "store" and i["rhs"]["kind"] == "undefined":
            cell = self.value(s, i["lhs"])
            require(cell.local, "undefined store outside private stack")
            s.cells.pop(cell.origin, None)
            return
        a, b = (self.value(s, i[k]) for k in ("lhs", "rhs"))
        if tag in ("memcpy", "memmove"):
            return self.copy(s, i, a, b)
        if tag == "store":
            return self.access(s, a, t, True, b)
        if tag == "slice":
            self.address(s, a, "slice", b)
            return replace(a, length=b)
        if tag in ("ptr_add", "ptr_elem_ptr", "slice_elem_val", "slice_elem_ptr"):
            p = replace(a, offset=plus(a.offset, b))
            if tag in ("slice_elem_val", "slice_elem_ptr"):
                self.need(s, "slice index", f"{b} < {a.length}")
                if tag == "slice_elem_val":
                    return self.access(s, p, t)
                p = replace(p, length=None)
            self.address(s, p, "address", "0" if tag == "ptr_add" else "1")
            return p
        if tag in CMP:
            ref = i["lhs"]
            operand = ref.get("type") or self.rec["instructions"][ref["index"]]["type"]
            if operand.get("signedness") == "signed" and tag not in ("cmp_eq", "cmp_neq"):
                return self.fresh(s, "bool")
            op = CMP[tag]
            return Predicate(f"{a} {op} {b}", f"{a} {NEG[op]} {b}")
        if self.check_arithmetic:
            if tag == "add":
                self.need(s, "addition", f"{a} + {b} < {2**bits(t)}")
            elif tag == "sub":
                self.need(s, "subtraction", f"{b} <= {a}")
            elif tag == "mul":
                if a.isdecimal() or b.isdecimal():
                    self.need(s, "multiplication", f"({a}) * ({b}) < {2**bits(t)}")
                else:
                    # A sufficient pair of linear subgoals for a*b < 2^width.
                    k = bits(t) // 2
                    self.need(s, "multiplication left", f"{a} < {2**k}")
                    self.need(s, "multiplication right", f"{b} < {2**(bits(t)-k)}")
            elif tag == "div_trunc":
                self.need(s, "division", f"{b} != 0")
            elif tag in ("shr", "shl"):
                self.need(s, "shift", f"{b} < {bits(t)}")
                if tag == "shl" and a == "1":
                    z = self.fresh(s, t)
                    s.facts += (f"{z} >= 1",)
                    return z
            elif tag == "sub_wrap" and i["rhs"]["kind"] == "instruction":
                # Recover x -% ((x / d) *% d). The dominating division
                # already required d != 0. Both operands must match exactly.
                table = self.rec["instructions"]
                product = table[i["rhs"]["index"]]
                if product["tag"] == "mul_wrap" and product["lhs"]["kind"] == "instruction":
                    div = table[product["lhs"]["index"]]
                    if div["tag"] == "div_trunc" and div["lhs"] == i["lhs"] and div["rhs"] == product["rhs"]:
                        divisor = self.value(s, div["rhs"])
                        z = self.fresh(s, t)
                        s.facts += (f"{z} < {divisor}",)
                        return z
        if tag == "min" and self.check_arithmetic:
            z = self.fresh(s, t)
            s.facts += (f"{z} <= {a}", f"{z} <= {b}")
            return z
        if tag == "add":
            return plus(a, b)
        if tag == "sub":
            if a.isdecimal() and b.isdecimal():
                return str(max(0, int(a) - int(b)))
            return f"({a} - {b})"
        if tag == "mul" and (a.isdecimal() or b.isdecimal()):
            return f"({a} * {b})"
        if tag in ("shr", "div_trunc") and b.isdecimal():
            d = int(b) if tag == "div_trunc" else 1 << int(b)
            if d > 0:
                return str(int(a) // d) if a.isdecimal() else f"({a} // {d})"
        if tag == "bit_and" and b.isdecimal():
            unit = (1 << bits(t)) - int(b)
            if unit > 0 and unit & (unit - 1) == 0:
                return f"(({a} // {unit}) * {unit})"
            if self.check_arithmetic:
                z = self.fresh(s, t)
                s.facts += (f"{z} <= {b}",)
                return z
        require(tag in ("add_wrap", "mul_wrap", "sub_wrap", "min", "mul", "shr", "shl",
                        "bit_and", "bit_or", "xor", "div_trunc"), f"unmodeled AIR {tag}")
        return self.fresh(s, t)


def negate(expr):
    return re.sub(r"==|!=|>=|<=|>|<", lambda m: NEG[m[0]], expr, count=1)
