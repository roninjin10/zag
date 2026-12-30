"""Lower the data produced by Zag comptime. Never interpolate user prover text."""
import re
from .capture import require
from .flow_view import TAGS, FIELDS

SORT = {"nat": "Nat", "heap": "(Nat → Nat)"}
OPS = {"add": "+", "sub": "-", "mul": "*", "mod": "%", "div": "/",
       "lt": "<", "le": "≤", "eq": "=", "and": "∧", "or": "∨", "implies": "→"}


def name(s):
    require(isinstance(s, str) and re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", s), "bad name")
    return s


def number(x):
    require(type(x) is int and x >= 0, "expected natural number")
    return str(x)


def var(s):
    return "v_" + name(s)


def product(items, empty="()"):
    return "(" + ", ".join(items) + ")" if items else empty


def component(root, i, size):
    require(type(i) is int and 0 <= i < size, "invalid state projection")
    return root + ".2" * i + (".1" if i < size-1 else "")


def indent(s):
    return "\n".join("  " + part for part in s.splitlines())


def completion_hint(term):
    """Tag the observation for diagnostics without interpreting the program."""
    while isinstance(term, list) and len(term) == 3 and term[0] == "all":
        term = term[2]
    match term:
        case ["finish", ["observeVoid", _, []], []]:
            return "completion"
        case ["finish", ["observeVoid", _, _], _]:
            return "observed"
        case ["finish", ["run", _, [kinds, *_], *_], _] if "heap" in kinds:
            return "heap"
    return None


class Lower:
    def __init__(self, subjects):
        self.subjects = subjects
        self.used = {}
        self.lemmas = {}
        self.refs = {}
        self.count = 0

    def ref(self, key, kind):
        require(key in self.subjects and self.subjects[key].startswith(f"Zag.{kind} :="),
                f"expected reflected {kind} for {key!r}")
        self.used[key] = kind
        return "arg_" + name(key) if self.statement else "Zag.Subject." + name(key)

    def term(self, node, ctx=None):
        ctx = ctx or {}
        def t(arg):
            return self.term(arg, ctx)
        match node:
            case ["num", n]:
                return f"({number(n)} : Nat)"
            case ["nat" | "heap", x]:
                return var(x)
            case ["base" | "index" | "value" as k]:
                return "_" + k
            case ["state" | "after" | "current" as k, i]:
                return component("_" + k, i, ctx[k])
            case ["event", field]:
                require(ctx.get("event") and field in (*FIELDS, "function", "serial"), "bad event field")
                return "_event." + field
            case ["walk", key, kinds, initial, steps, finish]:
                flow = self.ref(key, "Flow")
                require(kinds and len(steps) == len(TAGS), "invalid flow handler")
                state = " × ".join(SORT[k] for k in kinds)
                local = dict(ctx, state=len(kinds))
                def update(xs, env):
                    require(len(xs) == len(kinds), "invalid flow state")
                    return product([self.term(x, env) for x in xs])
                parts = []
                for i, (fault, values) in enumerate(steps):
                    env = dict(local, event=True)
                    parts.append(f"if _event.tag = {i} then ({self.term(fault, env)}, {update(values, env)}) else ")
                step = "".join(parts) + "(999, _state)"
                return (f"(Zag.walkFlow (S := {state}) (fun _state _event => {step}) "
                        f"(fun _state => {self.term(finish, local)}) {update(initial, ctx)} {flow})")
            case [op, a, b] if op in OPS:
                return f"({t(a)} {OPS[op]} {t(b)})"
            case ["not", p]:
                return f"(¬ {t(p)})"
            case ["ite", p, a, b]:
                return f"(if {t(p)} then {t(a)} else {t(b)})"
            case ["get", m, i]:
                return f"({t(m)} {t(i)})"
            case ["constant", x]:
                return f"(fun _ : Nat => {t(x)})"
            case ["set", m, i, x]:
                return f"(fun _j : Nat => if _j = {t(i)} then {t(x)} else {t(m)} _j)"
            case ["all" | "exists" as q, vs, p]:
                require(vs and len({v for _, v in vs}) == len(vs), "empty or repeated binder")
                bind = " ".join(f"({var(v)} : {SORT[k]})" for k, v in vs)
                return f"({'∀' if q == 'all' else '∃'} {bind}, {t(p)})"
            case ["slot", i]:
                return f"(Zag.Val.slot {number(i)})"
            case ["word", n]:
                return f"(Zag.Val.word {t(n)})"
            case ["buf", base, offset]:
                return f"(Zag.Val.buf {t(base)} {t(offset)})"
            case ["forHandlers", body]:
                return ("(∀ (_State : Type) (_handler : Zag.Handler _State) (_start : _State), "
                        + self.term(body, dict(ctx, abstract=True)) + ")")
            case ["abstractRun", key, fuel, args]:
                require(ctx.get("abstract"), "abstractRun requires forHandlers")
                params = ", ".join(map(t, args))
                return f"(Zag.run {self.ref(key, 'Fn')} _handler {t(fuel)} [{params}] _start)"
            case ["run", key, handler, fuel, args, initial]:
                f = self.ref(key, "Fn")
                h, _ = self.handler(handler, ctx)
                params = ", ".join(map(t, args))
                return f"(Zag.run {f} {h} {t(fuel)} [{params}] {product(list(map(t,initial)))})"
            case ["returned"]:
                require(ctx.get("return"), "returned requires observeWord")
                return "_returned"
            case ["observeWord" | "observeVoid" as op, run, fields]:
                word = op == "observeWord"
                binder = "_returned _after" if word else "_after"
                local = {**ctx, "after": self.width(run), "return": word}
                view = product([self.term(field, local) for field in fields])
                return f"(Zag.{op} {t(run)} (fun {binder} => {view}))"
            case ["returns", e, x, s]:
                return f"({t(e)} = .done (some (.word {t(x)})) {product(list(map(t,s)))})"
            case ["done", s]:
                return "(Zag.Outcome.done none " + product(list(map(t,s))) + ")"
            case ["finish", e, s]:
                return f"({t(e)} = .done none {product(list(map(t,s)))})"
            case ["fault", e]:
                return f"({t(e)} = .fault)"
            case ["ensures", e, condition]:
                p = self.term(condition, dict(ctx, after=self.width(e)))
                return f"(∃ _after, {t(e)} = .done none _after ∧ {p})"
            case ["let", [sort, x], value, body]:
                return f"(let {var(x)} : {SORT[sort]} := {t(value)}; {t(body)})"
            case ["textWord", key, i]:
                return f"({self.ref(key, 'Text')}.words[{number(i)}]?.getD 0)"
            case ["airResult", key]:
                return f"({self.ref(key, 'Air')}.result)"
            case ["airOperand", key, i, which]:
                require(which in ("lhs", "rhs"), "bad operand selector")
                return (f"(({self.ref(key, 'Air')}.body[{number(i)}]?.getD "
                        f"(Zag.AirInst.mk .add 0 0)).{which})")
            case ["airIs", key, i, op]:
                require(op in ("add", "sub", "mul"), "bad operator selector")
                return (f"(({self.ref(key, 'Air')}.body[{number(i)}]?.getD "
                        f"(Zag.AirInst.mk .add 0 0)).op = Zag.Arith.{op})")
            case ["air", key, n, body, result]:
                steps = []
                for op, a, b in body:
                    require(op in ("add", "sub", "mul"), "bad AIR arithmetic")
                    steps.append(f"⟨.{op}, {number(a)}, {number(b)}⟩")
                return (f"({self.ref(key, 'Air')} = "
                        f"⟨{number(n)}, [{', '.join(steps)}], {number(result)}⟩)")
            case ["text", key, words]:
                return f"({self.ref(key,'Text')}.words = [{', '.join(map(number,words))}])"
            case _:
                raise ValueError("unknown or ill-formed expression")

    def width(self, result):
        if result[0] == "run":
            return len(result[2][0])
        require(result[0] in ("observeVoid", "observeWord"), "expected execution")
        return len(result[2])

    def handler(self, data, ctx):
        kinds, ok, value, read, allowed, write = data
        state = " × ".join(SORT[k] for k in kinds) or "Unit"
        def expr(v):
            return self.term(v, dict(ctx, state=len(kinds)))
        def update(xs):
            require(len(xs) == len(kinds), "invalid state width")
            return product(list(map(expr, xs)))
        h = (f"(Zag.Handler.mk (S := {state}) "
             f"(fun _state _base _index => if {expr(ok)} then some ({expr(value)}, {update(read)}) else none) "
             f"(fun _state _base _index _value => if {expr(allowed)} then some {update(write)} else none))")
        return h, state

    def fresh(self):
        self.count += 1
        return f"hZag{self.count}"

    def simplify(self):
        subjects = ["Zag.Subject." + key for key in self.subjects]
        return "simp [*, " + ", ".join(subjects + [
            "Zag.observeWord", "Zag.observeVoid", "Zag.run", "Zag.execute", "Zag.initial", "List.find?", "Zag.evalBlock",
            "List.foldlM", "Zag.step", "Zag.operand", "Zag.put", "Zag.evaluateOp"]) + "]"

    def loop(self, run, post, count, pc, stride, tail, entry, rows, inv, base, advance, finish):
        """Induct on remaining trips. Register facts and all three invariant
        obligations are goals. None are axioms, even for a malformed schedule."""
        require(run[0] == "run" and rows, "expected run and nonempty loop bindings")
        _, key, model, fuel, _, _ = run
        h, state = self.handler(model, {})
        f = self.ref(key, "Fn")
        n, pc, stride, tail, entry = (self.term(count), *map(number, (pc, stride, tail, entry)))
        invariant = self.term(inv, {"current": len(model[0])})
        conclusion = self.term(post, {"after": len(model[0])})
        facts = []
        for i, (bank, reg, value) in enumerate(rows):
            r = {"reg": "_regs", "cell": "_cells"}[bank]
            facts.append(f"(_b{i} : {r} {number(reg)} = {self.term(value)})")
        names = ", ".join("_b" + str(i) for i in range(len(facts)))
        common = (f"{f}, Zag.execute, List.find?, Zag.evalBlock, List.foldlM, Zag.step, "
                  "Zag.operand, Zag.put, Zag.evaluateOp")
        cost = f"{stride} * _k + {tail}"
        budget = f"{stride} * {n} + {tail}"
        def guards(p, fact="v_inv"):
            # Rewrite from the current invariant, including nested conjunctions.
            # Leave quantified heap equalities to the user's preservation proof.
            if p[0] == "and":
                return guards(p[1], fact + ".1") + guards(p[2], fact + ".2")
            return [] if p[0] in ("all", "exists", "implies") else [fact]

        hints = "".join(", " + fact for fact in guards(inv))
        step_facts = ("    · first | rfl | assumption | simp [Zag.put, " + names + "]\n") * len(rows)
        first_facts = "· rfl\n" * len(rows)
        return f"""have _walk (_k v_index : Nat) (_rem : v_index + _k = {n})
    (_current : {state}) (_regs _cells : Zag.Bank)
    {' '.join(facts)} (v_inv : {invariant}) :
    ∃ _after, Zag.execute {f} {h} ({cost}) {pc} ⟨_regs, _cells, _current⟩ =
      .done none _after ∧ {conclusion} := by
  induction _k generalizing v_index _current _regs _cells with
  | zero =>
    -- zag.finish
    have _end : ¬ v_index < {n} := by omega
    refine ⟨_current, ?_, ?_⟩
    · simp [{common}, {names}, _end]
    · have _last : v_index = {n} := by omega
      rw [_last] at v_inv
{indent(indent(indent(self.proof(finish))))}
  | succ _k _ih =>
    -- zag.trip
    have v_lt : v_index < {n} := by omega
    have _next : v_index + 1 < 2^64 := by omega
    rw [show {stride} * (_k+1) + {tail} = ({cost}) + {stride} by omega]
    generalize _fuel : {cost} = _budget
    conv => enter [1, _after, 1, 1]; simp [{common}, {names}, v_lt, _next{hints}]
    rw [← _fuel]
    apply _ih (v_index + 1) (by omega)
{step_facts}    -- zag.advance
{indent(indent(self.proof(advance)))}
-- zag.entry
rw [show {self.term(fuel)} = ({budget}) + {entry} by omega]
generalize _fuel : {budget} = _budget
conv => enter [1, _after, 1, 1]; simp [Zag.run, Zag.initial, {common}]
rw [← _fuel]
apply _walk {n} 0 (Nat.zero_add _)
{first_facts}-- zag.base
{self.proof(base)}"""

    def proof(self, p):
        sub = self.proof
        match p:
            case ["handler"]: return "intro _State _handler _start"
            case ["lockstep", count, left, right, end, step]:
                from .simulation import Simulation
                return Simulation(self, count, left, right).generate(end, step)
            case ["loop", *args]: return self.loop(*args)
            case ["specialize", h, args]:
                return "specialize " + var(h) + " " + " ".join(map(self.term, args))
            case ["split"]: return "split"
            case ["each", pf]: return "all_goals\n" + indent(sub(pf))
            case ["seq", steps]:
                require(steps, "empty proof")
                return "\n".join(map(sub, steps))
            case ["intro", vs]:
                require(vs, "empty introduction")
                return "intro " + " ".join(map(var, vs))
            case ["linear"]: return "omega"
            case ["reduce"]: return self.simplify()
            case ["change", goal]: return "change " + self.term(goal)
            case ["refl"]: return "rfl"
            case ["assumption"]: return "assumption"
            case ["decide"]: return "decide"
            case ["pair", a, b]:
                return "constructor\n·\n" + indent(sub(a)) + "\n·\n" + indent(sub(b))
            case ["cases", condition, yes, no]:
                return ("by_cases " + self.fresh() + " : " + self.term(condition) +
                        "\n·\n" + indent(sub(yes)) + "\n·\n" + indent(sub(no)))
            case ["natCases", x, base, step]:
                return (f"cases {var(x)} with\n| zero =>\n" + indent(sub(base)) +
                        f"\n| succ {var(x)} =>\n" + indent(sub(step)))
            case ["induction", x, base, step]:
                return (f"induction {var(x)} with\n| zero =>\n" + indent(sub(base)) +
                        f"\n| succ {var(x)} v_ih =>\n" + indent(sub(step)))
            case ["have", h, prop, pf]:
                return f"have {var(h)} : {self.term(prop)} := by\n" + indent(sub(pf))
            case ["use", lemma, args]:
                require(lemma in self.lemmas, "unknown lemma " + name(lemma))
                return "exact " + self.lemmas[lemma] + " " + " ".join(map(self.term, args))
            case ["rewrite", h]: return "rw [" + var(h) + "]"
            case ["exact", h]: return "exact " + var(h)
            case ["witness", x]: return "refine ⟨" + self.term(x) + ", ?_⟩"
            case _:
                raise ValueError("unknown or incomplete proof step")

    def compile(self, entries, core, locations):
        out = [core] + [f"def Zag.Subject.{k} : {v}" for k,v in self.subjects.items()]
        out += ["open Zag", "set_option linter.unusedSimpArgs false", "set_option maxHeartbeats 3000000"]
        goals, spans, names, claimed = [], [], set(), set()
        for kind, label, line, file, term, proof in entries:
            require(kind in ("lemma","claim") and name(label) not in names, "bad or duplicate claim")
            names.add(label)
            where = locations[file] + ":" + number(line) + ": " + label
            if proof[0] == "context":
                _, module, proof = proof
                where = locations[module + ".zig"] + " via " + where
            self.used = {}
            self.statement = True
            diagnostic = proof[0] == "walkRefl"
            if diagnostic:
                require(len(proof) == 2 and term[0] == "eq" and term[1][0] == "walk" and
                        term[2] == ["num", 0], "expected a flow check against zero")
            statement = self.term(term[1] if diagnostic else term)
            args = " ".join(f"(arg_{k} : Zag.{ty})" for k,ty in self.used.items())
            if kind == "claim":
                require(self.used, where + ": claim must refer to a captured subject")
                claimed.update(self.used)
            predicate = "Zag.Spec." + label
            goal = " ".join([predicate] + ["Zag.Subject." + k for k in self.used])
            self.statement = False
            if diagnostic:
                require(len(self.used) == 1, "expected a single flow subject")
                key = name(term[1][1])
                faults = " ".join(map(name, proof[1]))
                check = "Zag.evaluate" + str(len(goals))
                # #reduce is for diagnostics. Only the checked equality counts.
                out += [f"def {check} {args} : Nat := {statement}",
                        f"-- flow {label} {key} {faults}",
                        f'#reduce ("zag.walk.{label}", {check} Zag.Subject.{key})']
                statement = f"{check} arg_{key} = 0"
                proof = ["refl"]
            try:
                pf = self.proof(proof)
            except ValueError as exc:
                raise ValueError(where + ": " + str(exc)) from exc
            if hint := completion_hint(term):
                pf = "-- zag." + hint + "\n" + pf
            theorem = "Zag.checked" + str(len(goals))
            spans.append((sum(part.count("\n")+1 for part in out)+1, where))
            out += [f"def {predicate} {args} : Prop := {statement}",
                    f"theorem {theorem} : {goal} := by\n  unfold {predicate}\n" + indent(pf)]
            self.lemmas[label] = theorem
            goals.append((goal, "comptime"))
        require(claimed and claimed == set(self.subjects), "missing claim for a captured subject")
        return ("\n".join(out)+"\n").encode(), goals, spans
