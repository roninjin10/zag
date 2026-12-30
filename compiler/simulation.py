"""Lower a two-machine induction proof selected by a Zag library.

A path specifies register/cell equalities at a cut, not a loop body. The
library supplies an effect case tree. Every leaf has to reduce to equality
or establish the supplied relation again on both next frames.
"""
from .capture import require
from .logic import indent, number, var


class Simulation:
    def __init__(self, lower, count, left, right):
        self.lower = lower
        self.count = lower.term(count)
        self.facts = []
        self.names = []
        self.ends = []
        self.unfold = ["Zag.execute", "List.find?", "Zag.evalBlock", "List.foldlM",
                       "Zag.step", "Zag.operand", "Zag.put", "Zag.evaluateOp"]
        require(left[3:6] == right[3:6], "lockstep requires equal block budgets")
        self.entry, self.stride, self.tail = map(number, left[3:6])
        for side, path in zip(("a", "b"), (left, right)):
            tag, key, pc, _, _, _, bindings = path
            require(tag == "path" and bindings, "expected path with live bindings")
            fn = lower.ref(key, "Fn")
            self.unfold.append(fn)
            self.ends.append(f"Zag.execute {fn} _handler ({self.budget('_k')}) {number(pc)} "
                             f"⟨_{side}r, _{side}c, _world⟩")
            for i, (bank, idx, value) in enumerate(bindings):
                name = f"_{side}{i}"
                self.names.append(name)
                suffix = {"reg": "r", "cell": "c"}[bank]
                self.facts.append(f"({name} : _{side}{suffix} {number(idx)} = {lower.term(value)})")

    def budget(self, count):
        return f"{self.stride} * {count} + {self.tail}"

    def tree(self, p, world="_world", facts=()):
        lower = self.lower

        def visit(sub, current=world, more=()):
            return self.tree(sub, current, facts + more)

        match p:
            case ["seq", steps] if steps:
                return "\n".join(map(visit, steps))
            case ["both"]:
                rules = self.unfold + self.names + list(facts)
                return "simp [" + ", ".join(rules) + "]"
            case ["resume"]:
                return ("rw [← _fuel]\napply _ih (v_index + 1) (by omega) <;> "
                        "simp [Zag.put, " + ", ".join(self.names) + "]")
            case ["readCases" | "writeCases" as kind, base, addr, x, bad, good]:
                op = "read" if kind == "readCases" else "write"
                at = f"{lower.term(base)} {lower.term(addr)}"
                name, state = lower.fresh(), lower.fresh()
                if op == "read":
                    success = "pair =>\n  obtain ⟨" + var(x) + ", " + state + "⟩ := pair"
                else:
                    at += " " + lower.term(x)
                    success = state + " =>"
                return (f"cases {name} : _handler.{op} {world} {at} with\n| none =>\n" +
                        indent(visit(bad, more=(name,))) + "\n| some " + success + "\n" +
                        indent(visit(good, state, (name,))))
            case _:
                return lower.proof(p)

    def generate(self, exit_proof, step_proof):
        cost, n = self.budget("_k"), self.count
        rules = ", ".join(self.unfold)
        return f"""have _walk (_k v_index : Nat) (_rem : v_index + _k = {n})
    (_world : _State) (_ar _ac _br _bc : Zag.Bank)
    {' '.join(self.facts)} : {self.ends[0]} = {self.ends[1]} := by
  induction _k generalizing v_index _world _ar _ac _br _bc with
  | zero =>
    -- zag.finish
    have _done : ¬ v_index < {n} := by omega
{indent(indent(self.tree(exit_proof, facts=('_done',))))}
  | succ _k _ih =>
    -- zag.trip
    have v_lt : v_index < {n} := by omega
    have _safe : v_index + 1 < 2^64 := by omega
    rw [show {self.stride} * (_k+1) + {self.tail} = ({cost}) + {self.stride} by omega]
    generalize _fuel : {cost} = _budget
{indent(indent(self.tree(step_proof, facts=('v_lt', '_safe'))))}
-- zag.entry
rw [show {self.stride} * {n} + {int(self.tail)+int(self.entry)} =
    ({self.budget(n)}) + {self.entry} by omega]
generalize _fuel : {self.budget(n)} = _budget
simp [Zag.run, Zag.initial, {rules}]
all_goals
  rw [← _fuel]
  apply _walk {n} 0 (Nat.zero_add _) <;> rfl"""
