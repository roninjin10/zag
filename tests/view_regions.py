"""Production-source coverage and boundary examples for the handler ABI."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler.caller_contracts import bind
from compiler.capture import Unsupported
from compiler.regions import Obligation, VIEW_ABI
from compiler.stack_regions import NEED
from compiler.view_regions import analyze
from reservation_regions import evaluate


def read(raw):
    claims = []
    report = analyze(raw, lambda *args: claims.append(args))
    return report, claims


def bindings(raw):
    report, claims = read(raw)
    paths = {name: VIEW_ABI for name in report["methods"]}
    pending = []
    for n, (method, line, kind, facts, goal) in enumerate(claims):
        Obligation.make(facts, goal)
        pending.append((method, line, kind, n, None))
    return bind({VIEW_ABI: raw}, "view", paths, pending, report["caller_contracts"]), claims


HOOKS = {"Native.before", "Native.next", "Native.jump", "Native.exit"}
SPILLS = {"wrap.handler", "Native.flush", "StackView.push_unsafe", "StackView.swap_n_unsafe"}


class StackView(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = (project / VIEW_ABI).read_bytes()
        cls.report, cls.claims = read(cls.raw)

    def test_declaration_origins(self):
        names = {"toLimbs", "fromLimbs", "spill", "wrap.handler", "enter"}
        names.update("StackView." + name for name in (
            "init", "push_unsafe", "pop_unsafe", "drop_unsafe", "peek_unsafe", "set_top_unsafe",
            "binary_op_unsafe", "dup_n_unsafe", "swap_n_unsafe", "size"))
        names.update("Native." + name for name in ("inlineOperand", "flush", "before", "next", "jump", "exit"))
        self.assertEqual(set(self.report["methods"]), names)
        self.assertEqual(set(self.report["declaration_lines"]), names)
        self.assertEqual({m for m, *_ in self.claims}, names)
        lines = self.raw.decode().splitlines()
        for method, line in self.report["declaration_lines"].items():
            self.assertIn("fn " + method.split(".")[-1] + "(", lines[line - 1])
        for method, at, kind, *_ in self.claims:
            self.assertGreaterEqual(at, self.report["declaration_lines"][method])
            if kind == "paired store extent":
                self.assertIn(r"\\stp", lines[at - 1])
        moved, _ = read(b"// fn fake() void {}\n" + self.raw.replace(b"\n", b"\r\n"))
        self.assertEqual(moved["declaration_lines"],
                         {k: v + 1 for k, v in self.report["declaration_lines"].items()})

    def test_handler_contracts(self):
        requirements = self.report["requirements"]
        for name in ("push_unsafe", "pop_unsafe", "peek_unsafe", "set_top_unsafe",
                     "binary_op_unsafe", "dup_n_unsafe"):
            self.assertEqual(requirements[name], NEED[name])
        self.assertEqual(requirements["swap_n_unsafe"], ["n > 0", *NEED["swap_n_unsafe"]])
        self.assertEqual(requirements["drop_unsafe"], ["count > 0", "sp + count <= cap"])
        goals = {(m, k): g for m, _, k, _, g in self.claims}
        self.assertEqual(goals["StackView.push_unsafe", "spill extent"], "sp + 0 <= cap")
        self.assertEqual(goals["StackView.pop_unsafe", "reload extent"], "sp + 1 + 0 <= cap")
        self.assertEqual(goals["StackView.drop_unsafe", "reload extent"], "sp + count + 0 <= cap")
        self.assertEqual(goals["StackView.binary_op_unsafe", "second operand extent"], "sp + 1 < cap")
        self.assertEqual(goals["StackView.swap_n_unsafe", "write swap operand extent"], "sp + n < cap")
        self.assertEqual(goals["StackView.dup_n_unsafe", "duplicate operand extent"], "sp + (n - 1) < cap")

    def test_boundaries_and_reachability(self):
        # Empty, nearly empty and full, up to the maximum u12 capacity. The
        # sentinel's last byte is the largest possible 64-bit address.
        seen = set()
        for cap in (0, 1, 4, 4095):
            for height in {0, min(1, cap), min(2, cap), max(0, cap-1), cap}:
                for i in {0, 1, 2, 3, cap}:
                    env = dict(base=2**64-32*(cap+1), cap=cap, sp=cap-height, next_sp=height,
                               count=max(1, height-1), n=min(255, 1+i), i=i, slot=2**64-32,
                               limbs=min(4, i+1), items=min(4, i+1)+1)
                    for number, (name, line, kind, facts, goal) in enumerate(self.claims):
                        if all(evaluate(f, env) for f in facts):
                            self.assertTrue(evaluate(goal, env), (name, line, kind, goal, env))
                            seen.add(number)
        self.assertEqual([entry for i, entry in enumerate(self.claims) if i not in seen], [])

    def test_fresh_pointer_and_materialization(self):
        published = set()
        for name, _, kind, facts, goal in self.claims:
            if kind == "reload after step extent":
                self.assertIn("next_sp <= cap", facts)
                self.assertNotIn("sp <= cap", facts)
                self.assertEqual(goal, "next_sp + 0 <= cap")
            if kind == "materialized frame":
                published.add(name)
                self.assertIn("i >= sp", facts)
                self.assertIn("i != sp + 0", facts)
            if kind == "retain initialized suffix":
                self.assertEqual(goal, "i > sp")
                if name in ("StackView.push_unsafe", "StackView.dup_n_unsafe"):
                    self.assertIn("i != sp + 0", facts)
                else:
                    self.assertNotIn("i != sp + 0", facts)
        self.assertEqual(published, HOOKS | {"Native.flush", "wrap.handler"})

    def test_contracts_bind_the_actual_callee_token(self):
        expected = {(name, "spill") for name in SPILLS} | {(name, "Native.flush") for name in HOOKS}
        expected.update({("StackView.dup_n_unsafe", "StackView.push_unsafe"),
                         ("wrap.handler", "toLimbs"), ("enter", "toLimbs"),
                         ("Native.inlineOperand", "fromLimbs")})
        raw = self.raw
        for name in (b"spill", b"flush", b"push_unsafe", b"toLimbs", b"fromLimbs"):
            raw = raw.replace(name + b"(", b"\n // " + name + b"(\n " + name + b"\n (")
        edges, claims = bindings(raw)
        lines = raw.decode().splitlines()
        self.assertCountEqual([(e["caller"], e["callee"]) for e in edges], expected)
        for edge in edges:
            self.assertEqual(lines[edge["line"]-1].strip(), edge["callee"].split(".")[-1])
            for kind, goals in edge["evidence"].items():
                for n in goals:
                    self.assertEqual(claims[n][:3], (edge["caller"], edge["line"], kind))

    def test_callee_mutations_reach_the_bound_caller(self):
        # The frame has two live items. Writing to the next slot is in bounds,
        # but leaves the current slot stale. The successful step can move sp.
        stack = dict(base=0, cap=3, sp=1, n=1, next_sp=0, limbs=2, items=3)
        dup = "StackView.dup_n_unsafe"
        for old, new, kind, expected in (
            (b"&s.sp[0]", b"&s.sp[1]", "materialized frame", HOOKS | {"Native.flush"}),
            (b"&sp[0]", b"&sp[1]", "materialized frame", {"wrap.handler"}),
            (b"limbs, 0..", b"limbs, 1..", "volatile first byte", HOOKS | SPILLS | {dup}),
            (b"&self.sp[0]", b"&self.sp[1]", "spill current top", {"StackView.push_unsafe", dup}),
            (b"self.sp -= 1;", b"self.sp -= 2;", "pointer subtraction", {dup}),
            (b"next_sp[0]", b"next_sp[1]", "reload after step current slot", {"wrap.handler"}),
            (b"WordType, sp[0]", b"WordType, sp[1]", "entry reload current slot", {"enter"}),
            (b"0..limbs", b"1..limbs", "all supplied limbs copied", {"Native.inlineOperand"}),
            (b"cursor[1 + index]", b"cursor[2 + index]", "supplied limb position", {"Native.inlineOperand"}),
        ):
            with self.subTest(change=new):
                changed = self.raw.replace(old, new, 1)
                self.assertNotEqual(changed, self.raw)
                edges, claims = bindings(changed)
                failed = set()
                for edge in edges:
                    for n in edge["evidence"].get(kind, []):
                        method, _, _, facts, goal = claims[n]
                        for i in range(stack["cap"] + 1):
                            env = dict(stack, i=i)
                            if all(evaluate(f, env) for f in facts) and not evaluate(goal, env):
                                failed.add(method)
                self.assertEqual(failed, expected)

    def test_jump_target_is_independent_of_flush(self):
        mutated = self.raw.replace(b"target[0].opcode_handler", b"target[1].opcode_handler")
        original, _ = bindings(self.raw)
        edges, claims = bindings(mutated)
        self.assertIn("1 < items", [g for _, _, kind, _, g in claims if kind == "jump target"])
        self.assertEqual(edges, original)
        for e in edges:
            for n in e["goals"]:
                self.assertEqual(claims[n], self.claims[n])

    def test_operands_come_from_source(self):
        for before, after, expected in [
            (b"self.sp -= 1;", b"self.sp -= 2;", "cap - (sp - 2) == cap - sp + 1"),
            (b"self.sp += 1;", b"self.sp += 2;", "sp + 2 + 0 <= cap"),
            (b"self.sp[n - 1]", b"self.sp[n - 2]", "sp + (n - 2) < cap"),
            (b"cursor[1 + index]", b"cursor[2 + index]", "2 + i < items"),
            (b"next_sp[0]", b"next_sp[1]", "next_sp + 1 <= cap"),
        ]:
            with self.subTest(operand=after):
                _, claims = read(self.raw.replace(before, after))
                self.assertIn(expected, {g for *_, g in claims})
                self.assertNotIn(expected, {g for *_, g in self.claims})

    def test_unmodeled_statements_emit_nothing(self):
        for before, after in [
            (b"self.tos = value;", b"self.replace(value);"),
            (b"self.push_unsafe(value);", b"self.push(value);"),
            (b"&self.sp[n], self.tos", b"&self.sp[0], self.tos"),
            (b"flush(frame, s, gas);", b"synchronize(frame, s, gas);"),
            (b"flush(frame, s, gas);", b"flush(frame, other, gas);"),
            (b"next_sp[0]", b"sp[0]"),
            (b".{ frame, next, next_sp,", b".{ frame, next, sp,"),
            (b"stp %[l0]", b"storePair %[l0]"),
            (b"frame.stack.stack_ptr = s.sp;", b"frame.restore(s.sp);"),
            (b"cursor[0].opcode_handler", b"getHandler(cursor)"),
        ]:
            with self.subTest(change=before):
                emitted = []
                with self.assertRaisesRegex(Unsupported, r"handler_abi\.zig"):
                    analyze(self.raw.replace(before, after), lambda *args: emitted.append(args))
                self.assertEqual(emitted, [])


if __name__ == "__main__":
    project = Path(sys.argv.pop(1))
    unittest.main(verbosity=2)
