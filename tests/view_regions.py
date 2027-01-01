"""Production-source coverage and boundary examples for the handler ABI."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler.capture import Unsupported
from compiler.stack_regions import NEED
from compiler.view_regions import analyze
from reservation_regions import evaluate


def read(raw):
    claims = []
    report = analyze(raw, lambda *args: claims.append(args))
    return report, claims


class StackView(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = (project / "src/preprocessor/handler_abi.zig").read_bytes()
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
        for name, _, kind, facts, goal in self.claims:
            if kind == "reload after step extent":
                self.assertIn("next_sp <= cap", facts)
                self.assertNotIn("sp <= cap", facts)
                self.assertEqual(goal, "next_sp + 0 <= cap")
            if kind == "materialized frame":
                self.assertIn(name, ("Native.flush", "wrap.handler"))
                self.assertIn("i >= sp", facts)
                self.assertIn("i != sp + 0", facts)
            if kind == "retain initialized suffix":
                self.assertEqual(goal, "i > sp")
                if name in ("StackView.push_unsafe", "StackView.dup_n_unsafe"):
                    self.assertIn("i != sp + 0", facts)
                else:
                    self.assertNotIn("i != sp + 0", facts)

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
            (b"flush(frame, s, gas);", b"synchronize(frame, s, gas);"),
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
