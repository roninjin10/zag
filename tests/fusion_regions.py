"""Check production fused handler admission, source locations and arithmetic."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler.capture import Unsupported
from compiler.fusion_regions import analyze
from compiler.regions import Obligation
from reservation_regions import evaluate

WORDS = ("push_mload_inline", "push_mstore_inline", "dup2_mstore", "add_mstore")
ALL = (*WORDS, "push_mstore8_inline")


def read(raw):
    claims = []
    report = analyze(raw, lambda *claim: claims.append(claim))
    return report, claims


class Fusion(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = (project / "src/instructions/handlers_memory_synthetic.zig").read_bytes()
        cls.report, cls.claims = read(cls.raw)

    def test_declarations_and_sites(self):
        expected = {*ALL, *(op + "_general" for op in ALL), *(op + "_grow" for op in WORDS),
                    "push_memory_out_of_bounds", "charge_memory_expansion"}
        self.assertEqual(set(self.report["methods"]), expected)
        self.assertEqual(set(self.report["declaration_lines"]), expected)
        self.assertEqual({m for m, *_ in self.claims}, expected)
        self.assertEqual(self.report["forwarders"], ["chargeGas"])
        lines = self.raw.decode().splitlines()
        for method, line in self.report["declaration_lines"].items():
            self.assertIn("fn " + method + "(", lines[line - 1])
        for method, line, kind, _, _ in self.claims:
            self.assertGreater(line, self.report["declaration_lines"][method])
            if kind == "drop reload slot":
                self.assertIn("s.drop_unsafe(3)", lines[line - 1])
            if kind == "inline metadata index":
                self.assertIn("getOpData(" if method.endswith("_general") else "cursor[1]", lines[line - 1])
            if kind == "tail call preserves operands":
                self.assertIn("return @call(", lines[line - 1])

    def test_boundary_witnesses(self):
        # Exercise a minimum-sized window, nonzero checkpoint and addresses
        # at the last representable byte, plus stack heights at both limits.
        for method, line, kind, facts, goal in self.claims:
            Obligation.make(facts, goal)
            seen = False
            for height in (0, 1, 2, 3, 4094, 4095):
                for limit, checkpoint, size in ((32, 0, 32), (96, 32, 1), (2**32 - 1, 0, 32)):
                    env = dict(items=3 if method.startswith("push_") else 2,
                               cap=4095, height=height, sp=4095-height, base=2**64 - 32*4096,
                               offset=limit-checkpoint-size, size=size, checkpoint=checkpoint,
                               limit=limit, total=limit, capacity=limit, memory=2**64-1-limit)
                    if all(evaluate(fact, env) for fact in facts):
                        seen = True
                        self.assertTrue(evaluate(goal, env), (method, line, kind, goal))
            self.assertTrue(seen, (method, line, kind, facts))

    def test_growth_paths(self):
        for name in WORDS:
            paths = {k: f for m, _, k, f, _ in self.claims if m == name + "_grow"}
            self.assertIn("offset <= limit - 32", paths["lossless offset"])
            self.assertIn("32 <= limit", paths["growth end"])
            fast, slow = paths["in-place growth extent"], paths["rechecked growth extent"]
            self.assertIn("checkpoint == 0", fast)
            self.assertIn("offset + 32 <= total", fast)
            self.assertNotIn("checkpoint == 0", slow)
            self.assertIn("offset + 32 <= total - checkpoint", slow)
            self.assertNotIn("offset <= limit - 32", paths["tail call preserves operands"])

    def test_general_success_facts(self):
        for name in ALL:
            paths = {k: f for m, _, k, f, _ in self.claims if m == name + "_general"}
            size = 1 if name == "push_mstore8_inline" else 32
            success = f"offset + {size} <= limit"
            self.assertNotIn(success, paths["offset usize cast"])
            self.assertNotIn(success, paths["expansion size"])
            self.assertIn(success, paths["memory access end"])
        expansion = {k: f for m, _, k, f, _ in self.claims if m == "charge_memory_expansion"}
        self.assertNotIn("offset <= limit - size", expansion["limit subtraction"])
        self.assertIn("offset <= limit - size", expansion["successful expansion"])

    def test_transfers(self):
        effects = {"push_mload_inline": "height + 1", "push_mstore_inline": "height - 1",
                   "push_mstore8_inline": "height - 1", "dup2_mstore": "height - 1",
                   "add_mstore": "height - 3", "push_memory_out_of_bounds": "height - 0"}
        seen = set()
        for m, _, kind, facts, goal in self.claims:
            if kind == "outgoing height":
                op = m.removesuffix("_general").removesuffix("_grow")
                self.assertEqual(goal.split(" == ")[1], effects[op])
                seen.add(m)
            if kind == "drop reload slot":
                self.assertEqual(goal, "sp + 3 <= cap")
                self.assertIn("height >= 3", facts)
            if kind == "store operand slot":
                self.assertEqual(goal, "sp + 2 < cap")
        self.assertEqual(seen, set(self.report["methods"]) - {"charge_memory_expansion"})

    def test_operands_follow_source(self):
        for before, after, expected in (
            (b"offset > MEMORY_LIMIT - 32", b"offset >= MEMORY_LIMIT - 32", "offset < limit - 32"),
            (b"offset > MEMORY_LIMIT - size", b"offset >= MEMORY_LIMIT - size", "offset < limit - size"),
            (b"offset_usize + 32", b"offset_usize + 33", "offset + 33 <= limit"),
            (b"s.drop_unsafe(3)", b"s.drop_unsafe(2)", "sp + 2 <= cap"),
        ):
            _, claims = read(self.raw.replace(before, after))
            self.assertNotEqual(claims, self.claims)
            changed = [c for c in claims if c not in self.claims]
            self.assertTrue(any(expected in f or expected == g for *_, f, g in changed))

    def test_complete_admission_before_emission(self):
        for before, after in ((b"word_in_bounds(", b"other_check("),
                              (b"next_cursor.cursor;", b"other_cursor.cursor;"),
                              (b"self.memory.set_byte_evm(", b"self.memory.other_write("),
                              (b"const testing =", b"fn unmodeled() void {} const testing =")):
            observed = []
            with self.assertRaises(Unsupported):
                analyze(self.raw.replace(before, after), lambda *c: observed.append(c))
            self.assertEqual(observed, [])


if __name__ == "__main__":
    project = Path(sys.argv.pop(1))
    unittest.main(verbosity=2)
