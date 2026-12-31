"""Check BaselineInterpreter source coverage and representative path facts."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler.capture import Unsupported
from compiler.baseline_regions import analyze
from reservation_regions import evaluate


def read(raw):
    claims = []
    report = analyze(raw, lambda *vc: claims.append(vc))
    return report, claims


class Baseline(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = (project / "src/frame/baseline_interpreter.zig").read_bytes()
        cls.report, cls.claims = read(cls.raw)

    def test_declarations(self):
        expected = {"JumpDests.bitmapLen", "JumpDests.init", "JumpDests.isMarked", "JumpDests.mark",
                    "landing", "pushValue", "finish", "calldataLoadWord", "mloadInline", "mstoreInline",
                    "mcopyInline", "calldatacopyInline", "returndatacopyInline", "sloadInline",
                    "haltInline", "delegateOp"}
        self.assertEqual(set(self.report["methods"]), expected)
        self.assertEqual({m for m, *_ in self.claims}, expected)
        lines = self.raw.decode().splitlines()
        for method, line in self.report["declaration_lines"].items():
            self.assertIn("fn " + method.split(".")[-1] + "(", lines[line-1])

    def test_access_bounds(self):
        for method, line, kind, facts, goal in self.claims:
            seen = False
            for length in (7, 31, 32, 33, 64, 128):
                for offset in (0, 3, 32, length-1):
                    env = dict(length=length, pc=offset, size=32, available=min(32, length-offset-1),
                               offset=offset, base=4096, cap=1024, sp=1024, limit=2**32-1,
                               total=128, checkpoint=0, capacity=128, memory=8192, mem_len=128,
                               n=32, d=96, s=32, input=2048, slot=4096, i=0, opcode=255, table_len=256)
                    if all(evaluate(f, env) for f in facts):
                        seen = True
                        self.assertTrue(evaluate(goal, env), (method, kind, goal))
            self.assertTrue(seen, (method, line, facts))

    def test_word_paths(self):
        for name, effect in (("mloadInline", "read"), ("mstoreInline", "write")):
            paths = {kind: facts for m, _, kind, facts, _ in self.claims if m == name}
            self.assertIn("offset + 32 <= total - checkpoint", paths[effect + " existing extent"])
            self.assertIn("offset <= limit - 32", paths["lossless offset"])
            self.assertIn("32 <= limit", paths["lossless offset"])
            self.assertIn("checkpoint == 0", paths[effect + " grown extent"])

    def test_copy_guard_order(self):
        for m, _, k, fs, _ in self.claims:
            if k == "length cast before destination check":
                self.assertEqual(m, "returndatacopyInline")
                self.assertIn("n <= length - s", fs)
                self.assertNotIn("n <= mem_len - d", fs)
            if k == "write memory extent":
                self.assertIn("n <= mem_len - d", fs)
                self.assertIn("n <= mem_len - s" if m == "mcopyInline" else "n <= length - s", fs)

    def test_source_changes_propagate(self):
        for before, after, claim in [
            (b"len > mem_len - d", b"len >= mem_len - d", "n < mem_len - d"),
            (b"words * 3", b"words * 2", "((n + 31) // 32) * 2 <= 18446744073709551615"),
            (b"code.len >= 33", b"code.len >= 34", "length >= 34"),
        ]:
            _, vcs = read(self.raw.replace(before, after))
            self.assertNotEqual(vcs, self.claims)
            self.assertTrue(any(claim in facts or claim == goal for *_, facts, goal in vcs))

    def test_unknown_operations_are_not_skipped(self):
        for old, new in [(b"word_in_bounds(", b"checkWord("), (b"@memmove(", b"moveData("),
                         (b"frame.output_data = &.{};", b"frame.clearOutput();")]:
            observed = []
            with self.assertRaises(Unsupported):
                analyze(self.raw.replace(old, new), lambda *args: observed.append(args))
            self.assertEqual(observed, [])


if __name__ == "__main__":
    project = Path(sys.argv.pop(1))
    unittest.main(verbosity=2)
