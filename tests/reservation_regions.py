"""Source binding and arithmetic examples for the Reservation reader."""
import ast
import operator
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler.capture import Unsupported
from compiler.reservation_regions import analyze


def read(raw):
    goals = []
    report = analyze(raw, lambda *vc: goals.append(vc))
    return report, goals


def evaluate(expression, values):
    """Evaluate the small natural-number language on boundary witnesses."""
    binary = {ast.Add: operator.add, ast.Sub: lambda x, y: max(x-y, 0),
              ast.Mult: operator.mul, ast.FloorDiv: operator.floordiv}
    compare = {ast.Gt: operator.gt, ast.GtE: operator.ge, ast.Lt: operator.lt,
               ast.LtE: operator.le, ast.Eq: operator.eq, ast.NotEq: operator.ne}

    def term(t):
        if isinstance(t, ast.Name):
            return values[t.id]
        if isinstance(t, ast.Constant):
            return t.value
        return binary[type(t.op)](term(t.left), term(t.right))

    node = ast.parse(expression, mode="eval").body
    return compare[type(node.ops[0])](term(node.left), term(node.comparators[0]))


class Reservation(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = (project / "src/memory/reservation.zig").read_bytes()
        cls.report, cls.vcs = read(cls.raw)

    def test_complete_struct(self):
        expected = {"map", "unmap", "of", "committed", "commit", "decommit", "base", "protectTo"}
        self.assertEqual(set(self.report["methods"]), expected)
        self.assertEqual({m for m, _, _, _, _ in self.vcs}, expected)
        self.assertTrue(any("mmap" in p for p in self.report["external_preconditions"]))
        self.assertIn("procStatusKb", self.report["uncovered"])
        lines = self.raw.decode().splitlines()
        for method, line, kind, _, _ in self.vcs:
            self.assertGreater(line, 0)
            if kind == "release all owned bytes":
                self.assertIn("std.posix.munmap", lines[line-1])
            if method == "protectTo" and kind == "mprotect refusal retained grant":
                self.assertIn("if (!granted)", lines[line-1])

    def test_grants_and_repeated_release(self):
        claims = {kind: (facts, goal) for _, _, kind, facts, goal in self.vcs}
        self.assertIn("size != 0", claims["acquire ownership"][0])
        self.assertEqual(claims["new grant extent"][1], "issued + size - released == size")
        self.assertIn("reserved != 0", claims["release live mapping"][0])
        self.assertEqual(claims["release live mapping"][1], "released < issued")
        self.assertEqual(claims["release all owned bytes"][1], "reserved == issued - released")
        self.assertIn("reserved == 0", claims["skip only when empty"][0])
        self.assertEqual(claims["no ownership after release"][1], "released + reserved + 0 == issued")
        self.assertIn("repeat unmap skips release", claims)

    def test_failure_edges(self):
        failures = [k for _, _, k, _, _ in self.vcs]
        self.assertEqual(failures.count("map error no outstanding bytes"), 3)
        for path in ("oversize error", "eager error", "protection error", "mprotect refusal",
                     "unsupported decommit", "unaligned refusal", "replacement refusal"):
            for resource in ("grant", "prefix", "items"):
                self.assertIn(path + " retained " + resource, failures)
        self.assertIn("retry smaller", failures)
        self.assertIn("retry after refusal", failures)

    def test_rounded_and_saturated_growth(self):
        granule = 65536
        largest = (2**64 - 1) // granule * granule
        # Choose the rounded request, ordinary doubled capacity, and clipped
        # candidate in turn. The last case saturates the usize multiplication.
        goals = [(fs, goal) for _, _, k, fs, goal in self.vcs if k == "saturating selection"]
        self.assertEqual(len(goals), 3)
        for cap, required, reserved in [(0, 1, granule), (2*granule, 2*granule+1, 8*granule),
                                         (3*granule, 3*granule+1, 4*granule),
                                         (largest-granule, largest, largest)]:
            exact = (required + granule - 1) // granule * granule
            env = dict(cap=cap, exact=exact, reserved=reserved)
            applicable = [g for fs, g in goals if all(evaluate(f, env) for f in fs)]
            self.assertEqual(len(applicable), 1)
            self.assertTrue(evaluate(applicable[0], env))
            env.update(length=cap, dirty=cap, required=required, units=reserved//granule,
                       blocks=exact//granule, base=4096, issued=reserved, released=0)
            for _, _, kind, facts, goal in self.vcs:
                if kind in ("alignment addition", "round up", "round within reservation"):
                    self.assertTrue(all(evaluate(f, env) for f in facts))
                    self.assertTrue(evaluate(goal, env))

    def test_aligned_ranges_and_clamps(self):
        for method in ("decommit", "protectTo"):
            spans = [goal for m, _, k, _, goal in self.vcs if m == method and k == "page length"]
            self.assertEqual({int(g.split()[-1]) for g in spans}, {4096, 16384, 65536})
        for _, _, kind, _, goal in self.vcs:
            if kind in ("clamp dirty", "clamp length", "no exposure on shrink"):
                for keep in (0, 4096, 16384):
                    self.assertTrue(evaluate(goal, dict(keep=keep, length=65536, dirty=2048)))

    def test_source_operands(self):
        for old, new, formula in [
            (b"list.capacity *| 2", b"list.capacity *| 3", "cap * 3"),
            (b"required <= list.capacity", b"required < list.capacity", "required < cap"),
            (b"keep >= self.list.capacity", b"keep > self.list.capacity", "keep > cap"),
        ]:
            with self.subTest(change=new):
                _, vcs = read(self.raw.replace(old, new))
                self.assertNotEqual(vcs, self.vcs)
                self.assertTrue(any(formula in s for *_, fs, goal in vcs for s in [*fs, goal]))

    def test_layout_and_comments(self):
        report, vcs = read((b"// Reservation.map() { }\n" + self.raw).replace(b"\n", b"\r\n"))
        self.assertEqual(report, self.report)
        self.assertEqual(vcs, [(m, line+1, k, fs, g) for m, line, k, fs, g in self.vcs])

    def test_unsupported_edits_publish_nothing(self):
        for old, new in [
            (b"self.list = .empty;", b"self.list = std.ArrayList(u8).empty;"),
            (b"catch return false;", b"catch { return false; };"),
            (b"std.posix.munmap(", b"releaseMapping("),
            (b"std.os.linux.mprotect(", b"protect("),
            (b"self.list.capacity = target;", b"self.list.capacity = target + 0;"),
        ]:
            observed = []
            with self.subTest(change=new), self.assertRaises(Unsupported):
                analyze(self.raw.replace(old, new), lambda *vc: observed.append(vc))
            self.assertFalse(observed)


if __name__ == "__main__":
    project = Path(sys.argv.pop(1))
    unittest.main(verbosity=2)
