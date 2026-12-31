"""Check guard translation and boundaries on the production Zig declarations."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler.capture import Unsupported
from compiler.guard_regions import analyze, OPS


def read(raw):
    claims = []
    report = analyze(raw, lambda *vc: claims.append(vc))
    return report, claims


class GuardRegions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = (project / OPS).read_bytes()
        cls.report, cls.claims = read(cls.raw)

    def test_coverage(self):
        self.assertEqual(len(self.report["methods"]), 10)
        self.assertEqual(set(self.report["methods"]), {row[0] for row in self.claims})
        self.assertTrue(self.report["limits"])
        self.assertTrue(self.report["external_preconditions"])
        for wrapper in ("Ref", "Fast", "Span"):
            kinds = {k for m, _, k, _, _ in self.claims if m == "blockStackGuard" + wrapper}
            self.assertTrue({"initialized_input", "peak_capacity"} <= kinds)

    def test_wrapping_subtraction(self):
        for variant, cond in [("Fast", "delta <= cap - needed"), ("Span", "delta < span")]:
            subject = "blockStackGuard" + variant + "Code"
            paths = {k: (f, g) for m, _, k, f, g in self.claims if m == subject}
            direct, wrapped = paths["direct_enough"][0], paths["wrapped_enough"][0]
            self.assertIn("delta == size - minimum", direct)
            self.assertIn("size >= minimum", direct)
            self.assertIn("size < minimum", wrapped)
            self.assertIn("delta == size + 4294967296 - minimum", wrapped)
            self.assertIn(cond, wrapped)
            self.assertEqual(paths["wrapped_enough"][1], "size >= minimum")
            self.assertEqual(paths["wrapped_then_underflow"][1], "size < minimum")

    def test_span_composition(self):
        paths = [facts for _, _, k, facts, _ in self.claims if k == "span_accepts"]
        self.assertEqual(len(paths), 2)
        self.assertIn("span == 0", paths[0])
        self.assertIn("span == cap - needed + 1", paths[1])
        for facts in paths:
            self.assertIn("cap < 65535", facts)
            self.assertIn("size - minimum < span", facts)
        self.assertIn("span <= 65535", {g for m, _, _, _, g in self.claims if m == "blockEntrySpan"})

    def test_capacity_and_jump(self):
        cases = {k: (f, g) for m, _, k, f, g in self.claims if m == "checkedCapacityAdd"}
        self.assertIn("carry == 1", cases["carry_end"][0])
        self.assertIn("carry == 0", cases["carry_end"][0])
        self.assertEqual(cases["exact_sum"][1], "low == used + length")
        self.assertEqual(cases["exact_end"][1], "used + length <= limit")
        fit, = [f for _, _, k, f, _ in self.claims if k == "fits_pc"]
        self.assertIn("length <= pcmax + 1", fit)
        self.assertIn("dest < length", fit)

    def test_operands_change_the_proof(self):
        for old, new, kind, expected in [
            (b"size -% min_u <=", b"size -% min_u <", "wrapped_enough", "delta < cap - needed"),
            (b"stack_capacity - needed + 1", b"stack_capacity - needed + 2", "span_cast", "span == cap - needed + 2"),
            (b"sum[0] > limit", b"sum[0] >= limit", "exact_end", "low < limit"),
            (b"dest < @as(u256, dense_len)", b"dest <= @as(u256, dense_len)", "fits_pc", "dest <= length"),
        ]:
            with self.subTest(change=new):
                _, changed = read(self.raw.replace(old, new))
                self.assertNotEqual(changed, self.claims)
                self.assertTrue(any(k == kind and expected in fs for _, _, k, fs, _ in changed))

    def test_closed_shapes(self):
        for old, new in [
            (b"ok = 0,", b"ok = 3,"),
            (b"size -% min_u", b"size - min_u"),
            (b"blockStackGuardRefCode(size,", b"other(size,"),
            (b"return sum[0];", b"return sum[1];"),
            (b"const dest_pc: u32", b"const dest_pc: u16"),
        ]:
            with self.subTest(change=new):
                seen = []
                with self.assertRaises(Unsupported):
                    analyze(self.raw.replace(old, new), lambda *vc: seen.append(vc))
                self.assertFalse(seen)


if __name__ == "__main__":
    project = Path(sys.argv.pop(1))
    unittest.main(verbosity=2)
