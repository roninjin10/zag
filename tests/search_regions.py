"""Exercise the source-to-obligation boundary on a real Guillotine checkout."""
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler.capture import Unsupported
from compiler.search_regions import analyze


def read(raw):
    obligations = []
    report = analyze(raw, lambda *vc: obligations.append(vc))
    return report, obligations


class SearchRegions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = (project / "src/core/verified_ops.zig").read_bytes()
        cls.report, cls.vcs = read(cls.raw)

    def test_access_coverage(self):
        report = json.loads(json.dumps(self.report))
        self.assertEqual(set(report["methods"]),
                         {"isValidJumpdestBytes", "bsearchJumpTableU32", "copyEvmBytes"})
        self.assertTrue(report["external_preconditions"])
        self.assertTrue(report["limits"])
        lines = self.raw.decode().splitlines()
        accesses = [(kind, lines[line-1].strip(), goal)
                    for _, line, kind, _, goal in self.vcs if kind.startswith(("read", "write"))]
        self.assertCountEqual(accesses, [
            ("read code", "const op = code[pc];", "pc < len"),
            ("read pcs", "const entry = pcs[mid];", "mid < len"),
            ("read src", "dst[i] = src[i];", "i < len"),
            ("write dst", "dst[i] = src[i];", "i < len"),
            ("read code byte range", "const op = code[pc];", "code_base + pc * 1 + 1 <= 18446744073709551616"),
            ("read pcs byte range", "const entry = pcs[mid];", "pcs_base + mid * 4 + 4 <= 18446744073709551616"),
            ("read src byte range", "dst[i] = src[i];", "src_base + i * 1 + 1 <= 18446744073709551616"),
            ("write dst byte range", "dst[i] = src[i];", "dst_base + i * 1 + 1 <= 18446744073709551616"),
        ])

    def test_induction_and_progress(self):
        for method, count in zip(self.report["methods"], [2, 2, 1]):
            kinds = [k for m, _, k, _, _ in self.vcs if method == m]
            self.assertIn("initial invariant", kinds)
            self.assertIn("preserve invariant", kinds)
            self.assertEqual(kinds.count("progress"), count)
        for _, _, kind, facts, _ in self.vcs:
            if kind != "initial invariant":
                self.assertTrue({"pc == 0", "lo == 0", "hi == len", "i == 0"}.isdisjoint(facts))

    def test_push_control_flow(self):
        facts_for = {goal: facts for _, _, _, facts, goal in self.vcs}
        self.assertIn("op >= 96", facts_for["96 <= op"])
        self.assertIn("op <= 127", facts_for["96 <= op"])
        step = facts_for["(pc + step) <= len"]
        self.assertIn("step <= (len - pc)", step)
        self.assertIn("step == (push_len + 1)", step)
        self.assertIn("push_len == ((op - 96) + 1)", step)
        self.assertIn("pc < len", step)
        self.assertNotIn("op >= 96", facts_for["(pc + 1) <= len"])
        self.assertIn("(pc + step) <= 18446744073709551615", facts_for)

    def test_halving_and_both_search_branches(self):
        search = [(kind, facts, goal) for method, _, kind, facts, goal in self.vcs
                  if method == "bsearchJumpTableU32"]
        goals = {goal for _, _, goal in search}
        self.assertTrue({"lo <= hi", "1 < 64", "mid < len", "(mid + 1) <= hi",
                         "lo <= mid", "hi - (mid + 1) < hi - lo", "mid - lo < hi - lo"} <= goals)
        for kind, facts, _ in search:
            if kind.startswith("read") or kind == "progress":
                self.assertIn("lo < hi", facts)
                self.assertIn("hi <= len", facts)
                self.assertIn("mid == (lo + ((hi - lo) // 2))", facts)
                self.assertIn("len * 4 <= 18446744073709551615", facts)

    def test_source_operands_drive_vcs(self):
        # Alternative search split and equivalent reorderings exercise the
        # operand reader independently of any acceptance by the proof kernel.
        for old, new, expected in [
            (b"((hi - lo) >> 1)", b"((hi - lo) >> 2)", "mid == (lo + ((hi - lo) // 4))"),
            (b"pc += step;", b"pc = step + pc;", "(step + pc) <= len"),
            (b"while (pc < len)", b"while (len > pc)", "len > pc"),
            (b"dst[i] = src[i];", b"dst[i] = src[i + 0];", "(i + 0) < len"),
        ]:
            with self.subTest(change=new):
                _, vcs = read(self.raw.replace(old, new))
                self.assertNotEqual(vcs, self.vcs)
                self.assertTrue(any(expected in facts or expected == goal for _, _, _, facts, goal in vcs))

    def test_layout_and_non_code(self):
        extra = b'const caption = "fn bsearchJumpTableU32() { }"; // fn copyEvmBytes() {}\n'
        report, vcs = read((extra + self.raw).replace(b"\n", b"\r\n"))
        self.assertEqual(report, self.report)
        self.assertEqual(vcs, [(m, n+1, k, fs, g) for m, n, k, fs, g in self.vcs])

    def test_only_complete_unique_leaf_bodies(self):
        for old, new in [
            (b"dst[i] = src[i];", b"dst[i] = identity(src[i]);"),
            (b"dst[i] = src[i];", b"dst[i] = src[i]; return;"),
            (b"pcs: [*]const u32", b"pcs: [*]const u64"),
            (b"pub inline fn copyEvmBytes", b"pub inline fn otherCopy"),
        ]:
            with self.subTest(change=new), self.assertRaises(Unsupported):
                read(self.raw.replace(old, new))
        with self.assertRaises(Unsupported):
            read(self.raw + self.raw)


if __name__ == "__main__":
    project = Path(sys.argv.pop(1))
    unittest.main(verbosity=2)
