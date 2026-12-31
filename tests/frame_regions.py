"""The frame proof starts with the ordinary Zig sources of the selected checkout."""
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler.frame_regions import analyze, Checker, CORE

class Frame(unittest.TestCase):
    def setUp(self):
        self.src = {f: (project / "src/core" / f).read_bytes() for f in CORE}

    def test_frame(self):
        obligations = []
        r = analyze(self.src, lambda *x: obligations.append(x))
        self.assertIn("evmRun", r["methods"])
        self.assertIn("stepDataOps", r["methods"])
        self.assertIn("markJumpDests", r["methods"])
        self.assertTrue(any(f == 'memmoveBytes' and 'write' in k for f, _, k, _, _ in obligations))
        self.assertTrue(any(f == 'evmRun' and 'invariant' in k for f, _, k, _, _ in obligations))

    def test_helper_read_contracts(self):
        c = Checker(self.src, lambda *args: None)
        self.assertEqual(c.start("memmoveBytes")[0].initialized["mem"], "(src_off + size)")
        self.assertEqual(c.start("storeBeWord")[0].initialized["mem"], "0")
        self.assertEqual(c.start("copyFromBufZeroPadded")[0].initialized["dst"], "0")
        self.assertEqual(c.start("markJumpDests")[0].initialized["valid_jd"], "0")

    def test_initialized_ranges(self):
        obs = []
        r = analyze(self.src, lambda *args: obs.append(args))
        checks = {(name, kind) for name, _, kind, _, _ in obs}
        for name in ("stepMemory", "evmStep", "evmRun"):
            for result in ("ret", "revert"):
                self.assertIn((name, result + " initialized range"), checks)
        for name in ("markJumpDests", "chargeGasAndGrowMem"):
            for kind in ("entry initialized", "induction initialized", "exit initialized"):
                self.assertIn((name, "loop " + kind), checks)
        self.assertIn(("evmRun", "reentry initialized stack"), checks)
        self.assertIn(("evmRun", "reentry initialized mem"), checks)
        self.assertEqual(sorted(t["theorem"] for t in r["loop_traces"].values()),
                         ["Backward", "Forward", "ZeroFill", "ZeroFill"])

    def test_trace_requires_same_loop_semantics(self):
        f = "verified_evm_mem.zig"
        self.src[f] = self.src[f].replace(b"mem[i] = 0;", b"mem[i] = 1;", 1)
        with self.assertRaisesRegex(ValueError, "zero-fill trace"):
            analyze(self.src, lambda *args: None)

    def test_source_dependency(self):
        def goals():
            data = []
            analyze(self.src, lambda *x: data.append(x))
            return data
        f = 'verified_evm_mem.zig'
        before = goals()
        self.src[f] = self.src[f].replace(b'i < 32)', b'i < 31)', 1)
        self.assertNotEqual(goals(), before)

if __name__ == "__main__":
    project = Path(sys.argv.pop(1))
    unittest.main(verbosity=2)
