"""The frame proof starts with the ordinary Zig sources of the selected checkout."""
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler.frame_regions import analyze, CORE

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
