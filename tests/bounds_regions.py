"""Source and summary checks for shared memory predicates."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler.bounds_regions import analyze, OPS
from compiler.regions import Obligation


def capture(raw):
    vcs = []
    report = analyze(raw, lambda *vc: vcs.append(vc))
    return report["methods"], {(name, kind): (facts, goal) for name, line, kind, facts, goal in vcs}


class Bounds(unittest.TestCase):
    def test_access_contract(self):
        methods, vcs = capture(source)
        self.assertEqual(len(methods), 5)
        for name in ("checkMemoryBoundsRef", "checkMemoryBoundsFast"):
            self.assertEqual(vcs[name, "success"][1], "offset + size <= limit")
            self.assertEqual(vcs[name, "rejection"][1], "offset + size > limit")
        self.assertEqual(vcs["checkMemoryBoundsFast", "handler usable offset"][1], "offset <= limit - size")
        self.assertIn("offset + size > 18446744073709551615", vcs["checkMemoryBoundsRef", "carry rejected"][0])
        for facts, goal in vcs.values():
            Obligation.make(facts, goal)

    def test_operand_is_read(self):
        old = b"return offset <= @as(u256, memory_limit - size);"
        _, changed = capture(source.replace(old, old.replace(b"<=", b"<"), 1))
        self.assertIn("offset < limit - size", changed["checkMemoryBoundsFast", "success"][0])
        _, changed = capture(source.replace(b"(n + 31) &", b"(n + 30) &", 1))
        self.assertIn("n + 30", changed["alignUp32", "covers input"][1])

    def test_requires_the_shift_rule(self):
        with self.assertRaisesRegex(ValueError, "expected 5"):
            capture(source.replace(b"@as(u64, byte_size) + 31) >> 5", b"@as(u64, byte_size) + 31) >> 6", 1))


if __name__ == "__main__":
    source = (Path(sys.argv.pop(1)) / OPS).read_bytes()
    unittest.main(verbosity=2)
