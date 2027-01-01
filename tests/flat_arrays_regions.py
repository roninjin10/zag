"""Caller checks for the original flat memory tests, including failed premises."""
from collections import Counter
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler import caller_contracts as cc, flat_arrays as a, regions as r


def evaluate(term):
    if type(term) is int:
        return term
    op, x, y = term
    if op != "add":
        raise ValueError(op)
    return evaluate(x) + evaluate(y)


def valid(vc):
    op, x, y = vc.conclusion
    return r.PREDICATES[op](evaluate(x), evaluate(y))


class Arrays(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = {n: (project / "src/core" / n).read_bytes() for n in a.CORE}

    def read(self, before=None, after=None):
        files = self.files.copy()
        path = a.CORE[1]
        if before:
            raw = files[path]
            start = raw.index(a.GROW.encode())
            self.assertIn(before, raw[start:])
            files[path] = raw[:start] + raw[start:].replace(before, after, 1)
        goals = []

        def emit(name, line, kind, facts, goal):
            goals.append((name, line, kind, r.Obligation.make(facts, goal)))

        return a.analyze(files, emit), goals

    def test_verified_call_sites(self):
        profile, goals = self.read()
        self.assertEqual(profile["external_preconditions"], [])
        lines = self.files[a.CORE[1]].splitlines()
        self.assertEqual(set(profile["declaration_lines"]), {a.GROW, a.BYTES})
        for name, at in profile["declaration_lines"].items():
            self.assertTrue(lines[at - 1].startswith(name.encode()))
        pending = [(n, l, k, i, None) for i, (n, l, k, _) in enumerate(goals)]
        bound = cc.bind({a.PATH: self.files[a.CORE[1]]}, "arrays", profile["sources"], pending,
                        profile["caller_contracts"])
        self.assertEqual(Counter(e["callee"] for e in bound), Counter(
            chargeGas=2, haltError=1, chargeGasAndGrowMem=4, storeBeWord=1,
            loadBeWord=3, copyFromBufZeroPadded=2, memmoveBytes=2))
        for _, _, kind, vc in goals:
            if kind.startswith("byte address"):
                continue  # Universal address lemma, checked by the region prover.
            if vc.variables:
                self.assertIn(vc.conclusion, vc.assumptions)
            else:
                self.assertTrue(valid(vc), (kind, vc))
        self.assertTrue(any(vc.conclusion == ("le", 2**256-1, 2**256-1)
                            for *_, vc in goals))

    def test_extent_and_read_bounds(self):
        for old, new, kind in (
            (b"[reg_count]u64", b"[9]u64", "requires chargeGas capacity regs"),
            (b"[reg_count]u64", b"[4]u64", "write regs"),
            (b"[128]u8", b"[96]u8", "requires chargeGasAndGrowMem capacity mem"),
            (b"mem[0..64]", b"mem[0..129]", "slice capacity mem"),
            (b"mem[64]", b"mem[128]", "initialized read mem"),
            (b"storeBeWord(&mem, 0", b"storeBeWord(&mem, 33", "requires storeBeWord input"),
            (b"mem.len, 0, 32", b"mem.len, 0, 33", "requires loadBeWord input"),
            (b"&mem, mem.len", b"&mem, 65", "requires loadBeWord initialized buf"),
            (b"&src, src.len", b"&src, 5", "requires copyFromBufZeroPadded initialized src"),
            (b"dst: [8]u8", b"dst: [5]u8", "requires copyFromBufZeroPadded input"),
            (b"dst[0..6]", b"dst[7..6]", "slice order dst"),
            (b"dst[0..6]", b"dst[0..9]", "initialized slice dst"),
            (b"&buf, 2, 0, 4", b"&buf, 5, 0, 4", "requires memmoveBytes input"),
            (b"&buf, 2, 0, 4", b"&buf, 2, 5, 4", "requires memmoveBytes initialized mem"),
        ):
            with self.subTest(change=new):
                _, goals = self.read(old, new)
                self.assertTrue(any(k == kind and not vc.variables and not valid(vc)
                                    for _, _, k, vc in goals))

    def test_no_assumption_from_expected_values(self):
        _, original = self.read()
        for old, new in (
            (b"Status.running,", b"Status.out_of_gas,"),
            (b"@as(u64, 64),", b"@as(u64, 300),"),
            (b"@as(u256, 0x37380000)", b"@as(u256, 1)"),
            (b"&[_]u8{ 0xbe", b"&[_]u8{ 0x00"),
        ):
            self.assertEqual(self.read(old, new)[1], original)
        lengths = [vc for _, _, kind, vc in original if kind == "requires chargeGasAndGrowMem initialized mem"]
        self.assertEqual(lengths[0].conclusion, ("le", 0, 128))
        self.assertEqual([v.conclusion for v in lengths[1:]], [("le", "x0", 128)] * 3)

    def test_reject_unmodeled_effects(self):
        for old, new in (
            (b"@splat(0xAA)", b"undefined"),
            (b"@splat(0xAA)", b"@splat(256)"),
            (b"std.math.maxInt(u256)", b"val"),
            (b"chargeGas(&regs, 40)", b"chargeGas(&mem, 40)"),
            (b"&dst, 0, &src", b"&src, 0, &dst"),
            (b"&dst, 0, &src", b"&dst, 0, &dst"),
            (b"&buf, 2, 0, 4", b"&buf, 2, 0, 4); memmoveBytes(&buf, 2, 0, 4"),
            (b"@as(u8, 0xAA)", b"@as(u8, mem[200])"),
        ):
            with self.subTest(change=new), self.assertRaises(ValueError):
                self.read(old, new)


if __name__ == "__main__":
    project = Path(sys.argv.pop(1))
    unittest.main(verbosity=2)
