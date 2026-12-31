"""Check the bytecode reader on original Guillotine files and changed operands."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler.bytecode_regions import BYTECODE, OPS, analyze
from compiler.capture import Unsupported

BUILDER = "buildBitmapsAndValidateWithLengthAndTracer"


def collect(raw, ops):
    claims = []
    report = analyze(raw, lambda *claim: claims.append(claim), ops)
    return report, claims


class BytecodeRegions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = (checkout / BYTECODE).read_bytes()
        cls.ops = (checkout / OPS).read_bytes()
        cls.report, cls.claims = collect(cls.raw, cls.ops)

    def cases(self, name, kind):
        found = [(facts, goal) for m, _, k, facts, goal in self.claims if (m, k) == (name, kind)]
        self.assertTrue(found, (name, kind))
        return found

    def test_source_scope(self):
        self.assertEqual(set(self.report["methods"]), {c[0] for c in self.claims})
        self.assertEqual(len(self.report["methods"]), 42)
        self.assertEqual(self.report["sources"], {"codeFitsPc": OPS})
        self.assertIn("fusionAt", self.report["uncovered"])
        self.assertIn("pretty_print", self.report["uncovered"])
        self.assertIn("get_unsafe", " ".join(self.report["external_preconditions"]))
        self.assertTrue(self.report["limits"])
        for m, line, kind, _, _ in self.claims:
            raw = self.ops if m == "codeFitsPc" else self.raw
            self.assertLessEqual(line, raw.count(b"\n") + 1)
            self.assertGreater(line, 0, kind)

    def test_pc_headroom(self):
        (facts, goal), = self.cases("codeFitsPc", "pc-headroom")
        self.assertEqual(facts, ["maxpc >= 33", "length <= maxpc - 33"])
        self.assertEqual(goal, "length + 33 <= maxpc")
        _, changed = collect(self.raw, self.ops.replace(b"pc_headroom: u32 = 33", b"pc_headroom: u32 = 32"))
        self.assertIn(["maxpc >= 32", "length <= maxpc - 32"],
                      [facts for _, _, kind, facts, _ in changed if kind == "pc-headroom"])
        self.assertIn((["pc < length"], "pc < length"), self.cases("get", "code-read-index"))
        (facts, _), = self.cases("getNextPc", "next-fits")
        self.assertIn("pc <= length", facts)
        self.assertIn("size <= 33", facts)

    def test_native_read_uses_full_width(self):
        for size, (facts, goal) in zip((8, 32), self.cases("pushValueIn", "push-window-extent")):
            self.assertIn(f"length >= {size}", facts)
            self.assertIn(f"first <= length - {size}", facts)
            self.assertEqual(goal, f"first + {size} <= length")
        (facts, goal), = self.cases("pushValueIn", "push2-extent")
        self.assertIn("first + 2 <= length", facts)
        self.assertEqual(goal, "first + 2 <= length")

    def test_slow_and_typed_reads(self):
        (facts, goal), = self.cases("pushValueSlow", "padded-destination-extent")
        self.assertIn("available <= size", facts)
        self.assertEqual(goal, "32 - size + available <= 32")
        (facts, goal), = self.cases("pushValueSlow", "padded-source-extent")
        self.assertIn("available <= length - first", facts)
        self.assertEqual(goal, "first + available <= length")
        (facts, _), = self.cases("pushValueSlow", "wide-index-add")
        self.assertIn("i < size", facts)
        self.assertIn(f"first + size <= {2**64}", facts)
        for method in ("readPushValue", "readPushValueN"):
            (facts, goal), = self.cases(method, "push-byte-index")
            self.assertIn("pc + 1 + size <= length", facts)
            self.assertIn("i < pc + 1 + size", facts)
            self.assertEqual(goal, "i < length")

    def test_initialized_bitmap_induction(self):
        self.assertEqual(self.cases(BUILDER, "sentinel-initialized"), [(["slot < 1"], "slot == 0")])
        (facts, goal), = self.cases(BUILDER, "suffix-initialized")
        self.assertIn("upto <= slot", facts)
        self.assertIn("slot < length", facts)
        self.assertEqual(goal, "upto < length")
        for prop in ("push-data-filled", "push-data-coverage", "push-count", "push-progress", "push-prefix"):
            (facts, _), = self.cases(BUILDER, prop)
            self.assertIn("available <= upto - i - 1", facts)
            self.assertIn("nextpc == i + 1 + available", facts)
            self.assertIn("jumps <= ops", facts)
            self.assertIn("ops <= i", facts)
        (facts, goal), = self.cases(BUILDER, "ordinary-coverage")
        self.assertIn("slot < i + 1", facts)
        self.assertEqual(goal, "slot == i")
        (facts, goal), = self.cases(BUILDER, "initialized-prefix")
        self.assertIn("i >= upto", facts)
        self.assertIn("slot < upto", facts)
        self.assertEqual(goal, "slot < i")

    def test_jump_scan_and_iterator(self):
        (facts, goal), = self.cases("analyzeJumpDests", "push-skip-fits")
        self.assertIn("i < length", facts)
        self.assertEqual(goal, "i + (1 + (opcode - 95)) <= maxpc")
        (facts, goal), = self.cases("Iterator.next", "iterator-bitmap-index")
        self.assertIn("pc < bitmap", facts)
        self.assertEqual(goal, "pc < bitmap")
        (facts, _), = self.cases("Iterator.next", "compare_jumpi-fits")
        self.assertIn("pc + width <= length", facts)
        (facts, _), = self.cases("secondPushStartsHigherFusion", "fold5-sub-index")
        self.assertIn("fourth + 1 < length", facts)
        (facts, _), = self.cases("Iterator.blockInfoIn", "scan-fits")
        self.assertIn("width <= 33", facts)

    def test_bit_scans(self):
        (facts, goal), = self.cases("countBitsInRange", "count-byte-index")
        self.assertIn("i < last", facts)
        self.assertIn("last <= length", facts)
        self.assertEqual(goal, "i < length")
        (facts, _), = self.cases("findNextSetBit", "result-fits")
        self.assertIn("bit < 8", facts)
        self.assertIn(f"8 * length <= {2**64 - 1}", facts)

    def test_changes_reach_obligations(self):
        for old, new, expected in (
            (b"first + 2 <= code.len", b"first + 2 < code.len", "first + 2 < length"),
            (b"code[first..][0..8]", b"code[first..][0..7]", "first + 7 <= length"),
            (b"bytes[32 - size ..]", b"bytes[31 - size ..]", "size <= 31"),
            (b"@memset(bitmap[i + 1 .. push_end]", b"@memset(bitmap[i + 2 .. push_end]", "i + 2 <= slot"),
            (b"i + 1 + available;", b"i + 2 + available;", "nextpc == i + 2 + available"),
            (b"self.packed_bitmap[0] = zero_bits;", b"self.packed_bitmap[1] = zero_bits;", "1 < 1"),
            (b"iterator.pc += 3;", b"iterator.pc += 4;", "pc + (4) <= maxpc"),
            (b"return i * 8 + bit;", b"return i * 9 + bit;", f"i * 9 + bit <= {2**64 - 1}"),
        ):
            with self.subTest(change=new):
                _, changed = collect(self.raw.replace(old, new, 1), self.ops)
                self.assertNotEqual(changed, self.claims)
                self.assertTrue(any(expected in fs or expected == g for *_, fs, g in changed))

    def test_reject_unrecognized_effects(self):
        for old, new in (
            (b"const runtime_code = code;", b"const runtime_code = code[1..];"),
            (b"return self.runtime_code[index];", b"return self.runtime_code[pc];"),
            (b"var bytes: [32]u8 = @splat(0);", b"var bytes: [32]u8 = undefined;"),
            (b"self.packed_bitmap = bitmap;", b"self.packed_bitmap = another;"),
            (b"bitmap[i] = bits;", b""),
            (b"self.allocator.free(self.packed_bitmap);", b""),
            (b"self.get_unsafe(@intCast(i))", b"self.get_unsafe(0)"),
            (b"return self.packed_bitmap[pc]", b"return self.packed_bitmap[0]"),
            (b"iterator.pc += ij.original_length;", b"iterator.pc += 2;"),
        ):
            with self.subTest(change=old):
                pending = []
                change = self.raw.replace(old, new, 1)
                self.assertNotEqual(change, self.raw)
                with self.assertRaises(Unsupported):
                    analyze(change, lambda *item: pending.append(item), self.ops)
                self.assertFalse(pending)
        with self.assertRaises(Unsupported):
            collect(self.raw, self.ops.replace(b"pc_max - pc_headroom;", b"pc_max;"))

    def test_comments_retain_source_locations(self):
        raw = (b"// pub fn get() void {}\n" + self.raw).replace(b"\n", b"\r\n")
        report, claims = collect(raw, self.ops)
        self.assertEqual(report, self.report)
        self.assertEqual(claims, [(m, n + int(m != "codeFitsPc"), k, facts, g)
                                  for m, n, k, facts, g in self.claims])


if __name__ == "__main__":
    checkout = Path(sys.argv.pop(1))
    unittest.main(verbosity=2)
