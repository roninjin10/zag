"""Check memory.zig source admission and the exact arithmetic sent to Zag."""
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler.capture import Unsupported
from compiler.word_regions import analyze


def collect(raw):
    claims = []
    report = analyze(raw, lambda *claim: claims.append(claim))
    return report, claims


class WordRegions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = (source / "src/memory/memory.zig").read_bytes()
        cls.report, cls.claims = collect(cls.raw)

    def cases(self, method, kind):
        cases = [(facts, goal) for m, _, k, facts, goal in self.claims if (m, k) == (method, kind)]
        self.assertTrue(cases, (method, kind))
        return cases

    def test_scope(self):
        report = json.loads(json.dumps(self.report))
        self.assertEqual(set(report["methods"]), {m for m, *_ in self.claims})
        self.assertIn("deinit", report["uncovered"])
        self.assertIn("unchecked", " ".join(report["external_preconditions"]))
        self.assertIn("ownership", " ".join(report["limits"]))
        self.assertEqual(set(report["methods"]), {
            "loadWordBigEndian", "storeWordBigEndian", "sync", "size_internal",
            "word_in_bounds", "word_ptr_unchecked", "word_ptr_in_bounds",
            "byte_in_bounds", "byte_ptr_unchecked", "byte_ptr_in_bounds",
            "get_slice", "get_slice_internal", "get_byte", "get_u256", "get_u256_evm",
            "growWithinCapacityForWordWrite", "growWithinCapacityZeroed", "zeroHorizon",
            "growBuffer", "ensure_capacity", "reserveTotal", "upgradeInline",
            "extendUninit", "copyPaddedGrowing", "set_data", "set_data_evm", "clear",
            "bytes_to_u256", "u256_to_bytes",
        })

    def test_location_and_limb_partition(self):
        lines = self.raw.decode().splitlines()
        for method in ("loadWordBigEndian", "storeWordBigEndian"):
            spans = [(lines[line - 1], goal) for m, line, kind, _, goal in self.claims
                     if m == method and kind == "limb-width"]
            self.assertEqual(len(spans), 4)
            for i, (text, goal) in enumerate(spans):
                self.assertIn(f"bytes[{i * 8}..{i * 8 + 8}]", text)
                self.assertEqual(goal, f"{i * 8} + 8 == {i * 8 + 8}")
            self.assertEqual(len(self.cases(method, "limb-address")), 4)

    def test_composed_pointer_guards(self):
        for name, width, flat, check, success in (
            ("word", 32, "offset < (total - checkpoint) - 31",
             "total >= checkpoint + 32", "offset <= total - checkpoint - 32"),
            ("byte", 1, "offset < (total - checkpoint)",
             "total > checkpoint", "offset < total - checkpoint"),
        ):
            for mode, preds in (("flat", [flat]), ("buffer", [check, success])):
                (facts, goal), = self.cases(name + "_ptr_in_bounds", mode + "-call")
                self.assertEqual(goal, f"checkpoint + offset + {width} <= total")
                self.assertTrue(set(preds) <= set(facts))
                (facts, goal), = self.cases(name + "_ptr_in_bounds", mode + "-truncate")
                self.assertEqual(goal, f"offset <= {2**64 - 1}")
                self.assertTrue(set(preds) <= set(facts))
                self.assertNotIn(goal, facts)
            (facts, _), = self.cases(name + "_ptr_unchecked", "truncate-exact")
            self.assertIn(f"offset + {width} <= total - checkpoint", facts)

    def test_checked_slices_include_empty_range(self):
        for name in ("get_slice", "get_slice_internal"):
            (facts, goal), = self.cases(name, "slice-extent")
            self.assertIn("checkpoint <= total", facts)
            self.assertIn("offset + size <= total - checkpoint", facts)
            self.assertIn(f"offset + size <= {2**64 - 1}", facts)
            self.assertNotIn("size > 0", facts)
            self.assertEqual(goal, "checkpoint + offset + size <= total")

    def test_growth_and_copy(self):
        for method in ("growBuffer", "extendUninit", "growWithinCapacityZeroed",
                       "growWithinCapacityForWordWrite"):
            (facts, _), = self.cases(method, "round-up")
            operand = "offset + 32" if method.endswith("WordWrite") else "requested"
            self.assertIn(f"aligned == (({operand} + 31) // 32) * 32", facts)
        gaps = self.cases("growWithinCapacityForWordWrite", "fixed-gap-write")
        self.assertEqual(len(gaps), 2)
        for (facts, goal), size in zip(gaps, (32, 64)):
            self.assertIn(f"gapend - total == {size}", facts)
            self.assertIn("horizon <= aligned", facts)
            self.assertEqual(goal, f"total + {size} <= capacity")
        for label in ("pool", "mapping", "heap"):
            (facts, goal), = self.cases("upgradeInline", label + "-destination")
            self.assertIn("requested > capacity", facts)
            self.assertIn("requested <= extent", facts)
            self.assertEqual(goal, "total <= extent")
        (facts, goal), = self.cases("copyPaddedGrowing", "source-read")
        self.assertIn("src < available", facts)
        self.assertIn("count <= available - src", facts)
        self.assertEqual(goal, "src + count <= available")

    def test_vector_loop_checks_test_before_assuming_guard(self):
        (facts, _), = self.cases("set_data_evm", "loop-test")
        self.assertIn("index <= size", facts)
        self.assertNotIn("index + width <= size", facts)
        (facts, goal), = self.cases("set_data_evm", "vector-write")
        self.assertIn("index + width <= size", facts)
        self.assertEqual(goal, "checkpoint + offset + index + width <= total")
        self.assertEqual(len(self.cases("set_data_evm", "copy-extent")), 3)

    def test_operands_are_read_from_source(self):
        for old, new, expected in (
            (b"bytes[8..16]", b"bytes[9..17]", "9 + 8 == 17"),
            (b"gap == 32", b"gap == 48", "gapend - total == 48"),
            (b"old_len..][0..64]", b"old_len..][0..48]", "total + 48 == gapend"),
            (b"offset < self.flat.len -|", b"offset <= self.flat.len -|", "offset <= (total - checkpoint) - 31"),
            (b"end > self.size_internal()", b"end >= self.size_internal()", "offset + size < total - checkpoint"),
            (b"i + config.vector_length <=", b"i + config.vector_length <", "index + width < size"),
            (b"return slice[0];", b"return slice[1];", "1 < 1"),
        ):
            with self.subTest(change=new):
                _, changed = collect(self.raw.replace(old, new, 1))
                self.assertNotEqual(changed, self.claims)
                self.assertTrue(any(expected in facts or expected == goal for *_, facts, goal in changed))

    def test_reject_unmodeled_effects_and_missing_checks(self):
        for old, new in (
            (b"const WORD_SIZE = 32", b"const WORD_SIZE = 16"),
            (b"checkpoint: u32,", b"checkpoint: u64,"),
            (b"self.flat.len -|", b"self.flat.len -"),
            (b"@truncate(offset)", b"@truncate(offset + 1)"),
            (b"return self.byte_ptr_unchecked(offset);", b"return self.byte_ptr_unchecked(0);"),
            (b"self.word_in_bounds(offset)", b"self.byte_in_bounds(offset)"),
            (b"if (end_overflow != 0 or end", b"if (end"),
            (b"start_idx + len_usize", b"start_idx + offset_usize"),
            (b"self.sync();\n            invariant.assert", b"invariant.assert"),
            (b"try self.reserveTotal(allocator, required_total);", b"try self.reserveTotal(allocator, old_len);"),
            (b"if (old_len < hz)", b"if (true)"),
            (b"@memmove(target[0..copied]", b"@memmove(target[0..length]"),
            (b"@alignCast(dst.ptr + i)", b"@alignCast(dst.ptr)"),
            (b"return slice[0];", b"return slice[0]; anotherCall();"),
            (b"pub fn get_byte(", b"pub fn get_slice("),
        ):
            with self.subTest(change=new):
                claims = []
                changed = self.raw.replace(old, new, 1)
                self.assertNotEqual(changed, self.raw)
                with self.assertRaises(Unsupported):
                    analyze(changed, lambda *claim: claims.append(claim))
                self.assertFalse(claims)

    def test_comments_and_line_endings(self):
        prefix = b'// fn get_slice_internal() { }\n'
        report, claims = collect((prefix + self.raw).replace(b"\n", b"\r\n"))
        self.assertEqual(report, self.report)
        self.assertEqual(claims, [(m, line + 1, k, facts, g) for m, line, k, facts, g in self.claims])


if __name__ == "__main__":
    source = Path(sys.argv.pop(1))
    unittest.main(verbosity=2)
