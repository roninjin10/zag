"""Check memory.zig source admission and the exact arithmetic sent to Zag."""
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler.capture import Unsupported
from compiler.caller_contracts import bind
from compiler.word_regions import analyze


def collect(raw):
    claims = []
    report = analyze(raw, lambda *claim: claims.append(claim))
    return report, claims


def bindings(raw, report, claims):
    path = "src/memory/memory.zig"
    pending = [(m, line, kind, i, None) for i, (m, line, kind, *_) in enumerate(claims)]
    return bind({path: raw}, "memory", dict.fromkeys(report["methods"], path),
                pending, report["caller_contracts"])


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
        self.assertEqual(report["uncovered"], [])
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
            "ownsBuffer", "deinit", "view", "init", "init_borrowed", "init_reserved",
            "init_inline", "init_inline_pooled", "init_child", "size", "resync", "get_buffer_ref",
            "set_byte", "set_byte_evm", "set_u256", "set_u256_evm",
            "calculate_memory_cost", "get_expansion_cost",
        })

    def test_constructor_release_and_transfer_paths(self):
        lines = self.raw.decode().splitlines()
        cleanups = [lines[n-1].strip() for m, n, k, _, _ in self.claims
                    if m == "init" and k.endswith("-live")]
        self.assertEqual(cleanups, ["errdefer buffer_ptr.deinit(allocator);",
                                    "errdefer allocator.destroy(buffer_ptr);"])
        for duty in ("header", "list"):
            self.assertEqual(self.cases("init", f"capacity-error-{duty}-balance"), [([], "1 + 0 == 1")])
            self.assertEqual(self.cases("init", f"owned-return-{duty}-balance"), [([], "0 + 1 == 1")])
        for duty in ("pool", "mapping"):
            self.assertEqual(self.cases("upgradeInline", f"commit-error-{duty}-balance"),
                             [([], "1 + 0 == 1")])
        for mode in ("pool", "mapping", "heap"):
            (facts, _), = self.cases("upgradeInline", mode + "-backed-borrow")
            self.assertIn("small == 1", facts)
            self.assertIn("owns + reserved + small <= 1", facts)

    def test_teardown_requires_owner_and_live_header(self):
        for label in ("borrowed-type-skip", "borrowed-instance-skip"):
            (facts, goal), = self.cases("deinit", label)
            self.assertIn("token == owns", facts)
            self.assertEqual(goal, "token == 0")
        for label, goal in (("unique-release", "token == 1"), ("deinit-list-closed", "1 == token"),
                            ("deinit-header-retained", "0 < token"), ("deinit-header-balance", "1 + 0 == token"),
                            ("deinit-list-balance", "1 + 0 == token")):
            (facts, conclusion), = self.cases("deinit", label)
            self.assertIn("owns != 0", facts)
            self.assertIn("enabled == 1", facts)
            self.assertEqual(conclusion, goal)

    def test_cleanup_counts_depend_on_registered_handlers_and_order(self):
        release = b"errdefer ops.release(ctx, pooled);"
        for old, new, kind, goal in (
            (b"errdefer allocator.destroy(buffer_ptr);", b"", "capacity-error-header-balance", "0 + 0 == 1"),
            (b"errdefer buffer_ptr.deinit(allocator);", b"", "capacity-error-list-closed", "0 == 1"),
            (b"errdefer res.unmap();", b"", "commit-error-mapping-balance", "0 + 0 == 1"),
            (release, release + release, "commit-error-pool-balance", "2 + 0 == 1"),
            (b"self.owns_buffer = false;", b"self.owns_buffer = true;", "second-call-skips", "1 == 0"),
            (b"self.buffer_ptr.deinit(allocator);\n            allocator.destroy(self.buffer_ptr);",
             b"allocator.destroy(self.buffer_ptr); self.buffer_ptr.deinit(allocator);",
             "deinit-header-retained", "1 < token"),
        ):
            with self.subTest(change=old):
                _, claims = collect(self.raw.replace(old, new, 1))
                self.assertIn((kind, goal), [(k, g) for _, _, k, _, g in claims])

    def test_mode_operands_and_boundary_calls(self):
        for old, new, kind, goal in (
            (b"view(buffer_ptr, 0, true, false)", b"view(buffer_ptr, 0, false, false)",
             "owned-return-header-balance", "0 + 0 == 1"),
            (b"view(buffer_ptr, checkpoint, false, false)", b"view(buffer_ptr, checkpoint, true, false)",
             "caller-keeps-ownership", "1 + 0 == 0"),
            (b"view(buffer_ptr, 0, false, true)", b"view(buffer_ptr, 0, false, false)",
             "reserved-mode", "0 == 1"),
            (b".inline_small = true,", b".inline_small = false,", "inline-mode", "0 == 1"),
            (b".owns_buffer = false,\n                .reserved = self.reserved,",
             b".owns_buffer = true, .reserved = self.reserved,", "parent-keeps-ownership", "owns + 1 == owns"),
        ):
            with self.subTest(change=old):
                _, claims = collect(self.raw.replace(old, new, 1))
                self.assertIn((kind, goal), [(k, g) for _, _, k, _, g in claims])
        for suffix in ("", "_evm"):
            for kind, width in (("u256", 32), ("byte", 1)):
                (facts, goal), = self.cases("set_" + kind + suffix, "local-array-copy")
                self.assertIn(f"index < {width}", facts)
                self.assertEqual(goal, "checkpoint + offset + index < total")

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
                (facts, goal), = self.cases(name + "_ptr_in_bounds", mode + "-requires")
                self.assertEqual(goal, f"offset + {width} <= total - checkpoint")
                self.assertTrue(set(preds) <= set(facts))
                self.assertNotIn(goal, facts)
                (facts, goal), = self.cases(name + "_ptr_in_bounds", mode + "-call")
                self.assertEqual(goal, f"checkpoint + offset + {width} <= total")
                self.assertTrue(set(preds) <= set(facts))
                (facts, goal), = self.cases(name + "_ptr_in_bounds", mode + "-truncate")
                self.assertEqual(goal, f"offset <= {2**64 - 1}")
                self.assertTrue(set(preds) <= set(facts))
                self.assertNotIn(goal, facts)
            (facts, _), = self.cases(name + "_ptr_unchecked", "truncate-exact")
            self.assertIn(f"offset + {width} <= total - checkpoint", facts)

    def test_real_call_evidence(self):
        expected = {
            "view": ("init", "init_borrowed", "init_reserved"),
            "word_ptr_unchecked": ("word_ptr_in_bounds",), "byte_ptr_unchecked": ("byte_ptr_in_bounds",),
            "growBuffer": ("ensure_capacity",), "reserveTotal": ("growBuffer", "extendUninit"),
            "upgradeInline": ("reserveTotal",), "extendUninit": ("copyPaddedGrowing",),
            "ensure_capacity": ("set_data", "set_data_evm", "get_u256_evm"),
            "get_slice": ("get_byte", "get_u256"), "get_slice_internal": ("get_u256_evm",),
            "bytes_to_u256": ("get_u256", "get_u256_evm"),
            "loadWordBigEndian": ("bytes_to_u256",), "storeWordBigEndian": ("u256_to_bytes",),
            "set_data": ("set_byte", "set_u256"), "set_data_evm": ("set_byte_evm", "set_u256_evm"),
        }
        edges = bindings(self.raw, self.report, self.claims)
        self.assertCountEqual([(e["caller"], e["callee"]) for e in edges],
                              [(caller, callee) for callee, callers in expected.items() for caller in callers])
        for edge in edges:
            for check, ids in edge["evidence"].items():
                self.assertEqual(len(ids), 1)
                self.assertEqual(self.claims[ids[0]][:3], (edge["caller"], edge["line"], check))
        shifted = [(m, n + (k == "slice-guard"), k, facts, goal) for m, n, k, facts, goal in self.claims]
        with self.assertRaisesRegex(ValueError, "no evidence"):
            bindings(self.raw, self.report, shifted)

    def test_growth_arguments_and_return_paths(self):
        for caller, request in (("set_data", "offset + size"), ("set_data_evm", "offset + size"),
                                ("get_u256_evm", "offset + 32"), ("copyPaddedGrowing", "dest + size")):
            (entry, goal), = self.cases(caller, "call-end-fits")
            self.assertIn(f"end == {request}", entry)
            self.assertIn(f"{request} <= {2**64 - 1}", entry)
            self.assertEqual(goal, f"end <= {2**64 - 1}")
            self.assertNotIn(goal, entry)
            padded = caller == "copyPaddedGrowing"
            self.assertEqual("size > 0" in entry, padded)
            for path, result in (("covered", "total == before"), ("expanded", "total == checkpoint + aligned")):
                (facts, goal), = self.cases(caller, "call-" + path)
                self.assertTrue(set(entry) <= set(facts))
                self.assertIn("aligned == ((end + 31) // 32) * 32", facts)
                self.assertIn(result, facts)
                self.assertEqual(goal, f"checkpoint + {request} <= total")
                self.assertNotIn(goal, facts)
            flat = [facts for m, _, k, facts, _ in self.claims if m == caller and k == "call-flat-return"]
            self.assertEqual(len(flat), int(not padded))
            if flat:
                self.assertIn("end <= before - checkpoint", flat[0])
        for caller in ("growBuffer", "extendUninit"):
            (facts, goal), = self.cases(caller, "reserve-covers")
            self.assertEqual("checkpoint + aligned > capacity" in facts, caller == "growBuffer")
            self.assertEqual(goal, "checkpoint + requested <= checkpoint + aligned")

    def test_slice_entry_depends_on_growth_and_callee_guard(self):
        for before, after, expected in (
            (b"get_slice_internal(offset, 32)", b"get_slice_internal(offset, 33)", "offset + 33 <= total - checkpoint"),
            (b"end > self.size_internal()", b"end >= self.size_internal()", "offset + 32 < total - checkpoint"),
        ):
            raw = self.raw.replace(before, after)
            report, claims = collect(raw)
            edge, = [e for e in bindings(raw, report, claims) if e["callee"] == "get_slice_internal"]
            _, _, _, facts, goal = claims[edge["evidence"]["slice-guard"][0]]
            self.assertIn("checkpoint + offset + 32 <= total", facts)
            self.assertEqual(goal, expected)
            self.assertNotIn(goal, facts)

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
            (b"if (!self.ownsBuffer()) return;", b"if (self.ownsBuffer()) return;"),
            (b"errdefer res.unmap();", b"defer res.unmap();"),
            (b"try buffer_ptr.ensureTotalCapacity", b"try another.ensureTotalCapacity"),
            (b"if (comptime is_flat) @compileError", b"if (false) @compileError"),
            (b"return self.buffer_ptr;", b"return other.buffer_ptr;"),
            (b"return new_cost - current_cost;", b"return self.get_buffer_ref().items.len;"),
            (b"pub fn size(", b"pub fn another() void {} pub fn size("),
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
        shifted = [dict(edge, line=edge["line"] + 1) for edge in self.report["caller_contracts"]]
        self.assertEqual(report, dict(self.report, caller_contracts=shifted))
        self.assertEqual(claims, [(m, line + 1, k, facts, g) for m, line, k, facts, g in self.claims])
        raw = self.raw.replace(b"try self.ensure_capacity(", b"try self.\nensure_capacity(")
        edges = bindings(raw, *collect(raw))
        for edge in edges:
            if edge["callee"] == "ensure_capacity":
                self.assertTrue(raw.splitlines()[edge["line"] - 1].startswith(b"ensure_capacity("))


if __name__ == "__main__":
    source = Path(sys.argv.pop(1))
    unittest.main(verbosity=2)
