"""Check the stack translation against a real, read-only Guillotine checkout."""
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler.capture import Unsupported
from compiler.stack_regions import analyze, STACK, OPS


def read(stack, ops):
    vcs = []
    report = analyze(stack, lambda *vc: vcs.append(vc), ops)
    return json.loads(json.dumps(report)), vcs


class StackRegions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.stack = (project / STACK).read_bytes()
        cls.ops = (project / OPS).read_bytes()
        cls.report, cls.vcs = read(cls.stack, cls.ops)

    def test_source_coverage(self):
        paths = self.report["sources"]
        self.assertCountEqual(self.report["methods"], paths.keys())
        self.assertEqual(list(paths.values()).count(STACK), 55)
        self.assertEqual(list(paths.values()).count(OPS), 8)
        self.assertTrue(self.report["external_preconditions"])
        self.assertTrue(self.report["limits"])
        self.assertEqual(set(paths) - {vc[0] for vc in self.vcs},
                         {"init", "size", "stack_limit", "assert"})
        # The source map must account for each directly indexed stack access.
        lines = self.stack.decode().split('\ntest "', 1)[0].splitlines()
        accesses = {i for i, text in enumerate(lines, 1)
                    if "self.stack_ptr[" in text.partition("//")[0]}
        proved = {line for method, line, kind, _, _ in self.vcs if paths[method] == STACK
                  and kind in {"read", "write", "swap_first", "swap_second", "initialized_slice"}}
        self.assertEqual(accesses, proved)
        for op in ("dup", "swap"):
            wrappers = {name: goal for name, _, kind, _, goal in self.vcs
                        if kind == "operand_u8" and name.startswith(op)}
            self.assertEqual(wrappers, {f"{op}{i}": f"{i} <= 255" for i in range(1, 17)})

    def test_caller_proves_unsafe_preconditions(self):
        calls = [(name, kind, facts, goal) for name, _, kind, facts, goal in self.vcs
                 if kind.startswith("call_")]
        self.assertCountEqual([c[0] for c in calls], ["push", "pop", "peek", "set_top", "dup_n", "dup_n_unsafe"])
        for name, kind, facts, goal in calls:
            self.assertIn(goal, self.report["requirements"][kind[5:]])
            if name != "dup_n_unsafe":
                self.assertNotIn(goal, facts)
                self.assertIn("base + 32 * sp > base" if kind == "call_push_unsafe"
                              else "base + 32 * sp < base + 32 * cap", facts)
        self.assertIn("n > 0", self.report["requirements"]["dup_n_unsafe"])
        self.assertIn("sp + n < cap", self.report["requirements"]["swap_n_unsafe"])

    def test_initialization_and_indexing(self):
        claims = {(m, k): (facts, goal) for m, _, k, facts, goal in self.vcs}
        self.assertEqual(claims["initBorrowed", "initialized_empty"][1], "slot == cap")
        self.assertEqual(claims["initBorrowed", "last_byte"][1], "base + 32 * slot + 31 <= 18446744073709551615")
        for m in ("push_unsafe", "pop_unsafe", "binary_op_unsafe"):
            facts, goal = claims[m, "initialized_suffix"]
            self.assertIn("slot <= cap", facts)
            self.assertEqual(goal, "slot >= sp")
        self.assertIn("slot != (sp - 1) + 0", claims["push_unsafe", "initialized_suffix"][0])
        self.assertIn("// 32 == cap - sp", claims["size_internal", "height"][1])
        self.assertIn("i < cap - sp", claims["get_slice", "initialized_slice"][0])
        self.assertIn("n <= (cap - sp)", claims["dup_n", "read"][0])
        self.assertEqual(claims["dup_n", "read"][1], "sp + (n - 1) < cap")
        self.assertIn("n < (cap - sp)", claims["swap_n", "swap_second"][0])
        self.assertEqual(claims["swap_n", "disjoint"][1], "0 != n")
        self.assertEqual(claims["checkedDupIndex", "index_subtraction"][1], "n >= 1")

    def test_raw_word_accesses(self):
        lines = self.ops.decode().splitlines()
        accesses = [(lines[line-1].strip(), facts, goal) for m, line, k, facts, goal in self.vcs
                    if m == "stackSwap1Top" and k.endswith("_bytes")]
        self.assertEqual(len(accesses), 4)
        for (stmt, facts, goal), i in zip(accesses, [0, 1, 0, 1]):
            self.assertIn(f"top[{i}]", stmt)
            self.assertIn("words >= 2", facts)
            self.assertEqual(goal, f"32 * ({i} + 1) <= 32 * words")
        for m, _, k, facts, goal in self.vcs:
            if m.startswith("stackPush") and k == "read_write_address":
                self.assertIn("words >= 1", facts)
                self.assertEqual(goal, "top + 32 * (0 + 1) <= 18446744073709551616")

    def test_handler_stack_effects(self):
        effects = {name: goal for name, _, k, _, goal in self.vcs if k == "one_slot_effect"}
        self.assertEqual(effects, dict.fromkeys(("push_unsafe", "pop_unsafe", "binary_op_unsafe"), "1 == 1"))
        altered = self.stack.replace(b"self.stack_ptr += 1;", b"self.stack_ptr += 0;", 1)
        _, vcs = read(altered, self.ops)
        self.assertIn(("pop_unsafe", "0 == 1"), [(m, g) for m, _, k, _, g in vcs if k == "one_slot_effect"])

    def test_changed_operands_drive_obligations(self):
        # Check the emitted formulas, independent of kernel acceptance.
        for path, old, new, method, kind, expected in [
            (STACK, b"self.stack_ptr -= 1;", b"self.stack_ptr -= 2;",
             "push_unsafe", "initialized_suffix", "slot >= (sp - 2)"),
            (STACK, b"return self.stack_ptr[0];", b"return self.stack_ptr[1];",
             "peek_unsafe", "read", "sp + (1) < cap"),
            (STACK, b"if (@intFromPtr(self.stack_ptr) <=", b"if (@intFromPtr(self.stack_ptr) <",
             "push", "call_push_unsafe", "base + 32 * sp >= base"),
            (STACK, b"return self.stack_ptr[0..count]", b"return self.stack_ptr[1..count]",
             "get_slice", "slice_order", "1 <= cap - sp"),
            (OPS, b"if (depth >= height)", b"if (depth > height)",
             "swap_n", "swap_second", "n <= (cap - sp)"),
            (OPS, b"return depth - 1;", b"return depth - 2;",
             "dup_n", "read", "sp + (n - 2) < cap"),
            (OPS, b"const b = top[1];", b"const b = top[2];",
             "stackSwap1Top", "read_bytes", "32 * (2 + 1) <= 32 * words"),
        ]:
            with self.subTest(change=new):
                src = {STACK: self.stack, OPS: self.ops}
                src[path] = src[path].replace(old, new)
                _, changed = read(src[STACK], src[OPS])
                self.assertNotEqual(changed, self.vcs)
                self.assertTrue(any(expected in facts + [goal] for m, _, k, facts, goal in changed
                                    if m == method and k == kind))

    def test_closed_source_shapes(self):
        for path, old, new in [
            (STACK, b'@import("../core/verified_ops.zig")', b'@import("other.zig")'),
            (STACK, b"memory[stack_capacity] = 0;", b""),
            (STACK, b"stack_capacity) + 1;", b"stack_capacity) + 2;"),
            (STACK, b"self.stack_ptr -= 1;", b"self.stack_ptr -= 1; notify();"),
            (STACK, b"self.push_unsafe(value);", b"self.push_unsafe(undefined);"),
            (STACK, b"@panic(message);", b"@panic(other());"),
            (STACK, b"return bytes_used / @sizeOf(WordType);", b"return bytes_used;"),
            (OPS, b"top: *u256", b"top: *u128"),
            (OPS, b"return depth - 1;", b"return helper(depth);"),
            (OPS, b"pub inline fn checkedDupIndex", b"// pub inline fn checkedDupIndex\npub inline fn otherIndex"),
        ]:
            with self.subTest(change=new):
                src = {STACK: self.stack, OPS: self.ops}
                src[path] = src[path].replace(old, new)
                seen = []
                with self.assertRaises(Unsupported):
                    analyze(src[STACK], lambda *vc: seen.append(vc), src[OPS])
                self.assertEqual(seen, [])

    def test_layout_and_helper_resolution(self):
        stack = (b"// self.stack_ptr[0] = 1;\n" + self.stack).replace(b"\n", b"\r\n")
        ops = b'const caption = "pub inline fn checkedDupIndex() {}";\n' + self.ops
        report, vcs = read(stack, ops)
        shifted = [dict(edge, line=edge["line"]+1) for edge in self.report["caller_contracts"]]
        self.assertEqual(report, dict(self.report, caller_contracts=shifted))
        self.assertEqual(vcs, [(m, line+1, k, fs, g) for m, line, k, fs, g in self.vcs])
        with self.assertRaises(Unsupported):
            read(self.stack, self.ops + self.ops)
        with self.assertRaises(Unsupported):
            read(self.stack, b"const Nest = struct {\n" + self.ops + b"\n};")
        with self.assertRaises(Unsupported):
            read(self.stack + b"\npub fn extra() void {}", self.ops)


if __name__ == "__main__":
    project = Path(sys.argv.pop(1))
    unittest.main(verbosity=2)
