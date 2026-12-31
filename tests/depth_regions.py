"""Exercise the native frame lifetime projection against untouched evm.zig."""
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler.capture import Unsupported
from compiler.depth_regions import analyze, EVM


def read(raw):
    vcs = []
    report = analyze(raw, lambda *vc: vcs.append(vc))
    return json.loads(json.dumps(report)), vcs


class NativeDepth(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = (project / EVM).read_bytes()
        cls.lines = cls.raw.decode().splitlines()
        cls.report, cls.vcs = read(cls.raw)

    def test_declaration_identity(self):
        decls = self.report["declaration_lines"]
        self.assertCountEqual(self.report["methods"], decls)
        self.assertEqual(len(decls), 16)
        for name, line in decls.items():
            self.assertIn(f"fn {name}(", self.lines[line-1])
        for name in ("initInPlace", "deinit", "acquire", "release"):
            self.assertIn("FrameStackPool", self.lines[decls[name]-1])
        self.assertCountEqual(self.report["partial_methods"], [
            "callImpl", "execute_frame", "executeNestedMutableCode", "executeNestedStaticCodeWithProg",
        ])
        self.assertTrue(self.report["limits"])
        self.assertTrue(self.report["external_preconditions"])

    def test_all_native_scopes(self):
        scopes = self.report["borrow_scopes"]
        self.assertCountEqual([s["path"] for s in scopes], ["general", "static", "static_mutable", "mutable"])
        for key, source in [("acquire", "self.frame_stacks.acquire()"),
                            ("release", "defer self.frame_stacks.release();"),
                            ("frame_cleanup", "defer frame.deinitBorrowedInPlace(")]:
            self.assertEqual([s[key] for s in scopes],
                             [i for i, line in enumerate(self.lines, 1) if source in line])
        for site in scopes:
            self.assertLess(site["acquire"], site["release"])
            self.assertLess(site["release"], site["frame_cleanup"])
            claims = [goal for m, line, _, _, goal in self.vcs
                      if m == site["method"] and line == site["release"]]
            self.assertIn("acquired - 1 == borrowed", claims)
        self.assertEqual(sum(k == "root_count" for _, _, k, _, _ in self.vcs), 2)
        self.assertEqual(sum(k == "u11_depth" for _, _, k, _, _ in self.vcs), 4)

    def test_layout_and_ownership(self):
        vcs = {kind: (facts, goal) for _, _, kind, facts, goal in self.vcs}
        self.assertEqual(vcs["root_index"][1], "depth < 2")
        self.assertIn("depth >= 2", vcs["heap_cursor"][0])
        self.assertIn("row == idx // 8", vcs["entry_index"][0])
        self.assertIn("col == idx - row * 8", vcs["entry_index"][0])
        self.assertEqual(vcs["entry_identity"][1], "row * 8 + col == idx")
        self.assertEqual(vcs["stack_extent"][1], "col * 32832 + 32800 <= 262656")
        self.assertEqual(vcs["same_chunk_disjoint"][1], "prior * 32832 + 32800 <= col * 32832")
        self.assertIn("row != chunks", vcs["kept_backing"][0])
        self.assertIn("row == chunks", vcs["new_backing"][0])
        self.assertIn("cached > 0", vcs["initialized_chunk"][0])
        self.assertEqual(vcs["cache_bound"][1], "cached + 1 <= 8")
        self.assertEqual(vcs["no_live_reference"][1], "i // 8 < chunks - 1")
        self.assertIn("needed == (slots + 8 - 1) // 8", vcs["no_live_reference"][0])
        self.assertTrue({"tls_retire", "heap_retire", "retain_live", "loop_progress"} <= set(vcs))

    def test_allocation_edges(self):
        attempts = [(line, k) for m, line, k, _, _ in self.vcs if m == "acquire" and k.endswith("_oom")]
        self.assertEqual([k for _, k in attempts],
                         ["stack_table_oom", "chunk_table_oom", "tls_chunk_oom", "heap_chunk_oom"])
        for line, _ in attempts:
            self.assertIn("try ", self.lines[line-1])
        growth = {goal for m, _, _, _, goal in self.vcs if m == "growCallStackOverflow"}
        self.assertTrue({"old <= candidate", "minimum <= candidate", "candidate <= extra",
                         "minimum - candidate * 2 < minimum - candidate"} <= growth)

    def test_guard_and_step_changes(self):
        for old, new, kind, expected in [
            (b"pub const chunk_len = 8;", b"pub const chunk_len = 4;", "entry_index", "row == idx // 4"),
            (b"heap_index == self.stacks.items.len", b"heap_index >= self.stacks.items.len",
             "next_position", "idx >= slots"),
            (b"self.in_use -|= 1;", b"self.in_use -|= 2;", "release_restores_prefix", "acquired - 2 == borrowed"),
            (b"new_len *= 2;", b"new_len *= 3;", "grow_progress", "candidate * 3 > candidate"),
            (b"self.chunks.items.len -= 1;", b"self.chunks.items.len -= 2;",
             "retain_chunks", "needed <= chunks - 2"),
        ]:
            with self.subTest(change=new):
                _, vcs = read(self.raw.replace(old, new))
                self.assertNotEqual(vcs, self.vcs)
                self.assertTrue(any(expected in fs + [g] for _, _, k, fs, g in vcs if k == kind))

    def test_reject_unaccounted_resources(self):
        for old, new in [
            (b"const FrameStackPool = struct {", b"const FrameStackPool = struct { const other = 1;"),
            (b"self.stacks.appendAssumeCapacity(", b"extra(); self.stacks.appendAssumeCapacity("),
            (b"defer self.frame_stacks.release();", b""),
            (b"defer frame.deinitBorrowedInPlace(", b"frame.deinitBorrowedInPlace("),
            (b"defer self.frame_stacks.roots = prev_roots;", b""),
            (b"frame.contract_address = address;", b"frame.contract_address = address; extra(stack_buffer);"),
            (b"const exit_code: handler_abi.ExitCode = exec:", b"self.frame_stacks.release(); const exit_code: handler_abi.ExitCode = exec:"),
            (b"try self.growCallStackOverflow(", b"try self.other("),
        ]:
            with self.subTest(change=old):
                self.assertIn(old, self.raw)
                seen = []
                with self.assertRaises(Unsupported):
                    analyze(self.raw.replace(old, new), lambda *vc: seen.append(vc))
                self.assertFalse(seen)

    def test_line_map_uses_fn_token(self):
        shifted = self.raw.replace(b"pub fn acquire(self: *FrameStackPool", b"pub\n fn acquire(self: *FrameStackPool")
        report, _ = read(shifted)
        before = self.report["declaration_lines"]
        after = report["declaration_lines"]
        self.assertEqual(after["acquire"], before["acquire"] + 1)
        self.assertEqual(after["acquireChunk"], before["acquireChunk"])


if __name__ == "__main__":
    project = Path(sys.argv.pop(1))
    unittest.main(verbosity=2)
