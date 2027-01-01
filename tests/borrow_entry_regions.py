"""Exercise the borrowed-code reader on the upstream test and wrapper."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler import borrow_entry as entry, caller_contracts, pad_regions, regions
from compiler.capture import Unsupported
from reservation_regions import evaluate


def read(raw, pad):
    rows = []
    report = entry.analyze(raw, lambda *row: rows.append(row), pad)
    paths = dict.fromkeys(report["methods"], entry.DB)
    pending = [(m, line, kind, i, None) for i, (m, line, kind, *_) in enumerate(rows)]
    edges = caller_contracts.bind({entry.DB: raw}, "borrow", paths, pending, report["caller_contracts"])
    return dict(report, sources=paths), rows, edges


class Borrowed(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = (project / entry.DB).read_bytes()
        cls.pad = (project / pad_regions.PATH).read_bytes()
        cls.report, cls.rows, cls.edges = read(cls.raw, cls.pad)

    def change(self, old, new):
        self.assertIn(old, self.raw)
        return self.raw.replace(old, new)

    def test_every_attempt_and_forwarding(self):
        sites = [dict(file=entry.DB, method=m, goals=[i]) for i, (m, *_) in enumerate(self.rows)]
        decls = regions.inventory({entry.DB: self.raw}, {"borrow": self.report}, sites)[entry.DB]
        self.assertEqual([d["name"] for d in decls if d["mode"] == "partial"], [entry.WRAPPER, entry.TEST])
        self.assertEqual([e["callee"] for e in self.edges], [entry.TARGET] + [entry.WRAPPER] * 3)
        self.assertEqual(len({e["line"] for e in self.edges}), 4)
        for edge in self.edges:
            self.assertIn("borrowed byte zero", edge["evidence"])
            self.assertIn("PUSH32 and STOP", edge["evidence"])
            for i in edge["goals"]:
                self.assertEqual(self.rows[i][:2], (edge["caller"], edge["line"]))
        raw = self.change(b"db.set_code_borrowed(slice)", b"db.\n set_code_borrowed(slice)")
        _, _, edges = read(raw, self.pad)
        for edge in edges[1:]:
            self.assertIn(b"set_code_borrowed(slice)", raw.splitlines()[edge["line"] - 1])

    def test_actual_bytes_and_maximum_end(self):
        raw = self.change(b"const raw = [_]u8{ 0x60, 0x01,", b"const raw = [_]u8{ 0xff,")
        for rows, size in [(self.rows, 6), (read(raw, self.pad)[1], 5)]:
            for method, _, kind, facts, goal in rows:
                regions.Obligation.make(facts, goal)
                for n in ([0, entry.USIZE - 33] if method == entry.WRAPPER else [size]):
                    for offset in (0, 32):
                        env = dict(length=n, extent=n+33, base=entry.USIZE-n-33, fill=0, offset=offset)
                        self.assertTrue(all(evaluate(f, env) for f in facts), (kind, facts))
                        self.assertTrue(evaluate(goal, env), (kind, goal))

    def test_source_edits_refute_bounds_and_initialization(self):
        _, short, _ = read(self.raw, self.pad.replace(b"usize = 33;", b"usize = 32;"))
        self.assertTrue(any(m == entry.WRAPPER and k == "advertised zero suffix" and not fs
                            and not evaluate(g, {}) for m, _, k, fs, g in short))
        for old, new, kind, length, pad, failures in [
            (b"usize = 33;", b"usize = 32;", "PUSH32 and STOP", 6, 32, 3),
            (b"code_pad_len]u8 = @splat(0)", b"code_pad_len]u8 = @splat(1)", "borrowed byte zero", 6, 33, 3),
            (b"padded[0..raw.len :0]", b"padded[0..raw.len :1]", "sentinel matches fill", 6, 33, 1),
            (b"padded[0..raw.len :0]", b"padded[1..raw.len :0]", "unchanged slice base", 5, 33, 3),
            (b"padded[0..raw.len],", b"padded[1..raw.len],", "copy equal lengths", 6, 33, 1),
        ]:
            with self.subTest(kind=kind):
                _, rows, _ = read(self.raw.replace(old, new), self.pad.replace(old, new))
                env = dict(length=length, extent=6+pad, base=0, offset=0)
                self.assertEqual(sum(m == entry.TEST and k == kind and all(evaluate(f, env) for f in fs)
                                     and not evaluate(g, env) for m, _, k, fs, g in rows), failures)

    def test_unmodeled_effects_rejected_before_emission(self):
        for old, new in [
            (b'@import("code_pad.zig")', b'@import("other.zig")'),
            (b"code_pad_len: usize = code_pad.len", b"code_pad_len: usize = 33"),
            (b"raw.len + Database.code_pad_len", b"raw.len + 1"),
            (b"@memcpy(padded[0..raw.len], &raw);", b""),
            (b"const raw = [_]u8{ 0x60,", b"const raw = [_]u8{ undefined,"),
            (b"const hash = try db.set_code_borrowed(slice);", b"const hash = try db.set_code_borrowed(other);"),
            (b"db.set_code_borrowed(slice));", b"db.set_code_borrowed(slice[1..]));"),
            (b"try db.begin_ephemeral_view();", b"try db.begin_ephemeral_view(); padded[raw.len] = 1;"),
            (b"try self.set_code_borrowed_hashed(hash, code);", b"try self.set_code_borrowed_hashed(hash, other);"),
            (b"try self.set_code_borrowed_hashed", b"self.set_code_borrowed_hashed"),
            (b"defer db.deinit();", b""),
            (b"pub const Database = struct", b"fn extra() void { db.set_code_borrowed(slice); } pub const Database = struct"),
        ]:
            with self.subTest(old=old):
                seen = []
                with self.assertRaises(Unsupported):
                    entry.analyze(self.change(old, new), lambda *args: seen.append(args), self.pad)
                self.assertEqual(seen, [])


if __name__ == "__main__":
    project = Path(sys.argv.pop(1))
    unittest.main(verbosity=2)
