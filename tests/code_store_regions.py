"""Local source and proof checks for the database and block bytecode stores."""
from collections import Counter
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler import code_store_regions as cs, pad_regions as pad, caller_contracts as cc
from compiler.capture import Unsupported
from compiler.regions import Obligation
from reservation_regions import evaluate


class Stores(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = {name:(project / name).read_bytes() for name in (cs.DB, cs.SPEC, cs.MV, pad.PATH)}
        cls.report, cls.rows, cls.edges = cls.read()

    @classmethod
    def read(cls, change=None):
        files = dict(cls.files)
        if change:
            path, old, new = change
            if files[path].count(old) != 1:
                raise AssertionError("expected a unique source fragment")
            files[path] = files[path].replace(old, new)
        rows = []
        profile = cs.analyze(files[cs.DB], lambda *a:rows.append(a), files[cs.SPEC], files[cs.MV], files[pad.PATH])
        pending = []
        goals = {}
        for name, line, kind, facts, goal in rows:
            i = goals.setdefault(Obligation.make(facts, goal), len(goals))
            pending.append((name, line, kind, i, None))
        edges = cc.bind(files, "code_store", profile["sources"], pending, profile["caller_contracts"])
        return profile, rows, edges

    def test_actual_callers(self):
        self.assertEqual(Counter(e["callee"] for e in self.edges),
                         {"code_pad.dupe":2, "code_pad.alloc":1, "code_pad.free":4, "freeAllCodeInMap":2})
        self.assertEqual({e["caller"] for e in self.edges if e["callee"] == "freeAllCodeInMap"},
                         {"deinit", "clearOverlaySlow"})
        self.assertIn("applyUndo", self.report["partial_methods"])
        self.assertTrue(all(e["goals"] for e in self.edges))

    def test_reachable_boundary(self):
        for method, line, kind, facts, goal in self.rows:
            size = 23 if kind.startswith("designator") else 2**32-1
            env = dict(size=size, base=2**64-1-size-33, length=size, extent=size+33)
            self.assertTrue(all(evaluate(f, env) for f in facts), (method, line, kind))
            self.assertTrue(evaluate(goal, env), (method, line, kind))
            if kind == "padded request":
                self.assertFalse(any("extent" in f for f in facts))

    def test_layer_identity_and_padding_are_obligations(self):
        for name, change in (
            ("allocator matches overlay", (cs.DB, b"if (self.overlay_active) self.allocator else self.code_pool.allocator();",
                                          b"if (self.overlay_active) self.code_pool.allocator() else self.code_pool.allocator();")),
            ("undo allocator", (cs.DB, b"code_pad.free(self.code_pool.allocator(), removed.value)",
                                b"code_pad.free(self.allocator, removed.value)")),
            ("release exact extent", (pad.PATH, b"return padded[0..code.len :0]", b"return padded[1..code.len :0]")),
        ):
            with self.subTest(name=name):
                _, rows, _ = self.read(change)
                env = dict(size=100, length=99 if change[0] == pad.PATH else 100, extent=133, base=0)
                self.assertTrue(any(k == name and all(evaluate(f, env) for f in facts) and not evaluate(g, env)
                                    for _, _, k, facts, g in rows))

    def test_ownership_order_is_structural(self):
        for change in (
            (cs.DB, b"errdefer code_pad.free(code_alloc, code_copy);", b"defer code_pad.free(code_alloc, code_copy);"),
            (cs.DB, b"try self.overlay_code.put(hash, code_copy);", b"try self.overlay_code.put(hash, code);"),
            (cs.DB, b"if (self.code_storage.fetchRemove(e.hash))", b"if (self.code_storage.get(e.hash))"),
            (cs.DB, b"self.freeAllCodeInMap(&self.overlay_code);\n        self.overlay_code.deinit();",
             b"self.freeAllCodeInMap(&self.code_storage);\n        self.overlay_code.deinit();"),
            (cs.SPEC, b"const copy = try code_pad.dupe(self.arena.allocator(), code);", b"const copy = code;"),
            (cs.MV, b"try code_pad.dupe(allocator, bytes)", b"bytes"),
            (cs.MV, b"const code_pad =", b"fn extra() void { code_pad.free(a, b); } const code_pad ="),
        ):
            with self.subTest(change=change):
                with self.assertRaises(Unsupported):
                    self.read(change)


if __name__ == "__main__":
    project = Path(sys.argv.pop(1))
    unittest.main(verbosity=2)
