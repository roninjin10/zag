"""EVMC stateless code forwarding, cache postconditions and cleanup."""
from collections import Counter
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler import caller_contracts as cc, code_store_regions as cs, evmc_regions as ev
from compiler.capture import Unsupported
from compiler.regions import Obligation
from reservation_regions import evaluate


class Evmc(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = {path: (project / path).read_bytes() for path in
                     (ev.API, ev.HOST, ev.ROOT, cs.DB, ev.cache_regions.PATH, ev.pad_regions.PATH)}
        cls.profile, cls.rows, cls.returns = cls.read()

    @classmethod
    def read(cls, change=None):
        files = dict(cls.files)
        if change:
            file, old, new = change
            if files[file].count(old) != 1:
                raise AssertionError(f"expected unique source fragment: {old!r}")
            files[file] = files[file].replace(old, new)
        rows, pending, returns, ids = [], [], [], {}
        profile = ev.analyze(files[ev.API], lambda *a:rows.append(a), files[ev.HOST], files[ev.ROOT],
                             files[cs.DB], files[ev.cache_regions.PATH], files[ev.pad_regions.PATH])
        for name, line, kind, facts, goal in rows:
            i = ids.setdefault(Obligation.make(facts, goal), len(ids))
            pending.append((name, line, kind, i, None))
        profile["caller_contracts"] = cc.bind(files, "evmc", profile["sources"],
                                               pending, profile["caller_contracts"])

        def cache(name, line, kind, facts, goal):
            i = ids.setdefault(Obligation.make(facts, goal), len(ids))
            if kind.startswith("padded result "):
                returns.append((name, goal, i))

        ev.cache_regions.analyze(files[ev.cache_regions.PATH], cache, files[ev.pad_regions.PATH])
        return profile, rows, returns

    def test_routes(self):
        edges = self.profile["caller_contracts"]
        counts = Counter(e["callee"] for e in edges)
        self.assertEqual(len(edges), 30)
        self.assertEqual(counts["executeWithOptionalHash"], 2)
        self.assertEqual(counts["dispatchRevision"], 2)
        self.assertEqual(counts["executeForFork"], 15)
        self.assertTrue(all(e["goals"] for e in edges))
        for name in ("EvmcHostDb.reset", "resetSlow", "EvmcHostDb.set_code_borrowed_hashed",
                     "Database.set_code_borrowed_hashed", "executePreFundedCode", "CodeDigestCache.resolve"):
            self.assertEqual(counts[name], 1)
        self.assertEqual(set(self.profile["methods"]), set(self.profile["partial_methods"]))

    def test_returns_need_both_origins_and_each_fact(self):
        for i in range(len(self.returns)):
            with self.subTest(i=i):
                with self.assertRaises(Unsupported):
                    ev.bind_returns(dict(self.profile), self.returns[:i]+self.returns[i+1:])
        with self.assertRaises(Unsupported):
            ev.bind_returns(dict(self.profile), self.returns + self.returns[:1])
        proof, _, returns = self.read()
        ev.bind_returns(proof, returns)
        edge, = (e for e in proof["caller_contracts"] if e["callee"] == "CodeDigestCache.resolve")
        self.assertEqual(set(edge["return_evidence"]),
                         {name+" · "+fact for name in ("resolveInSet", "insert")
                          for fact in self.profile["cache_result"]})

    def test_reachable_bounds(self):
        # Each individual implication has a reachable antecedent. Absent
        # pointers pass validation with zero size only.
        for _, at, kind, facts, goal in self.rows:
            n = 0 if "absent" in kind else 24576
            env = dict(fill=0, offset=32, ptr=ev.USIZE-n, size=n, index=n-1, available=n, base=ev.USIZE-n-33,
                       length=n, extent=n+33, inner=1, outer=1)
            self.assertTrue(all(evaluate(f, env) for f in facts), (at, kind, facts))
            self.assertTrue(evaluate(goal, env), (at, kind, goal))

    def test_guard_and_dirty_flags_change_the_proof(self):
        for change, kind, env in (
            ((ev.API, b"code_ptr == null and code_size > 0", b"code_ptr == null and code_size > 1"),
             "accepted absent code", dict(size=1)),
            ((ev.API, b"msg.input_data == null and msg.input_size > 0", b"msg.input_data == null and msg.input_size > 2"),
             "accepted absent input", dict(size=2)),
            ((ev.API, b"|p| p[0..code_size] else &.{};", b"|p| p[1..code_size] else &.{};"),
             "code lower bound", dict(ptr=10, size=0, available=0)),
            ((ev.HOST, b"self.has_dirty = true;\n        return self.inner.set_code_borrowed_hashed",
              b"self.has_dirty = false;\n        return self.inner.set_code_borrowed_hashed"),
             "loan selects slow reset", dict(inner=1, outer=0)),
            ((ev.HOST, b"self.inner_dirty = true;\n        self.has_dirty = true;\n        return self.inner.set_code_hashed_slice",
              b"self.inner_dirty = false;\n        self.has_dirty = true;\n        return self.inner.set_code_hashed_slice"),
             "copy selects inner reset", dict(inner=0, outer=1)),
        ):
            with self.subTest(kind=kind):
                _, rows, _ = self.read(change)
                self.assertTrue(any(k == kind and all(evaluate(f, env) for f in fs) and not evaluate(g, env)
                                    for _, _, k, fs, g in rows))

    def test_identity_order_and_extra_calls(self):
        for change in (
            (ev.API, b".paris => executeForFork(.MERGE,", b".paris => executeForFork(.OSAKA,"),
            (ev.API, b"code_slice, resolved.hash, resolved.padded", b"code_slice, resolved.hash, null"),
            (ev.API, b".padded = resolved.padded", b".padded = code_slice"),
            (ev.API, b"db.set_code_borrowed_hashed(hash, cached_padded)", b"db.set_code_borrowed_hashed(hash, code_slice)"),
            (ev.API, b"scratch.db.reset(null, null);", b""),
            (ev.API, b"defer {\n        scratch.db.reset", b"{\n        scratch.db.reset"),
            (ev.API, b"if (host == null) {\n            const prepared", b"if (host != null) {\n            const prepared"),
            (ev.API, b"fn prepareStatelessCode(", b"fn extra() void { prepareStatelessCode(); } fn prepareStatelessCode("),
            (ev.HOST, b"self.inner = evm.Database.init(alloc);", b""),
            (ev.HOST, b"return self.inner.set_code_borrowed_hashed(hash, code);", b"return;"),
            (ev.ROOT, b'pub const Database = @import("storage/database.zig")', b'pub const Database = @import("other.zig")'),
            (cs.DB, b"code_pad_len: usize = code_pad.len;", b"code_pad_len: usize = 1;"),
        ):
            with self.subTest(change=change):
                with self.assertRaises(Unsupported):
                    self.read(change)


if __name__ == "__main__":
    project = Path(sys.argv.pop(1))
    unittest.main(verbosity=2)
