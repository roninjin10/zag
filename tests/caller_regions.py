"""Caller predicates must use the real caller state and the callee entry rule."""
from collections import Counter, defaultdict
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler import step_entry, caller_contracts as cc, frame_entry as local, frame_regions as f, regions as r


class Callers(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = {name:(project / "src/core" / name).read_bytes() for name in f.CORE}

    def read(self, change=None):
        files = dict(self.files)
        if change:
            old, new = change
            self.assertIn(old, files[f.CORE[0]])
            files[f.CORE[0]] = files[f.CORE[0]].replace(old, new, 1)
        vcs = []
        def emit(fn, line, kind, facts, conclusion):
            vcs.append((line, kind, r.Obligation.make(facts, conclusion)))
        return local.analyze(files, emit), vcs

    def test_real_local_arrays(self):
        profile, vcs = self.read()
        self.assertEqual([edge["callee"] for edge in profile["caller_contracts"]],
                         ["markJumpDests", "evmRun", "loadBeWord"])
        self.assertEqual(profile["external_preconditions"], [])
        # Before evmRun, the local caller supplies actual lengths and zero
        # initialized prefixes. No symbolic entry bound comes from a tracer.
        for line, _, vc in vcs:
            if line <= 344:
                self.assertFalse(vc.assumptions)
                self.assertFalse(vc.variables)
                def value(t):
                    if type(t) is int:
                        return t
                    op, a, b = t
                    self.assertEqual(op, "add")
                    return value(a) + value(b)
                op, a, b = vc.conclusion
                self.assertTrue(r.PREDICATES[op](value(a), value(b)))

    def test_extent_and_initialization_are_distinct(self):
        for before, after, kind in [
            (b"stack: [1024]", b"stack: [240]", "requires evmRun capacity stack"),
            (b"mem: [1024]", b"mem: [64]", "requires evmRun capacity mem"),
            (b"jd: [prog.len]", b"jd: [1]", "requires markJumpDests capacity valid_jd"),
            (b"0, 0, 100_000", b"0, 1, 100_000", "requires evmRun initialized stack"),
            (b"100_000, 0, 1024", b"100_000, 1, 1024", "requires evmRun initialized mem"),
        ]:
            with self.subTest(kind=kind):
                _, vcs = self.read((before, after))
                self.assertTrue(any(k == kind and r.closed(v.conclusion) is False for _, k, v in vcs))

    def test_no_contract_from_assertions_or_argument_permutations(self):
        original = self.read()[1]
        changed = self.read((b"@as(u256, 84)", b"@as(u256, 77)"))[1]
        self.assertEqual(original, changed)
        with self.assertRaises(ValueError):
            self.read((b"&prog, &jd, &empty", b"&jd, &prog, &empty"))

    def test_callee_entry_is_single_source(self):
        raw = []
        class Stronger(f.Checker):
            def start(self, name):
                states = super().start(name)
                if name == "loadBeWord":
                    for state in states:
                        state.facts += ("n <= 19",)
                return states
        c = Stronger(self.files, lambda *a:raw.append(a))
        c.fn = "caller"
        s = f.State({}, {}, initialized={"bytes":"32"})
        c.instantiate(s, 1, "loadBeWord", dict(buf=f.Region("bytes", "32", f.CONST),
                                              buf_len="32", start="0", n="32"))
        self.assertTrue(any(r.closed(r.comparison(t[-1])) is False for t in raw))

    def test_no_unrelated_evidence(self):
        row = dict(caller="caller", callee="consume", line=2, checks=["extent"], same_line=True,
                   requirement="Length fits")
        def bind(pending, **changes):
            return cc.bind({"a.zig": b"fn caller() void {\nconsume();\n}"}, "test",
                           {"caller":"a.zig"}, pending, [dict(row, **changes)])
        goal = ("caller", 2, "extent", 17, None)
        self.assertEqual(bind([goal])[0]["goals"], [17])
        for pending in ([], [("other", *goal[1:])], [("caller", 1, *goal[2:])]):
            with self.assertRaisesRegex(ValueError, "no evidence"):
                bind(pending)
        with self.assertRaisesRegex(ValueError, "missing call target"):
            bind([goal], callee="different")

    def test_every_pointer_call_has_proof_obligations(self):
        goals = defaultdict(set)
        rows_for_returns = []
        def emit(name, line, kind, facts, goal):
            goals[name, line].add(kind)
            rows_for_returns.append((name, line, kind, len(rows_for_returns), None))
        p = f.analyze(self.files, emit)
        rows = p["caller_contracts"]
        self.assertEqual({(c, k) for c, names in p["calls"].items() for k in names if k in f.ABI},
                         {(e["caller"], e["callee"].split(".")[-1]) for e in rows})
        self.assertEqual(len(rows), 61)
        funcs, _ = f.load(self.files)
        self.assertEqual(Counter((k, line, n) for k, fn in funcs.items()
                                 for (n, line), (nxt, _) in zip(fn.body, fn.body[1:])
                                 if n in f.ABI and nxt == "("),
                         Counter((e["caller"], e["line"], e["callee"].split(".")[-1]) for e in rows))
        for edge in rows:
            self.assertTrue(set(edge["checks"]) <= goals[edge["caller"], edge["line"]])
        multiple = next(row for row in p["return_spans"]
                        if p["exit_counts"][row[0]] > 1 and row[2] < row[3])
        checks = rows_for_returns.copy()
        name, line, _, goal, _ = checks[multiple[2]]
        checks[multiple[2]] = (name, line, "different", goal, None)
        profiles = {"frame":p, "local_frame":{"caller_contracts":[]}}
        with self.assertRaisesRegex(ValueError, "incomplete return obligations"):
            cc.bind_returns(profiles, checks)
        cc.bind_returns(profiles, rows_for_returns)
        self.assertEqual(p["exit_counts"], {k:len(v) for k,v in p["return_paths"].items()})

    def test_stack_transition_preserves_memory(self):
        c = f.Checker(self.files, lambda *args:None)
        c.fn = "evmStep"
        c.calls[c.fn] = set()
        s, = c.start("evmStep")
        s.initialized["mem"] = "prefix"
        paths = c.invoke(s, 22, "stepStack", ("80", s.env["regs"], s.env["stack"], s.env["code"]))
        for end, _ in paths:
            self.assertEqual(end.regs["mem_len"], "r3")
            self.assertEqual(end.initialized["mem"], "prefix")

    def test_direct_step_footprints(self):
        from reservation_regions import evaluate
        engine = f.Checker(self.files, lambda *a: None)
        for name, expression in f.STEP_SPACE.items():
            self.assertEqual(engine.start(name)[0].env["stack"].length, expression)
            for sp in (0, 1, 3, 15, 16, 1023, 1024):
                want = min(sp + (name == "stepDataOps"), 1024)
                self.assertTrue(evaluate(f"{expression} == {want}", {"r1":sp}))
        for name in ("evmRun", "evmStep"):
            self.assertEqual(engine.start(name)[0].env["stack"].length, "1024")

    def test_actual_step_caller_uses_local_capacity(self):
        def parse(before=None, after=None):
            files = self.files.copy()
            if before:
                self.assertIn(before, files[f.CORE[1]])
                files[f.CORE[1]] = files[f.CORE[1]].replace(before, after)
            claims = []
            profile = step_entry.analyze(files, lambda *args:claims.append(args))
            self.assertEqual(Counter(c["callee"] for c in profile["caller_contracts"]),
                             {"stepMemory":7, "stepDataOps":4, "loadBeWord":1})
            return claims
        original = parse()
        self.assertEqual(original, parse(b"Status.stack_underflow, stepMemory", b"Status.running, stepMemory"))
        self.assertTrue(any(kind == "requires stepDataOps capacity stack" and goal.endswith("<= 16")
                            for _, _, kind, _, goal in original))
        # The local array accesses use slots 0, 1 and 2. Three physical
        # words are insufficient for the data helper's generic push case.
        changed = parse(b"stack: [16]", b"stack: [3]")
        from reservation_regions import evaluate
        self.assertTrue(any(kind == "requires stepDataOps capacity stack" and not evaluate(goal, {})
                            for _, _, kind, _, goal in changed))
        with self.assertRaises(ValueError):
            parse(b"var stack: [16]u256 = @splat(0);", b"var stack: [16]u256 = undefined;")
        with self.assertRaises(ValueError):
            parse(b"&code, &calldata, &returndata", b"&code, &returndata, &calldata")

    def test_missing_duplicate_at_same_location(self):
        raw = b"fn copySmall() void {}\nfn two() void {copySmall(); copySmall();}"
        site = dict(file="a", line=2, callee="copySmall")
        def verify(edges):
            cc.check_direct_calls({"a":raw}, {"a":dict(caller_contracts=edges)}, (), ("a",))
        verify([site, site])
        with self.assertRaisesRegex(ValueError, "direct caller coverage"):
            verify([site])

    def test_sparse_or_unversioned_view_never_implies_completion(self):
        import tempfile
        with tempfile.TemporaryDirectory() as d:
            result = cc.scope(Path(d), [], {}, {}, {})
        self.assertIsNone(result["tracked_zig_count"])
        self.assertTrue(result["blockers"])


if __name__ == "__main__":
    project = Path(sys.argv.pop(1))
    unittest.main(verbosity=2)
