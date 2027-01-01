"""Contextual scalar invocations must never close a target universally."""
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler import access_graph, access_scalar, air_access, call_closure

EXAMPLE = ROOT / "tests/scalar-example"


def graph():
    b = air_access.read_graph(EXAMPLE, EXAMPLE/"air")[1]
    k = {v.name.split("#")[0].split(".")[-1]: i for i, v in b.items()}
    return b, k


class Scalar(unittest.TestCase):
    def test_two_specializations_do_not_cover_every_caller(self):
        b, k = graph()
        denied = {"demand", "assert", "zero", "mismatched", "arbitrary", "before", "prefix"}
        raw = {i: [(e.pc, e.target) for e in f.calls] for i, f in b.items()}
        result = air_access.report(b, set(), {"external": (k["demand"], {})})
        self.assertEqual(result["entries"]["external"]["status"], "open body")
        active = set(result["conditionalBodies"])
        self.assertTrue(all(k[name] not in active for name in denied))
        for name in ("precise", "different", "rounded", "fromBytes"):
            self.assertIn(k[name], active)
        for i, row in result["records"].items():
            self.assertEqual([tuple(e) for e in row["calls"]], raw[i])
        self.assertIn(k["assert"], access_graph.reachable(b, {k["precise"]}))
        c = result["counts"]["all"]
        self.assertEqual((c["scalarSites"], c["admittedScalarSites"], c["prefixScalarSites"]), (6, 4, 1))
        self.assertEqual(c["directSites"], c["openDirectSites"] + c["prefixDirectSites"] + c["admittedDirectSites"])
        self.assertEqual(c["directSites"], 22)
        self.assertEqual(c["admitted"], 5)
        self.assertEqual(c["instantiatedResults"], 2)
        self.assertEqual(result["records"][k["precise"]]["instantiations"], {})

    def test_scope_of_valid_literal_with_open_caller(self):
        b, k = graph()
        data = air_access.report(b, set(), {})
        rows = data["records"]
        earlier, later = rows[k["prefix"]], rows[k["before"]]
        self.assertIn("scalarInvocations", later)
        self.assertNotIn("prefix", later)
        self.assertEqual(earlier["prefix"]["calls"], earlier["calls"])
        self.assertEqual(len(call_closure.bindings(data)), 4)
        trace, = earlier["scalarInvocations"].values()
        self.assertEqual(trace["inputs"], (8,))
        self.assertEqual([dst for _, _, dst in trace["calls"]], [k["predicate"], k["assert"], k["assert"]])
        self.assertEqual([v for _, _, _, v, _ in trace["branches"]], [False, False])
        self.assertIn(("mask", 8, 7, 0), [row[2:6] for row in trace["steps"]])

    def test_unreachable_must_be_on_the_other_arm(self):
        b, k = graph()
        _, tab, _, _ = b[k["assert"]].scalar_code
        branch, = [n for n in tab if n and n[0] == "cond_br"]
        branch[2], branch[3] = branch[3], branch[2]
        self.assertIsNone(access_scalar.evaluate(b, k["demand"], (8,)))
        with self.assertRaisesRegex(ValueError, "unproved scalar"):
            access_graph.solve(b)

    def test_opaque_bool_is_not_true(self):
        b, k = graph()
        _, tab, _, _ = b[k["demand"]].scalar_code
        tab[2][2] = [-3]
        self.assertIsNone(access_scalar.evaluate(b, k["demand"], (8,)))

    def test_no_substitution_across_callers_or_missing_nested_bodies(self):
        b, k = graph()
        good = b[k["precise"]]
        b[k["zero"]].scalar_sites = good.scalar_sites.copy()
        with self.assertRaisesRegex(ValueError, "unproved scalar"):
            access_graph.solve(b)
        del b[k["assert"]]
        self.assertIsNone(access_scalar.evaluate(b, k["demand"], (8,)))

    def test_returning_false_is_distinct_from_asserting_it(self):
        b, k = graph()
        self.assertIsNotNone(access_scalar.evaluate(b, k["predicate"], (3,)))
        self.assertIsNone(access_scalar.evaluate(b, k["demand"], (3,)))
        for values in ((None,), (0,), (True,), (1 << 64,), (1, 2)):
            self.assertIsNone(access_scalar.evaluate(b, k["demand"], values))

    def test_record_and_nested_call_binding(self):
        b, k = graph()
        data = air_access.report(b, set(), {})
        leaf = data["records"][k["precise"]]["scalarInvocations"]
        row = leaf.pop(0)
        with self.assertRaisesRegex(ValueError, "missing scalar"):
            call_closure.bindings(data)
        leaf[0] = row
        row["calls"][1] = (k["predicate"], 3, k["demand"])
        with self.assertRaisesRegex(ValueError, "nested scalar"):
            call_closure.bindings(data)

    def test_missing_claim_or_wrong_branch(self):
        for change in ("branch", "claim"):
            b, k = graph()
            data = air_access.report(b, set(), {})
            trace = data["records"][k["precise"]]["scalarInvocations"][0]
            if change == "claim":
                trace["claim"] = "Other"
            else:
                fn, pc, ref, truth, step = trace["branches"][0]
                trace["branches"][0] = fn, pc, ref, not truth, step
            with self.assertRaisesRegex(ValueError, "wrong scalar"):
                call_closure.bindings(data)

    def test_recursion_and_arbitrary_memory_are_excluded(self):
        b, k = graph()
        self.assertIsNone(b[k["prefix"]].scalar_code)
        _, tab, _, _ = b[k["demand"]].scalar_code
        tab[1][1] = k["demand"]
        self.assertIsNone(access_scalar.evaluate(b, k["demand"], (8,)))

    def test_replay_including_specializations(self):
        b, _ = graph()
        data = air_access.report(b, set(), {})
        with tempfile.TemporaryDirectory() as d:
            replay = call_closure.verify(Path(d), 120, call_closure.bindings(data))
        self.assertEqual(replay["replay"], "kernel replay accepted 7")

    def test_changed_mask_and_underflow_fail_the_kernel(self):
        for steps in ((("mask", 3, 2, 0, 0, 0),), (("minus", 0, 1, 0, 0, 0),),
                      (("equal", 8, 8, 1, 0, 0), ("choose", 0, 0, 0, 1, 0))):
            with tempfile.TemporaryDirectory() as d:
                with self.assertRaisesRegex(ValueError, "call closure lean failed"):
                    call_closure.verify(Path(d), 120, {"Bad": ("scalar", steps, None)})


if __name__ == "__main__":
    unittest.main()
