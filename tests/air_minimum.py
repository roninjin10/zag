"""Uncounted many-item pointer demands and their actual callers."""
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler import access_graph, air_access, call_closure
from compiler.access_body import analyze, READ, UPDATE

EXAMPLE = ROOT / "tests/minimum-example"
PTR = [199, "many", 7, True, False, True]
WORD = [15, "int"]


def graph():
    b = air_access.read_graph(EXAMPLE, EXAMPLE/"air")[1]
    names = {v.name.split("#")[0].split(".")[-1]: k for k, v in b.items()}
    return b, names


def snippet(params, code, seq=None):
    args = [["arg", t, i] for i, t in enumerate(params)]
    instructions = args + code
    return analyze(dict(schema="zag.air-access.v5", name="f#1", sourceFile="root.zig", sourceSha256="a"*64,
                        parameters=params, result=[7, "int"], varargs=False, instructions=instructions,
                        body=list(range(len(instructions))) if seq is None else seq), "test")


class Minimum(unittest.TestCase):
    def test_compiled_minima_and_count_guard(self):
        bodies, k = graph()
        data = air_access.report(bodies, set(), {})
        rows = data["records"]
        self.assertEqual(set(bodies)-set(data["conditionalBodies"]), {k[x] for x in ("unknown", "counted", "unrelated")})
        self.assertEqual(rows[k["forwardTwo"]]["minimumElements"], {0: 2, 1: 1})
        self.assertEqual(rows[k["outer"]]["minimumElements"], {0: 5})
        self.assertEqual(rows[k["pair"]]["minimumElements"], {0: 2})
        self.assertEqual(rows[k["replace"]]["minimumElements"], {0: 4})
        self.assertEqual(rows[k["replace"]]["requires"], {0: UPDATE})
        checked = rows[k["checkedPair"]]
        self.assertEqual(checked["minimumGuards"][0][1:4], [0, 1, 2])
        self.assertEqual(checked["extents"], {0: 1})
        claims = call_closure.bindings(data)
        self.assertIn("Minimum2Within5", claims)
        self.assertIn(("floor", 2, 2), claims.values())
        with tempfile.TemporaryDirectory() as d:
            result = call_closure.verify(Path(d), 120, claims)
        self.assertEqual(result["claims"], [*call_closure.CLAIMS, *claims])

    def test_recursive_permutation_and_audit(self):
        rec = snippet([PTR, PTR], [["ptr_elem_val", 0, -6], ["call", 1, [1, 0], -1]])
        bodies = {1: rec}
        active, rejected = access_graph.solve(bodies)
        self.assertFalse(rejected)
        self.assertEqual(rec.minima, {0: 3, 1: 3})
        rec.minima[1] = 2
        with self.assertRaisesRegex(ValueError, "insufficient caller minimum"):
            access_graph.audit(bodies, active)

    def test_mutual_recursion_and_no_bootstrap(self):
        a = snippet([PTR], [["call", 2, [0], -1]])
        b = snippet([PTR], [["call", 1, [0], -1]])
        active, _ = access_graph.solve({1: a, 2: b})
        self.assertEqual(active, {1: {}, 2: {}})
        self.assertFalse(a.minima or b.minima)
        b = snippet([PTR], [["ptr_elem_val", 0, -10], ["call", 1, [0], -1]])
        active, _ = access_graph.solve({1: a, 2: b})
        self.assertEqual(active, {1: {0: READ}, 2: {0: READ}})
        self.assertEqual(a.minima, {0: 7})

    def test_prefix_cannot_use_later_requirements(self):
        reader = snippet([PTR], [["ptr_elem_val", 0, -5], ["ret", 1]])
        caller = snippet([PTR], [["call", 2, [0], -1], ["assembly"], ["ptr_elem_val", 0, -20]])
        data = air_access.report({1: caller, 2: reader}, set(), {})
        part = data["records"][1]["prefix"]
        self.assertEqual(part["minimumElements"], {0: 2})
        self.assertEqual(part["minimumAccesses"], [])
        self.assertIn("Minimum2Within2", call_closure.bindings(data))

    def test_plain_permission_is_not_a_host_extent(self):
        reader = snippet([PTR], [["ptr_elem_val", 0, -4]])
        data = air_access.report({1: reader}, set(), {"exported": (1, {0: READ})})
        self.assertEqual(data["entries"]["exported"]["status"], "missing foreign premise")
        self.assertNotIn("Foreign1", call_closure.bindings(data))

    def test_no_guard_on_a_different_branch(self):
        read = snippet([PTR], [["ptr_elem_val", 0, -5]])
        call = snippet([PTR, WORD], [["cmp_gt", 1, -5], ["call", 2, [0], -1],
                                      ["cond_br", 2, [], [3]]], [0, 1, 2, 4])
        self.assertIn(1, access_graph.solve({1: call, 2: read})[1])

    def test_missing_minimum_or_guard_cannot_replay(self):
        for key in ("outer", "checkedPair"):
            b, k = graph()
            data = air_access.report(b, set(), {})
            record = data["records"][k[key]]
            if key == "outer":
                record["minimumElements"][0] = 1
            else:
                record["minimumGuards"] = []
            with self.assertRaisesRegex(ValueError, "minimum guard|required extent"):
                call_closure.bindings(data)

    def test_kernel_rejects_weak_guard(self):
        with tempfile.TemporaryDirectory() as d:
            with self.assertRaisesRegex(ValueError, "call closure lean failed"):
                call_closure.verify(Path(d), 120, {"Guard": ("floor", 2, 1)})


if __name__ == "__main__":
    unittest.main()
