"""Defined operands at continuing predecessors, optional arms and error paths."""
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler import access_capture, air_access, call_closure
from compiler.access_body import analyze

EXAMPLE = ROOT / "tests/join-example"


def fixture():
    bodies = air_access.read_graph(EXAMPLE, EXAMPLE/"air")[1]
    keys = {b.name.split("#")[0].split(".")[-1]: k for k, b in bodies.items()}
    return air_access.report(bodies, set(bodies), {}), keys


def record(name):
    return next(r for _, r in access_capture.directory_records(EXAMPLE/"air")
                if r["name"].startswith("root." + name + "#"))


def modified(name, replace):
    r = record(name)
    replace(r["instructions"])
    summaries = {n[1]: ((), "tagged") for n in r["instructions"]
                 if n and n[0] == "call" and len(n[2]) == 2}
    return analyze(r, "mutation", summaries)


class Join(unittest.TestCase):
    def test_constants_do_not_supply_identity(self):
        for value in (-3, -4, -1):
            def ambiguous(t):
                t[4][1] = t[5][1] = value
            b = modified("fallback", ambiguous)
            self.assertFalse(b.choices)
            self.assertEqual(b.barrier, (9, "unproved by-value argument 0"))
        b = modified("twice", lambda t: t[6].__setitem__(2, -3))
        self.assertFalse(b.choices)
        self.assertIsNone(b.post)

    def test_success_failure_and_returning_arms(self):
        data, k = fixture()
        self.assertEqual({n for n, i in k.items() if "open" in data["records"][i]},
                         {"early", "later", "partial", "opaqueLoad"})
        self.assertEqual((data["taggedResults"], data["taggedUses"], data["selectedValues"]), (4, 6, 13))
        self.assertEqual(data["records"][k["checked"]]["taggedReturns"][-1][-1], "Absent")
        self.assertEqual(data["records"][k["stop"]]["selections"][-1][2], [(6, 5)])
        self.assertEqual(len(data["records"][k["fallback"]]["selections"][-1][2]), 2)
        self.assertEqual(data["records"][k["opaqueLoad"]]["open"][1], "unproved read origin")
        self.assertEqual(data["records"][k["partial"]]["open"][1], "unproved by-value argument 0")
        claims = call_closure.bindings(data)
        with tempfile.TemporaryDirectory() as d:
            replay = call_closure.verify(Path(d), 120, claims)["replay"]
            self.assertEqual(replay, "kernel replay accepted 7")

    def test_prefix_stops_at_last_admitted_call(self):
        data, k = fixture()
        before = data["records"][k["early"]]["prefix"]
        self.assertEqual([s[0] for s in before["selections"]], ["arm", "join"])
        self.assertNotIn("prefix", data["records"][k["later"]])
        self.assertNotIn("selections", data["records"][k["opaqueLoad"]]["prefix"])

    def test_missing_guard_or_different_subject(self):
        for op in (["is_null", 3], ["is_non_null", 0], ["is_non_err", 3]):
            b = modified("fallback", lambda t: t.__setitem__(4, op))
            self.assertEqual(b.barrier, (9, "unproved by-value argument 0"))
        for op in (["is_err", 3], ["is_non_err", 0], ["is_non_null", 3]):
            b = modified("recover", lambda t: t.__setitem__(4, op))
            self.assertEqual(b.barrier, (10, "unproved by-value argument 0"))

    def test_complementary_arms(self):
        def flip(t):
            t[4][0] = "is_null"
            t[8][2], t[8][3] = t[8][3], t[8][2]
        b = modified("fallback", flip)
        self.assertIsNone(b.barrier)
        self.assertEqual(b.choices[0][4:8], ("is_null", False, "optional", True))

    def test_incomplete_error_or_branch_result(self):
        b = modified("checked", lambda t: t[7].pop())
        self.assertIsNone(b.post)
        with self.assertRaisesRegex(ValueError, "incomplete AIR traversal"):
            modified("twice", lambda t: t[6][1].pop())
        b = modified("twice", lambda t: t.__setitem__(5, ["not", 1, [33, "bool"]]))
        self.assertIsNone(b.post)
        self.assertIsNotNone(b.barrier)
        for missing in (-2, -1):
            b = modified("branch", lambda t: t[5].__setitem__(2, missing))
            self.assertIsNotNone(b.barrier)

    def test_caller_or_predecessor_mismatch(self):
        for problem in ("count", "subject", "constant", "missing", "operand", "use", "return"):
            data, k = fixture()
            caller = data["records"][k["fallback"]]
            rows = caller["selections"]
            if problem == "count":
                rows.pop()
            elif problem == "subject":
                rows[0] = (*rows[0][:-1], 0)
            elif problem == "constant":
                rows[0] = (*rows[0][:2], -3, *rows[0][3:-1], -3)
            elif problem == "missing":
                rows[1][2].pop()
            elif problem == "operand":
                rows[1][2][0] = (6, 1)
            elif problem == "use":
                caller["instantiations"].clear()
            else:
                data["records"][k["choose"]]["taggedReturns"].pop()
            with self.assertRaisesRegex(ValueError, "variant|incoming|predecessor|tagged|selection"):
                call_closure.bindings(data)

    def test_kernel_rejects_reversed_arms_and_omitted_predecessor(self):
        for bad in (("arm", (False, True), True), ("arm", (True, False), True),
                    ("choice", 2, [0]), ("choice", 2, [1, 1])):
            with tempfile.TemporaryDirectory() as d:
                with self.assertRaisesRegex(ValueError, "call closure lean failed"):
                    call_closure.verify(Path(d), 120, {"Bad": bad})


if __name__ == "__main__":
    unittest.main()
