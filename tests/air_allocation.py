"""Bind success, failure and the extent to the same compiled call."""
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler import access_allocation, access_capture, air_access, call_closure
from compiler.access_body import analyze

EXAMPLE = ROOT / "tests/allocation-example"


def fixture():
    _, bodies, _, bound = air_access.read_graph(EXAMPLE, EXAMPLE/"air")
    names = {b.name.split("#")[0].split(".")[-1]: k for k, b in bodies.items()}
    return air_access.report(bodies, bound, {}), names


def inspect(name, update):
    r = next(row for _, row in access_capture.directory_records(EXAMPLE/"air")
             if row["name"].startswith(f"root.{name}#"))
    update(r["instructions"])
    return access_allocation.identify(r, analyze(r, "modified"))


class Allocation(unittest.TestCase):
    def test_two_levels_and_partial_calls_do_not_close(self):
        data, names = fixture()
        calls = {v["caller"]: v for v in data["allocationUses"]}
        self.assertEqual(set(calls), {names[n] for n in ("forward", "checked", "reserve", "literal")})
        self.assertEqual(calls[names["forward"]]["target"], names["checked"])
        self.assertEqual(calls[names["forward"]]["layout"], calls[names["checked"]]["target"])
        self.assertEqual(data["allocationWrappers"], {names["checked"]: calls[names["checked"]]["layout"]})
        self.assertEqual(calls[names["literal"]]["count"], -20)
        self.assertEqual({k for k, c in calls.items() if "fill" in c}, {names["checked"], names["reserve"]})
        self.assertEqual(data["otherAllocationCalls"], [(names["recover"], 11, calls[names["reserve"]]["layout"])])
        for k in calls:
            self.assertIn("open", data["records"][k])
        groups = call_closure.bindings(data)
        self.assertEqual(sum(label.startswith("Allocation") for label in groups), 5)
        with tempfile.TemporaryDirectory() as d:
            result = call_closure.verify(Path(d), 120, groups)
            self.assertEqual(result["replay"], "kernel replay accepted 14")

    def test_catch_has_one_success_predecessor_and_immediate_failure(self):
        for i, pos, bad in ((11, 1, 7), (11, 0, "is_err"), (12, 1, 7), (13, 2, 7),
                            (14, 1, 7), (15, 1, 12), (16, 1, 7), (10, 2, [7, -2]), (10, 2, [-1, 1])):
            with self.subTest(pc=i):
                self.assertFalse(inspect("reserve", lambda t: t[i].__setitem__(pos, bad)))
        self.assertFalse(inspect("recover", lambda t: None))

    def test_try_propagates_the_error(self):
        for pc, pos, v in ((9, 1, 1), (10, 1, 1), (11, 1, 9), (12, 1, 8), (13, 2, 5)):
            with self.subTest(pc=pc):
                self.assertFalse(inspect("checked", lambda t: t[pc].__setitem__(pos, v)))

    def test_observe_only_the_selected_slice(self):
        for pc, pos, v in ((20, 1, 1), (21, 1, 19), (21, 2, -2), (18, 2, 0)):
            got = inspect("reserve", lambda t: t[pc].__setitem__(pos, v))
            self.assertNotIn("fill", got[10])

    def test_changed_wrapper_inputs_or_return(self):
        for i, pos, bad in ((8, 2, [5, -5]), (8, 2, [0, 1]), (16, 1, 0), (17, 1, 8), (15, 1, 1)):
            got = inspect("checked", lambda t: t[i].__setitem__(pos, bad))
            self.assertNotIn("forward", got[8])

    def test_caller_population_and_result_identity(self):
        for changed in ("failureSource", "payloadSource", "testSource", "layout", "fill", "wrapper", "drop", "extra"):
            data, names = fixture()
            calls = data["allocationUses"]
            v = next(u for u in calls if u["caller"] == names["checked"])
            if changed == "drop":
                data["otherAllocationCalls"].clear()
            elif changed == "extra":
                calls.append(v)
            elif changed == "wrapper":
                v["forward"]["count"] += 1
            elif changed == "fill":
                v["fill"]["slice"] += 1
            else:
                v[changed] += 1
            with self.assertRaisesRegex(ValueError, "allocation"):
                call_closure.bindings(data)

    def test_forwarding_requires_the_whole_evidence(self):
        for bogus in (None, {}, {"count": 1}):
            data, names = fixture()
            fake = next(u for u in data["allocationUses"] if u["caller"] == names["reserve"])
            fake["forward"] = bogus
            data["allocationWrappers"][names["reserve"]] = fake["layout"]
            with self.assertRaisesRegex(ValueError, "allocation wrapper"):
                call_closure.bindings(data)
        self.assertIn("forward", inspect("checked", lambda t: t[13].__setitem__(0, "try_cold"))[8])
        self.assertNotIn("forward", inspect("checked", lambda t: t[1].__setitem__(2, 0))[8])

    def test_all_open_still_enumerates_direct_callers(self):
        _, bodies, _, bound = air_access.read_graph(EXAMPLE, EXAMPLE/"air")
        for b in bodies.values():
            b.allocations.clear()
        data = air_access.report(bodies, bound, {})
        self.assertEqual(data["allocationUses"], [])
        self.assertEqual(len(data["otherAllocationCalls"]), 4)
        self.assertFalse(call_closure.allocation_paths(data))
        del data["otherAllocationCalls"]
        with self.assertRaisesRegex(ValueError, "missing or duplicate allocation"):
            call_closure.bindings(data)

    def test_kernel_rejects_a_wrong_tag_or_different_extent(self):
        for ids, sizes in (((1, 1, 2, 1), (4, 4)), ((1, 1, 1, 1), (4, 8))):
            groups = {"Rule": ("allocation", None, None), "Bad": ("allocation", ids, sizes)}
            with tempfile.TemporaryDirectory() as d:
                with self.assertRaisesRegex(ValueError, "call closure lean failed"):
                    call_closure.verify(Path(d), 120, groups)

    def test_unsigned_arithmetic_has_fresh_identity(self):
        word = [15, "int"]
        def index(test):
            t = [["arg", word, 0], ["add", 0, -5], ["bit_cast", 1, [9, "int"]],
                 ["cmp_lt", test, -8], ["slice_elem_val", -1, 1, [151, 2, 4, 8, 1, 8], None],
                 ["ret", 4], ["cond_br", 3, [4, 5], []]]
            return analyze(dict(name="test#1", sourceFile="a.zig", sourceSha256="a"*64, varargs=False,
                                parameters=[word], result=[2, "int"], schema="zag.air-access.v7",
                                body=[0, 1, 2, 3, 6], instructions=t), "test")
        self.assertEqual(index(2).ceilings[4], (1, 3, 3, True, 4))
        self.assertIsNotNone(index(0).barrier)


if __name__ == "__main__":
    unittest.main()
