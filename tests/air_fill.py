"""Every iteration must initialize its own element before the array is returned."""
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler import access_capture, access_fill, air_access, call_closure
from compiler.access_body import analyze

EXAMPLE = ROOT / "tests/fill-example"


def fixture():
    bodies = air_access.read_graph(EXAMPLE, EXAMPLE/"air")[1]
    keys = {v.name.split("#")[0].split(".")[-1]: k for k, v in bodies.items()}
    return air_access.report(bodies, set(bodies), {}), keys


def record(name):
    return next(r for _, r in access_capture.directory_records(EXAMPLE/"air")
                if r["name"].startswith("root." + name + "#"))


class Fill(unittest.TestCase):
    def test_callers_and_full_extent(self):
        data, keys = fixture()
        self.assertEqual({n for n, k in keys.items() if k in data["conditionalBodies"]},
                         {"full", "split", "bytes", "firstByte", "last", "end"})
        self.assertEqual(data["arrayFills"], 3)
        self.assertEqual(data["counts"]["all"]["admittedDirectSites"], 3)
        for name, count, stride in (("full", 5, 8), ("split", 5, 8), ("bytes", 12, 1)):
            row = data["records"][keys[name]]
            loop = row["arrayFill"]
            self.assertEqual((loop["length"], loop["stride"], loop["bytes"]), (count, stride, count*stride))
            self.assertEqual(row["result"], "aggregate")
        groups = call_closure.bindings(data)
        self.assertEqual(sum(k.startswith("Fill") for k in groups), 3)
        with tempfile.TemporaryDirectory() as d:
            replay = call_closure.verify(Path(d), 120, groups)["replay"]
            self.assertEqual(replay, "kernel replay accepted 20")

    def reject(self, update, name="full"):
        r = record(name)
        update(r["instructions"])
        b = analyze(r, "mutation")
        self.assertIsNotNone(b.barrier)
        access_fill.recognize(r, b)
        self.assertIsNotNone(b.barrier)
        self.assertIsNone(b.fill)

    def test_parameter_identity_stays_open(self):
        r = record("full")
        r["instructions"][0][2] = -1
        b = analyze(r, "mutation")
        access_fill.recognize(r, b)
        self.assertEqual(b.barrier, (0, "parameter identity"))
        self.assertIsNone(b.fill)

    def test_counter_guard_step_exit_and_destination(self):
        for pc, field, wrong in ((4, 2, -5), (7, 1, 1), (10, 1, 7), (10, 2, -8), (10, 2, -10),
                                 (11, 1, 3), (11, 2, -4), (11, 4, 8), (14, 1, 3), (15, 1, 5),
                                 (16, 1, 8), (18, 2, -6), (19, 1, 1), (20, 1, 8)):
            with self.subTest(pc=pc, field=field, wrong=wrong):
                self.reject(lambda t: t[pc].__setitem__(field, wrong))

    def test_no_holes_hidden_accesses_or_early_breaks(self):
        for node in (["load", 1, [180, "array"]], ["br", 5, -3], ["mul", 0, -2], ["store", 3, -6],
                     ["ret", -1], ["call", 42, [], -1], ["sub", 1, -4], ["add", 0, -1]):
            self.reject(lambda t: t.__setitem__(13, node))
        self.reject(lambda t: t[14].__setitem__(2, -2))
        self.reject(lambda t: t[15].__setitem__(1, 8), "split")
        self.reject(lambda t: t[15].__setitem__(2, -2), "split")

    def test_exact_returned_array_and_layout(self):
        for pc, field, wrong in ((22, 1, 1), (23, 1, 3), (23, 2, [180, "struct"]),
                                 (24, 2, 0), (25, 1, 1)):
            self.reject(lambda t: t[pc].__setitem__(field, wrong))
        self.reject(lambda t: t[21][2][2][0][1].__setitem__(1, 32))
        self.reject(lambda t: t[11][3].__setitem__(2, 7))

    def test_events_and_coverage_bound_to_replay(self):
        for change in ("load", "store", "bound", "bytes", "drop", "comparison", "offset", "arrayPointer", "elementType"):
            data, keys = fixture()
            row = data["records"][keys["full"]]
            if change == "drop":
                del row["arrayFill"]
                data["arrayFills"] -= 1
            elif change == "bound":
                row["bounds"].clear()
            else:
                row["arrayFill"][change] += 1
            with self.assertRaisesRegex(ValueError, "array fill"):
                call_closure.bindings(data)

    def test_kernel_requires_exact_trip_count_and_byte_extent(self):
        for bad in (((4, 5, 8), 40), ((6, 5, 8), 40), ((5, 5, 8), 32)):
            with tempfile.TemporaryDirectory() as d:
                with self.assertRaisesRegex(ValueError, "call closure lean failed"):
                    call_closure.verify(Path(d), 120, {"Bad": ("fill", *bad)})


if __name__ == "__main__":
    unittest.main()
