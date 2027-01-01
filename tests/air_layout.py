"""Check a field-built result and a typed allocation through compiled AIR."""
import copy
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler import access_capture, access_request, access_result, air_access, call_closure
from compiler.access_body import analyze

EXAMPLE = ROOT / "tests/layout-example"
AIR = EXAMPLE / "air"


def records():
    return [r for _, r in access_capture.directory_records(AIR)]


def classify(r):
    b = analyze(r, "test")
    access_result.recognize(r, b)
    return b


def graph():
    return air_access.read_graph(EXAMPLE, AIR)[1]


def constructor():
    return next(r for r in records() if r["name"].startswith("root.create#"))


def member(rows, name):
    return next(v for v in rows.values() if v["name"].startswith("root." + name + "#"))


class Layout(unittest.TestCase):
    def test_compiled_and_replayed(self):
        bodies = graph()
        data = air_access.report(bodies, set(bodies), {})
        self.assertEqual(data["constructedResults"], 1)
        self.assertEqual(sorted(v["stride"] for v in data["requestedSlices"].values()), [1, 24])
        for k, view in data["requestedSlices"].items():
            self.assertIn("open", data["records"][k])
            self.assertEqual(data["byteRequests"][view["target"]]["caller"]["scale"], view["stride"])
        row = member(data["records"], "create")
        self.assertEqual(row["result"], "aggregate")
        caller = member(data["records"], "readConstructed")
        self.assertNotIn("open", caller)
        self.assertIn("aggregate", caller["instantiations"].values())
        obj = row["construction"]
        self.assertEqual(obj["bytes"], 40)
        self.assertEqual(sorted((offset, n) for _, offset, n, _ in obj["stores"]),
                         [(0, 1), (8, 8), (16, 8), (24, 8), (32, 4)])
        groups = call_closure.bindings(data)
        self.assertEqual(sum(k.startswith("Field") for k in groups), 5)
        self.assertEqual(sum(k.startswith("Initialize") for k in groups), 1)
        self.assertEqual(sum(k.startswith("Layout") for k in groups), 2)
        with tempfile.TemporaryDirectory() as d:
            replay = call_closure.verify(Path(d), 120, groups)
        self.assertEqual(replay["claims"], [*call_closure.CLAIMS, *groups])

    def test_unproved_actual_remains_open(self):
        caller = next(r for r in records() if r["name"].startswith("root.readConstructed#"))
        call = next(i for i in caller["instructions"] if i and i[0] == "call")
        signature = classify(constructor()).params
        for undefined in (-1, -2):
            call[2][0] = undefined
            b = analyze(caller, "test", {call[1]: (signature, "aggregate")})
            self.assertIn("unproved by-value argument", b.barrier[1])
            self.assertFalse(b.prefix)

    def test_defined_aggregate_is_not_a_pointer_grant(self):
        ptr = [51, "one", 2, True, False, True]
        r = dict(name="use#11", varargs=False, sourceFile="a.zig", sourceSha256="f"*64,
                 schema="zag.air-access.v5", parameters=[ptr], result=[2, "int"], body=[0, 1, 2, 3, 4],
                 instructions=[["arg", ptr, 0], ["call", 22, [0], -1], ["agg_field_val", 1, 0, True],
                               ["load", 2, [2, "int"]], ["ret", 3]])
        b = analyze(r, "test", {22: ((tuple(ptr),), "aggregate")})
        self.assertEqual(b.instantiations, {1: "aggregate"})
        self.assertEqual(b.barrier, (3, "unproved read origin"))

    def test_missing_store_or_undefined_value(self):
        r = constructor()
        obj = classify(r).construction
        for pc, _, _, _ in obj["stores"]:
            for replacement in (None, -1, -2, obj["slot"]):
                with self.subTest(pc=pc, replacement=replacement):
                    test = copy.deepcopy(r)
                    if replacement is None:
                        test["instructions"][pc] = None
                        test["body"].remove(pc)
                    else:
                        test["instructions"][pc][2] = replacement
                    self.assertIsNotNone(classify(test).barrier)

    def test_nested_layout_and_wrong_parent(self):
        r = constructor()
        slot = classify(r).construction["slot"]
        for offset in (0, 17, 2**64):
            test = copy.deepcopy(r)
            test["instructions"][slot][2][2][1][0] = offset
            self.assertIsNotNone(classify(test).barrier)
        test = copy.deepcopy(r)
        test["instructions"][slot][2][2][1][1][2][1][0] = 0
        self.assertIsNotNone(classify(test).barrier)
        pc = next(i for i in r["instructions"] if i and i[0].startswith("struct_field_ptr") and i[1] != slot)
        pc[1] = slot
        self.assertIsNotNone(classify(r).barrier)

    def test_changed_stride_does_not_discharge_the_slice(self):
        bodies = graph()
        key = next(k for k, b in bodies.items() if b.request and b.request.get("stride") == 24)
        bodies[key].request["stride"] = 23
        data = air_access.report(bodies, set(bodies), {})
        self.assertNotIn(key, data["requestedSlices"])
        self.assertIn("open", data["records"][key])
        self.assertIn(bodies[key].request["target"], data["byteRequests"])

    def test_unrelated_count_or_try_operand(self):
        r = next(row for row in records() if (access_request.recognize(row) or {}).get("stride") == 24)
        for op, idx in (("try", 2), ("sub", 1), ("ptr_add", 2), ("slice", 2)):
            changed = copy.deepcopy(r)
            step = next(i for i in changed["instructions"] if i and i[0] == op)
            step[idx] = -5
            self.assertIsNone(access_request.recognize(changed))

    def test_kernel_rejects_distinct_strides_and_outside_store(self):
        for groups in ({"SizeRule": ("request", None, None), "Bad": ("layout", 23, 24)},
                       {"Bad": ("leaves", [(0,), (1, 0), (1, 1)], [(0,), (1, 0)])},
                       {"Bad": ("field", (9, 8), 16)}):
            with self.subTest(groups=groups), tempfile.TemporaryDirectory() as d:
                with self.assertRaisesRegex(ValueError, "call closure lean failed"):
                    call_closure.verify(Path(d), 120, groups)


if __name__ == "__main__":
    unittest.main()
