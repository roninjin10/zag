"""Cross-call allocation requests from compiled Zig, including both recovery paths."""
import copy
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler import access_capture, access_request, air_access, call_closure

EXAMPLE = ROOT / "tests/request-example"
AIR = EXAMPLE / "air"


def compiled():
    rows = {}
    for _, row in access_capture.directory_records(AIR):
        shape = access_request.recognize(row)
        if shape:
            rows[shape["kind"]] = row
    return rows


def graph():
    return air_access.read_graph(EXAMPLE, AIR)[1]


class Requests(unittest.TestCase):
    def test_replay_and_open_callees(self):
        bodies = graph()
        data = air_access.report(bodies, set(bodies), {})
        requests = data["byteRequests"]
        self.assertEqual(sorted(v["caller"]["scale"] for v in requests.values()), [1, 24])
        for key, proof in requests.items():
            dst = proof["caller"]["bytes"]
            self.assertIn("open", data["records"][key])
            self.assertIn("open", data["records"][dst])
            self.assertIn(proof["caller"]["multiply"], data["conditionalBodies"])
            self.assertIn([proof["dispatch"]["callbackAt"], None], data["records"][dst]["calls"])
        groups = call_closure.bindings(data)
        self.assertEqual(sum(k.startswith("Request") for k in groups), 3)
        with tempfile.TemporaryDirectory() as d:
            checked = call_closure.verify(Path(d), 120, groups)
        self.assertEqual(checked["claims"], [*call_closure.CLAIMS, *groups])

    def test_every_link_is_required(self):
        bodies = graph()
        data = air_access.report(bodies, set(), {})
        for k, proof in data["byteRequests"].items():
            for callee in ("multiply", "bytes"):
                reduced = bodies.copy()
                del reduced[proof["caller"][callee]]
                result = air_access.report(reduced, set(), {})
                self.assertNotIn(k, result.get("byteRequests", {}))
            corrupt = copy.deepcopy(data)
            corrupt["byteRequests"][k]["dispatch"]["callbackAt"] += 1
            with self.assertRaisesRegex(ValueError, "wrong byte request binding"):
                call_closure.bindings(corrupt)

    def test_swapped_argument_positions(self):
        for row in compiled().values():
            x, y = [i for i in row["instructions"] if i and i[0] == "arg"][-2:]
            x[2], y[2] = y[2], x[2]
            self.assertIsNone(access_request.recognize(row))
            y[2] = x[2]
            self.assertIsNone(access_request.recognize(row))

    def test_actual_operands_and_guards(self):
        records = compiled()
        self.assertEqual(set(records), {"multiply", "checked", "dispatch"})
        changes = [
            ("multiply", "mul_with_overflow", 1, 1),
            ("multiply", "cmp_neq", 2, -5),
            ("multiply", "ret", 2, "OutOfMemory"),
            ("checked", "is_non_err", 1, 1),
            ("checked", "unwrap_errunion_payload", 1, 1),
            ("checked", "ret", 2, "Overflow"),
            ("dispatch", "is_non_null", 1, 1),
            ("dispatch", "cmp_eq", 2, -5),
            ("dispatch", "sub", 2, -5),
            ("dispatch", "ptr_add", 2, -5),
            ("dispatch", "memset", 2, -4),
            ("dispatch", "struct_field_ptr_index_1", 0, "struct_field_ptr_index_0"),
        ]
        for key, tag, position, new in changes:
            with self.subTest(key=key, tag=tag):
                row = copy.deepcopy(records[key])
                inst = next(i for i in row["instructions"] if i and i[0] == tag)
                self.assertNotEqual(inst[position], new)
                inst[position] = new
                self.assertIsNone(access_request.recognize(row))

    def test_substitute_unrelated_count_or_failure(self):
        for role in ("checked", "dispatch"):
            row = compiled()[role]
            call = [i for i in row["instructions"] if i and i[0] == "call"][-1]
            call[2][1] = 2  # return address is also a usize
            self.assertIsNone(access_request.recognize(row))
        row = compiled()["dispatch"]
        error = next(i for i in row["instructions"] if i and i[0] == "ret" and len(i) == 3)
        error[2] = "Other"
        self.assertIsNone(access_request.recognize(row))

    def test_complete_blocks_no_name_shortcut(self):
        for row in compiled().values():
            row["name"] = "unrelated#994"
            row["sourceFile"] = "custom.zig"
            self.assertIsNotNone(access_request.recognize(row))
            row["body"].append(len(row["instructions"]))
            row["instructions"].append(["unreach"])
            self.assertIsNone(access_request.recognize(row))

    def test_kernel_rejects_changed_specialization(self):
        def substitute(obj):
            plan = original(obj)
            # Keep the actual proposition intact and apply the general
            # theorem at a different width in the proof term.
            args = plan[-1][-1][1][0][1]
            self.assertEqual(args[-1], 24)
            args[-1] = 23
            return plan

        groups = {"RequestRule": ("request", None, None), "Site": ("request", 24, None)}
        original = call_closure.plan_section
        with tempfile.TemporaryDirectory() as d, patch.object(call_closure, "plan_section", substitute):
            with self.assertRaisesRegex(ValueError, "call closure lean failed"):
                call_closure.verify(Path(d), 120, groups)


if __name__ == "__main__":
    unittest.main()
