"""Allocation hypotheses must stay attached to their exact caller and reply."""
from copy import deepcopy
from pathlib import Path
from unittest.mock import patch
import json
import random
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler import access_capture, access_frame, access_result, air_access, call_closure
from compiler.access_body import UPDATE
from compiler.air_check import encoded


EXAMPLE = ROOT / "tests/frame-example"


def fixture(air=EXAMPLE/"air"):
    _, bodies, _, bound = air_access.read_graph(EXAMPLE, air)
    ids = {b.name.split("#")[0].split(".")[-1]: k for k, b in bodies.items()}
    return bodies, ids, air_access.report(bodies, bound, {})


def modified(name, edit):
    # Replay from the AIR projection. Changing the JSON of a derived
    # receipt alone cannot exercise the actual inference rule.
    with tempfile.TemporaryDirectory() as tmp:
        for raw, row in access_capture.directory_records(EXAMPLE/"air"):
            if row["name"].startswith("root." + name + "#"):
                edit(row, row["instructions"])
                raw = encoded(row)
            (Path(tmp)/(air_access.digest(row["name"].encode()) + ".json")).write_bytes(raw)
        return fixture(Path(tmp))


class Frame(unittest.TestCase):
    def test_real_caller_replay(self):
        b, ids, d = fixture()
        self.assertEqual(set(d["recordFrames"]), {ids["copy"], ids["nonempty"]})
        self.assertEqual([k for k, *_ in d["otherRecordCopies"]], [ids["changed"]])
        self.assertEqual([k for k, *_ in d["otherDuplicateCalls"]], [ids["other"]])
        self.assertEqual(len(d["conditionalBodies"]), 3)
        self.assertEqual(d["counts"]["all"]["openDirectSites"], 15)
        self.assertEqual(d["counts"]["all"]["prefixDirectSites"], 5)
        self.assertEqual(d["firstErrorUses"], 2)
        self.assertEqual(set(d["firstErrorHandlers"]), {ids["remember"]})
        x = d["recordFrames"][ids["copy"]]
        self.assertEqual((x["field"], x["size"]), (1, 32))
        self.assertEqual(x["fields"], [(15, 0, 8), (182, 8, 16), (2, 24, 1)])
        self.assertEqual(x["requires"], {0: UPDATE})
        self.assertEqual(x["checkedCalls"], [(6, ids["defaults"]), (25, ids["remember"])])
        self.assertEqual(x["transfers"], [(25, 0, 0, UPDATE)])
        self.assertEqual(x["failure"]["errors"], [22, 23])
        self.assertEqual(x["failure"]["end"], 27)
        self.assertEqual(x["success"]["end"], 31)
        self.assertEqual(x["input"][1][2], 3)
        self.assertEqual(d["recordFrames"][ids["nonempty"]]["input"][1][2], 10)
        self.assertEqual(set(x["openPremises"]), {"success", "failure", "either"})
        dep = x["dependency"]
        self.assertEqual([dep["indirectAt"], None], d["records"][dep["dispatch"]]["calls"][0])
        for key in (ids["copy"], ids["nonempty"], ids["use"], ids["second"], x["target"], dep["dispatch"]):
            self.assertIn("open", d["records"][key])
            self.assertNotIn(key, d["conditionalBodies"])
            self.assertNotIn("result", d["records"][key])
        groups = call_closure.bindings(d, b)
        self.assertEqual(groups["FrameField1Of3"], ("resultFrame", 1, 3))
        self.assertIn("FirstRecordedError", groups)
        with tempfile.TemporaryDirectory() as tmp:
            result = call_closure.verify(Path(tmp), 120, groups)
        self.assertEqual(result["claims"], [*call_closure.CLAIMS, *groups])
        self.assertEqual(result["replay"], "kernel replay accepted 25")

    def test_no_promotion_if_derivation_removed(self):
        _, _, d = fixture()
        with patch.object(access_frame, "derive", lambda *_: {}):
            _, _, other = fixture()
        for key in ("conditionalBodies", "counts", "records", "entries", "barriers"):
            self.assertEqual(d[key], other[key])
        self.assertNotIn("recordFrames", other)

    def test_operand_mutations(self):
        cases = {
            "test subject": (17, 1, 6),
            "wrong polarity": (17, 0, "is_err"),
            "wrong payload": (18, 1, 6),
            "wrong element": (19, 2, [49, "slice", 4, True, False, True]),
            "mutable cast": (19, 2, [49, "slice", 2, False, False, True]),
            "wrong join": (21, 2, 19),
            "ignored extract": (22, 1, 6),
            "passed extract": (23, 1, 6),
            "wrong error": (24, 1, 1),
            "wrong receiver": (25, 2, [5, 24]),
            "slot escape": (6, 2, [5]),
            "wrong failed load": (26, 1, 2),
            "wrong success load": (30, 1, 2),
            "wrong failed return": (27, 1, 6),
            "wrong success return": (31, 1, 6),
            "other field": (9, 0, "struct_field_ptr_index_2"),
            "wrong field root": (9, 1, 2),
            "wrong result stored": (29, 2, 6),
            "wrong receiver spill": (3, 2, 1),
        }
        for key, (pc, i, replacement) in cases.items():
            with self.subTest(key=key):
                b, ids, d = modified("copy", lambda r, t: t[pc].__setitem__(i, replacement))
                self.assertNotIn(ids["copy"], d.get("recordFrames", {}))
                self.assertIn(ids["nonempty"], d["recordFrames"])

    def test_larger_arm_does_not_abort_graph(self):
        def extra(r, t):
            t[14] = ["ret_addr"]
            t[10][1].insert(2, 14)
        b, ids, d = modified("copy", extra)
        self.assertEqual(set(d["recordFrames"]), {ids["nonempty"]})
        self.assertIn(ids["copy"], [k for k, *_ in d["otherRecordCopies"]])
        call_closure.bindings(d, b)

    def test_guarded_null_is_required(self):
        b, ids, d = modified("defaults", lambda r, t: t[1][4].clear())
        self.assertIn(ids["defaults"], d["conditionalBodies"])
        self.assertFalse(d["recordFrames"])
        self.assertEqual(len(d["otherRecordCopies"]), 3)
        self.assertNotIn("FirstRecordedError", call_closure.bindings(d, b))

    def test_no_claim_for_unrecognized_handler(self):
        for pc, key, value in ((9, 0, "is_non_null"), (11, 0, "struct_field_ptr_index_0"),
                               (12, 1, -3), (13, 2, -3)):
            with self.subTest(pc=pc):
                b, ids, d = modified("remember", lambda r, t: t[pc].__setitem__(key, value))
                self.assertFalse(d.get("firstErrorHandlers"))
                self.assertFalse(d.get("firstErrorUses"))
                self.assertNotIn("FirstRecordedError", call_closure.bindings(d, b))

    def test_unused_pointer_post_is_serialized_without_grant(self):
        def returning(r, t):
            r["result"] = r["parameters"][0]
            t[17] = ["ret", 0]
        b, ids, d = modified("remember", returning)
        x = d["recordFrames"][ids["copy"]]
        self.assertEqual(x["instantiations"][25]["root"], 0)
        self.assertFalse(d["firstErrorHandlers"])
        self.assertIn("recordFrames", json.loads(encoded(d)))
        self.assertNotIn("FirstRecordedError", call_closure.bindings(d, b))

    def test_missing_bounds_and_overlap(self):
        for offset in (0, 7, 9, 24, 32, 2**64-8):
            with self.subTest(offset=offset):
                b, ids, d = modified("copy", lambda r, t: r["resultLayout"][2][1].__setitem__(0, offset))
                self.assertEqual(set(d["recordFrames"]), {ids["nonempty"]})

    def test_layout_independent_byte_model(self):
        rng = random.Random(3982)
        for _ in range(512):
            size = rng.randrange(1, 80)
            fields = [(rng.randrange(0, size + 2), rng.randrange(0, 9)) for _ in range(rng.randrange(1, 7))]
            layout = [100, size, [[p, [i, n, None]] for i, (p, n) in enumerate(fields)]]
            occupied, valid = set(), True
            for offset, length in fields:
                span = set(range(offset, offset + length))
                if not span or occupied & span or not span <= set(range(size)):
                    valid = False
                occupied |= span
            self.assertEqual(access_result.layouts(layout, 0, (), {}), valid)

    def test_receipt_rebound_to_dependencies(self):
        b, ids, original = fixture()
        k = ids["copy"]
        with self.assertRaisesRegex(ValueError, "missing original record"):
            call_closure.bindings(original)
        cases = {
            "receiver": lambda d, x: x.update(receiver=1),
            "fewer premises": lambda d, x: x["openPremises"]["either"].pop(),
            "missing success": lambda d, x: x.pop("success"),
            "source length": lambda d, x: d["immutableArguments"].__setitem__(
                0, (*d["immutableArguments"][0][:-1], (*d["immutableArguments"][0][-1][:2],
                    2, *d["immutableArguments"][0][-1][3:]))),
            "copy": lambda d, x: d["allocationUses"][0]["duplicate"].update(copyAt=99999),
            "duplicate": lambda d, x: d["allocationUses"].append(d["allocationUses"][0]),
            "constructor": lambda d, x: d["records"][ids["defaults"]]["directReturns"][0].pop("nullFields"),
            "callee": lambda d, x: d["records"][ids["remember"]].update(record="irrelevant"),
            "dispatch": lambda d, x: d["records"][x["dependency"]["dispatch"]].update(record="wrong"),
            "missing edge": lambda d, x: d["records"][k]["calls"].pop(),
            "handler field": lambda d, x: d["firstErrorHandlers"][ids["remember"]].update(field=8),
            "promote": lambda d, x: d["records"][k].pop("open"),
        }
        for key, edit in cases.items():
            with self.subTest(key=key):
                d = deepcopy(original)
                edit(d, d["recordFrames"][k])
                with self.assertRaises((ValueError, KeyError)):
                    call_closure.bindings(d, b)

    def test_kernel_rejects_overlap_and_bad_field(self):
        for label, row in (("Overlap", ("fieldPair", (0, 10, 9, 24), 32)),
                           ("Past", ("resultFrame", 3, 3))):
            with self.subTest(label=label), tempfile.TemporaryDirectory() as tmp:
                with self.assertRaisesRegex(ValueError, "call closure lean failed"):
                    call_closure.verify(Path(tmp), 120, {label: row})


if __name__ == "__main__":
    unittest.main()
