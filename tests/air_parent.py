"""Check projection contracts from compiler output, including the caller side."""
from copy import deepcopy
from pathlib import Path
import random
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler import access_capture, access_graph, access_parent, air_access, call_closure
from compiler.air_check import encoded


P = ROOT / "tests/parent-example"


def read(edit=None):
    with tempfile.TemporaryDirectory() as folder:
        path = P/"air"
        if edit:
            for raw, r in access_capture.directory_records(path):
                edit(r["name"].split("#")[0], r)
                (Path(folder)/(air_access.digest(r["name"].encode())+".json")).write_bytes(encoded(r))
            path = Path(folder)
        _, b, _, bound = air_access.read_graph(P, path)
    return b, air_access.report(b, bound, {})


class Parent(unittest.TestCase):
    def test_caller_identity_and_permissions(self):
        b, d = read()
        self.assertEqual({k: v["requires"] for k, v in d["records"].items() if "open" not in v},
                         {k: {0: "update" if k in (221, 226) else "read"}
                          for k in (178, 179, 188, 211, 216, 221, 226)})
        self.assertEqual(d["records"][233]["open"], (1, "unproved enclosing object"))
        self.assertEqual(set(d["parentRequirements"]), {188, 226})
        self.assertEqual(d["parentRequirements"][188]["layout"], (174, 184, 1, 8, 16, 4, 8, 4))
        self.assertEqual(d["openParents"], [])
        self.assertEqual(d["localParents"][0]["body"], 211)
        self.assertEqual([(x["caller"], x["at"], x["target"], x.get("projection"), x.get("argument"), x["status"])
                          for x in d["parentCalls"]], [
                              (179, 7, 188, 5, 6, "body"), (216, 8, 188, 6, 7, "body"),
                              (221, 7, 226, 5, 6, "body"), (233, 1, 188, None, None, "open")])
        self.assertEqual(b[216].calls[0].actual[0].path, (1, 1))
        groups = call_closure.bindings(d, b)
        self.assertIn("Transfer178At1To179", groups)
        self.assertEqual(sum(spec[0] == "embedding" for spec in groups.values()), 6)
        with tempfile.TemporaryDirectory() as home:
            result = call_closure.verify(Path(home), 120, groups)
        self.assertEqual(result["replay"], "kernel replay accepted 13")

    def test_formal_child_grant_does_not_supply_parent(self):
        b, _ = read()
        entries = {"read": (188, {0: "read"}), "exact": (179, {0: "read"})}
        d = air_access.report(b, set(b), entries)
        self.assertEqual(d["entries"]["read"]["missing"], {0: "read"})
        self.assertEqual(d["entries"]["read"]["status"], "missing foreign premise")
        self.assertEqual(d["entries"]["exact"]["status"], "conditional typed accesses")
        call_closure.bindings(d, b, entries)
        d["entries"]["read"].update(missing={}, status="conditional typed accesses")
        with self.assertRaises(ValueError):
            call_closure.bindings(d, b, entries)

    def test_sibling_and_weaker_alignment(self):
        def sibling(name, r):
            if name == "root.exact":
                r["fieldLayouts"][0][3] = 2
                r["instructions"][5][0] = "struct_field_ptr_index_2"
        b, d = read(sibling)
        self.assertEqual(d["records"][179]["open"], (7, "unproved enclosing object"))
        self.assertEqual(d["records"][178]["open"], (1, "open callee"))
        self.assertNotIn("Parent179At7To188", call_closure.bindings(d, b))
        for who, column, value in [("root.exact", 6, 4), ("root.exact", 12, 16),
                                   ("root.read", 11, 16), ("root.read", 12, 16)]:
            def edit(name, r):
                if name == who:
                    r["fieldLayouts"][0][column] = value
            with self.subTest(who=who, column=column):
                b, d = read(edit)
                self.assertNotIn(179, d["conditionalBodies"])
                self.assertNotIn(178, d["conditionalBodies"])
                self.assertNotIn("Parent179At7To188", call_closure.bindings(d, b))

    def test_derived_argument_projected_prefix_and_dispatch(self):
        p = ROOT/"tests/parent-hop"
        _, b, _, bound = air_access.read_graph(p, p/"air")
        d = air_access.report(b, bound, {})
        self.assertEqual(d["parentRequirements"][1417]["layout"], (177, 186, 0, 0, 16, 8, 8, 8))
        self.assertEqual(d["records"][181]["requires"], {0: "update", 1: "read"})
        self.assertEqual(d["records"][1429]["open"], (3, "indirect or foreign call"))
        self.assertEqual(d["records"][1429]["control"]["additional"], [7, 13])
        self.assertEqual([(s["caller"], s["at"], s["root"], s["status"]) for s in d["parentCalls"]], [
            (181, 16, 1, "body"), (1429, 13, 0, "prefix"), (1534, 6, 0, "prefix"), (1535, 7, 0, "body")])
        goals = call_closure.bindings(d, b)
        self.assertIn("Dispatch181At16To1417", goals)
        self.assertIn("Parent181At16To1417", goals)
        self.assertIn("Parent1429At13To1417", goals)
        partial = deepcopy(d)
        partial["records"][1429]["prefix"]["calls"].append([100, 1417])
        active, _ = access_graph.solve(b)
        from compiler import access_control
        selected = access_control.extend(b, active, access_graph.prefixes(b, active))
        with self.assertRaisesRegex(ValueError, "missing checked parent transfer"):
            access_parent.derive(b, partial, selected)
        with tempfile.TemporaryDirectory() as home:
            replay = call_closure.verify(Path(home), 120, goals)
        self.assertEqual(replay["replay"], "kernel replay accepted 15")
        d["records"][181]["transfers"][0][2] = 0
        with self.assertRaisesRegex(ValueError, "changed call permission transfers"):
            call_closure.bindings(d, b)

    def test_local_inverse_in_checked_cut_and_whole_parent_separation(self):
        p = ROOT/"tests/parent-cut"
        _, b, _, bound = air_access.read_graph(p, p/"air")
        d = air_access.report(b, bound, {})
        self.assertEqual(d["openParents"], [])
        self.assertEqual(d["records"][204]["control"]["additional"], [7, 15])
        self.assertFalse(b[204].cancellations)
        self.assertEqual([(s["body"], s["at"], s["projection"]) for s in d["localParents"]], [(204, 13, 12)])
        self.assertEqual(d["records"][201]["open"], (9, "aliased mutable arguments"))
        self.assertEqual(d["records"][179]["requires"], {0: "update", 1: "read"})
        groups = call_closure.bindings(d, b)
        self.assertIn("ParentLocal204At13", groups)
        self.assertNotIn("Parent201At9To186", groups)
        with tempfile.TemporaryDirectory() as home:
            replay = call_closure.verify(Path(home), 120, groups)
        self.assertEqual(replay["replay"], "kernel replay accepted 9")
        d["localParents"].clear()
        d["openParents"].append((204, 13))
        with self.assertRaisesRegex(ValueError, "changed enclosing object evidence"):
            call_closure.bindings(d, b)

    def test_runtime_slots_skip_comptime_parameters(self):
        def shifted(name, r):
            if name == "root.read":
                r["instructions"][0][2] = 1
        b, d = read(shifted)
        self.assertEqual(d["parentRequirements"][188]["position"], 0)
        self.assertIn("Parent179At7To188", call_closure.bindings(d, b))

    def test_unmodelled_inverse_stays_open(self):
        for tag in ("root.read", "root.clear", "root.local"):
            def drop(name, r):
                if name == tag:
                    r["fieldLayouts"] = [v for v in r["fieldLayouts"] if not v[2]]
            b, d = read(drop)
            key = {"root.read": 188, "root.clear": 226, "root.local": 211}[tag]
            self.assertNotIn(key, d["conditionalBodies"])
            self.assertIn(key, [k for k, _ in d["openParents"]])
            call_closure.bindings(d, b)

    def test_layout_and_qualifier_validation(self):
        for idx, value in ((0, -1), (1, -1), (2, 1), (3, True), (3, 0),
                           (6, 16), (7, 2**64), (8, 0), (9, 0), (10, 3), (11, False)):
            def edit(name, r):
                if name == "root.read":
                    r["fieldLayouts"][0][idx] = value
            with self.subTest(idx=idx, value=value), self.assertRaises(ValueError):
                read(edit)
        for pc in (1, 3):
            def change(name, r):
                if name == "root.read":
                    r["instructions"][pc][2][2] += 1
            b, d = read(change)
            self.assertNotIn(188, d["conditionalBodies"])

    def test_replay_and_independent_transfer_audit(self):
        b, d = read()
        for change in (lambda x: x["parentRequirements"].pop(188), lambda x: x["parentCalls"].pop(),
                       lambda x: x["parentCalls"][0].update(argument=5), lambda x: x["openParents"].append((211, 6)),
                       lambda x: x["parentCalls"][-1].update(status="body"), lambda x: x.pop("parentBoundary"),
                       lambda x: x["localParents"][0].update(projection=3)):
            with self.subTest(change=change), self.assertRaises(ValueError):
                other = deepcopy(d)
                change(other)
                call_closure.bindings(other, b)
        other = deepcopy(d)
        other["records"][179]["transfers"][0][2] = -1
        with self.assertRaisesRegex(ValueError, "changed call permission transfers"):
            call_closure.bindings(other, b)
        for k, field, value in ((188, "local", []), (211, "result", None)):
            other = deepcopy(d)
            other["records"][k][field] = value
            with self.assertRaises(ValueError):
                call_closure.bindings(other, b)
        active, _ = access_graph.solve(b)
        b[179].calls[0].projections = None
        with self.assertRaisesRegex(ValueError, "missing enclosing object"):
            access_graph.audit(b, active)

    def test_alignment_and_bounds_properties(self):
        r = next(r for _, r in access_capture.directory_records(P/"air") if r["name"].startswith("root.read#"))
        row = r["fieldLayouts"][0]
        rng = random.Random(7721)
        for _ in range(256):
            offset, span, parent, child = (rng.randrange(20), rng.randrange(1, 17),
                                          1 << rng.randrange(6), 1 << rng.randrange(6))
            row[6:9], row[11:13] = (offset, 16, span), (parent, child)
            if offset + span > 16:
                with self.assertRaises(ValueError):
                    access_parent.layouts(r)
            else:
                self.assertEqual(2 in access_parent.layouts(r),
                                 parent <= 8 and child <= 8 and offset % max(child, 4) == 0)

    def test_kernel_requires_both_descriptors_and_real_bounds(self):
        out = (174, 184, 1, 8, 16, 4, 8, 4)
        for col in range(len(out)+1):
            back = list(out)
            left = out
            if col == len(out):
                back[5] = 9
                left = back
            else:
                back[col] += 1
            with self.subTest(column=col), tempfile.TemporaryDirectory() as tmp:
                with self.assertRaisesRegex(ValueError, "call closure lean failed"):
                    call_closure.verify(Path(tmp), 120, {"InverseTest": ("embedding", left, back)})


if __name__ == "__main__":
    unittest.main()
