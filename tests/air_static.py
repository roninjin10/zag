"""A read capability belongs to one actual operand, never to all constants."""
import copy
from pathlib import Path
import random
import json
import shutil
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler import access_allocation, access_capture, access_graph, air_access, call_closure
from compiler.access_body import READ, STORE, UPDATE, WRITE, Origin, analyze, immutable_arguments

EXAMPLE = ROOT / "tests/static-example"


def snapshot():
    _, bodies, _, bound = air_access.read_graph(EXAMPLE, EXAMPLE/"air")
    names = {v.name.split("#")[0].split(".")[-1]: k for k, v in bodies.items()}
    return bodies, names, bound


def fixture():
    bodies, names, bound = snapshot()
    return air_access.report(bodies, bound, {}), names


def record(fragment):
    return next(row for _, row in access_capture.directory_records(EXAMPLE/"air")
                if fragment in row["name"])


class Static(unittest.TestCase):
    def test_replay_and_caller_classes(self):
        data, ids = fixture()
        self.assertEqual(len(data["immutableArguments"]), 7)
        for name in ("fromNumbers", "fromString", "fromArgument"):
            self.assertIn(ids[name], data["conditionalBodies"])
        self.assertEqual(data["records"][ids["fromArgument"]]["requires"], {0: READ})
        for name in ("fromNumbers", "fromString"):
            self.assertFalse(data["records"][ids[name]]["requires"])
        self.assertFalse(record("root.mutable#")["immutableArguments"])
        self.assertEqual({k for k, _, _ in data["duplicateSources"]},
                         {ids["copy"], ids["padded"], ids["secondPadded"]})
        self.assertEqual([k for k, _, _ in data["otherDuplicateCalls"]], [ids["copyUnrelatedCount"]])
        self.assertEqual(set(data["duplicateBorrows"]), {ids["copyView"]})
        req = data["duplicateBorrows"][ids["copyView"]]
        self.assertEqual((req["root"], req["length"], req["requires"]), (1, 2, {0: READ, 1: READ}))
        for a, _, target in data["duplicateSources"]:
            self.assertIn("open", data["records"][a])
            self.assertIn("open", data["records"][target])
        groups = call_closure.bindings(data)
        self.assertEqual(sum(k.startswith("Duplicate") for k in groups), 2)
        with tempfile.TemporaryDirectory() as d:
            result = call_closure.verify(Path(d), 120, groups)
        self.assertEqual(result["claims"], [*call_closure.CLAIMS, *groups])
        self.assertEqual(result["replay"], "kernel replay accepted 25")

    def test_same_length_has_distinct_operand_evidence(self):
        data, names = fixture()
        a, b = [u for u in data["immutableArguments"] if u[0] in (names["padded"], names["secondPadded"])]
        self.assertEqual(a[-1][2:], (3, 3, 4, 12))
        self.assertEqual(a[-1][1:], b[-1][1:])
        self.assertNotEqual(a[4], b[4])
        self.assertNotEqual(a[-1][0], b[-1][0])
        # Equal dimensions may share arithmetic. They cannot share the binding.
        at = data["immutableArguments"].index(a)
        data["immutableArguments"][at] = (*a[:-1], b[-1])
        with self.assertRaisesRegex(ValueError, "immutable storage"):
            call_closure.bindings(data)

    def test_never_reuse_the_opaque_constant_marker(self):
        r = record("root.twoStrings#")
        for keep in (0, 1):
            v = copy.deepcopy(r)
            v["immutableArguments"] = [v["immutableArguments"][keep]]
            b = analyze(v, "one")
            self.assertEqual(b.barrier, (0, f"unproved by-value argument {1-keep}"))
            self.assertIsNone(b.calls[0].actual[1-keep])
        r["immutableArguments"] *= 2
        with self.assertRaisesRegex(ValueError, "unmatched immutable"):
            analyze(r, "both")

    def test_mode_and_formal_identity(self):
        bodies, names, _ = snapshot()
        a = bodies[names["fromString"]]
        edge, = a.calls
        target = bodies[edge.target]
        self.assertEqual(access_graph.transfer(a, edge, target, {0: READ}), ({}, None))
        for mode in (UPDATE, WRITE, STORE):
            self.assertIsNone(access_graph.transfer(a, edge, target, {0: mode})[0])
        self.assertIsNone(access_graph.transfer(a, edge, bodies[names["pick"]], {})[0])
        actual, = edge.actual
        edge.actual = (Origin(-1, actual.ty, ()),)
        self.assertIsNone(access_graph.transfer(a, edge, target, {0: READ})[0])

    def test_rejects_bad_storage_and_old_schema(self):
        base = record("root.copy#")
        for pos, wrong in ((0, 1 << 32), (1, 9), (2, 0), (2, 6), (3, 4), (4, 0), (5, 4), (5, True)):
            r = copy.deepcopy(base)
            r["immutableArguments"][0][3][pos] = wrong
            with self.assertRaisesRegex(ValueError, "immutable|pointer identity"):
                analyze(r, "bad layout")
        for field in (3, 4, 5):
            r = copy.deepcopy(base)
            ty = r["immutableArguments"][0][2]
            ty[field] = not ty[field]
            with self.assertRaisesRegex(ValueError, "immutable"):
                analyze(r, "bad flags")
        base["schema"] = "zag.air-access.v7"
        with self.assertRaisesRegex(ValueError, "unexpected immutable"):
            analyze(base, "bad schema")

    def test_generated_storage_dimensions(self):
        rng = random.Random(3394)
        r = record("root.copy#")
        row, = r["immutableArguments"]
        for _ in range(512):
            cap, stride = rng.randint(1, 65536), rng.choice((1, 2, 4, 8, 32, 2**63))
            size = rng.choice((0, cap, cap + 1, rng.randint(1, cap)))
            width = cap * stride + rng.choice((-1, 0, 1))
            row[-1][2:] = size, cap, stride, width
            good = 1 <= size <= cap and cap * stride <= width < 2**64
            try:
                value = immutable_arguments(r, r["instructions"])
            except ValueError:
                self.assertFalse(good)
            else:
                self.assertTrue(good)
                self.assertEqual(value[row[0], row[1]][1], tuple(row[-1]))

    def test_exact_copy_and_count(self):
        base = record("mem.Allocator.dupe")
        for pc, i, wrong in ((6, 2, 0), (10, 1, 4), (11, 1, 4), (13, 2, [8, -5]), (14, 1, 8),
                             (16, 1, 13), (17, 2, 8), (18, 1, 1), (19, 1, 17), (20, 1, 17),
                             (21, 1, 1), (21, 2, 17), (21, 0, "memmove"), (22, 1, 1), (23, 1, 13)):
            with self.subTest(pc=pc, field=i):
                r = copy.deepcopy(base)
                r["instructions"][pc][i] = wrong
                sites = access_allocation.identify(r, analyze(r, "modified"))
                self.assertNotIn("duplicate", sites.get(13, {}))

    def test_allocator_return_length_is_not_interchangeable(self):
        data, names = fixture()
        copy_fn = next(t for k, _, t in data["duplicateSources"] if k == names["copy"])
        view_fn = data["records"][copy_fn]["calls"][0][1]
        with tempfile.TemporaryDirectory() as d:
            air = Path(d)/"air"
            shutil.copytree(EXAMPLE/"air", air)
            for file in air.iterdir():
                row = json.loads(file.read_bytes())
                if row["name"] == data["records"][view_fn]["name"]:
                    view = row["instructions"][data["requestedSlices"][view_fn]["sliceAt"]]
                    self.assertEqual(view[0], "slice")
                    view[2] = -5  # Fixed one element, regardless of the request.
                    file.write_text(json.dumps(row) + "\n")
                    break
            else:
                self.fail("missing compiled allocator")
            _, bodies, _, bound = air_access.read_graph(EXAMPLE, air)
            after = air_access.report(bodies, bound, {})
        self.assertEqual(after["records"][copy_fn]["record"], data["records"][copy_fn]["record"])
        self.assertNotIn(view_fn, after["requestedSlices"])
        self.assertEqual(len(after["duplicateSources"]), 2)
        self.assertFalse(any(dst == copy_fn for _, _, dst in after["duplicateSources"]))
        self.assertFalse(any(u["caller"] == copy_fn for u in after["allocationUses"]))
        self.assertFalse(any(label.startswith(f"Duplicate{copy_fn}At") for label in call_closure.bindings(after)))

    def test_dropped_or_changed_contract(self):
        for what in ("source", "borrow", "length", "pending", "permission", "write", "return", "fromLen", "toLen"):
            data, names = fixture()
            if what == "source":
                data["duplicateSources"].pop()
            elif what == "borrow":
                data["duplicateBorrows"].clear()
            elif what == "length":
                data["duplicateBorrows"][names["copyView"]]["length"] += 1
            elif what == "pending":
                data["otherDuplicateCalls"].clear()
            elif what == "permission":
                data["immutableArguments"] = []
            else:
                item = next(u["duplicate"] for u in data["allocationUses"] if "duplicate" in u)
                if what in {"fromLen", "toLen"}:
                    pc, value = item[what]
                    item[what] = pc, value+1
                else:
                    item["write" if what == "write" else "returned"] += 1
            with self.assertRaisesRegex(ValueError, "duplication|immutable|borrow"):
                call_closure.bindings(data)

    def test_wrong_kernel_operands_fail(self):
        for ids, dims in (((1, 2, 5, 5, 5), (1, 1)), ((1, 1, 5, 5, 5), (4, 3))):
            with tempfile.TemporaryDirectory() as d:
                with self.assertRaisesRegex(ValueError, "call closure lean failed"):
                    call_closure.verify(Path(d), 120, {"Wrong": ("duplicate", ids, dims)})


if __name__ == "__main__":
    unittest.main()
