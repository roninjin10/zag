"""Immutable scalar tables require storage evidence and a bound on this path."""
import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler import air_access, call_closure
from compiler.access_body import analyze

EXAMPLE = ROOT / "tests/table-example"
TABLE = [151, 2, 4, 8, 1, 8]
WORD = [15, "int"]


def read(table=TABLE, cmp="cmp_lt", *, operand=0, count=4, invert=False, index=0):
    arms = [[], [3, 4]] if invert else [[3, 4], []]
    instructions = [["arg", WORD, 0], ["arg", WORD, 1], [cmp, operand, -4-count],
                    ["slice_elem_val", -1, index, table, None], ["ret", 3], ["cond_br", 2, *arms]]
    return analyze(dict(schema="zag.air-access.v6", name="table#1", sourceFile="root.zig",
                        sourceSha256="a"*64, parameters=[WORD, WORD], result=[2, "int"], varargs=False,
                        instructions=instructions, body=[0, 1, 2, 5]), "r")


class Table(unittest.TestCase):
    def test_strict_and_complementary_guards(self):
        for body in (read(), read(cmp="cmp_gte", invert=True), read(cmp="cmp_lte", count=3)):
            self.assertIsNone(body.barrier)
            self.assertEqual(body.bounds, [(3, "bounded", 3, 4)])
            self.assertEqual(body.ceilings[3][:3], (0, 3, 2))
            self.assertEqual(body.ceilings[3][4] - int(body.ceilings[3][3]), 3)
            self.assertEqual(body.static_tables[3], TABLE)

    def test_different_length_word_or_branch(self):
        for body in (read(None), read(operand=1), read(invert=True),
                     read(cmp="cmp_lte"), read(count=5), read(index=-3), read(index=-8)):
            self.assertIsNotNone(body.barrier)

    def test_wrong_footprint_and_bad_capacity(self):
        for table in ([151, 2, 4, 3, 1, 4], [151, 2, 4, 4, 2, 7], [151, 2, 4, 4, 0, 8],
                      [151, 2, 0, 4, 1, 8], [151, 2, 4, 8, True, 8]):
            with self.assertRaisesRegex(ValueError, "table"):
                read(table)

    def test_constant_prefix_shorter_than_storage(self):
        b = read(index=-7)
        self.assertEqual(b.bounds, [(3, "array", 3, 4)])
        groups = call_closure.bindings(air_access.report({1: b}, {1}, {}))
        self.assertEqual(groups["Table1At3Of151"], ("table", (4, 8, 1), 8))
        self.assertEqual(groups["Element1At3"], ("array", 3, 4))

    def test_missing_extent_cannot_replay(self):
        for key in ("staticTables", "guardCeilings", "bounds"):
            data = air_access.report({1: read()}, {1}, {})
            data["records"][1][key].clear()
            with self.assertRaisesRegex(ValueError, "guard|table"):
                call_closure.bindings(data)

    def fixture(self):
        bodies = air_access.read_graph(EXAMPLE, EXAMPLE/"air")[1]
        keys = {v.name.split("#")[0].split(".")[-1]: k for k, v in bodies.items()}
        return air_access.report(bodies, set(bodies), {}), keys

    def test_compiler_capture_partitions_bodies_and_prefixes(self):
        data, keys = self.fixture()
        self.assertEqual(set(keys), {"guarded", "read", "scan", "inArray", "recognized", "fromInt__func_0",
                                     "tooLarge", "unchecked", "unrelated", "mutable", "byBucket", "roundRobin",
                                     "lastBucketTooLarge", "wrongModulo", "offset", "partial", "prefix", "suffix"})
        self.assertEqual({name for name, k in keys.items() if k in data["conditionalBodies"]},
                         {"guarded", "read", "scan", "inArray", "recognized", "fromInt__func_0",
                          "byBucket", "roundRobin"})
        self.assertEqual(data["counts"]["all"]["tableReads"], 4)
        self.assertEqual(data["counts"]["all"]["prefixTableReads"], 1)
        self.assertEqual(data["guardCeilings"], 5)
        self.assertEqual(data["reducedIndices"], 2)
        self.assertTrue(data["records"][keys["prefix"]]["prefix"]["staticTables"])
        self.assertNotIn("prefix", data["records"][keys["suffix"]])
        claims = call_closure.bindings(data)
        self.assertEqual(sum(label.startswith("Table") for label in claims), 5)
        self.assertEqual(claims[f"Reduce{keys['byBucket']}At13Word11From1"], ("quotient", (7, 27), 3))
        self.assertEqual(claims[f"Reduce{keys['roundRobin']}At2Word1From0"], ("remainder", (3, 2**64-1), 2))
        with tempfile.TemporaryDirectory() as d:
            replay = call_closure.verify(Path(d), 120, claims)["replay"]
            self.assertEqual(replay, "kernel replay accepted 23")

    def test_prefix_reduction_does_not_admit_later_effects(self):
        bodies = air_access.read_graph(EXAMPLE, EXAMPLE/"air")[1]
        k = next(k for k, body in bodies.items() if body.name.startswith("root.prefix#"))
        rows = (json.loads(p.read_bytes()) for p in (EXAMPLE/"air").glob("*.json"))
        r = next(row for row in rows if row["name"] == bodies[k].name)
        r["instructions"][7][2] = -32  # early return when i >= 28
        r["instructions"].append(["div_trunc", 0, -11])
        r["body"].insert(r["body"].index(11), 19)
        r["instructions"][11][2] = 19
        bodies[k] = analyze(r, "mutation")
        data = air_access.report(bodies, set(bodies), {})
        prefix = data["records"][k]["prefix"]
        self.assertEqual(prefix["reducedIndices"][11][1], "quotient")
        self.assertIn("open", data["records"][k])
        groups = call_closure.bindings(data)
        self.assertEqual(groups[f"Reduce{k}At11Word19From0"], ("quotient", (7, 27), 3))
        self.assertEqual(groups[f"Upper{k}At11Word0Test7"], ("upper", (True, 28), 27))
        prefix["guardCeilings"] = {11: (0, 3, 7, True, 4)}
        with self.assertRaisesRegex(ValueError, "ambiguous upper guard"):
            call_closure.bindings(data)

    def test_missing_reduction_cannot_replay(self):
        for name in ("roundRobin", "byBucket"):
            data, keys = self.fixture()
            data["records"][keys[name]]["reducedIndices"].clear()
            with self.assertRaisesRegex(ValueError, "missing index reduction"):
                call_closure.bindings(data)

    def test_kernel_rejects_tightened_bounds_and_zero_divisor(self):
        for bad in (("upper", (False, 4), 3), ("upper", (True, 5), 3),
                    ("quotient", (7, 28), 3), ("remainder", (5, 2**64-1), 3),
                    ("quotient", (0, 27), 3)):
            with tempfile.TemporaryDirectory() as d:
                with self.assertRaisesRegex(ValueError, "call closure lean failed"):
                    call_closure.verify(Path(d), 120, {"Bad": bad})

    def test_kernel_rejects_short_storage_or_long_view(self):
        for args, width in (((5, 4, 1), 4), ((4, 4, 3), 11)):
            with tempfile.TemporaryDirectory() as d:
                with self.assertRaisesRegex(ValueError, "call closure lean failed"):
                    call_closure.verify(Path(d), 120, {"Bad": ("table", args, width)})


if __name__ == "__main__":
    unittest.main()
