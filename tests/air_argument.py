"""Exact typed arguments from interned struct constants and their limits."""
from copy import deepcopy
from pathlib import Path
import random
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler import access_argument, access_capture, access_graph, air_access, call_closure
from compiler.air_check import encoded
from compiler.capture import Unsupported

FIXTURE = ROOT / "tests/argument-example"
FIELDS = ((0, 9, 1), (1, 49, 3), (2, 33, 1), (3, 179, 3), (4, 180, 1))
VALUES = ((0, 9, 189), (1, 49, 191, 190, 164), (2, 33, 125), (3, 179, 199, 198, 113), (4, 180, 193))


def raw(k):
    return next(r for _, r in access_capture.directory_records(FIXTURE/"air")
                if r["name"].endswith("#" + str(k)))


def graph(k=None, edit=None):
    path = FIXTURE/"air"
    with tempfile.TemporaryDirectory() as tmp:
        if k is not None:
            for line, rec in access_capture.directory_records(path):
                if rec["name"].endswith("#" + str(k)):
                    edit(rec)
                    line = encoded(rec)
                name = air_access.digest(rec["name"].encode()) + ".json"
                (Path(tmp)/name).write_bytes(line)
            path = Path(tmp)
        _, b, _, bound = air_access.read_graph(FIXTURE, path)
    return b, air_access.report(b, bound, {})


class ConstantStruct(unittest.TestCase):
    def test_compiler_distinguishes_arguments(self):
        b, d = graph()
        self.assertEqual(d["conditionalBodies"], [210, 1446, 1448, 1555, 1556])
        self.assertEqual([(v["caller"], v["at"], v["position"], v["status"]) for v in d["structArguments"]],
                         [(175, 0, 0, "open"), (1444, 1, 0, "prefix"), (1446, 1, 0, "body"),
                          (1446, 1, 1, "body"), (1555, 0, 0, "body"), (1556, 0, 0, "body")])
        self.assertEqual(d["missingStructArguments"], [(208, 0, 210, 0), (216, 0, 210, 0)])
        self.assertEqual(b[1446].calls[0].actual, (None, None, None))
        self.assertEqual(d["records"][1446]["transfers"], [])
        self.assertEqual(d["records"][1444]["prefix"]["calls"], [[1, 210]])
        self.assertEqual(d["records"][1444]["open"], (2, "indirect or foreign call"))
        groups = call_closure.bindings(d, b)
        self.assertEqual(groups["Struct1446At1Arg0"], ("structArgument", (176, FIELDS), (176, VALUES)))
        self.assertEqual(groups["Struct1446At1Arg1"][2][1][1], (1, 49, 1458, 1457, 113))
        with tempfile.TemporaryDirectory() as tmp:
            result = call_closure.verify(Path(tmp), 120, groups)
        self.assertEqual(result["replay"], "kernel replay accepted 9")

    def test_no_access_or_missing_values(self):
        b, d = graph()
        self.assertEqual(d["records"][182]["open"], (6, "unproved slice index"))
        self.assertEqual(d["records"][175]["open"], (0, "open callee"))
        self.assertNotIn("Struct175At0Arg0", call_closure.bindings(d, b))
        for k in (208, 216):
            self.assertEqual(raw(k)["structArguments"], [])
            self.assertEqual(d["records"][k]["open"], (0, "unproved by-value argument 0"))
        for slot in (0, 1):
            b, d = graph(1446, lambda r: r["structArguments"].pop(slot))
            self.assertEqual(d["records"][1446]["open"], (1, f"unproved by-value argument {slot}"))
            self.assertFalse(any("Struct1446" in x for x in call_closure.bindings(d, b)))

    def test_type_identity_and_dispatch(self):
        def other(r):
            r["structArguments"][0][2:4] = [2000, 177]
        b, d = graph(1556, other)
        self.assertEqual(d["records"][1556]["open"], (0, "unproved struct argument"))
        self.assertNotIn("Struct1556At0Arg0", call_closure.bindings(d, b))
        b, _ = graph()
        owner, target = b[1556], b[210]
        edge, = owner.calls
        for attr in ("dispatch", "scalar_sites"):
            getattr(owner, attr)[0] = {}
            self.assertFalse(access_argument.supplies(owner, edge, target))
            getattr(owner, attr).clear()
        owner.struct_args[0][0]["type"] += 1
        with self.assertRaisesRegex(Unsupported, "missing struct"):
            access_graph.audit_obligations(b, {210: {}}, owner, {}, {}, [edge])

    def test_tampered_operands(self):
        for edit in (lambda r: r.pop("structArguments"), lambda r: r.update(schema="zag.air-access.v13"),
                     lambda r: r["instructions"][1][2].__setitem__(0, -3),
                     lambda r: r["structArguments"].reverse(),
                     lambda r: r["structArguments"][0].__setitem__(0, False),
                     lambda r: r["structArguments"][0][4].pop(),
                     lambda r: r["structArguments"][0][5].reverse(),
                     lambda r: r["structArguments"][0][5][3].pop(),
                     lambda r: r["structArguments"][0][5][3].__setitem__(5, 2**64)):
            r = raw(1446)
            edit(r)
            with self.assertRaises(Unsupported):
                access_argument.operands(r)

    def test_receipt_and_recovered_air(self):
        b, d = graph()
        for edit in (lambda r: r["structArguments"].pop(),
                     lambda r: r["structArguments"][0].update(status="body"),
                     lambda r: r["structArguments"][1]["evidence"].update(value=187),
                     lambda r: r["structArguments"][1]["evidence"]["observed"][1].__setitem__(5, 0),
                     lambda r: r.pop("structBoundary")):
            changed = deepcopy(d)
            edit(changed)
            with self.assertRaisesRegex(Unsupported, "changed struct argument evidence"):
                call_closure.bindings(changed, b)
        b[1444].struct_args[1][0]["value"] += 1
        with self.assertRaisesRegex(Unsupported, "changed struct argument origin"):
            call_closure.bindings(d, b)

    def test_identity_is_shared_only_within_one_capture(self):
        def change_decl(r):
            q = r["structArguments"][0]
            q[4][2][1] = q[5][2][1] = 1793

        def change_len(r):
            r["structArguments"][0][2] = 8000
            row = r["structArguments"][0][5][1]
            row[2] = 8001
            row[4] = 113  # length identity already used for zero

        for edit, text in ((change_decl, "struct declaration"), (change_len, "slice length"),
                           (lambda r: r["structArguments"][0][5][2].__setitem__(2, 128), "struct constant")):
            with self.assertRaisesRegex(Unsupported, "conflicting " + text):
                graph(1444, edit)

    def test_defined_component_ranges(self):
        rng = random.Random(17292)
        source = raw(1556)
        for _ in range(512):
            record = deepcopy(source)
            field = record["structArguments"][0][5][1]
            pos = rng.randrange(2, 6)
            limit = 2**64 if pos == 5 else 2**32-1
            v = field[pos] = rng.choice((0, True, False, -1, limit-1, limit, rng.randrange(limit+10)))
            if type(v) is int and 0 <= v < limit:
                evidence = access_argument.operands(record)
                self.assertEqual(evidence[0][0]["observed"][1][pos], v)
            else:
                with self.assertRaises(Unsupported):
                    access_argument.operands(record)

    def test_kernel_rejects_wrong_shape(self):
        invalid = ((175, VALUES), (176, VALUES[:-1]), (176, tuple(reversed(VALUES))),
                   (176, VALUES[:1] + ((1, 49, 191),) + VALUES[2:]),
                   (176, VALUES[:1] + ((1, 49, 191, 2**32-1, 164),) + VALUES[2:]))
        for supplied in invalid:
            groups = dict(Bad=("structArgument", (176, FIELDS), supplied))
            with self.subTest(supplied=supplied), tempfile.TemporaryDirectory() as tmp:
                with self.assertRaisesRegex(ValueError, "call closure lean failed"):
                    call_closure.verify(Path(tmp), 120, groups)


if __name__ == "__main__":
    unittest.main()
