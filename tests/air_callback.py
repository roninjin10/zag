"""Typed function stores, conditional table results and two-step AIR execution."""
from copy import deepcopy
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler import access_capture, access_callback, access_publish, air_access, call_closure
from compiler.air_check import encoded


EXAMPLE = ROOT / "tests/callback-example"


def fixture(air=EXAMPLE/"air"):
    _, bodies, _, bound = air_access.read_graph(EXAMPLE, air)
    ids = {b.name.split("#")[0].split(".")[-1]: k for k, b in bodies.items()}
    return bodies, ids, air_access.report(bodies, bound, {})


def modified(name, edit):
    # Replay from the AIR projection. Changing the JSON of a derived
    # receipt alone cannot exercise the actual inference rule.
    with tempfile.TemporaryDirectory() as tmp:
        for raw, row in access_capture.directory_records(EXAMPLE/"air"):
            if row["name"].split("#")[0].split(".")[-1] == name:
                edit(row, row["instructions"])
                raw = encoded(row)
            (Path(tmp)/(air_access.digest(row["name"].encode()) + ".json")).write_bytes(raw)
        return fixture(Path(tmp))


def raw(name):
    return next(r for _, r in access_capture.directory_records(EXAMPLE/"air")
                if r["name"].startswith("root." + name + "#"))


class Callback(unittest.TestCase):
    def test_body_and_table_are_different_claims(self):
        b, ids, d = fixture()
        self.assertEqual(len(d["conditionalBodies"]), 7)
        self.assertEqual(len(d["functionStores"]), 12)
        self.assertEqual({k: (v["value"], v["steps"], v["effects"]) for k, v in d["receiverReturns"].items()},
                         {ids["fixed"]: (2**32-1, 2, []), ids["query"]: (7, 2, [])})
        self.assertEqual(set(d["returnedTables"]), {ids["create"]})
        table = d["returnedTables"][ids["create"]]
        self.assertEqual((table["path"], table["call"], table["failure"], table["finish"]), ((0,), 1, 6, 27))
        for slot, name in enumerate(("destroy", "read", "query", "check")):
            self.assertEqual(table["slots"][slot]["target"], ids[name])
            self.assertEqual(table["steps"][slot], (13 + 2*slot, slot, ids[name]))
        self.assertEqual(table["steps"][-1], (21, 4, None))
        self.assertEqual(d["tableAliases"][ids["alias"]]["callee"], ids["create"])
        for name in ("create", "alias", "allocate"):
            self.assertIn("open", d["records"][ids[name]])
        groups = call_closure.bindings(d, b)
        self.assertEqual(groups["Receiver1432"], ("receiver", (176, 176, 7, 11), 7))
        self.assertEqual(groups["Install180Field2To1432"], ("installed", (2, table["steps"]), 1432))
        with tempfile.TemporaryDirectory() as tmp:
            replay = call_closure.verify(Path(tmp), 120, groups)
        self.assertEqual(replay["claims"], [*call_closure.CLAIMS, *groups])
        self.assertEqual(replay["replay"], "kernel replay accepted 14")

    def test_only_proven_calls_are_resolved(self):
        b, ids, d = fixture()
        self.assertEqual(d["resolvedDispatch"], [dict(caller=ids["roundtrip"], at=10, checked=True, store=6, load=9,
                         pointer=1433, signature=1422, root=0, field=2, target=ids["query"])])
        self.assertEqual(d["records"][ids["roundtrip"]]["requires"], {0: "update"})
        self.assertEqual(d["records"][ids["install"]]["requires"], {0: "preserving-store"})
        self.assertEqual(d["records"][ids["roundtrip"]]["calls"], [[10, ids["query"]]])
        self.assertEqual(d["counts"]["all"]["unresolvedSites"], 4)
        self.assertEqual(d["records"][ids["query"]]["requires"], {})
        for name in ("overwritten", "dependsOnInput", "dynamic"):
            self.assertIn("open", d["records"][ids[name]])
            self.assertEqual(d["records"][ids[name]]["calls"][0][1], None)
        del b[ids["roundtrip"]].dispatch[10]
        d["resolvedDispatch"] = []
        with self.assertRaisesRegex(ValueError, "missing indirect"):
            call_closure.bindings(d, b)

    def test_call_before_open_suffix_still_requires_proof(self):
        def suffix(r, t):
            t[11:] = [["load", -1, [7, "int"]], ["ret", 11]]
            r["body"].append(12)

        b, ids, d = modified("roundtrip", suffix)
        self.assertIn("open", d["records"][ids["roundtrip"]])
        self.assertEqual(d["records"][ids["roundtrip"]]["prefix"]["calls"], [[10, ids["query"]]])
        self.assertIn("Dispatch1558At10To1432", call_closure.bindings(d, b))
        del d["resolvedDispatch"]
        with self.assertRaises(ValueError):
            call_closure.bindings(d, b)

    def test_dispatch_tracks_typed_storage(self):
        for pc, field, value in [(8, 0, "struct_field_ptr_index_1"), (7, 1, 0), (10, 3, 7),
                                 (3, 2, [187, "one", 177, True, False, True])]:
            with self.subTest(pc=pc):
                b, ids, d = modified("roundtrip", lambda r, t: t[pc].__setitem__(field, value))
                self.assertNotIn(ids["roundtrip"], d["conditionalBodies"])
                self.assertEqual(d["resolvedDispatch"], [])
                call_closure.bindings(d, b)
        r = raw("roundtrip")
        self.assertEqual(access_callback.dispatch_site(r, 6, 9, 10), (0, 2, 2))
        for pc in (3, 5, 7, 8):
            other = deepcopy(r)
            other["instructions"][pc][2][2] += 1
            self.assertIsNone(access_callback.dispatch_site(other, 6, 9, 10))

    def test_complete_receiver_ignores_only_the_argument(self):
        r = raw("query")
        for literal in (0, 1, 9, 2**32-1):
            r["instructions"][1][1] = -4-literal
            self.assertEqual(access_callback.receiver(r)["value"], literal)
        for literal in (-2**32-4, -3, -2, 0, False):
            r["instructions"][1][1] = literal
            self.assertIsNone(access_callback.receiver(r))
        for change in (lambda r: r.update(varargs=True), lambda r: r.update(callingConvention="auto"),
                       lambda r: r["instructions"][0].__setitem__(2, 1),
                       lambda r: r["instructions"].append(["ret", -5]),
                       lambda r: r.update(result=[15, "int"]), lambda r: r.update(body=[1, 0])):
            other = raw("query")
            change(other)
            self.assertIsNone(access_callback.receiver(other))

    def test_constructor_does_not_grant_allocation_or_aliases(self):
        for pc, idx, value in [(27, 1, 0), (25, 0, "union_field_ptr"), (24, 1, 8),
                               (23, 1, 11), (12, 0, "union_field_ptr"), (26, 1, 24), (7, 1, 1),
                               (4, 2, 0), (6, 1, -2)]:
            with self.subTest(pc=pc):
                r = raw("create")
                r["instructions"][pc][idx] = value
                self.assertIsNone(access_publish.receiver_table(r))
        r = raw("create")
        r["instructions"][21][1] = 16
        self.assertNotIn(2, access_publish.receiver_table(r)["slots"])
        _, _, d = modified("alias", lambda r, t: t[1].__setitem__(1, -2))
        self.assertFalse(d["tableAliases"])

    def test_metadata_is_bound_to_the_graph(self):
        b, ids, d = fixture()
        for name in ("returnedTables", "functionStores", "receiverReturns", "resolvedDispatch", "tableAliases",
                     "callbackBoundary"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                call_closure.bindings({k: v for k, v in d.items() if k != name}, b)
        for change in (lambda o: o["functionStores"].pop(),
                       lambda o: o["receiverReturns"][ids["query"]].update(value=2),
                       lambda o: o["returnedTables"][ids["create"]]["steps"].reverse(),
                       lambda o: o["resolvedDispatch"][0].update(target=ids["read"]),
                       lambda o: o["tableAliases"][ids["alias"]].update(exit=0)):
            other = deepcopy(d)
            change(other)
            with self.assertRaises(ValueError):
                call_closure.bindings(other, b)
        b[ids["query"]].function_type += 1
        with self.assertRaises(ValueError):
            call_closure.bindings(d, b)

    def test_kernel_rejects_wrong_return_or_installation(self):
        for spec in (("receiver", (176, 177, 7, 11), 7), ("receiver", (176, 176, 7, 2**32+4), 0),
                     ("receiver", (176, 176, 7, 11), 8), ("installed", (2, [(6, 2, 10), (9, 2, 11)]), 10),
                     ("installed", (2, [(6, 2, 10), (9, 2, None)]), 10)):
            with self.subTest(spec=spec), tempfile.TemporaryDirectory() as tmp:
                with self.assertRaisesRegex(ValueError, "call closure lean failed"):
                    call_closure.verify(Path(tmp), 120, {"Invalid": spec})


if __name__ == "__main__":
    unittest.main()
