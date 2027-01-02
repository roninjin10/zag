"""Defined struct return paths. Pointee permissions are never implied."""
from copy import deepcopy
from pathlib import Path
import sys
import tempfile
import unittest
import zlib

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler import access_capture, access_relay, air_access, call_closure
from compiler.air_check import encoded


EXAMPLE = ROOT / "tests/return-example"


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


class Forward(unittest.TestCase):
    def test_result_to_caller(self):
        b, ids, d = fixture()
        wrappers = d["forwardedResults"]
        self.assertEqual(set(wrappers), {ids[s] for s in ("first", "relay", "selected", "forward", "split")})
        self.assertEqual((d["forwardedUses"], d["forwardedCopies"]), (8, 4))
        self.assertEqual(wrappers[ids["selected"]], dict(type=201, constructors=[], calls=[
            (4, 3, ids["first"], "forwarded"), (8, 7, ids["relay"], "forwarded")]))
        self.assertEqual(wrappers[ids["split"]]["constructors"][0]["operands"], [(0, 0), (1, -6)])
        caller = d["records"][ids["position"]]
        self.assertEqual(caller["forwardedStores"], [(4, 2, 3, -4, (), 201)])
        self.assertEqual(caller["transfers"], [[6, 0, -4, "read"]])
        self.assertEqual(caller["requires"], {})
        self.assertEqual(d["records"][ids["output"]]["requires"], {1: "preserving-store"})
        groups = call_closure.bindings(d, b)
        self.assertEqual(groups["FieldPreservation"], ("relay", None, None))
        self.assertEqual(groups["Return231Selection"], ("choice", 2, [0, 1]))
        self.assertEqual(groups["Return230Store4At3From2"], ("copy", 201, 201))
        self.assertEqual(groups["Direct179At8From7Type176"], ("direct", (2, [0, 1]), []))
        with tempfile.TemporaryDirectory() as tmp:
            replay = call_closure.verify(Path(tmp), 120, groups)
        self.assertEqual(replay["claims"], [*call_closure.CLAIMS, *groups])
        self.assertEqual(replay["replay"], "kernel replay accepted 25")

    def test_copy_does_not_grant_a_read(self):
        _, ids, d = fixture()
        n = d["records"][ids["noPointee"]]
        self.assertEqual(n["open"], (7, "unproved read origin"))
        self.assertEqual(n["prefix"]["calls"], [[1, ids["relay"]]])
        self.assertNotIn("forwardedStores", n["prefix"])
        self.assertEqual(d["records"][ids["partial"]]["open"], (4, "unproved stack initialization"))
        self.assertIsNone(d["records"][ids["incomplete"]]["result"])

    def test_each_exit_must_define_the_result(self):
        for name, pc, arg, bad in [
            ("selected", 8, 1, -2), ("selected", 4, 1, -1),
            ("split", 7, 1, [0, -2]), ("split", 4, 1, -2),
            ("seed", 5, 2, -2), ("seed", 5, 1, 2),
            ("direct", 1, 1, [-1, -5]), ("first", 2, 1, -2),
        ]:
            with self.subTest(name=name, pc=pc, bad=bad):
                b, ids, data = modified(name, lambda r, t: t[pc].__setitem__(arg, bad))
                consumer = "mixed" if name in ("split", "direct") else "position"
                self.assertNotIn(ids[consumer], data["conditionalBodies"])
                self.assertNotIn(ids[name], data.get("forwardedResults", {}))
                call_closure.bindings(data, b)

    def test_type_identity_and_dependency_order(self):
        b, ids, data = modified("first", lambda r, t: r["result"].__setitem__(0, 333))
        for name in ("first", "relay", "selected"):
            self.assertIsNone(b[ids[name]].post)
        self.assertIn("open", data["records"][ids["position"]])
        b, ids, d = fixture()
        cycle = deepcopy(d["forwardedResults"])
        cycle[ids["first"]]["calls"] = [(2, 1, ids["relay"], "forwarded")]
        with self.assertRaisesRegex(ValueError, "cyclic"):
            access_relay.bind_returns(d["records"], b, {}, cycle, {})

    def test_recursive_calls_do_not_manufacture_values(self):
        _, ids, _ = fixture()
        for name in ("first", "relay", "selected"):
            b, _, data = modified("first", lambda r, t: t[1].__setitem__(1, ids[name]))
            self.assertNotIn(ids["first"], data.get("forwardedResults", {}))
            self.assertNotIn(ids["position"], data["conditionalBodies"])
            call_closure.bindings(data, b)

    def test_normal_exit_limit_cannot_fall_back_to_scalar_rule(self):
        def arms(n):
            def replace(r, t):
                t[2:] = [["switch_br", *[[i+3] for i in range(n)]]] + [["ret", 1] for _ in range(n)]
            return modified("first", replace)

        for n in (1, 2, 63, 64, 65, 128):
            b, ids, d = arms(n)
            self.assertEqual(ids["position"] in d["conditionalBodies"], n <= 64)
            self.assertEqual(ids["first"] in d["forwardedResults"], n <= 64)
            call_closure.instantiate(call_closure.bindings(d, b))

    def test_reject_contradictory_air(self):
        b, _, d = modified("split", lambda r, t: t[7][1].pop())
        with self.assertRaisesRegex(ValueError, "inconsistent struct field count"):
            call_closure.bindings(d, b)
        b, ids, d = modified("first", lambda r, t: t[2].__setitem__(0, "ret_load"))
        self.assertNotIn(ids["first"], d["forwardedResults"])
        self.assertNotIn(ids["position"], d["conditionalBodies"])
        b, ids, d = modified("output", lambda r, t: (r["parameters"][1].__setitem__(2, 333),
                                                         t[1][1].__setitem__(2, 333)))
        with self.assertRaisesRegex(ValueError, "unmatched forwarded store"):
            call_closure.bindings(d, b)

    def test_replay_rederives_scopes_and_consumers(self):
        b, ids, d = fixture()
        changed = deepcopy(d)
        changed["records"][ids["output"]]["prefix"] = {"open": "discard"}
        changed["forwardedUses"] -= 1
        changed["forwardedCopies"] -= 1
        with self.assertRaisesRegex(ValueError, "prefix population"):
            call_closure.bindings(changed, b)
        changed = deepcopy(d)
        del changed["records"][ids["noPointee"]]["prefix"]
        changed["forwardedUses"] -= 1
        with self.assertRaisesRegex(ValueError, "prefix population"):
            call_closure.bindings(changed, b)
        changed = deepcopy(d)
        changed["counts"]["all"]["prefixDirectSites"] -= 1
        with self.assertRaisesRegex(ValueError, "coverage counts"):
            call_closure.bindings(changed, b)
        edge = b[ids["noPointee"]].calls[0]
        edge.target = ids["first"]
        with self.assertRaisesRegex(ValueError, "changed forwarded caller AIR"):
            call_closure.bindings(air_access.report(b, set(b), {}), b)
        edge.target = ids["relay"]
        b[ids["output"]].relay_stores.clear()
        changed = air_access.report(b, set(b), {})
        with self.assertRaisesRegex(ValueError, "changed forwarded caller AIR"):
            call_closure.bindings(changed, b)

    def test_replay_checks_all_evidence(self):
        b, ids, d = fixture()
        for edit in (
            lambda f, r: f.pop(ids["selected"]),
            lambda f, r: f[ids["selected"]]["calls"].pop(),
            lambda f, r: f[ids["first"]].update(type=202),
            lambda f, r: f[ids["split"]]["constructors"].clear(),
            lambda f, r: r["seed"]["construction"]["stores"].pop(),
            lambda f, r: r["direct"]["directReturns"][0]["operands"].reverse(),
            lambda f, r: r["output"]["forwardedStores"].clear(),
            lambda f, r: r["position"]["forwardedStores"].__setitem__(0, (4, 2, 1, -4, (), 201)),
            lambda f, r: r["position"]["forwardedStores"].__setitem__(0, (4, 2, 3, -4, (0,), 201)),
            lambda f, r: r["position"]["transfers"].clear(),
            lambda f, r: r["relay"]["instantiations"].clear(),
            lambda f, r: r["selected"]["calls"].reverse(),
            lambda f, r: r["noPointee"]["prefix"]["instantiations"].clear(),
            lambda f, r: r["partial"]["calls"].pop(),
        ):
            copy = deepcopy(d)
            edit(copy["forwardedResults"], {name: copy["records"][k] for name, k in ids.items()})
            with self.assertRaises((ValueError, KeyError)):
                call_closure.bindings(copy, b)
        for key in ("forwardedResults", "forwardedUses", "forwardedCopies", "forwardedBoundary"):
            with self.assertRaises(ValueError):
                call_closure.bindings({k: v for k, v in d.items() if k != key}, b)
        with self.assertRaises(ValueError):
            call_closure.bindings(d)
        for key in ("seed", "relay", "split"):
            producer = b[ids[key]]
            raw = producer.returned
            producer.returned = zlib.compress(b"{}")
            with self.assertRaisesRegex(ValueError, "changed return AIR"):
                call_closure.bindings(d, b)
            producer.returned = raw

    def test_kernel_requires_type_and_coverage(self):
        for spec in [("copy", 201, 176), ("choice", 2, [0, 0])]:
            with tempfile.TemporaryDirectory() as tmp:
                with self.assertRaisesRegex(ValueError, "call closure lean failed"):
                    call_closure.verify(Path(tmp), 120, {"Invalid": spec})


if __name__ == "__main__":
    unittest.main()
