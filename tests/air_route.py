"""Guarded parent contracts over original compiler records."""
from copy import deepcopy
from pathlib import Path
import random
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler import access_capture, access_route, air_access, call_closure
from compiler.air_check import encoded

P = ROOT / "tests/guard-example"
RULE = "Guard174Field0Link1Parent1414Field1"


def read(edit=None):
    with tempfile.TemporaryDirectory() as folder:
        path = P/"air"
        if edit:
            for raw, r in access_capture.directory_records(path):
                edit(r["name"].split("#")[0], r)
                (Path(folder)/(air_access.digest(r["name"].encode())+".json")).write_bytes(encoded(r))
            path = Path(folder)
        _, bodies, _, bound = air_access.read_graph(P, path)
    return bodies, air_access.report(bodies, bound, {})


class Routes(unittest.TestCase):
    def test_conditional_only(self):
        b, d = read()
        self.assertEqual(d["conditionalBodies"], [1418])
        self.assertEqual(set(d["inverseReturns"]), {1418})
        self.assertEqual(d["inverseReturns"][1418]["layout"], (1414, 181, 1, 8, 24, 8, 8, 8))
        self.assertEqual(set(d["forwardedParents"]), {1531})
        self.assertEqual(d["forwardedParents"][1531]["prefix"],
                         [(3, "initialize", -3), (6, "read", -3), (8, "read", 0)])
        self.assertEqual([(s["caller"], s["at"], s["target"], s["inverse"], s["slot"], s["loads"])
                          for s in d["guardedParents"]],
                         [(1529, 12, 1531, 1418, 2, (6, 9)), (1535, 11, 1418, 1418, 1, (5, 8))])
        self.assertEqual(d["guardedParents"][1]["read"]["load"], 17)
        self.assertEqual(d["otherParentRoutes"], [(178, 12, 1418, "unsupported route"),
                                                   (1431, 7, 1418, "no conditional capture"),
                                                   (1527, 15, 1418, "unsupported route")])
        self.assertTrue(all(s["status"] == "open" for s in d["parentCalls"]))
        g = call_closure.bindings(d, b)
        self.assertEqual(g[RULE+"Apart"], ("fieldPair", (0, 1, 8, 16), 16))
        self.assertEqual(g[RULE+"Read2Apart"], ("fieldPair", (8, 16, 16, 24), 24))
        with tempfile.TemporaryDirectory() as tmp:
            result = call_closure.verify(Path(tmp), 120, g)
        self.assertEqual(result["replay"], "kernel replay accepted 9")

    def test_plain_permissions_do_not_establish_routes(self):
        b, _ = read()
        roots = {"raw": (1418, {0: "read"}), "forward": (1531, {0: "read"}), "view": (1535, {0: "read"})}
        d = air_access.report(b, set(b), roots)
        self.assertEqual(d["entries"]["raw"]["missing"], {0: "read"})
        for key in ("view", "forward"):
            self.assertEqual(d["entries"][key]["status"], "open body")
        call_closure.bindings(d, b, roots)

    def test_completeness_and_replay(self):
        b, d = read()
        for edit in (
            lambda x: x["guardedParents"].pop(),
            lambda x: x["guardedParents"].append(deepcopy(x["guardedParents"][0])),
            lambda x: x["guardedParents"][1]["read"].update(load=18),
            lambda x: x["guardedParents"][0].update(target=1418),
            lambda x: x["guardedParents"][1].update(obligation="closed"),
            lambda x: x["inverseReturns"][1418].update(finish=2),
            lambda x: x["forwardedParents"][1531].update(argument=1),
            lambda x: x["otherParentRoutes"].pop(),
            lambda x: x.pop("routeBoundary"),
        ):
            copy = deepcopy(d)
            edit(copy)
            with self.assertRaisesRegex(ValueError, "changed enclosing caller route"):
                call_closure.bindings(copy, b)
        b[1535].control = b[1529].control
        with self.assertRaisesRegex(ValueError, "changed return AIR"):
            call_closure.bindings(d, b)

    def test_receiver_and_polarity(self):
        def reverse(t):
            t[20][2], t[20][3] = t[20][3], t[20][2]

        for change in (reverse, lambda t: t[20].__setitem__(1, 0), lambda t: t[8].__setitem__(1, 1),
                       lambda t: t[3].__setitem__(1, 0), lambda t: t[11][2].append(10)):
            def edit(name, r):
                if name == "root.direct":
                    change(r["instructions"])

            b, d = read(edit)
            self.assertEqual([s["caller"] for s in d["guardedParents"]], [1529])
            self.assertIn((1535, 11, 1418, "unsupported route"), d["otherParentRoutes"])
            call_closure.bindings(d, b)

    def test_defined_companions_only(self):
        for args in ([11], [11, 1, 1], [11, -2], [11, -1], [0, 1]):
            def edit(name, r):
                if name == "root.nested":
                    r["instructions"][12][2] = args

            b, d = read(edit)
            self.assertEqual([s["caller"] for s in d["guardedParents"]], [1535])
            call_closure.bindings(d, b)

    def test_original_parent_and_original_slot(self):
        def wrong_return(name, r):
            if name == "root.owner":
                r["instructions"][3][1] = 0

        b, d = read(wrong_return)
        self.assertNotIn("inverseReturns", d)
        call_closure.bindings(d, b)

        def wrong_reload(name, r):
            if name == "root.direct":
                r["instructions"][15][1] = 3

        b, d = read(wrong_reload)
        self.assertNotIn("read", d["guardedParents"][1])
        self.assertNotIn(RULE+"Read2", call_closure.bindings(d, b))

    def test_intervening_store_or_unrelated_source(self):
        def write(name, r):
            if name == "root.maybe":
                t = r["instructions"]
                r["body"].insert(r["body"].index(15), len(t))
                t.append(["store", 0, -3])

        b, d = read(write)
        self.assertEqual(d["forwardedParents"], {})
        self.assertEqual([s["caller"] for s in d["guardedParents"]], [1535])
        call_closure.bindings(d, b)

        def store(name, r):
            if name == "root.direct":
                t = r["instructions"]
                t[20][2].insert(0, len(t))
                t.append(["store", 1, 0])

        b, d = read(store)
        self.assertEqual([s["caller"] for s in d["guardedParents"]], [1529])
        call_closure.bindings(d, b)

    def test_ranges_in_both_orders(self):
        rng = random.Random(74611)
        for _ in range(512):
            a, b = [(174, 33, rng.randrange(4), rng.randrange(24), 32, rng.randrange(1, 9), 8, 1)
                    for i in range(2)]
            result = access_route.intervals(a, b)
            self.assertEqual(result, access_route.intervals(b, a))
            left, right = (set(range(x[3], x[3]+x[5])) for x in (a, b))
            self.assertEqual(result is not None, a[2] != b[2] and left.isdisjoint(right))

    def test_kernel_rejects_excess_width(self):
        b, d = read()
        kind, pair, layout = call_closure.bindings(d, b)[RULE]
        invalid = layout[:5] + (17,) + layout[6:]
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaisesRegex(ValueError, "call closure lean failed"):
                call_closure.verify(Path(tmp), 120, {RULE: (kind, pair, invalid)})


if __name__ == "__main__":
    unittest.main()
