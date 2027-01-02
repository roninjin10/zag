"""Resolved Zig producer summaries, including named constant tables."""
from copy import deepcopy
from pathlib import Path
import random
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler import access_capture, access_issuer as issuer, air_access, call_closure
from compiler.air_check import encoded
from compiler.capture import Unsupported

P = ROOT / "tests/issuer-example"


def read(name="", edit=None):
    with tempfile.TemporaryDirectory() as tmp:
        path = P/"air"
        if edit:
            for raw, r in access_capture.directory_records(path):
                if r["name"].split("#")[0] == "root." + name:
                    edit(r)
                    raw = encoded(r)
                (Path(tmp)/(air_access.digest(r["name"].encode())+".json")).write_bytes(raw)
            path = Path(tmp)
        _, bodies, _, bound = air_access.read_graph(P, path)
    return bodies, air_access.report(bodies, bound, {})


class Issuers(unittest.TestCase):
    def test_complete_local_facts(self):
        b, d = read()
        self.assertEqual(len(b), 7)
        self.assertEqual(list(d["projectionResults"]), [219])
        row = d["projectionResults"][219]
        self.assertEqual(row["embedding"], (174, 204, 1, 8, 32, 24, 8, 8))
        self.assertEqual(row["layout"], (204, 188, 1, 8, 24, 8, 8, 8))
        self.assertEqual(row["errors"], [(None, 10)])
        self.assertEqual(row["loan"], "open")
        self.assertNotIn("selection", row)
        self.assertEqual(list(d["projectionWrappers"]), [215])
        self.assertEqual(d["projectionWrappers"][215]["permission"], "open")
        self.assertEqual(d["projectionOthers"], [])
        self.assertEqual(list(d["receiverUpdates"]), [208])
        pub = d["receiverUpdates"][208]
        self.assertEqual((pub["source"], pub["store"], pub["child"], pub["publish"], pub["guard"]),
                         (2, 12, 17, 18, 21))
        self.assertEqual(pub["consumer"], d["guardedParents"][0]["claim"])
        self.assertEqual(d["conditionalBodies"], [215, 219, 233])
        self.assertEqual(d["contextRequirements"][215]["object"], b[219].params[0])
        self.assertEqual(d["contextCalls"], [])
        self.assertEqual(d["records"][219]["requires"], {0: "read"})
        groups = call_closure.bindings(d, b)
        self.assertEqual(groups["NestedResult219"], ("nestedProjection", row["embedding"], row["layout"]))
        self.assertEqual(groups["PublishParent208Link"], ("installed", (1, [(18, 1, 17), (21, 0, None)]), 17))
        self.assertEqual(groups["PreserveProjectionOrOOM"], ("forwardProjection", 0, 1))
        with tempfile.TemporaryDirectory() as tmp:
            result = call_closure.verify(Path(tmp), 120, groups)
        self.assertEqual(result["replay"], "kernel replay accepted 19")

    def test_named_constant_only_at_this_call(self):
        b, d = read()
        row, = d["methodArguments"]
        self.assertEqual(row, dict(caller=178, at=2, position=1, pointer=195, backing=217,
                                   table=(182, "one", 180, True, False, True), field=0, address=216,
                                   target=215, method=(193, "one", 192, True, False, True), callee=184,
                                   record=b[215].record, parameter="exact", dispatch="open"))
        self.assertIn([9, None], d["records"][184]["calls"])
        _, empty = read("run", lambda r: r.update(methodArguments=[]))
        self.assertEqual(empty["methodArguments"], [])
        self.assertEqual(empty["records"][184], d["records"][184])

    def test_contradictory_operand(self):
        def overlap(r):
            r["immutableArguments"] = [[2, 1, [121, "slice", 2, True, False, True], [305, 2, 4, 4, 1, 4]]]
        with self.assertRaisesRegex(Unsupported, "conflicting immutable"):
            read("run", overlap)
        b, d = read()
        b[208].function_stores = ((0, 216, 208, 207, (194, "one", 207, True, False, True), ()),)
        with self.assertRaisesRegex(Unsupported, "conflicting immutable"):
            issuer.bindings_table(b)
        for pos, bad in [(0, 3), (1, 0), (2, 216), (3, -1), (4, [182, "one", 180, False, False, True]),
                         (5, True), (6, -3), (7, 184), (8, [193, "one", 20, True, False, True])]:
            with self.subTest(pos=pos), self.assertRaises(Unsupported):
                read("run", lambda r: r["methodArguments"][0].__setitem__(pos, bad))

    def test_ambiguous_flags(self):
        for bad in ([[20, 1, True]], [[21, 1, 1]], [[21, 0, True]], [[21, 1, True]] * 2):
            with self.subTest(bad=bad), self.assertRaises(Unsupported):
                read("publish", lambda r: r.update(booleanOperands=bad))
        for flags in ([], [[21, 1, False]]):
            _, d = read("publish", lambda r: r.update(booleanOperands=flags))
            self.assertEqual(d["receiverUpdates"], {})

    def test_noncanonical_exit_and_forwarding(self):
        _, d = read("select", lambda r: r["instructions"][10].__setitem__(1, -2))
        self.assertEqual((d["projectionResults"], d["projectionWrappers"]), ({}, {}))
        for pc, pos, val in [(3, 2, [0]), (4, 1, 1), (6, 1, 3), (7, 2, 5), (9, 2, "Overflow")]:
            with self.subTest(pc=pc):
                _, d = read("relay", lambda r: r["instructions"][pc].__setitem__(pos, val))
                self.assertEqual(d["projectionWrappers"], {})
                self.assertEqual(d["projectionOthers"], [(215, 3, 219)])

    def test_receiver_update_needs_same_objects(self):
        for pc, pos, val in [(9, 1, 1), (12, 2, 2), (15, 1, 5), (18, 2, 16), (19, 1, 8)]:
            with self.subTest(pc=pc):
                _, d = read("publish", lambda r: r["instructions"][pc].__setitem__(pos, val))
                self.assertEqual(d["receiverUpdates"], {})

    def test_replay_compares_every_group(self):
        b, d = read()
        for change in (lambda x: x["methodArguments"][0].update(target=219),
                       lambda x: x["projectionResults"][219]["errors"].clear(),
                       lambda x: x["projectionWrappers"][215].update(permission="proven"),
                       lambda x: x["projectionOthers"].append([178, 2, 219]),
                       lambda x: x["receiverUpdates"][208].update(child=16),
                       lambda x: x.pop("issuerBoundary")):
            other = deepcopy(d)
            change(other)
            with self.assertRaisesRegex(Unsupported, "changed enclosing producer inventory"):
                call_closure.bindings(other, b)

    def test_random_constant_positions(self):
        rng = random.Random(314165)
        for _ in range(400):
            n = rng.randrange(1, 32)
            args = [rng.choice([-1, -2, -3, -4, 0, 3]) for _ in range(n)]
            pos = rng.randrange(n + 1)
            r = dict(schema="zag.air-access.v13", instructions=[["call", 12, args, -1]],
                     methodArguments=[], booleanOperands=[[0, pos, True]])
            if pos < n and args[pos] == -3:
                self.assertEqual(issuer.constants(r), ({(0, pos): True}, ()))
            else:
                with self.assertRaises(Unsupported):
                    issuer.constants(r)

    def test_kernel_refuses_inconsistent_layout_and_increment(self):
        b, d = read()
        kind, outer, inner = call_closure.bindings(d, b)["NestedResult219"]
        for rule in ((kind, outer, inner[:3]+(17,)+inner[4:]),
                     (kind, outer, (201,)+inner[1:]), ("selectSlot", 2, 2**64-1)):
            with self.subTest(rule=rule), tempfile.TemporaryDirectory() as tmp:
                with self.assertRaisesRegex(ValueError, "call closure lean failed"):
                    call_closure.verify(Path(tmp), 120, {"Wrong": rule})


if __name__ == "__main__":
    unittest.main()
