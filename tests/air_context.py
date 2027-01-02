"""Round-trip type erasure, exact argument origins and grant boundaries."""
from copy import deepcopy
from pathlib import Path
import random
import sys
import tempfile
import unittest
import zlib

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler import access_capture, access_context as context, access_graph, air_access, call_closure
from compiler.air_check import encoded
from compiler.capture import Unsupported

P = ROOT / "tests/context-example"
SOURCE = (176, "one", 174, True, False, True)
ERASED = (460, "one", 32, True, False, True)


def read(key=None, edit=None, entries=None):
    with tempfile.TemporaryDirectory() as tmp:
        path = P/"air"
        if key is not None:
            for raw, r in access_capture.directory_records(path):
                edits = key if isinstance(key, dict) else {key: edit}
                if change := edits.get(int(r["name"].rsplit("#", 1)[1])):
                    change(r)
                    raw = encoded(r)
                (Path(tmp)/(air_access.digest(r["name"].encode())+".json")).write_bytes(raw)
            path = Path(tmp)
        _, bodies, _, bound = air_access.read_graph(P, path)
    return bodies, air_access.report(bodies, bound, entries or {})


def accessor(r):
    r["instructions"] = r["instructions"][:2] + [["ret", 1]]
    r.update(fieldLayouts=[], body=[0, 1, 2], result=list(SOURCE))


class Context(unittest.TestCase):
    def test_forward_to_accessor(self):
        def wrapper(r):
            r["instructions"] = r["instructions"][:2] + [
                ["struct_field_ptr_index_0", 1, [1412, "one", 15, True, False, True]],
                ["load", 2, [15, "int"]], ["ret", 3]]
            r.update(body=list(range(5)))

        def outer(r):
            r["instructions"][2][1] = 1519

        entries = {"wrapper": (1519, {0: "read"}), "outer": (1516, {0: "read"})}
        b, d = read({1407: accessor, 1519: wrapper, 1516: outer}, entries=entries)
        self.assertEqual(d["entries"]["wrapper"]["missing"], {0: "read"})
        self.assertEqual(d["entries"]["outer"]["missing"], {})
        self.assertEqual(d["records"][1519]["requires"], {0: "read"})
        self.assertEqual(d["records"][1519]["instantiations"][1],
                         dict(root=0, type=SOURCE, path=("context",)))
        proofs = call_closure.bindings(d, b, entries)
        self.assertIn("Context1519At1To1407", proofs)
        self.assertIn("Context1516At2To1519", proofs)

    def test_result_inference_is_monotone(self):
        def unrelated(r):
            r["parameters"].append(list(SOURCE))
            r.update(instructions=[r["instructions"][0], ["arg", list(SOURCE), 1],
                                   ["call", 1407, [0], -1], ["ret", 1]], body=list(range(4)), result=list(SOURCE))

        def echo(r):
            r["result"] = list(SOURCE)

        def late(r):
            echo(r)
            r["instructions"].append(["not", -3, [33, "bool"]])
            r["body"].insert(1, 3)

        for edit in (unrelated, echo, late):
            b, d = read({1407: accessor, 1519: edit, 1516: echo})
            self.assertIsNone(b[1516].post)
            expected = context.Origin(1, SOURCE) if edit == unrelated else None
            self.assertEqual(b[1519].post, expected)
            self.assertEqual(1519 in d["conditionalBodies"], edit != late)
            call_closure.bindings(d, b)

    def test_type_survives_erasure(self):
        b, d = read()
        self.assertEqual(d["conditionalBodies"], [1407, 1417, 1515, 1516, 1522, 1525])
        self.assertEqual(set(d["contextRequirements"]), {1407, 1525})
        self.assertEqual(d["contextRequirements"][1407], dict(position=0, source=0, at=1,
                                                              opaque=ERASED, object=SOURCE))
        self.assertEqual([(x["caller"], x["at"], x["target"], x["status"]) for x in d["contextCalls"]],
                         [(1405, 3, 1407, "prefix"), (1516, 2, 1407, "body"),
                          (1519, 1, 1407, "open"), (1522, 3, 1525, "body")])
        self.assertEqual(d["records"][1515]["requires"], {0: "read"})
        self.assertEqual(d["records"][1522]["requires"], {0: "update"})
        self.assertEqual(d["records"][1405]["prefix"]["transfers"], [[3, 0, 0, "read"]])
        self.assertEqual(d["records"][1405]["open"], (4, "indirect or foreign call"))
        self.assertEqual(d["records"][1519]["open"], (1, "unproved typed context"))
        groups = call_closure.bindings(d, b)
        self.assertEqual(groups["Context1516At2To1407"], ("typedContext", (176, 460), (176, 460)))
        self.assertEqual(groups["Context1522At3To1525"], ("typedContext", (1520, 1523), (1520, 1523)))
        self.assertNotIn("Context1519At1To1407", groups)
        with tempfile.TemporaryDirectory() as tmp:
            check = call_closure.verify(Path(tmp), 120, groups)
        self.assertEqual(check["replay"], "kernel replay accepted 10")

    def test_host_cannot_grant_a_type(self):
        roots = {"opaque": (1407, {0: "read"}), "typed": (1515, {0: "read"}),
                 "opaqueWrite": (1525, {0: "update"})}
        b, d = read(entries=roots)
        self.assertEqual(d["entries"]["opaque"]["missing"], {0: "read"})
        self.assertEqual(d["entries"]["opaqueWrite"]["missing"], {0: "update"})
        self.assertEqual(d["entries"]["typed"]["missing"], {})
        call_closure.bindings(d, b, roots)
        d["entries"]["opaque"].update(missing={}, status="conditional typed accesses")
        with self.assertRaisesRegex(Unsupported, "changed export"):
            call_closure.bindings(d, b, roots)

    def test_same_layout_different_identity(self):
        def change(r):
            other = [1415, "one", 1413, True, False, True]
            r["parameters"][0] = r["instructions"][0][1] = other
        b, d = read(1516, change)
        self.assertEqual(d["records"][1516]["open"], (2, "unproved typed context"))
        self.assertEqual(d["records"][1515]["open"], (1, "open callee"))
        self.assertNotIn("prefix", d["records"][1516])
        self.assertNotIn("Context1516At2To1407", call_closure.bindings(d, b))

    def test_missing_or_displaced_cast(self):
        def gap(r):
            r["instructions"].append(["not", -3, [33, "bool"]])
            r["body"].insert(2, 4)
        for edit in (gap, lambda r: r["instructions"][2][2].__setitem__(0, 0)):
            b, d = read(1516, edit)
            self.assertIn("open", d["records"][1516])
            self.assertNotIn("Context1516At2To1407", call_closure.bindings(d, b))

    def test_update_separation_after_erasure(self):
        b, _ = read()
        for caller, target, mode in ((1516, 1407, "read"), (1522, 1525, "update")):
            owner, callee = b[caller], b[target]
            edge, = owner.calls
            ty = owner.params[0]
            p = len(callee.params)
            callee.params += (ty,)
            owner.params += (ty,)
            edge.actual += (context.Origin(0, ty),)
            need = {0: mode, p: "read"}
            result = access_graph.transfer(owner, edge, callee, need)
            if mode == "read":
                self.assertEqual(result, ({0: "read"}, None))
            else:
                self.assertEqual(result, (None, "aliased mutable arguments"))
            root = len(owner.params)-1
            edge.actual = edge.actual[:-1] + (context.Origin(root, ty),)
            self.assertEqual(access_graph.transfer(owner, edge, callee, need), ({0: mode, root: "read"}, None))

    def test_projected_erasure_after_open_sibling(self):
        def arms(r):
            r["parameters"].append([33, "bool"])
            r["instructions"].extend([["arg", [33, "bool"], 2], ["ret", -4], ["cond_br", 6, [4, 7], [2, 3, 5]]])
            r["body"] = [0, 1, 6, 8]
        b, d = read(1405, arms)
        self.assertEqual(d["records"][1405]["control"]["additional"], [3])
        self.assertEqual(d["records"][1405]["prefix"]["transfers"], [[3, 0, 0, "read"]])
        proofs = call_closure.bindings(d, b)
        self.assertIn("PredecessorClosure", proofs)
        self.assertIn("Context1405At3To1407", proofs)

    def test_replay_rechecks_the_call_boundary(self):
        def gap(r):
            r["instructions"].append(["not", -3, [33, "bool"]])
            r["body"].insert(2, 4)
        b, _ = read()
        new, _ = read(1516, gap)
        proof = b[1516]
        proof.record = new[1516].record
        for raw, r in access_capture.directory_records(P / "air"):
            if r["name"].endswith("#1516"):
                gap(r)
                proof.returned = zlib.compress(encoded(r))
        with self.assertRaisesRegex(Unsupported, "nonadjacent"):
            context.replay_call(proof, proof.calls[0], b[1407].context)
        proof.scalar_sites[2] = {}
        self.assertEqual(access_graph.transfer(proof, proof.calls[0], b[1407], {0: "read"}),
                         (None, "unproved typed context"))

    def test_no_context_pointer_post(self):
        def pointers(r):
            r["result"] = list(SOURCE)
            r["instructions"][8] = ["ret", 1]
        b, d = read(1407, pointers)
        self.assertIsNone(b[1407].post)
        self.assertIsNone(d["records"][1407]["result"])

    def test_authority_recomputed(self):
        b, d = read()
        active, _ = access_graph.solve(b)
        owner = b[1516]
        edge, = owner.calls
        for key, value in (("object", ERASED), ("call", 1), ("target", 1525), ("position", 1)):
            other = deepcopy(edge)
            other.erasure[key] = value
            self.assertFalse(context.supplies(other, b[1407]))
            with self.assertRaises(Unsupported):
                access_graph.audit_obligations(b, active, owner, active[1516], owner.local, [other])
        for edit in (lambda x: x["contextCalls"][0]["evidence"].update(source=1),
                     lambda x: x["contextCalls"].pop(),
                     lambda x: x["contextCalls"][2].update(status="body"),
                     lambda x: x["contextRequirements"][1407].update(object=ERASED),
                     lambda x: x.pop("contextBoundary")):
            other = deepcopy(d)
            edit(other)
            with self.assertRaisesRegex(Unsupported, "changed context evidence"):
                call_closure.bindings(other, b)
        edge.erasure["source"] = 2
        with self.assertRaisesRegex(Unsupported, "wrong erased argument"):
            call_closure.bindings(d, b)

    def test_exact_qualifiers(self):
        rng = random.Random(8807)
        for _ in range(512):
            obj = (176, rng.choice(("one", "many", "slice", "c")), rng.choice((174, 32)),
                   *[rng.choice((True, False)) for _ in range(3)])
            self.assertEqual(context.compatible(obj, ERASED), obj == SOURCE)
        for index, val in ((1, "many"), (2, 174), (3, False), (4, True), (5, False)):
            other = ERASED[:index] + (val,) + ERASED[index+1:]
            self.assertFalse(context.compatible(SOURCE, other))

    def test_kernel_rejects_other_type_and_qualifier(self):
        for obj in ((1415, 460), (176, 1523)):
            with self.subTest(obj=obj), tempfile.TemporaryDirectory() as tmp:
                with self.assertRaisesRegex(ValueError, "call closure lean failed"):
                    call_closure.verify(Path(tmp), 120, {"Wrong": ("typedContext", (176, 460), obj)})


if __name__ == "__main__":
    unittest.main()
