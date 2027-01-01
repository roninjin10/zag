"""Initialization of fresh caller storage by a whole-object store."""
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler import access_capture, air_access, call_closure
from compiler.access_body import analyze
from compiler.access_graph import audit_obligations, transfer

EXAMPLE = ROOT / "tests/slot-example"


def graph():
    bodies = air_access.read_graph(EXAMPLE, EXAMPLE/"air")[1]
    keys = {v.name.split("#")[0].split(".")[-1]: k for k, v in bodies.items()}
    return bodies, keys


def fixture():
    bodies, keys = graph()
    return air_access.report(bodies, set(bodies), {}), keys


def record(name):
    return next(r for _, r in access_capture.directory_records(EXAMPLE/"air")
                if r["name"].startswith("root." + name + "#"))


class Slot(unittest.TestCase):
    def test_declaration_and_call_status(self):
        data, keys = fixture()
        self.assertEqual({n for n, k in keys.items() if "open" in data["records"][k]},
                         {"possibly", "skipped", "early", "other", "incomplete", "clobber"})
        self.assertEqual(data["freshDeclarations"], 5)
        self.assertEqual(data["outputCalls"], 4)
        self.assertEqual(data["counts"]["all"]["prefixTransfers"], 3)
        self.assertEqual(data["records"][keys["clobber"]]["open"], (4, "unproved stack initialization"))
        for name in ("incomplete", "skipped", "possibly"):
            self.assertEqual(data["records"][keys[name]]["open"][1], "unproved stack read")
        groups = call_closure.bindings(data)
        self.assertEqual(sum(label.startswith("Output") for label in groups), 4)
        with tempfile.TemporaryDirectory() as d:
            result = call_closure.verify(Path(d), 120, groups)
            self.assertEqual(result["replay"], "kernel replay accepted 14")

    def test_only_whole_exact_unconditional_writers(self):
        bodies, k = graph()
        for name in ("partial", "conditional", "consume", "supplied"):
            self.assertIsNone(bodies[k[name]].writer)
        self.assertEqual(bodies[k["fill"]].writer[0], 0)
        self.assertEqual(bodies[k["pair"]].writer[0], 1)
        r = record("fill")
        r["instructions"][2][2] = -2
        self.assertIsNone(analyze(r, "mutation").writer)

    def test_no_alias_or_intervening_instructions(self):
        for change in ("alias", "intervene", "earlier_use", "tail"):
            r = record("supplied")
            tab = r["instructions"]
            if change == "alias":
                tab[3][2][1] = 1
            elif change == "tail":
                tab[3][0] = "call_always_tail"
            else:
                r["body"].insert(3 if change == "intervene" else 2, len(tab))
                tab.append(["ptr_cast", 1, tab[4][2]])
            b = analyze(r, "mutation", writers={tab[3][1]: (0, tab[1][1][0], 2)})
            self.assertIsNone(b.calls[0].output)

    def test_read_and_wrong_subobject_before_write(self):
        r = record("supplied")
        r["body"].insert(3, len(r["instructions"]))
        r["instructions"].append(["load", 1, [9, "int"]])
        b = analyze(r, "mutation")
        self.assertEqual(b.barrier[1], "unproved stack read")
        bodies, keys = graph()
        self.assertIsNone(bodies[keys["other"]].calls[0].actual[0])
        self.assertIsNotNone(bodies[keys["local"]].calls[0].actual[0])

    def test_proof_requires_matching_output_and_effect(self):
        for change in ("store", "root", "target", "mode", "drop", "declaration"):
            data, k = fixture()
            u, v = data["records"][k["supplied"]], data["records"][k["fill"]]
            pc, = u["outputSlots"]
            p, slot, ty, site = u["outputSlots"][pc]
            if change == "store":
                u["outputSlots"][pc] = (p, slot, ty, site+1)
            elif change == "root":
                u["outputSlots"][pc] = (p, slot-1, ty, site)
            elif change == "target":
                del v["wholeStore"]
            elif change == "mode":
                v["local"] = [(site, "read", p)]
            elif change == "drop":
                del u["outputSlots"]
            else:
                u["freshSlots"][slot] = (-slot-1, pc, ty)
            with self.assertRaisesRegex(ValueError, "output|initialization|declaration"):
                call_closure.bindings(data)

    def test_independent_graph_audit_and_propagation(self):
        for change in ("target", "slot", "effect"):
            bodies, keys = graph()
            caller, callee = bodies[keys["supplied"]], bodies[keys["fill"]]
            e = caller.calls[0]
            if change == "target":
                callee.writer = None
            elif change == "slot":
                caller.fresh.clear()
            else:
                e.output = None
            self.assertEqual(transfer(caller, e, callee, callee.local)[1], "mutable stack argument")
            active = {e.target: callee.local}
            with self.assertRaisesRegex(ValueError, "unverified private output"):
                audit_obligations(bodies, active, caller, {}, {}, [e])

    def test_order_and_uniqueness_in_both_audits(self):
        for duplicate in (False, True):
            def change(events):
                if duplicate:
                    events.append((99, "initialize-call", events[0][2]))
                else:
                    events.reverse()
            bodies, k = graph()
            caller = bodies[k["supplied"]]
            change(caller.events)
            with self.assertRaisesRegex(ValueError, "output order"):
                audit_obligations(bodies, {}, caller, {}, {}, caller.calls)
            data, k = fixture()
            change(data["records"][k["supplied"]]["local"])
            with self.assertRaisesRegex(ValueError, "output order"):
                call_closure.bindings(data)

    def test_kernel_requires_slot_and_type_identity(self):
        for mismatch in (((1, 2), (7, 7)), ((1, 1), (7, 8))):
            with tempfile.TemporaryDirectory() as d:
                with self.assertRaisesRegex(ValueError, "call closure lean failed"):
                    call_closure.verify(Path(d), 120, {"Bad": ("output", *mismatch)})


if __name__ == "__main__":
    unittest.main()
