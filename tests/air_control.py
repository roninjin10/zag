"""An omitted operation must have no path to any credited call."""
from copy import deepcopy
from pathlib import Path
import random
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler import access_capture, access_control as control, air_access, call_closure
from compiler.access_body import READ, UPDATE, analyze


EXAMPLE = ROOT / "tests/control-example"


def snapshot():
    _, bodies, _, bound = air_access.read_graph(EXAMPLE, EXAMPLE/"air")
    names = {v.name.split("#")[0].split(".")[-1]: k for k, v in bodies.items()}
    return bodies, names, bound


def fixture():
    bodies, ids, bound = snapshot()
    return bodies, ids, air_access.report(bodies, bound, {})


def source(name):
    return next(r for _, r in access_capture.directory_records(EXAMPLE/"air")
                if r["name"].startswith("root." + name + "#"))


class Control(unittest.TestCase):
    def test_full_inventory_even_after_barrier_without_return_proofs(self):
        bodies, ids, data = fixture()
        self.assertFalse(any(b.returned for b in bodies.values()))
        row = data["records"][ids["after"]]
        self.assertEqual([pc for pc, _ in row["calls"]], [2, 4])
        for edit in (lambda r: r["calls"][1].__setitem__(1, None),
                     lambda r: r["calls"][1].__setitem__(0, 7),
                     lambda r: r["calls"].reverse(),
                     lambda r: r.update(instructions=r["instructions"] + 1)):
            changed = deepcopy(data)
            edit(changed["records"][ids["after"]])
            with self.assertRaisesRegex(ValueError, "instruction or call inventory"):
                call_closure.bindings(changed, bodies)

    def test_replay(self):
        bodies, ids, data = fixture()
        self.assertEqual(set(data["conditionalBodies"]), {ids[k] for k in ("peek", "poke", "byte")})
        c = data["counts"]["all"]
        self.assertEqual([c[k] for k in ("bodies", "directSites", "prefixDirectSites", "prefixTransfers",
                                         "openDirectSites", "projectedBodies", "projectedSites")],
                         [19, 37, 19, 18, 18, 11, 16])
        groups = call_closure.bindings(data, bodies)
        self.assertEqual(groups["PredecessorClosure"], ("predecessors", None, None))
        with tempfile.TemporaryDirectory() as d:
            result = call_closure.verify(Path(d), 120, groups)
        self.assertEqual(result["claims"], [*call_closure.CLAIMS, *groups])
        self.assertEqual(result["replay"], "kernel replay accepted 27")

    def test_ret_vs_break(self):
        bodies, ids, data = fixture()
        rows = data["records"]
        for name in ("alternative", "localEffect"):
            item = rows[ids[name]]
            self.assertEqual(item["control"]["selected"], [0, 1, 2, 5, 6, 7])
            self.assertEqual(item["prefix"]["calls"], [[7, ids["peek"]]])
            self.assertEqual(item["prefix"]["requires"], {0: READ})
            self.assertIn("open", item)
        for name in ("after", "continuation", "both"):
            item = rows[ids[name]]
            self.assertIn("open", item)
            self.assertNotIn("prefix", item)
        # Only change the return in the open branch to rejoin the call.
        r = source("alternative")
        r["instructions"][4] = ["br", 2, -3]
        start, edges = control.inventory(r)
        self.assertEqual(edges[4], (7,))
        with self.assertRaisesRegex(ValueError, "open predecessor"):
            control.audit(start, edges, {0, 1, 2, 5, 6, 7}, {7})

    def test_output_and_nested(self):
        _, ids, d = fixture()
        r = d["records"]
        nested = r[ids["nested"]]
        self.assertEqual(nested["control"]["additional"], [12, 17])
        self.assertEqual(nested["prefix"]["requires"], {0: READ, 1: READ})
        self.assertEqual(nested["prefix"]["calls"], [[pc, ids["peek"]] for pc in (4, 12, 17)])
        private = r[ids["private"]]["prefix"]
        self.assertEqual(private["requires"], {})
        self.assertEqual(private["local"], [(8, "declare", -8), (9, "initialize-call", -8)])
        self.assertEqual(set(private["outputSlots"]), {9})
        self.assertEqual(r[ids["aliasing"]]["prefix"]["requires"], {0: UPDATE})
        switch = r[ids["select"]]
        self.assertEqual(switch["control"]["additional"], [5, 8, 13])
        self.assertEqual(switch["prefix"]["requires"], {0: UPDATE})
        self.assertEqual(dict(switch["control"]["successors"])[11], (3, 5, 7, 10))

    def test_minimum_only_counts_retained_calls(self):
        for name, want in (("omit", {}), ("demand", {1: 3})):
            b, ids, bound = snapshot()
            subset = {ids[n]: b[ids[n]] for n in (name, "change", "peek")}
            d = air_access.report(subset, bound & subset.keys(), {})
            self.assertEqual(d.get("minimumContracts", 0), int(bool(want)))
            self.assertEqual(d["records"][ids[name]]["prefix"].get("minimumElements", {}), want)
            self.assertEqual("Minimum3Within3" in call_closure.bindings(d, subset), bool(want))

    def test_optional_and_error_entries(self):
        _, ids, d = fixture()
        r = d["records"]
        success = r[ids["trySuccess"]]["prefix"]
        self.assertEqual(success["instantiations"], {3: "tagged", 11: "scalar"})
        self.assertEqual(success["selections"][0], ("arm", 5, 3, 4, "is_non_err", True, "error_union", True, 3))
        optional = r[ids["optional"]]["prefix"]
        self.assertEqual(optional["requires"], {0: READ})
        self.assertEqual(optional["selections"], [("join", 1, [(4, 3)], [(4, 3)])])

    def test_try_normal_and_error_edges(self):
        for tag in ("try", "try_cold"):
            for exits in (True, False):
                r = dict(varargs=False, body=[0, 4, 5, 6], instructions=[
                    ["arg"], ["call"], ["ret" if exits else "br", 4, -3],
                    [tag, [1, 2], 0], ["block", [3, 7]], ["call"], ["ret"], ["br", 4, -3]])
                start, graph = control.inventory(r)
                self.assertEqual(graph[3], (1, 7))
                self.assertEqual(graph[2], () if exits else (5,))
                cert = dict(start=start, successors=sorted(graph.items()))
                control.check_edges(r, cert)
                cone = control.flood(control.reverse(graph), [5])
                self.assertEqual(1 in cone, not exits)
                control.audit(start, graph, cone, {5})

    def test_loop_predecessors(self):
        _, ids, d = fixture()
        row = d["records"][ids["loopElse"]]
        self.assertIn("open", row)
        self.assertEqual(row["control"]["additional"], [30])
        self.assertNotIn(10, row["control"]["selected"])
        self.assertEqual(dict(row["control"]["successors"])[25], (10,))
        self.assertNotIn("prefix", d["records"][ids["repeat"]])
        for tag in sorted(control.HIDDEN):
            r = source("alternative")
            r["instructions"][3] = [tag]
            with self.assertRaisesRegex(ValueError, "hidden control"):
                control.check_edges(r, {"start": 0, "successors": []})

    def test_fail_closed_on_receipt_edits(self):
        b, ids, data = fixture()
        with self.assertRaisesRegex(ValueError, "missing original projected caller"):
            call_closure.bindings(data)
        for key, edit in (
                ("open predecessor", lambda c, p: c["selected"].remove(10)),
                ("dropped access", lambda c, p: p["local"].pop()),
                ("missing instruction", lambda c, p: c["successors"].pop()),
                ("effect order", lambda c, p: p["local"].reverse()),
                ("wrong credit", lambda c, p: c.update(additional=[6])),
                ("omitted edge", lambda c, p: c["successors"].__setitem__(8, (8, ()))),
                ("invented back edge", lambda c, p: c["successors"].__setitem__(0, (0, (0, 1)))),
                ("added point", lambda c, p: c["selected"].append(18)),
                ("missing call", lambda c, p: p["calls"].pop()),
                ("omitted minimum", lambda c, p: p["minimumAccesses"].clear()),
                ("lost result", lambda c, p: p["instantiations"].clear()),
                ("stale proof", lambda c, p: p["requires"].update({0: UPDATE}))):
            with self.subTest(key=key):
                changed = deepcopy(data)
                row = changed["records"][ids["demand"]]
                edit(row["control"], row["prefix"])
                with self.assertRaises((ValueError, KeyError)):
                    call_closure.bindings(changed, b)

    def test_same_mode_different_root_is_not_interchangeable(self):
        b, ids, data = fixture()
        data["records"][ids["nested"]]["prefix"]["transfers"][1][2] = 0
        with self.assertRaisesRegex(ValueError, "incorrect projected evidence"):
            call_closure.bindings(data, b)

    def test_no_partial_traversal_or_hidden_arm(self):
        r = source("alternative")
        start, edges = control.inventory(r)
        for missing in (0, 1, 2, 5, 6):
            with self.assertRaises(ValueError):
                control.audit(start, edges, {0, 1, 2, 5, 6, 7} - {missing}, {7})
        for missing in (0, 1, 2, 6):
            with self.assertRaises(ValueError):
                analyze(r, "test", selected={0, 1, 2, 5, 6, 7} - {missing})

    def test_random_predecessor_sets_against_explicit_paths(self):
        rng = random.Random(92407)
        for _ in range(512):
            # Each vertex has an edge from the start, possibly via others.
            n = rng.randrange(3, 12)
            graph = {i: set() for i in range(n)}
            for j in range(1, n):
                graph[rng.randrange(j)].add(j)
            for i in range(n):
                for j in range(i+1, n):
                    if rng.randrange(5) == 0:
                        graph[i].add(j)
            calls = set(rng.sample(range(1, n), rng.randrange(1, n)))
            want = set()

            def paths(pc, path):
                if pc in calls:
                    want.update(path + [pc])
                for step in graph[pc]:
                    paths(step, path + [pc])
            paths(0, [])
            got = control.flood(control.reverse(graph), calls)
            self.assertEqual(got, want)
            control.audit(0, graph, got, calls)
            for pc in got:
                with self.assertRaises(ValueError):
                    control.audit(0, graph, got - {pc}, calls)

    def test_reverse_premise_cannot_be_replaced_by_forward(self):
        real = call_closure.plan_section

        def reverse_premise(obj):
            theory = real(obj)
            goal = theory[-2][-1]
            premise = goal[1][1][1][0]
            direction = premise[1][1][1][1][1]
            self.assertEqual(direction, [["app", ["member", "b"]], ["app", ["member", "a"]]])
            direction.reverse()
            return theory

        proof = {"PredecessorClosure": ("predecessors", None, None)}
        with tempfile.TemporaryDirectory() as tmp, patch.object(call_closure, "plan_section", reverse_premise):
            with self.assertRaisesRegex(ValueError, "changed concrete permission statement"):
                call_closure.verify(Path(tmp), 120, proof)


if __name__ == "__main__":
    unittest.main()
