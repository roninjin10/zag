"""Counted cleanup across optional results, early returns and loops."""
import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler import access_loan, air_access, call_closure

EXAMPLE = ROOT / "tests/loan-example"


def graph():
    bodies = air_access.read_graph(EXAMPLE, EXAMPLE/"air")[1]
    names = {v.name.split("#")[0].split(".")[-1]: k for k, v in bodies.items()}
    return bodies, names


def record(name):
    for p in (EXAMPLE/"air").glob("*.json"):
        r = json.loads(p.read_bytes())
        if r["name"].split("#")[0] == "root." + name:
            return r
    raise AssertionError(name)


class Loans(unittest.TestCase):
    def test_all_normal_returns_including_back_edge(self):
        bodies, k = graph()
        data = air_access.report(bodies, set(), {})
        self.assertEqual(set(data["countedLoans"]), {k["inspect"]})
        path = data["countedLoans"][k["inspect"]]
        self.assertEqual(path["acquire"], k["acquire"])
        self.assertEqual(path["release"], k["release"])
        self.assertEqual(len(path["repeats"]), 1)
        self.assertEqual(len(path["exits"]), 3)
        self.assertEqual(len({end for _, end, _ in path["exits"]}), 3)
        self.assertTrue(all(token == path["token"] for _, _, token in path["exits"]))
        self.assertEqual({v["action"] for v in data["counterOperations"].values()}, {"add", "sub"})
        self.assertIn("open", data["records"][k["inspect"]])
        self.assertIn("open", data["records"][k["relay"]])
        self.assertEqual(len(data["otherCounterCalls"]), 7)
        self.assertEqual({i for i, _, _ in data["otherCounterCalls"]},
                         {k["missing"], k["twice"], k["unrelated"]})

    def test_inference_ignores_symbol_names(self):
        for name in ("inspect", "acquire", "release"):
            r = record(name)
            expected = access_loan.recognize(r)
            self.assertTrue(expected)
            r["name"] = "arbitrary#1"
            self.assertEqual(access_loan.recognize(r), expected)

    def test_mismatched_receiver_or_field(self):
        for side in ("acquire", "release"):
            for key in ("receiver", "field"):
                bodies, k = graph()
                bodies[k[side]].loan[key] = None
                self.assertFalse(access_loan.link(bodies))

    def test_unit_change_same_field(self):
        for name, op in (("acquire", "add"), ("release", "sub")):
            r = record(name)
            change, = [n for n in r["instructions"] if n and n[0] == op]
            change[2] = -6
            self.assertIsNone(access_loan.recognize(r))
            r = record(name)
            t = r["instructions"]
            t[access_loan.recognize(r)["store"]][1] = 0
            self.assertIsNone(access_loan.recognize(r))

    def test_wrong_payload_or_guard(self):
        for key in ("guard", "payload"):
            r = record("inspect")
            s = access_loan.recognize(r)
            r["instructions"][s[key]][1] = 0
            self.assertIsNone(access_loan.recognize(r))

    def test_unsupported_loop_control_fails_closed(self):
        r = record("inspect")
        pc, _ = access_loan.recognize(r)["repeats"][0]
        for bad in (["repeat", pc], ["br", pc], ["assembly"], ["ret", -3]):
            r["instructions"][pc] = bad
            self.assertIsNone(access_loan.recognize(r))

    def test_unreachable_is_recorded_separately(self):
        r = record("inspect")
        pc, _ = access_loan.recognize(r)["repeats"][0]
        r["instructions"][pc] = ["unreach"]
        self.assertEqual(access_loan.recognize(r)["unresolved"], [pc])

    def test_missing_or_duplicate_calls_do_not_replay(self):
        for tag in ("missing", "duplicate", "other"):
            b, k = graph()
            data = air_access.report(b, set(), {})
            pairs = data["countedLoans"][k["inspect"]]["exits"]
            if tag == "other":
                data["otherCounterCalls"].clear()
            elif tag == "missing":
                pairs.pop()
            else:
                pairs.append(pairs[-1])
            with self.assertRaisesRegex(ValueError, "loan call|unmatched release|missing counter"):
                call_closure.bindings(data)

    def test_duplicate_resolved_call_is_rejected(self):
        b, k = graph()
        data = air_access.report(b, set(), {})
        calls = data["records"][k["inspect"]]["calls"]
        calls.append(calls[0])
        with self.assertRaisesRegex(ValueError, "duplicate direct counter"):
            call_closure.bindings(data)

    def test_kernel_checks_arbitrary_prefix_and_every_receiver(self):
        b, _ = graph()
        data = air_access.report(b, set(), {})
        proofs = call_closure.bindings(data)
        with tempfile.TemporaryDirectory() as tmp:
            report = call_closure.verify(Path(tmp), 120, proofs)
            self.assertEqual(report["replay"], "kernel replay accepted 5")
            self.assertIn("LoanBalance", report["claims"])
        for ids, args in (((1, 2, 3), (3,)), ((1, 1, 3), (3, 3, 4))):
            bad = {"LoanBalance": ("loan", None, None), "Mismatch": ("loan", ids, args)}
            with tempfile.TemporaryDirectory() as tmp:
                with self.assertRaisesRegex(ValueError, "call closure lean failed"):
                    call_closure.verify(Path(tmp), 120, bad)


if __name__ == "__main__":
    unittest.main()
