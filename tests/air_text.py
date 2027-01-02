"""Closed constant returns and static text on resolved Zig AIR."""
from copy import deepcopy
from pathlib import Path
import itertools
import sys
import tempfile
import unittest
import zlib

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler import access_capture, access_text, access_total, air_access, call_closure
from compiler.air_check import encoded


EXAMPLE = ROOT / "tests/text-example"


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


class Text(unittest.TestCase):
    def test_terminal_and_static_results(self):
        b, ids, d = fixture()
        whole = d["immediateReturns"]
        self.assertEqual(set(whole), {ids[k] for k in ("amount", "enabled", "disabled")})
        self.assertIs(whole[ids["enabled"]]["value"], True)
        self.assertIs(whole[ids["disabled"]]["value"], False)
        amount = whole[ids["amount"]]
        self.assertEqual((amount["steps"], amount["value"], amount["effects"]), (1, 37, []))
        self.assertEqual(amount["instructions"], [["ret", -41]])
        results = d["staticText"]
        self.assertEqual(set(results), {ids[k] for k in ("lookup", "literal", "label", "forward")})
        self.assertEqual(d["staticTextUses"], 2)
        self.assertEqual(results[ids["label"]]["exits"], [(2, dict(call=1, target=ids["forward"]))])
        self.assertEqual(results[ids["forward"]]["exits"], [(2, dict(call=1, target=ids["lookup"]))])
        literal, names = results[ids["lookup"]]["exits"]
        self.assertEqual(literal[1]["literal"][-3:], [7, 8, 0])
        self.assertEqual([v[2] for v in names[1]["fields"][5]], [3, 4, 5])
        for k in results:
            self.assertEqual(d["records"][k]["result"], "static-z")
            self.assertEqual(d["records"][k]["requires"], {})
        groups = call_closure.bindings(d, b)
        self.assertEqual(groups["ZeroAt0In1"], ("scanZero", (0, 1), 0))
        self.assertEqual(groups["ZeroAt3In4"], ("scanZero", (3, 4), 0))
        self.assertEqual(groups["TextSpill10At10"], ("spill", 10, 10))
        with tempfile.TemporaryDirectory() as tmp:
            result = call_closure.verify(Path(tmp), 120, groups)
        self.assertEqual(result["claims"], [*call_closure.CLAIMS, *groups])
        self.assertEqual(result["replay"], "kernel replay accepted 26")

    def test_no_inferred_authority(self):
        b, ids, d = fixture()
        for name in ("mixed", "arbitrary", "writable", "offset", "uncertain", "callback"):
            self.assertNotIn(ids[name], d["staticText"])
            self.assertIsNone(b[ids[name]].post)
        self.assertEqual(d["records"][ids["callback"]]["open"], (1, "indirect or foreign call"))
        self.assertIn("open", d["records"][ids["uncertain"]])
        self.assertNotIn(ids["other"], d["immediateReturns"])

    def test_raw_spill_and_dispatch(self):
        for pc, i, bad in [
            (4, 0, "is_null"), (5, 2, [999, "enum"]), (6, 2, 0),
            (7, 1, -2), (9, 1, 0), (9, 3, 48), (9, 4, 50), (9, 5, 2),
            (11, 2, -3), (12, 1, 0), (13, 1, 0), (14, 1, 12), (15, 1, 10),
        ]:
            with self.subTest(pc=pc, i=i, bad=bad):
                b, ids, d = modified("lookup", lambda r, t: t[pc].__setitem__(i, bad))
                for who in ("lookup", "forward", "label"):
                    self.assertNotIn(ids[who], d["staticText"])
                self.assertIn(ids["literal"], d["staticText"])
                call_closure.bindings(d, b)

    def test_all_exits_required(self):
        for pc in (3, 6):
            _, ids, d = modified("literal", lambda r, t: t[pc].pop())
            self.assertNotIn(ids["literal"], d["staticText"])
        for change in (
            lambda n: n.pop(), lambda n: n.reverse(), lambda n: n.__setitem__(1, n[0]),
            lambda n: n[2].__setitem__(4, 1), lambda n: n[1].__setitem__(3, n[1][2]),
        ):
            _, ids, d = modified("lookup", lambda r, t: change(t[9][6]))
            self.assertNotIn(ids["lookup"], d["staticText"])

    def test_intervening_instruction(self):
        def mutate(r, t):
            t[2] = ["store", 10, -3]
            r["body"].insert(r["body"].index(12), 2)
        _, ids, d = modified("lookup", mutate)
        self.assertNotIn(ids["lookup"], d["staticText"])

    def test_reject_recursive_forwarding(self):
        def loop(r, t):
            t[1][1] = int(r["name"].split("#")[1])
        b, ids, d = modified("forward", loop)
        self.assertNotIn(ids["label"], d["staticText"])
        self.assertNotIn(ids["forward"], d["staticText"])
        call_closure.bindings(d, b)

    def test_ordinal_and_zero_property(self):
        # All placements of earlier zeros through length 9. No assumption
        # that the sentinel is the first occurrence in the object.
        for n in range(10):
            for prefix in itertools.product((0, 255), repeat=n):
                data = bytes((*prefix, 0))
                pos = 0
                for i in range(n+1):
                    self.assertLessEqual(pos, i)
                    self.assertLess(pos, len(data))
                    if data[pos]:
                        self.assertEqual(pos, i)
                        pos += 1
                self.assertEqual(pos, data.index(0))
        b, ids, _ = fixture()
        r = access_text.capture(b[ids["lookup"]])
        node = r["instructions"][9]
        node[5] = 160
        node[6] = [[i, 5000+i, i % 10, i % 10+1, 0] for i in range(160)]
        self.assertTrue(access_text.named(r["instructions"], node, b[ids["lookup"]].choices))
        node[6][-1][-1] = 1
        self.assertFalse(access_text.named(r["instructions"], node, b[ids["lookup"]].choices))

    def test_optional_null_is_not_a_boolean(self):
        real, keys, _ = fixture()
        self.assertEqual(real[keys["noValue"]].post, "tagged")

        def optional(r, t):
            r["result"] = [1009, "one", 2, True, True, True]
            r["returnConstants"] = [[0, "null", 1008]]
        b, ids, d = modified("disabled", optional)
        self.assertNotIn(ids["disabled"], d["immediateReturns"])
        self.assertEqual(b[ids["disabled"]].post, "tagged")
        with self.assertRaisesRegex(ValueError, "invalid constant return"):
            modified("disabled", lambda r, t: r["returnConstants"][0].__setitem__(2, 0))

    def test_immediate_domain(self):
        b, ids, _ = fixture()
        r = access_text.capture(b[ids["amount"]])
        for code in (-1, -2, -3, False, 0, -(2**64+4)):
            r["instructions"][0][1] = code
            self.assertIsNone(access_total.immediate(r))
        r["instructions"][0][1] = -(2**64+3)
        self.assertEqual(access_total.immediate(r)[-1], 2**64-1)
        for key, bad in [("result", [33, "bool"]), ("body", [False]), ("body", [0, 1]),
                         ("instructions", [["ret", -41], None]), ("varargs", True),
                         ("instructions", [["ret_load", -41]]), ("parameters", [[2, "int"]])]:
            self.assertIsNone(access_total.immediate({**r, key: bad}))
        amount = b[ids["amount"]]
        self.assertTrue(access_total.signature("amount", "exportfnamount()usize", amount))
        self.assertFalse(access_total.signature("amount", "exportfnamount()bool", amount))
        amount.immediate_abi = access_total.signature("amount", "exportfnamount()Alias", amount)
        self.assertFalse(amount.immediate_abi)
        self.assertNotIn(ids["amount"], air_access.report(b, set(b), {})["immediateReturns"])

    def test_deleting_all_table_evidence_is_rejected(self):
        b, ids, d = fixture()
        k = next(k for k, rec in d["records"].items() if "staticTables" in rec)
        changed = deepcopy(d)
        row = changed["records"][k]
        row["bounds"] = []
        for name in ("staticTables", "guardCeilings"):
            row.pop(name)
            changed[name] = 0
        for totals in changed["counts"].values():
            totals["tableReads"] = totals["bounds"] = 0
        with self.assertRaisesRegex(ValueError, "dependency evidence"):
            access_text.bindings(changed, b)

    def test_source_binding_is_independent(self):
        b, ids, d = fixture()
        k = ids["amount"]
        d["records"][k]["sourceBound"] = False
        d["immediateReturns"].pop(k)
        with self.assertRaisesRegex(ValueError, "source binding"):
            call_closure.bindings(d, b)
        _, _, second = fixture()
        b[k].source_bound = False
        with self.assertRaisesRegex(ValueError, "source binding"):
            call_closure.bindings(second, b)

    def test_replay_rechecks_raw_evidence(self):
        b, ids, d = fixture()
        k, label = ids["lookup"], ids["label"]
        for change in (
            lambda x: x["staticText"][k]["exits"].pop(),
            lambda x: x["staticText"][k]["exits"][1][1].update(loadedFrom=11),
            lambda x: x["staticText"][k]["exits"][1][1]["fields"][5].reverse(),
            lambda x: x["records"][k]["local"].pop(),
            lambda x: x["records"][k]["selections"].pop(),
            lambda x: x["records"][label]["calls"][0].__setitem__(1, k),
            lambda x: x["records"][label]["instantiations"].clear(),
            lambda x: x["immediateReturns"][ids["enabled"]].update(value=1),
            lambda x: x["records"][ids["amount"]].update(record="0"*64),
            lambda x: x.pop("immediateReturns"),
        ):
            other = deepcopy(d)
            change(other)
            with self.assertRaises((ValueError, KeyError)):
                call_closure.bindings(other, b)
        r = access_text.capture(b[k])
        r["instructions"][9][6].reverse()
        b[k].returned = zlib.compress(encoded(r))
        with self.assertRaisesRegex(ValueError, "changed return AIR"):
            call_closure.bindings(d, b)

    def test_kernel_rejects_false_contracts(self):
        for spec in [("scanZero", (3, 3), 0), ("scanZero", (3, 4), 1), ("spill", 10, 12),
                     ("immediate", (33, 3, 0), 1), ("immediate", (15, 2**64+4, 0), 0)]:
            with self.subTest(spec=spec), tempfile.TemporaryDirectory() as tmp:
                with self.assertRaisesRegex(ValueError, "call closure lean failed"):
                    call_closure.verify(Path(tmp), 120, {"Invalid": spec})


if __name__ == "__main__":
    unittest.main()
