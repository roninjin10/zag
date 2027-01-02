"""Complete loop and caller correspondence for byte table searches."""
from copy import deepcopy
from pathlib import Path
import itertools
import tempfile
import unittest

from air_text import fixture, modified
from compiler import access_search, access_text, call_closure


class Search(unittest.TestCase):
    def test_whole_loop_and_all_modelled_callers(self):
        b, ids, d = fixture()
        target, = d["tableSearches"]
        self.assertEqual(target, ids["fromInt__func_0"])
        search = d["tableSearches"][target]
        self.assertEqual(search["table"][2:], [3, 3, 1, 3])
        self.assertEqual((search["initialize"], search["index"], search["guard"], search["access"],
                          search["compare"], search["increment"], search["store"]), (4, 10, 13, 14, 17, 25, 26))
        self.assertEqual((search["hit"], search["miss"]), (19, 28))
        self.assertEqual(d["otherSearchCalls"], [])
        expected = {"label": "forward", "forward": "lookup", "lookup": "fromInt__func_0",
                    "member": "recognized", "recognized": "fromInt__func_0"}
        self.assertEqual({k: row["target"] for k, row in d["searchCallers"].items()},
                         {ids[name]: ids[dst] for name, dst in expected.items()})
        self.assertEqual(d["searchCallers"][ids["recognized"]]["kind"], "membership")
        self.assertEqual(d["searchCallers"][ids["lookup"]]["kind"], "name")
        self.assertEqual(call_closure.bindings(d, b)["Search3Within3"], ("search", 3, 3))

    def test_exact_program_needed(self):
        # These edits can leave an independently checkable partial result.
        # The full search may not use it.
        cases = [
            (4, 2, -5), (13, 2, -6), (14, 2, -4), (16, 1, 0), (17, 0, "cmp_neq"),
            (17, 2, 16), (18, 1, 0), (19, 1, -3), (20, 1, 11), (23, 1, 11),
            (25, 2, -6), (26, 2, 10), (27, 1, 8),
        ]
        for pc, i, bad in cases:
            with self.subTest(pc=pc, i=i, bad=bad):
                b, _, _ = fixture()
                k = next(i for i, caller in b.items() if caller.name.startswith("enums."))
                r = access_text.capture(b[k])
                r["instructions"][pc][i] = bad
                with self.assertRaises(access_search.Different):
                    access_search.search(r, b[k])

    def test_absence_requires_real_null(self):
        for change in [lambda m: m.clear(), lambda m: m[0].__setitem__(2, 11111)]:
            _, _, d = modified("fromInt__func_0", lambda r, t: change(r["returnConstants"]))
            self.assertNotIn("tableSearches", d)
            self.assertNotIn("searchCallers", d)

    def test_one_extra_operation_is_not_ignored(self):
        def extra(r, t):
            t[1] = ["ret_addr"]
            t[9][1].insert(0, 1)
        _, _, d = modified("fromInt__func_0", extra)
        self.assertNotIn("tableSearches", d)

    def test_forwarded_byte_and_boolean_branch(self):
        for who, pc, i, bad in [("member", 1, 2, [-4]), ("recognized", 3, 2, [-4]),
                                ("recognized", 4, 0, "is_null"), ("recognized", 7, 1, -5),
                                ("recognized", 9, 1, -4), ("lookup", 3, 2, [-5])]:
            with self.subTest(who=who, pc=pc):
                b, ids, d = modified(who, lambda r, t: t[pc].__setitem__(i, bad))
                self.assertNotIn(ids[who], d["searchCallers"])
                self.assertNotIn(ids["label" if who == "lookup" else "member"], d["searchCallers"])
                self.assertIn(ids["recognized" if who == "lookup" else "lookup"], d["searchCallers"])
                if who != "member":
                    self.assertEqual(d["otherSearchCalls"], [(ids[who], 3, ids["fromInt__func_0"])])
                call_closure.bindings(d, b)

    def test_receipts_must_preserve_full_graph(self):
        b, ids, d = fixture()
        k = ids["fromInt__func_0"]
        for change in [lambda x: x["tableSearches"][k].update(increment=24),
                       lambda x: x["searchCallers"][ids["lookup"]].update(guard=8),
                       lambda x: x["records"][k]["staticTables"].clear(),
                       lambda x: x["records"][ids["recognized"]]["selections"].clear(),
                       lambda x: x["records"][ids["member"]].update(instantiations={}),
                       lambda x: x["searchCallers"].pop(ids["member"]),
                       lambda x: x.pop("otherSearchCalls")]:
            other = deepcopy(d)
            change(other)
            with self.assertRaises((ValueError, KeyError)):
                access_search.bindings(other, b)

    def test_admission_and_entry_recomputed(self):
        b, ids, d = fixture()
        member, amount = ids["member"], ids["amount"]
        for change in (
            lambda x: (x["records"][member].update(requires={0: "read"}), x["searchCallers"].pop(member)),
            lambda x: (x["records"][amount].update(open=(0, "other")), x["immediateReturns"].pop(amount)),
            lambda x: x["records"][amount].update(extents={0: 1}),
            lambda x: x["records"][amount].update(instructions=True),
            lambda x: x["staticText"][ids["lookup"]]["exits"][1][1].update(read=10),
        ):
            changed = deepcopy(d)
            change(changed)
            with self.assertRaises(ValueError):
                call_closure.bindings(changed, b)
        trusted = {"member": (member, {})}
        from compiler import air_access
        named = air_access.report(b, {k for k, v in b.items() if v.source_bound}, trusted)
        call_closure.bindings(named, b, trusted)
        named["entries"]["member"]["id"] = ids["lookup"]
        with self.assertRaisesRegex(ValueError, "changed export"):
            call_closure.bindings(named, b, trusted)

    def test_exhaustive_small_tables(self):
        for n in range(6):
            for table in itertools.product(range(3), repeat=n):
                for key in range(4):
                    p = 0
                    for step in range(n):
                        self.assertLessEqual(p, step)
                        if table[p] != key:
                            p += 1
                        self.assertNotIn(key, table[:p])
                    self.assertEqual(p, table.index(key) if key in table else n)

    def test_kernel_rejects_bound_beyond_storage(self):
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaisesRegex(ValueError, "call closure lean failed"):
                call_closure.verify(Path(tmp), 120, {"Short": ("search", 160, 159)})


if __name__ == "__main__":
    unittest.main()
