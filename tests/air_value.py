"""A returned record supplies defined fields, with no embedded pointer grants."""
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler import access_capture, air_access, call_closure
from compiler.access_body import analyze

EXAMPLE = ROOT / "tests/value-example"


def fixture():
    bodies = air_access.read_graph(EXAMPLE, EXAMPLE/"air")[1]
    keys = {b.name.split("#")[0].split(".")[-1]: k for k, b in bodies.items()}
    return air_access.report(bodies, set(bodies), {}), keys


def load_record(name):
    return next(r for _, r in access_capture.directory_records(EXAMPLE/"air")
                if r["name"].startswith("root." + name + "#"))


class Values(unittest.TestCase):
    def test_normal_return_coverage(self):
        data, keys = fixture()
        cold = data["records"][keys["cold"]]
        self.assertEqual(cold["result"], "record")
        path, = cold["directReturns"]
        self.assertEqual(path["arity"], 5)
        self.assertEqual([v[0] for v in path["emptyViews"]], [2, 3])
        self.assertEqual(len(data["records"][keys["select"]]["directReturns"]), 2)
        self.assertNotIn("directReturns", data["records"][keys["broken"]])
        self.assertIn("open", data["records"][keys["missing"]])
        self.assertIn("open", data["records"][keys["noAuthority"]])
        self.assertNotIn("open", data["records"][keys["remaining"]])
        self.assertNotIn("open", data["records"][keys["chosen"]])

    def test_opaque_operand_needs_its_own_empty_view(self):
        for pos in (0, 1):
            row = load_record("cold")
            agg, = [n for n in row["instructions"] if n and n[0] == "aggregate_init"]
            del agg[3][pos]
            self.assertIsNone(analyze(row, "mutation").post)

    def test_bad_view_position_length_and_type(self):
        for index, change in ((0, 5), (0, 1), (1, True), (2, -1), (3, 1)):
            row = load_record("cold")
            agg, = [n for n in row["instructions"] if n and n[0] == "aggregate_init"]
            agg[3][0][index] = change
            with self.assertRaisesRegex(ValueError, "empty view"):
                analyze(row, "mutation")

    def test_direct_type_and_unknown_field(self):
        for kind in ("result", "opaque", "undef"):
            row = load_record("cold")
            agg, = [n for n in row["instructions"] if n and n[0] == "aggregate_init"]
            if kind == "result":
                agg[2][0] += 1
            else:
                agg[1][1] = -1 if kind == "opaque" else -2
            self.assertIsNone(analyze(row, "mutation").post)

    def test_kernel_requires_exact_positions_lengths_and_types(self):
        for wrong in (("direct", (3, [0, 2]), [0]), ("direct", (2, [0, 0]), []),
                      ("direct", (2, [0, 1]), [1]), ("copy", 9, 15)):
            with tempfile.TemporaryDirectory() as d:
                with self.assertRaisesRegex(ValueError, "call closure lean failed"):
                    call_closure.verify(Path(d), 120, {"Bad": wrong})

    def test_prefix_ends_at_the_last_call(self):
        data, keys = fixture()
        first = data["records"][keys["first"]]["prefix"]
        after = data["records"][keys["noAuthority"]]["prefix"]
        self.assertEqual(len(first["directStores"]), 1)
        self.assertNotIn("directStores", after)
        self.assertIn("record", after["instantiations"].values())

    def test_guard_or_embedded_pointer_is_not_an_access_grant(self):
        data, keys = fixture()
        self.assertEqual(data["records"][keys["wrap"]]["result"], "record")
        for name, why in (("noPointeePermission", "unproved read origin"),
                          ("guardedView", "unproved slice index")):
            row = data["records"][keys[name]]
            self.assertEqual(row["open"][1], why)
            self.assertIn("record", row["prefix"]["instantiations"].values())

    def test_missing_copy_or_call(self):
        for what in ("store", "pc", "source", "use", "target"):
            data, keys = fixture()
            caller = data["records"][keys["remaining"]]
            pc, src, root, ty = caller["directStores"][0]
            if what == "store":
                del caller["directStores"]
            elif what == "pc":
                caller["directStores"] = [(src, src, root, ty)]
            elif what == "source":
                caller["directStores"] = [(pc, pc, root, ty)]
            elif what == "use":
                del caller["instantiations"][src]
            else:
                del data["records"][keys["cold"]]["directReturns"]
            with self.assertRaisesRegex(ValueError, "direct|store source"):
                call_closure.bindings(data)

    def test_incomplete_return_cannot_replay(self):
        data, keys = fixture()
        data["records"][keys["select"]]["directReturns"].pop()
        with self.assertRaisesRegex(ValueError, "incomplete normal return"):
            call_closure.bindings(data)

    def test_caller_binding_and_replay(self):
        data, keys = fixture()
        self.assertEqual((data["directResults"], data["directUses"], data["directCopies"]), (3, 6, 3))
        groups = call_closure.bindings(data)
        with tempfile.TemporaryDirectory() as d:
            replay = call_closure.verify(Path(d), 120, groups)["replay"]
            self.assertEqual(replay, "kernel replay accepted 14")
        row = data["records"][keys["remaining"]]
        pc, src, root, ty = row["directStores"][0]
        row["directStores"] = [(pc, src, root, ty+1)]
        mismatch = call_closure.bindings(data)
        self.assertIn(("copy", ty, ty+1), mismatch.values())
        with tempfile.TemporaryDirectory() as d:
            with self.assertRaisesRegex(ValueError, "call closure lean failed"):
                call_closure.verify(Path(d), 120, mismatch)

    def test_inconsistent_returns(self):
        data, keys = fixture()
        data["records"][keys["select"]]["directReturns"][0]["type"] += 1
        with self.assertRaisesRegex(ValueError, "inconsistent direct"):
            call_closure.bindings(data)


if __name__ == "__main__":
    unittest.main()
