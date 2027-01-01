"""Check the dispatch schedule proof on production Zig and in-memory edits."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler.accum_regions import BIAS, OPS, ROOM
from compiler.capture import Unsupported
from compiler.regions import Obligation, inventory
from compiler.schedule_regions import DISPATCH, MAX_LENGTH, analyze
from reservation_regions import evaluate


def read(raw, ops, claims):
    return analyze(raw, lambda *row: claims.append(row), ops)


class ScheduleRegions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = (project / DISPATCH).read_bytes()
        cls.ops = (project / OPS).read_bytes()
        cls.claims = []
        cls.report = read(cls.raw, cls.ops, cls.claims)

    def changed(self, old, new, ops=False):
        raw = self.ops if ops else self.raw
        self.assertIn(old, raw)
        edited = raw.replace(old, new, 1)
        claims = []
        read(self.raw if ops else edited, edited if ops else self.ops, claims)
        return claims

    def paths(self, name, kind, claims=None):
        rows = self.claims if claims is None else claims
        result = [(f, g) for m, _, k, f, g in rows if m == name and k == kind]
        self.assertTrue(result, (name, kind))
        return result

    def test_source_and_contract_bindings(self):
        report = self.report
        lines = self.raw.decode().splitlines()
        self.assertEqual(len(report["methods"]), 12)
        self.assertEqual(set(report["methods"]), {m for m, *_ in self.claims})
        self.assertEqual(set(report["sources"].values()), {DISPATCH})
        entries = inventory({DISPATCH: self.raw}, {"schedule": report}, [])[DISPATCH]
        self.assertEqual({d["name"] for d in entries if d["mode"] == "partial"}, set(report["partial_methods"]))
        for name, line in report["declaration_lines"].items():
            self.assertIn("fn " + name.split(".")[-1] + "(", lines[line - 1])
        for method, line, _, facts, goal in self.claims:
            self.assertGreater(line, report["declaration_lines"][method])
            Obligation.make(facts, goal)
        self.assertGreaterEqual(len(report["caller_contracts"]), 30)
        for edge in report["caller_contracts"]:
            method, at = edge["caller"], edge["line"]
            self.assertIn(edge["callee"].split(".")[-1] + "(", lines[at - 1])
            self.assertTrue(edge["same_line"])
            self.assertTrue(edge["checks"])
            self.assertLessEqual(set(edge["checks"]),
                                 {k for m, line, k, *_ in self.claims if m == method and line == at})

    def test_unguarded_entries_include_saturation(self):
        # Compare against the mathematical clamp, including impossible blocks.
        for method in ("Preprocessor.init", "Preprocessor.initFromCode"):
            for kind in ("unguarded minimum", "unguarded growth"):
                (facts, goal), = self.paths(method, kind)
                for amount in (0, 1, 32767, 32768, BIAS - 1):
                    need, grow = (amount, 0) if kind.endswith("minimum") else (0, amount)
                    env = dict(gas=0, low=BIAS-need, high=BIAS+grow, minimum=min(32767, need),
                               growth=min(32767, grow), entry=2, cap=4)
                    allowed = all(evaluate(f, env) for f in facts)
                    self.assertEqual(allowed, amount == 0)
                    if allowed:
                        self.assertTrue(evaluate(goal, env))
                # The normalized goal still needs the original getter and its
                # comparison. Otherwise the saturated arm could lose its guard.
                vc = Obligation.make(facts, goal)
                self.assertTrue(any(f[0] == "eq" for f in vc.assumptions))

    def test_accumulator_call_budget(self):
        for method in ("Preprocessor.initFromCode", "Preprocessor.emitBlock", "BlockBuilder.step"):
            for facts, goal in self.paths(method, "accumulator step budget"):
                self.assertEqual(goal, ROOM)
                self.assertNotIn(goal, facts)
                for length in (1, MAX_LENGTH, MAX_LENGTH + 1):
                    env = dict(length=length, pc=length-1, count=length-1, end=length)
                    self.assertEqual(all(evaluate(f, env) for f in facts), length <= MAX_LENGTH)
                    self.assertEqual(evaluate(goal, env), length <= MAX_LENGTH)

    def test_header_retention_without_assertions(self):
        (facts, goal), = self.paths("BlockBuilder.close", "metadata write")
        self.assertNotIn("header < items", facts)
        for growth in (0, 1, 4096):
            env = dict(header=1, opened=2, items=2+growth)
            self.assertTrue(all(evaluate(f, env) for f in [*facts, goal]))
        for kind in ("header last slot", "header in list", "header after first slot"):
            for facts, goal in self.paths("Preprocessor.initFromCode", kind):
                for before in (0, 3, 55):
                    for count in (1, 2):
                        env = dict(before=before, items=before+count)
                        if all(evaluate(f, env) for f in facts):
                            self.assertTrue(evaluate(goal, env))

    def test_empty_schedule_and_last_destination(self):
        for kind in ("first handler index", "first handler before invalid"):
            for prefix, (facts, goal) in enumerate(self.paths("Preprocessor.finishSchedule", kind)):
                env = dict(items=prefix+4, body=prefix)
                self.assertTrue(all(evaluate(t, env) for t in [*facts, goal]))
        for kind in ("resolved cursor", "copy from destination", "copy to patch", "cursor follows copied record"):
            (facts, goal), = self.paths("Preprocessor.resolveStaticJumps", kind)
            # handler / static / copy / JUMPDEST / metadata / implicit STOP
            env = dict(dest=3, patch=1, body=5, items=9)
            self.assertTrue(all(evaluate(t, env) for t in [*facts, goal]))

    def test_mutations_have_counterexamples(self):
        for old, new, name, kind, env in (
            (b"first.max_stack > 0", b"first.max_stack > 1", "initFromCode", "unguarded growth",
             dict(gas=0, minimum=0, growth=1, high=BIAS+1, entry=4, cap=4)),
            (b"first_block_info.min_stack > 0", b"first_block_info.min_stack > 1", "init", "unguarded minimum",
             dict(gas=0, minimum=1, growth=0, low=BIAS-1, entry=0, cap=4)),
            (b"blockInfoIn(code, 0, 0)", b"blockInfoIn(code, 1, 0)", "initFromCode",
             "scan starts in code or at end", dict(length=0, maxpc=255)),
            (b"while (part < pc)", b"while (part <= pc)", "initFromCode", "fusion instruction index",
             dict(pc=4, end=4, length=4, count=2)),
            (b"block.begin(schedule_items.items.len - 1)", b"block.begin(schedule_items.items.len - 2)",
             "initFromCode", "header last slot", dict(items=3, before=2)),
            (b"const header = items.items.len + 1;", b"const header = items.items.len + 2;",
             "emitBlock", "metadata write", dict(items=2, before=0, appended=0)),
            (b"schedule[jumpdest_index + 1]", b"schedule[jumpdest_index + 2]", "resolveStaticJumps",
             "copy from destination", dict(dest=3, patch=1, body=5, items=9)),
            (b"jumpdest_items = 2", b"jumpdest_items = 1", "resolveStaticJumps",
             "cursor follows copied record", dict(dest=3, patch=1, body=5, items=9)),
            (b"pc_headroom: u32 = 33", b"pc_headroom: u32 = 32", "initFromCode",
             "accepted PC headroom", dict(length=223, maxpc=255)),
        ):
            with self.subTest(change=new):
                changed = self.changed(old, new, ops=old.startswith(b"pc_headroom"))
                paths = self.paths("Preprocessor." + name, kind, changed)
                self.assertTrue(any(all(evaluate(t, env) for t in f) and not evaluate(g, env) for f, g in paths))

    def test_unknown_transport_rejected_before_emission(self):
        for old, new in (
            (b"first_block_gas = first_block_info", b"first_block_gas = .{}"),
            (b".max_stack = first.max_stack", b".max_stack = first.min_stack"),
            (b"block_info.min_stack, block_info.max_stack", b"block_info.min_stack, 0"),
            (b"block.step(schedule_items.items, code[part])", b"block.step(schedule_items.items, opcode)"),
            (b"self.* = .{ .open = true, .header = header }", b"self.open = true"),
            (b"Iterator.blockInfoOf(self.acc)", b"Iterator.blockInfoOf(.{})"),
            (b"items[header] = .{ .jump_dest", b"items[0] = .{ .jump_dest"),
            (b".has_first_block = has_first_block", b".has_first_block = false"),
            (b".schedule_index = meta_index", b".schedule_index = meta_index + 1"),
            (b"schedule[jumpdest_index + 1].jump_dest", b"zero_block"),
        ):
            with self.subTest(change=new):
                pending = []
                self.assertIn(old, self.raw)
                with self.assertRaises(Unsupported):
                    read(self.raw.replace(old, new, 1), self.ops, pending)
                self.assertFalse(pending)


if __name__ == "__main__":
    project = Path(sys.argv.pop(1))
    unittest.main(verbosity=2)
