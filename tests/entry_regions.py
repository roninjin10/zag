"""Source and proof-path checks against an unchanged Guillotine checkout."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler.capture import Unsupported
from compiler.entry_regions import FRAME_FILE, HANDLERS, METADATA, analyze
from compiler.regions import Obligation
from compiler.stack_regions import OPS
from reservation_regions import evaluate


def read(files, claims):
    return analyze(files[METADATA], lambda *row: claims.append(row),
                   files[HANDLERS], files[FRAME_FILE], files[OPS])


class EntryRegions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = {path: (project / path).read_bytes()
                     for path in (METADATA, HANDLERS, FRAME_FILE, OPS)}
        cls.claims = []
        cls.report = read(cls.files, cls.claims)

    def change(self, path, old, new):
        self.assertIn(old, self.files[path])
        return {**self.files, path: self.files[path].replace(old, new, 1)}

    def test_locations_and_contracts(self):
        self.assertEqual(set(self.report["methods"]), {row[0] for row in self.claims})
        self.assertEqual(self.report["partial_methods"], ["Handlers.takeStaticJump"])
        for method, line in self.report["declaration_lines"].items():
            lines = self.files[self.report["sources"][method]].decode().splitlines()
            self.assertIn("fn " + method.split(".")[-1] + "(", lines[line - 1])
        for edge in self.report["caller_contracts"]:
            method = edge["caller"]
            lines = self.files[self.report["sources"][method]].decode().splitlines()
            self.assertIn(edge["callee"], lines[edge["line"] - 1])
            self.assertTrue(edge["checks"])
            self.assertLessEqual(set(edge["checks"]), {k for m, _, k, _, _ in self.claims if m == method})
        for _, _, _, facts, goal in self.claims:
            Obligation.make(facts, goal)

    def test_acceptance_comes_from_actual_guard_code(self):
        for method in ("Handlers.checkBlock", "Handlers.enterBlock", "Handlers.takeStaticJump",
                       "Handlers.fallThroughStaticJump", "Frame.interpret"):
            first = method == "Frame.interpret"
            paths = [f for m, _, k, f, _ in self.claims if m == method and k == "peak growth"]
            self.assertEqual(len(paths), 2 if first else 4)
            self.assertTrue(any("size < minimum" in f for f in paths))
            self.assertTrue(any("delta == size + 4294967296 - minimum" in f for f in paths))
            if not first:
                self.assertTrue(any("span == 0" in f for f in paths))
                self.assertTrue(any("span == cap - needed + 1" in f for f in paths))
            for f in paths:
                self.assertIn("size == cap - sp", f)
                self.assertIn("delta <= cap - needed" if first else "delta < span", f)
                self.assertNotIn("growth <= sp", f)
                self.assertNotIn("size + growth <= cap", f)
                self.assertNotIn("sp + minimum <= cap", f)

    def test_boundary_witnesses(self):
        for method in ("Handlers.enterBlock", "Frame.interpret"):
            paths = [(f, g) for m, _, k, f, g in self.claims if m == method and k == "peak growth"]
            # At cap=4 and minimum=2, growth=2 there is exactly one legal height.
            for size in range(5):
                env = dict(base=0, cap=4, minimum=2, growth=2, needed=4, span=1,
                           size=size, sp=4-size, delta=(size-2) % 2**32)
                accepted = [g for f, g in paths if all(evaluate(t, env) for t in f)]
                self.assertEqual(len(accepted), int(size == 2))
                self.assertTrue(all(evaluate(g, env) for g in accepted))

    def test_changes_reach_the_dispatch_obligations(self):
        for old, new, method in (
            (b"min_stack) < @as(u32, span)", b"min_stack) <= @as(u32, span)", "Handlers.enterBlock"),
            (b"stack_capacity - needed + 1", b"stack_capacity - needed + 2", "Handlers.enterBlock"),
            (b"size -% min_u <=", b"size -% min_u >=", "Frame.interpret"),
        ):
            changed = []
            read(self.change(OPS, old, new), changed)
            env = dict(base=0, cap=4, minimum=0, growth=1, needed=1, span=5 if old.endswith(b"+ 1") else 4,
                       size=4, sp=0, delta=4)
            self.assertTrue(any(all(evaluate(t, env) for t in f) and not evaluate(g, env)
                                for m, _, k, f, g in changed if m == method and k == "peak growth"))

    def test_clamps_and_cursor_offsets_are_obligations(self):
        for path, old, new, goal in (
            (METADATA, b"@intCast(min_stack) else 0", b"@intCast(min_stack) else 1",
             "1 == biased_minimum - 32768"),
            (FRAME_FILE, b"start_index = 1;", b"start_index = 2;", "2 == 1"),
            (HANDLERS, b"cursor[1].jump_dest", b"cursor[0].jump_dest", "0 == 1"),
        ):
            changed = []
            read(self.change(path, old, new), changed)
            self.assertIn(goal, [c[-1] for c in changed])
            self.assertNotIn(goal, [c[-1] for c in self.claims])

    def test_unmodeled_calls_and_exits_fail_before_emission(self):
        for path, old, new in (
            (METADATA, b"min_u, max_u, stack_capacity", b"min_u, min_u, stack_capacity"),
            (METADATA, b".min_stack = min_u,", b".min_stack = max_u,"),
            (HANDLERS, b"@intCast(s.size(self))", b"@intCast(self.stack.size())"),
            (HANDLERS, b"blockStackGuardSpan(size, meta.min_stack, meta.entry_span)", b".ok"),
            (HANDLERS, b"return .{ .halt = .{ .gas = gas, .code = .stack_underflow } };",
             b"return .{ .ok = gas };"),
            (HANDLERS, b".ok => |gas| return N.next", b".ok => |gas| return N.jump"),
            (HANDLERS, b".ok => |gas| gas,", b".ok => |gas| gas + 1,"),
            (FRAME_FILE, b"current_stack_size: u32 = @intCast(self.stack.size())", b"current_stack_size: u32 = 0"),
            (FRAME_FILE, b"if (dispatch_schedule.has_first_block)", b"if (false)"),
            (FRAME_FILE, b"return Error.StackOverflow;", b"{}"),
            (FRAME_FILE, b"self.dispatch = Dispatch{\n", b"self.stack.pop_unsafe(); self.dispatch = Dispatch{\n"),
            (OPS, b"blockStackGuardSpanCode(size, min_stack, span)", b"0"),
        ):
            with self.subTest(change=old):
                pending = []
                with self.assertRaises(Unsupported):
                    read(self.change(path, old, new), pending)
                self.assertFalse(pending)


if __name__ == "__main__":
    project = Path(sys.argv.pop(1))
    unittest.main(verbosity=2)
