"""Check caller obligations against Guillotine's ordinary memory handlers."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler.capture import Unsupported
from compiler.handler_regions import analyze
from reservation_regions import evaluate  # Shared test evaluator for Nat arithmetic.


def read(raw):
    vcs = []
    report = analyze(raw, lambda *args: vcs.append(args))
    return report, vcs


class Handlers(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = (project / "src/instructions/handlers_memory.zig").read_bytes()
        cls.report, cls.vcs = read(cls.raw)

    def test_all_memory_paths(self):
        methods = {"copyEnds", "copySmall", "mload", "mload_grow", "mload_general",
                   "mstore", "mstore_grow", "mstore_general", "mstore8", "mstore8_general",
                   "msize", "mcopy", "mcopy_large", "mcopy_general", "checkMemoryBounds",
                   "checkMemoryLimit"}
        self.assertEqual(set(self.report["methods"]), methods)
        self.assertEqual({m for m, *_ in self.vcs}, methods)
        self.assertEqual(self.report["forwarders"], ["chargeGas"])
        self.assertTrue(any("StackView" in s for s in self.report["external_preconditions"]))

    def test_vector_schedule(self):
        trace = self.report["vector_trace"]
        self.assertEqual(trace["theorem"], "CopyEnds")
        self.assertIn(b"fn copyEnds(", self.raw.splitlines()[trace["line"] - 1])
        # The trace theorem requires a snapshot for each vector before either store.
        lines = self.raw.splitlines(keepends=True)
        i = next(i for i, line in enumerate(lines) if b"const tail_value: Chunk =" in line)
        lines[i], lines[i + 1] = lines[i + 1], lines[i]
        with self.assertRaises((ValueError, Unsupported)):
            read(b"".join(lines))

    def test_copy_size_classes_and_overlap(self):
        for count in range(65):
            # The source and destination overlap for every count > 1.
            env = dict(count=count, src=4096, dest=4097)
            seen = []
            for method, _, kind, facts, goal in self.vcs:
                if method != "copySmall" or not all(evaluate(f, env) for f in facts):
                    continue
                self.assertTrue(evaluate(goal, env))
                if kind == "copyEnds lower":
                    seen.append(int(goal.split()[0]))
            if count < 2:
                self.assertEqual(seen, [])
                continue
            self.assertEqual(len(seen), 1)
            width, = seen
            env.update(width=width, tail=count-width)
            for method, _, kind, facts, goal in self.vcs:
                if method == "copyEnds":
                    self.assertTrue(all(evaluate(f, env) for f in facts), kind)
                    self.assertTrue(evaluate(goal, env), kind)
        loads = [n for m, n, k, *_ in self.vcs if m == "copyEnds" and k.startswith("read")]
        stores = [n for m, n, k, *_ in self.vcs if m == "copyEnds" and k.startswith("write")]
        self.assertLess(max(loads), min(stores))

    def test_reachable_examples_for_each_handler_obligation(self):
        # Include a full u12 stack and a sentinel ending at the address limit.
        # Exercise zero and nonzero checkpoints on overlapping ranges.
        for method, line, kind, facts, goal in self.vcs:
            if method in ("copySmall", "copyEnds"):
                continue
            if kind.startswith("vector "):
                continue  # All active lengths and all four windows are exercised below.
            seen = False
            for checkpoint in (0, 32):
                for height in (0, 1, 2, 3, 4095):
                    env = dict(height=height, cap=4095, sp=4095-height, base=2**64-32*4096,
                               checkpoint=checkpoint, total=128, mem_len=128-checkpoint,
                               capacity=128, memory=2**64-1-128, limit=2**32-1,
                               offset=64, count=64, size=32, value=2**32-1, dest=32, src=31)
                    if all(evaluate(f, env) for f in facts):
                        seen = True
                        self.assertTrue(evaluate(goal, env), (method, line, kind))
            self.assertTrue(seen, (method, line, facts, goal))

    def test_each_concrete_vector_call(self):
        site, = [c for c in self.report["caller_contracts"] if c["callee"] == "copySmall"]
        self.assertEqual(site["caller"], "mcopy")
        vectors = [(k, fs, g) for m, n, k, fs, g in self.vcs
                   if m == "mcopy" and k.startswith("vector ") and n == site["line"]]
        self.assertEqual(len(vectors), 5 * (5 + 4 * 2))
        self.assertTrue(all(k in site["checks"] for k, _, _ in vectors))
        for count in range(1, 65):
            # The higher window ends exactly at the end of the backing.
            env = dict(count=count, src=95-count, dest=96-count, checkpoint=32, total=128,
                       capacity=128, memory=2**64-1-128, limit=128, mem_len=96)
            active = set()
            for kind, facts, goal in vectors:
                if all(evaluate(f, env) for f in facts):
                    active.add(int(kind.split()[1]))
                    self.assertTrue(evaluate(goal, env), (count, kind))
            self.assertEqual(active, set() if count == 1 else {min(32, 1 << (count.bit_length() - 1))})

    def test_stack_materialization(self):
        goals = {(m, k, g) for m, _, k, _, g in self.vcs}
        for m in ("mcopy", "mcopy_large"):
            self.assertIn((m, "read below sentinel", "sp + 2 < cap"), goals)
            self.assertIn((m, "reload through sentinel", "sp + 3 <= cap"), goals)
        self.assertIn(("msize", "spill through sentinel", "sp + 0 <= cap"), goals)
        self.assertIn(("mstore_general", "stack pop_unsafe", "(sp + 1) < cap"), goals)
        self.assertIn(("mcopy_general", "stack pop_unsafe", "(sp + 2) < cap"), goals)

    def test_guard_dominance(self):
        lines = self.raw.decode().splitlines()
        for method, n, kind, facts, _ in self.vcs:
            if method == "mcopy_general" and kind.startswith("end before"):
                self.assertIn("count <= limit", facts)
                self.assertNotIn("src + count <= limit", facts)
            if method == "mcopy_general" and kind.startswith(("read after", "write after")):
                self.assertIn("@memmove", lines[n-1])
                for operand in ("src", "dest"):
                    self.assertIn(f"checkpoint + {operand} + count <= total", facts)
            if kind == "room subtraction":
                self.assertIn("count <= mem_len", facts)
                self.assertNotIn("src <= mem_len - count", facts)
            if kind == "fast growth extent":
                self.assertIn("checkpoint == 0", facts)
            if kind == "rechecked growth extent":
                self.assertIn("offset + 32 <= total - checkpoint", facts)
                self.assertNotIn("checkpoint == 0", facts)

    def test_operand_capture(self):
        for old, new, expected in [
            (b"count >= 32", b"count > 31", "count > 31"),
            (b"size_word > small_copy_max", b"size_word >= small_copy_max", "count < 64"),
            (b"return end[0] <= MEMORY_LIMIT;", b"return end[0] < MEMORY_LIMIT;", "offset + size < limit"),
            (b"s.sp[2]", b"s.sp[1]", "sp + 1 < cap"),
        ]:
            with self.subTest(change=new):
                _, vcs = read(self.raw.replace(old, new))
                self.assertNotEqual(vcs, self.vcs)
                self.assertTrue(any(expected in fs or expected == g for *_, fs, g in vcs))

    def test_reject_unmodeled_calls_and_changed_continuations(self):
        for new_raw in (
            self.raw.replace(b"N.before(", b"N.instrument("),
            self.raw.replace(b"src[tail..]", b"src[tail+0..]"),
            self.raw.replace(b"@memmove(", b"copyRanges("),
            self.raw.replace(b"self.stack.pop_unsafe()", b"self.stack.pop()"),
            self.raw.replace(b"return FrameType.memoryHalt(err);", b"return err;"),
            self.raw.replace(b"return N.next(self, .MSIZE", b"return N.forward(self, .MSIZE"),
        ):
            emitted = []
            with self.assertRaises(Unsupported):
                analyze(new_raw, lambda *vc: emitted.append(vc))
            self.assertEqual(emitted, [])


if __name__ == "__main__":
    project = Path(sys.argv.pop(1))
    unittest.main(verbosity=2)
