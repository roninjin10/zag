"""Caller-side checks on both interpreter paths and the local overlap test."""
from collections import Counter
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler import baseline_regions, copy_entry, regions as r, tier0_regions as tier
from compiler.capture import Unsupported
from reservation_regions import evaluate


class Tier0(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw, cls.handlers, cls.opcodes, cls.info, cls.baseline = (
            (project / path).read_bytes() for path in
            (tier.PATH, r.HANDLER, r.operand_regions.OPCODE, r.operand_regions.INFO, r.BASELINE))
        cls.report, cls.vcs = cls.read()

    @classmethod
    def read(cls, raw=None, info=None, handlers=None):
        vcs = []
        profile = tier.analyze(raw or cls.raw, lambda *args:vcs.append(args),
                               handlers or cls.handlers, cls.opcodes, info or cls.info)
        return profile, vcs

    def test_live_edges(self):
        self.assertEqual(Counter(c["callee"] for c in self.report["caller_contracts"]),
                         {"underflows":1, "opMcopySlow":1, "copySmall":1, "Baseline.mcopyInline":1, "next":3})
        for edge in self.report["caller_contracts"]:
            self.assertTrue(edge["same_line"])
            kinds = {k for m, line, k, *_ in self.vcs if (m, line) == (edge["caller"], edge["line"])}
            self.assertTrue(set(edge["checks"]) <= kinds)

    def test_boundary_including_sentinel(self):
        # Exactly three operands at the final code byte, sentinel ends at
        # the address-space limit, overlapping ranges at the last byte.
        for m, line, k, facts, goal in self.vcs:
            count = int(k.split()[1]) if k.startswith("vector ") else 64
            env = dict(base=2**64-32*4096, cap=4095, sp=4092, code_len=42, pc=41,
                       code=2**64-1-43, op=94, need=3, byte=255, memory=2**64-1-128,
                       checkpoint=32, total=128, mem_len=96, capacity=128,
                       limit=128, count=count, dest=96-count, src=95-count)
            if "pc + 1 < code_len" in facts:
                env["pc"] -= 1  # A nonterminal JUMPDEST requires one more code byte.
            self.assertTrue(all(evaluate(f, env) for f in facts), (m, line, k, facts))
            self.assertTrue(evaluate(goal, env), (m, line, k, goal))

    def test_metadata_flows_into_guard(self):
        old = b"info[0x5e] = .{ .gas_cost = GasConstants.GasFastestStep, .stack_inputs = 3"
        self.assertIn(old, self.info)
        for n in (0, 2):
            _, vcs = self.read(info=self.info.replace(old, old[:-1] + str(n).encode()))
            facts, goal = next((fs, g) for _, _, k, fs, g in vcs if k == "accepted MCOPY operands")
            env = dict(base=0, sp=5, cap=7)
            self.assertTrue(all(evaluate(f, env) for f in facts))
            self.assertFalse(evaluate(goal, env))
        with self.assertRaises(Unsupported):
            baseline_regions.analyze(self.baseline.replace(b".need = @intCast(need)", b".need = 2"), lambda *a:None)

    def test_guard_is_not_a_premise_before_the_addition(self):
        for _, _, k, facts, _ in self.vcs:
            if "before length test" in k:
                self.assertFalse(any("+ count" in f for f in facts))
            if k == "vector 8 dest tail extent":
                self.assertIn("dest + count <= mem_len", facts)
                self.assertIn("count < 16", facts)
                self.assertIn("count >= 8", facts)
        _, changed = self.read(handlers=self.handlers.replace(b"count >= 8", b"count > 7"))
        self.assertTrue(any(k == "vector 8 dest tail extent" and "count > 7" in fs
                            for _, _, k, fs, _ in changed))

    def test_offset_casts_precede_self_copy_skip(self):
        seen = []
        env = dict(count=64, src=32, dest=32, checkpoint=32, total=128,
                   capacity=128, memory=0, limit=128, mem_len=96)
        for _, line, k, fs, g in self.vcs:
            if k in ("src cast", "dest cast"):
                self.assertIn(b"@intCast", self.raw.splitlines()[line-1])
                self.assertTrue(all(evaluate(f, env) for f in fs))
                self.assertTrue(evaluate(g, env))
                seen.append(k)
            if k == "small count":
                self.assertIn("dest != src", fs)
        self.assertEqual(seen, ["dest cast", "src cast"])

    def test_complete_continuations(self):
        for old, new in [(b"op_table = Baseline.op_table", b"op_table = other"),
                         (b"handlers_memory.copySmall(data + d", b"handlers_memory.copySmall(data + s_off"),
                         (b"underflows(0x5E", b"underflows(0x5D"),
                         (b"outlined(&opMcopySlow)", b"outlined(&other)")]:
            self.assertIn(old, self.raw)
            with self.assertRaises(Unsupported):
                self.read(raw=self.raw.replace(old, new))

    def test_three_paths_to_first_block_byte(self):
        pad = (project / r.pad_regions.PATH).read_bytes()
        def read(raw):
            vcs = []
            report = r.tier0_entry.analyze(raw, lambda *args:vcs.append(args), pad)
            self.assertEqual(len(report["caller_contracts"]), 7)
            return [(k, fs, g) for _, _, k, fs, g in vcs if k.startswith("first opcode ")]
        cases = read(self.baseline)
        self.assertEqual(len(cases), 5)
        self.assertEqual({k for k, fs, g in cases if "pc < code_len" in fs},
                         {"first opcode " + x for x in ("pending exit", "fresh or resumed", "last ready block")})
        env = dict(cap=1024, sp=1024, base=0, code_len=8, pc=8, code=1000)
        self.assertFalse(any(all(evaluate(f, env) for f in fs) and not evaluate(g, env) for _, fs, g in cases))
        changed = read(self.baseline.replace(b"if (pc >= code_len)", b"if (pc > code_len)"))
        self.assertEqual(sum(all(evaluate(f, env) for f in fs) and not evaluate(g, env) for _, fs, g in changed), 3)
        with self.assertRaises(Unsupported):
            read(self.baseline.replace(b"TcoBlock.runBlock(&block_ctx, pc)", b"TcoBlock.runBlock(&block_ctx, start_pc)"))

    def test_both_array_callers(self):
        vcs = []
        report = copy_entry.analyze(self.handlers, lambda *a:vcs.append(a))
        self.assertEqual(len(report["caller_contracts"]), 2)
        self.assertEqual(report["external_preconditions"], [])
        env = dict(index=255, count=64, src=96, dest=96)
        for *_, facts, goal in vcs:
            self.assertTrue(all(evaluate(f, env) for f in facts))
            self.assertTrue(evaluate(goal, env))
        changed = []
        copy_entry.analyze(self.handlers.replace(b"var seed: [256]", b"var seed: [164]"), lambda *a:changed.append(a))
        self.assertTrue(any(k == "initialized source" and not fs and not evaluate(g, {})
                            for m, n, k, fs, g in changed))
        with self.assertRaises(Unsupported):
            copy_entry.analyze(self.handlers.replace(b"var actual = seed;", b"var actual = undefined;"), lambda *a:None)


if __name__ == "__main__":
    project = Path(sys.argv.pop(1))
    unittest.main(verbosity=2)
