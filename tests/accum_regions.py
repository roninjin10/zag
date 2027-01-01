"""Production source binding and concrete witnesses for block prefix induction."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler.accum_regions import BYTECODE, OPS, analyze
from compiler.capture import Unsupported
from compiler.regions import Obligation
from reservation_regions import evaluate


def read(files, claims):
    return analyze(files[OPS], lambda *vc: claims.append(vc), files[BYTECODE])


B = 2**31
MAX_COUNT = (B - 1) // 255


class AccumRegions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = {path: (project / path).read_bytes() for path in (OPS, BYTECODE)}
        cls.claims = []
        cls.report = read(cls.files, cls.claims)

    def test_sites(self):
        self.assertEqual(len(self.report["methods"]), 13)
        self.assertEqual(set(self.report["methods"]), {m for m, *_ in self.claims})
        for method, line in self.report["declaration_lines"].items():
            source = self.files[self.report["sources"][method]].decode().splitlines()
            self.assertIn("fn " + method.split(".")[-1] + "(", source[line-1])
        for method, line, _, facts, goal in self.claims:
            self.assertGreater(line, self.report["declaration_lines"][method])
            self.assertNotIn(goal, facts)
            Obligation.make(facts, goal)
        self.assertEqual(len(self.report["caller_contracts"]), 4)
        for edge in self.report["caller_contracts"]:
            source = self.files[self.report["sources"][edge["caller"]]].decode().splitlines()
            self.assertIn(edge["callee"].split(".")[-1] + "(", source[edge["line"]-1])
            checks = {k for m, line, k, *_ in self.claims if m == edge["caller"] and line == edge["line"]}
            self.assertTrue(edge["checks"])
            self.assertLessEqual(set(edge["checks"]), checks)

    def test_prefix_witnesses(self):
        # Compute the trace from abstract takes/gives, independently of the
        # signed updating rules. Choose the sole valid entry height and cap.
        block = [("Regular", 2, 1), ("Dup", 3, 4), ("Swap", 17, 17),
                 ("Regular", 3, 0), ("Push", 0, 1), ("Regular", 0, 3),
                 ("Dup", 1, 2), ("Swap", 2, 2), ("Push", 0, 1), ("Regular", 255, 255)]
        taken = given = demand = growth = 0
        states = []
        for count, (op, inputs, outputs) in enumerate(block):
            state = dict(count=count, taken=taken, given=given, low=B-demand, high=B+growth,
                         effect=B+given-taken, inputs=inputs, outputs=outputs, n=outputs-1,
                         gas=0, cost=1, total=1, pc=count, length=len(block), width=1)
            taken += inputs
            demand = max(demand, taken-given)
            given += outputs
            growth = max(growth, given-taken)
            state.update(floor=B-demand, peak=B+growth, updated=B+given-taken)
            states.append((op, state))

        seen = set()
        for op, env in states:
            height = demand + env["effect"] - B
            env.update(entry=demand, cap=demand+growth, height=height, sp=demand+growth-height,
                       next=demand+env["updated"]-B)
            self.assertGreaterEqual(height, env["inputs"])
            self.assertLessEqual(env["next"], env["cap"])
            for i, (method, _, kind, facts, goal) in enumerate(self.claims):
                if not (method == "BlockAccumulator.step" + op or method == "Iterator.blockInfoIn"
                        or method == "Iterator.accumulate" and kind.startswith(op.lower() + " ")):
                    continue
                env["bound"] = B-env["floor"] if kind == "least demand" else env["peak"]-B
                if all(evaluate(f, env) for f in facts):
                    self.assertTrue(evaluate(goal, env), (method, kind, goal, env))
                    seen.add(i)
        # Require witnesses on both sides of each actual extrema update.
        missing = [(m, k, f) for i, (m, _, k, f, _) in enumerate(self.claims) if i not in seen
                   and (m.startswith("BlockAccumulator.step") or m in ("Iterator.accumulate", "Iterator.blockInfoIn"))
                   and not (k.startswith(("Dup ", "Swap ", "saturating gas")))]
        self.assertFalse(missing)

    def test_all_depths(self):
        for op, first in (("Dup", 128), ("Swap", 144)):
            rules = [(f, g) for m, _, k, f, g in self.claims
                     if m == "Iterator.accumulate" and k.startswith(op + " ")]
            self.assertEqual(len(rules), 2)
            for opcode in range(256):
                for facts, goal in rules:
                    env = dict(opcode=opcode)
                    taken = all(evaluate(f, env) for f in facts)
                    self.assertEqual(taken, first <= opcode <= first + 15)
                    if taken:
                        self.assertTrue(evaluate(goal, env))

    def test_signed_and_scan_boundaries(self):
        for sign in (-1, 1):
            count = MAX_COUNT-1
            taken, given = (255*count, 0) if sign < 0 else (0, 255*count)
            env = dict(count=count, pc=count, length=MAX_COUNT, width=33, gas=0, cost=0,
                       effect=B+given-taken, low=B-taken, high=B+given, taken=taken, given=given,
                       inputs=255 if sign < 0 else 0, outputs=255 if sign > 0 else 0,
                       bound=255*MAX_COUNT, entry=B-1, cap=2*B, growth=given)
            env.update(floor=B-taken-env["inputs"], peak=B+given+env["outputs"], total=0)
            for m, _, k, facts, goal in self.claims:
                if m in ("BlockAccumulator.stepRegular", "Iterator.blockInfoIn", "Iterator.blockInfoOf"):
                    if all(evaluate(f, env) for f in facts):
                        self.assertTrue(evaluate(goal, env), (m, k, env))
            budget, = [facts for _, _, k, facts, _ in self.claims if k == "next step budget"]
            self.assertTrue(all(evaluate(f, env) for f in budget))
            env["length"] += 1
            self.assertFalse(all(evaluate(f, env) for f in budget))

    def test_saturations(self):
        for m, _, k, facts, goal in self.claims:
            if ".required" in m:
                limit = 32767 if m.endswith("I16") else 65535
                cases = [dict(low=B-n, high=B+n, entry=h, cap=limit-1)
                         for n in (0, 1, limit-1, limit, limit+1, B-1) for h in (0, limit-1)]
            elif "gas" in k:
                cases = [dict(gas=g, cost=c, total=min(2**64-1, g+c))
                         for g in (0, 2**32-1, 2**32, 2**64-1) for c in (0, 1, 2**64-1)]
            else:
                continue
            hits = [env for env in cases if all(evaluate(f, env) for f in facts)]
            self.assertTrue(hits, (m, k, facts))
            for env in hits:
                self.assertTrue(evaluate(goal, env), (m, k, env, goal))

    def change(self, path, before, after):
        self.assertIn(before, self.files[path])
        return {**self.files, path: self.files[path].replace(before, after, 1)}

    def test_updates_change_the_implications(self):
        # An insufficient or an excessive bound must change a checked goal.
        state = dict(low=B, effect=B, high=B, given=0, taken=0, count=0, n=1, bound=2, inputs=1, outputs=0)
        for path, old, new, kind, env in (
            (OPS, b"stack_effect < self.min_stack", b"stack_effect > self.min_stack",
             "minimum covers operands", dict(state, floor=B)),
            (OPS, b"stack_effect += 1", b"stack_effect += 2", "opcode effect", state),
            (OPS, b"@as(i32, n) - 1", b"@as(i32, n) - 0", "minimum covers operands", dict(state, floor=B-1)),
            (OPS, b"@as(i32, n) - 1", b"@as(i32, n) - 2", "least demand", dict(state, floor=B-3)),
            (OPS, b"min_stack >= 0) return 0", b"min_stack >= 0) return 1", "empty requirement", state),
            (BYTECODE, b"opcode - 0x90 + 1, cost", b"opcode - 0x90 + 2, cost", "Swap depth limit", dict(opcode=159)),
        ):
            with self.subTest(change=new):
                changed = []
                read(self.change(path, old, new), changed)
                self.assertTrue(any(k == kind and all(evaluate(f, env) for f in fs) and not evaluate(goal, env)
                                    for _, _, k, fs, goal in changed))

    def test_unrecognized_source_emits_nothing(self):
        for path, old, new in (
            (OPS, b"stack_effect: i32 = 0", b"stack_effect: i32 = 1"),
            (OPS, b"self.gas +|= gas", b"self.gas += gas"),
            (OPS, b"self.stack_effect -=", b"self.stack_effect -%="),
            (OPS, b"@min(needed,", b"@max(needed,"),
            (OPS, b"maxInt(i16)", b"maxInt(u16)"),
            (BYTECODE, b"accumulate(&acc, opcode);", b"accumulate(&acc, 0);"),
            (BYTECODE, b"acc.stepDup(", b"acc.stepSwap("),
            (BYTECODE, b"opcode_info[opcode].stack_inputs", b"opcode_info[opcode].stack_outputs"),
            (BYTECODE, b".min_stack = acc.requiredMinStackI16()", b".min_stack = 0"),
        ):
            with self.subTest(change=old):
                pending = []
                with self.assertRaises(Unsupported):
                    read(self.change(path, old, new), pending)
                self.assertFalse(pending)


if __name__ == "__main__":
    project = Path(sys.argv.pop(1))
    unittest.main(verbosity=2)
