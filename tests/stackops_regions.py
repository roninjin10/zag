"""Check source spans, guard capture and boundary witnesses for stack opcodes."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler.capture import Unsupported
from compiler.stackops_regions import analyze
from reservation_regions import evaluate


def read(raw):
    claims = []
    report = analyze(raw, lambda *vc: claims.append(vc))
    return report, claims


class StackOps(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = (project / "src/instructions/handlers_stack.zig").read_bytes()
        cls.report, cls.claims = read(cls.raw)

    def test_complete_handler_struct(self):
        expected = {"pop", "push0", "pushLimbsHandler", "pushLimbsHandler.pushHandler",
                    "generatePushHandler", "generatePushHandler.pushHandler",
                    "generateDupHandler", "generateDupHandler.dupHandler",
                    "generateSwapHandler", "generateSwapHandler.swapHandler"}
        self.assertEqual(set(self.report["methods"]), expected)
        self.assertEqual({m for m, *_ in self.claims}, expected)
        declarations = self.report["declaration_lines"]
        self.assertEqual(set(declarations), expected)
        lines = self.raw.decode().splitlines()
        for method, line in declarations.items():
            self.assertIn("fn " + method.split(".")[-1] + "(", lines[line-1])
        self.assertLess(declarations["pushLimbsHandler.pushHandler"],
                        declarations["generatePushHandler.pushHandler"])
        for method, line, kind, _, _ in self.claims:
            self.assertGreater(line, declarations[method])
            if kind.startswith(("first limb", "next limb")):
                self.assertIn("cursor[", lines[line-1])
            if kind.startswith("stack "):
                self.assertIn(kind.split()[1], lines[line-1])

    def test_comptime_domains(self):
        for family, maximum in (("Push", 32), ("Dup", 16), ("Swap", 16)):
            name = "generate" + family + "Handler"
            facts, = [fs for m, _, k, fs, _ in self.claims if m == name and k == "parameter bound"]
            admitted = [n for n in range(256) if all(evaluate(f, dict(n=n)) for f in facts)]
            self.assertEqual(admitted, list(range(1, maximum+1)))
            if family == "Push":
                self.assertEqual({g for m, _, k, _, g in self.claims
                                  if m == name and k == "shared handler argument"},
                                 {"limbs >= 1", "limbs <= 4"})

    def test_boundary_witnesses(self):
        # End both the live schedule prefix and the stack sentinel at 2^64.
        # Check every allowed width, including DUP1 and one-limb pushes.
        for method, line, kind, facts, goal in self.claims:
            seen = False
            stride = 8 if method.startswith("pushLimbsHandler") else 16
            maximum = 16 if method.startswith(("generateDup", "generateSwap")) else 32
            for n in range(1, maximum+1):
                limbs = (n + 7) // 8
                for height in (0, 1, n, n + 1, 4094, 4095):
                    for limb in range(1, limbs) if kind.startswith(("next limb", "shift")) else (0,):
                        env = dict(n=n, limbs=limbs, limb=limb, cursor=2**64-stride*(1+limbs),
                                   height=height, cap=4095, sp=4095-height, base=2**64-32*4096)
                        if all(evaluate(f, env) for f in facts):
                            seen = True
                            self.assertTrue(evaluate(goal, env), (method, line, kind, env, goal))
            self.assertTrue(seen, (method, line, kind, facts, goal))

    def test_register_view(self):
        paths = {(m, k): (fs, g) for m, _, k, fs, g in self.claims}
        dup = "generateDupHandler.dupHandler"
        swap = "generateSwapHandler.swapHandler"
        self.assertEqual(paths["pop", "reload slot"][1], "sp + 1 <= cap")
        self.assertEqual(paths["push0", "spill slot"][1], "sp <= cap")
        self.assertIn("n != 1", paths[dup, "duplicate read slot"][0])
        self.assertEqual(paths[dup, "duplicate read slot"][1], "sp + (n - 1) < cap")
        self.assertNotIn("n != 1", paths[dup, "spill slot"][0])
        self.assertEqual(paths[swap, "swap read and write slot"][1], "sp + n < cap")
        self.assertEqual(paths[swap, "outgoing height"][1], "cap - (sp) == height")
        for factory, stride in (("pushLimbsHandler", 8), ("generatePushHandler", 16)):
            method = factory + ".pushHandler"
            facts, goal = paths[method, "next limb address"]
            self.assertIn("limb < limbs", facts)
            self.assertIn("limb >= 1", facts)
            self.assertIn(f"cursor + {stride} * (1 + limb + 1)", goal)
            self.assertEqual((method, "before hook spill slot") in paths, stride == 16)

    def test_operands_follow_source(self):
        for old, new, expression in [
            (b"push_n > 32", b"push_n >= 33", "n < 33"),
            (b"dup_n > 16", b"dup_n >= 17", "n < 17"),
            (b"swap_n > 16", b"swap_n >= 17", "n < 17"),
            (b"64 * limb", b"32 * limb", "32 * limb + 64 <= 256"),
        ]:
            _, changed = read(self.raw.replace(old, new))
            self.assertNotEqual(changed, self.claims)
            self.assertTrue(any(expression in fs or expression == g for *_, fs, g in changed))

    def test_unrecognized_statements_emit_nothing(self):
        for old, new in [(b"Dispatch.pushLimbCount(", b"Dispatch.count("),
                         (b"pushLimbsHandler(limbs);", b"makeHandler(limbs);"),
                         (b"s.swap_n_unsafe(", b"s.exchange("),
                         (b"}.swapHandler;", b"}.otherHandler;"),
                         (b"const TestProgram =", b"const OtherProgram =")]:
            emitted = []
            with self.assertRaises(Unsupported):
                analyze(self.raw.replace(old, new), lambda *vc: emitted.append(vc))
            self.assertEqual(emitted, [])


if __name__ == "__main__":
    project = Path(sys.argv.pop(1))
    unittest.main(verbosity=2)
