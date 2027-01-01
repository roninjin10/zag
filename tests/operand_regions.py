"""Exercise the opcode table, installed handlers and accepted-step implications together."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler.capture import Unsupported
from compiler.operand_regions import ACC, BIND, BYTECODE, HANDLERS, INFO, OPCODE, analyze
from reservation_regions import evaluate


def read(files, emitted):
    return analyze(files[BYTECODE], lambda *vc: emitted.append(vc), files[OPCODE], files[INFO], files[HANDLERS])


class Operands(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = {p: (project / p).read_bytes() for p in (BYTECODE, HANDLERS, INFO, OPCODE)}
        cls.claims = []
        cls.report = read(cls.files, cls.claims)
        cls.rows = cls.report["operand_bindings"]

    def changed(self, path, old, new):
        self.assertIn(old, self.files[path])
        return {**self.files, path: self.files[path].replace(old, new, 1)}

    def test_source_lines_and_contracts(self):
        lines = {path: raw.decode().splitlines() for path, raw in self.files.items()}
        self.assertEqual(self.report["sources"], {BIND: HANDLERS, ACC: BYTECODE})
        for name, path in self.report["sources"].items():
            line = self.report["declaration_lines"][name]
            self.assertIn("fn " + name.split(".")[-1] + "(", lines[path][line-1])
        for row in self.rows:
            self.assertIn(row["handler"], lines[HANDLERS][row["binding_line"]-1])
            self.assertIn(row["step"], lines[BYTECODE][row["step_line"]-1])
            self.assertIn("info[", lines[INFO][row["metadata_line"]-1])
        self.assertEqual(len(self.report["caller_contracts"]), 13)
        sites = {(name, line, kind) for name, line, kind, *_ in self.claims}
        for contract in self.report["caller_contracts"]:
            self.assertTrue(contract["checks"])
            for kind in contract["checks"]:
                self.assertIn((contract["caller"], contract["line"], kind), sites)

    def test_all_installed_bytes(self):
        direct = {0x50: ("POP", 1, 0), 0x51: ("MLOAD", 1, 1), 0x52: ("MSTORE", 2, 0),
                  0x53: ("MSTORE8", 2, 0), 0x59: ("MSIZE", 0, 1), 0x5E: ("MCOPY", 3, 0),
                  0x5F: ("PUSH0", 0, 1)}
        self.assertEqual([row["byte"] for row in self.rows], sorted(direct) + list(range(0x60, 0xA0)))
        seen = set()
        for row in self.rows:
            byte, n = row["byte"], row["parameter"]
            if byte in direct:
                tag, need, give = direct[byte]
                self.assertEqual((row["opcode"], row["inputs"], row["outputs"]), direct[byte])
                self.assertEqual(row["step"], "stepRegular")
                self.assertIsNone(n)
            else:
                tag, first = ("PUSH", 96) if byte < 128 else ("DUP", 128) if byte < 144 else ("SWAP", 144)
                self.assertEqual(n, byte - first + 1)
                self.assertEqual(row["opcode"], tag + str(n))
                self.assertEqual(row["step"], "step" + tag.capitalize())
                need = 0 if tag == "PUSH" else n + (tag == "SWAP")
                give = need + (tag != "SWAP")
            for cap in (0, 17, 4095):
                for h in {0, max(0, need-1), need, max(0, cap-1), cap}:
                    if h > cap:
                        continue
                    env = dict(opcode=byte, n=n, height=h, sp=cap-h, cap=cap, next=max(0, h-need+give))
                    for _, _, kind, facts, goal in self.claims:
                        if kind.split()[0] != tag:
                            continue
                        active = all(evaluate(f, env) for f in facts)
                        if kind.endswith("operand pointer"):
                            self.assertEqual(active, need <= h and h - need + give <= cap, (tag, env))
                        if active:
                            seen.add(kind)
                            self.assertTrue(evaluate(goal, env), (kind, env, facts, goal))
        self.assertEqual(seen, {c[2] for c in self.claims})

    def test_table_effects_are_observed(self):
        for byte, tag, field, old, new in (
            (0x52, "MSTORE", "inputs", 2, 1), (0x53, "MSTORE8", "inputs", 2, 3),
            (0x51, "MLOAD", "outputs", 1, 0), (0x5E, "MCOPY", "inputs", 3, 2),
            (0x59, "MSIZE", "outputs", 1, 0),
        ):
            original = next(line for line in self.files[INFO].splitlines() if f"info[{byte:#x}]".encode() in line)
            changed = original.replace(f"stack_{field} = {old}".encode(), f"stack_{field} = {new}".encode())
            claims = []
            read(self.changed(INFO, original, changed), claims)
            # A wrong constant row must fail even if no accepted block could exercise it.
            self.assertTrue(any(not facts and kind.startswith(tag + " operand") and not evaluate(goal, {})
                                for _, _, kind, facts, goal in claims), tag)

    def test_switch_bias_is_observed(self):
        claims = []
        read(self.changed(BYTECODE, b"stepDup(opcode - 0x80 + 1", b"stepDup(opcode - 0x80 + 2"), claims)
        [(facts, goal)] = [(fs, g) for _, _, k, fs, g in claims if k == "DUP operand position"]
        env = dict(opcode=128, n=1)
        self.assertTrue(all(evaluate(f, env) for f in facts))
        self.assertFalse(evaluate(goal, env))

    def test_incomplete_or_ambiguous_input_emits_nothing(self):
        for path, before, after in (
            (INFO, b"break :blk info;", b"info[0x52] = info[0x51]; break :blk info;"),
            (INFO, b"info[0x52]", b"info[0x51]"),
            (INFO, b"info[0x52]", b"info[0xa6]"),
            (INFO, b"while (i < 32)", b"while (i < 31)"),
            (INFO, b"0x80 + i", b"0x7f + i"),
            (OPCODE, b"DUP16 = 0x8f", b"DUP16 = 0xa6"),
            (HANDLERS, b"&MemoryHandlers.mstore;", b"&MemoryHandlers.mload;"),
            (HANDLERS, b"generateSwapHandler(swap_n)", b"generateSwapHandler(swap_n + 1)"),
            (HANDLERS, b"1..33", b"1..32"),
            (HANDLERS, b"return h;", b"h[0x51] = undef; return h;"),
            (BYTECODE, b"acc.stepRegular(opcode_info[opcode]", b"acc.stepRegular(opcode_info[0]"),
            (BYTECODE, b"0x90...0x9F => acc.", b"0x90...0x9E => acc."),
        ):
            with self.subTest(before=before, after=after):
                emitted = []
                with self.assertRaises(Unsupported):
                    read(self.changed(path, before, after), emitted)
                self.assertEqual(emitted, [])


if __name__ == "__main__":
    project = Path(sys.argv.pop(1))
    unittest.main(verbosity=2)
