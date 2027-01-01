"""Exercise the C input reader against the unchanged Guillotine file."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler.caller_contracts import bind
from compiler.capture import Unsupported
from compiler.foreign_regions import API, analyze
from compiler.regions import Obligation
from compiler.stack_regions import MAX
from reservation_regions import evaluate


def read(raw):
    rows = []
    report = analyze(raw, lambda *row: rows.append(row))
    return report, rows


class ForeignRegions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = (project / API).read_bytes()
        cls.report, cls.rows = read(cls.raw)

    def replace(self, old, new):
        self.assertIn(old, self.raw)
        return self.raw.replace(old, new, 1)

    def test_declarations_and_caller_provenance(self):
        expected = {"guillotine_set_code", "run", "runTx", "evm_bytecode_create"}
        self.assertEqual(set(self.report["partial_methods"]), expected)
        self.assertEqual(set(self.report["methods"]),
                         expected | {"inputSlice", "guillotine_execution_options_default"})
        self.assertEqual(set(self.report["methods"]), {m for m, *_ in self.rows})
        self.assertIn("readable allocation", " ".join(self.report["external_preconditions"]))
        self.assertIn("chains_api.run", " ".join(self.report["limits"]))
        # Bind the token of the actual call, even on a continuation line.
        raw = self.raw.replace(b"= inputSlice(", b"=\n    // inputSlice(\n    inputSlice\n    (")
        report, rows = read(raw)
        lines = raw.decode().splitlines()
        for name, line in report["declaration_lines"].items():
            self.assertIn("fn " + name + "(", lines[line-1])
        pending = []
        for n, (m, line, kind, facts, goal) in enumerate(rows):
            Obligation.make(facts, goal)
            pending.append((m, line, kind, n, None))
        edges = bind({API: raw}, "foreign", report["sources"], pending, report["caller_contracts"])
        self.assertEqual(len(edges), 4)
        self.assertEqual({e["caller"] for e in edges}, expected)
        for edge in edges:
            self.assertEqual(edge["callee"], "inputSlice")
            self.assertEqual(lines[edge["line"]-1].strip(), "inputSlice")
            self.assertIn("byte address", edge["evidence"])
            for n in edge["goals"]:
                self.assertEqual(rows[n][:2], (edge["caller"], edge["line"]))

    def test_three_paths_no_storage_for_empty_or_null(self):
        for method, ptr, length in [
            ("inputSlice", "ptr", "len"), ("guillotine_set_code", "code", "code_len"),
            ("run", "p_input", "p_input_len"), ("runTx", "p_input", "p_input_len"),
            ("evm_bytecode_create", "data", "data_len"),
        ]:
            claims = {k: (f, g) for m, _, k, f, g in self.rows if m == method}
            paths = ("empty slice", "null rejection", "nonempty slice")
            for base, count, path in [(0, 0, paths[0]), (MAX, 0, paths[0]), (0, MAX, paths[1]),
                                      (MAX, 1, paths[2]), (1, MAX, paths[2])]:
                env = {ptr: base, length: count}
                hit = [k for k in paths if all(evaluate(t, env) for t in claims[k][0])]
                self.assertEqual(hit, [path])
                self.assertTrue(evaluate(claims[path][1], env))
                if path == paths[2]:
                    env.update(readable=count, i=count-1)
                    for kind in ("ordered slice", "unchanged base", "unchanged length",
                                 "readable byte", "byte address"):
                        facts, goal = claims[kind]
                        self.assertTrue(all(evaluate(t, env) for t in [*facts, goal]))
            facts, _ = claims["byte address"]
            self.assertIn(f"{ptr} != 0", facts)
            self.assertIn(f"{length} <= readable", facts)
            self.assertIn(f"{ptr} + readable <= {MAX+1}", facts)

    def test_abi_fields_and_options(self):
        for m, size, fields in [
            ("run", 136, {"input": 72, "input_len": 80, "call_type": 96}),
            ("runTx", 232, {"input": 208, "input_len": 216, "tx_type": 0}),
        ]:
            claims = {k: (f, g) for method, _, k, f, g in self.rows if method == m}
            for field, start in fields.items():
                facts, goal = claims[field + " field address"]
                self.assertIn("params != 0", facts)
                self.assertIn(f"{size} <= params_bytes", facts)
                self.assertEqual(goal, f"params + {start} + i <= {MAX}")
                env = dict(params=MAX+1-size, params_bytes=size, i=0 if field.endswith("_type") else 7)
                self.assertTrue(all(evaluate(t, env) for t in [*facts, goal]))
        stores = [(f, g) for _, _, k, f, g in self.rows if k.startswith("options store")]
        self.assertEqual(len(stores), 2)
        for facts, goal in stores:
            self.assertIn("options != 0", facts)
            self.assertIn("i < 24", facts)
            env = dict(options=MAX-23, writable=24, i=23)
            self.assertTrue(all(evaluate(t, env) for t in [*facts, goal]))

    def test_guard_and_offset_reach_every_caller(self):
        for old, new, kind in [
            (b"if (len == 0) return &.{};", b"if (len <= 1) return &.{};", "empty slice"),
            (b"return p[0..len];", b"return p[1..len];", "unchanged length"),
        ]:
            _, changed = read(self.replace(old, new))
            failed = set()
            for m, _, k, facts, goal in changed:
                if k == kind:
                    env = dict.fromkeys(("ptr", "len", "code", "code_len", "p_input",
                                         "p_input_len", "data", "data_len", "readable"), 1)
                    if all(evaluate(t, env) for t in facts) and not evaluate(goal, env):
                        failed.add(m)
            self.assertEqual(failed, set(self.report["partial_methods"]) | {"inputSlice"})

    def test_unmodeled_paths_fail_before_emission(self):
        for old, new in [
            (b"const p = ptr orelse {", b"const p = ptr.?; {"),
            (b"const p = params orelse {", b"const p = params.?; {"),
            (b'inputSlice(code, code_len, "code")', b'inputSlice(code, 1, "code")'),
            (b'inputSlice(p.input, p.input_len,', b'inputSlice(p.input, p.gas,'),
            (b'inputSlice(data, data_len, "data") orelse return null', b'inputSlice(data, data_len, "data").?'),
            (b".code = slice });", b".code = &.{} });"),
            (b"execute(instance, p, input, mode, true,", b"execute(instance, p, &.{}, mode, true,"),
            (b"executeTxOnInstance(instance, p, input, mode,", b"executeTxOnInstance(instance, p, &.{}, mode,"),
            (b"createHandle(ffi_allocator, slice)", b"createHandle(ffi_allocator, &.{})"),
            (b"input_len: usize,", b"input_len: u32,"),
            (b"out.* = default_options;", b"out.* = undefined;"),
            (b"const out = options orelse return;", b"const out = options.?;"),
            (b"pub fn inputSlice", b"const alias = inputSlice; pub fn inputSlice"),
        ]:
            with self.subTest(old=old):
                claims = []
                with self.assertRaises(Unsupported):
                    analyze(self.replace(old, new), lambda *r: claims.append(r))
                self.assertFalse(claims)


if __name__ == "__main__":
    project = Path(sys.argv.pop(1))
    unittest.main(verbosity=2)
