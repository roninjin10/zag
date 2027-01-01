"""Exercise the interprocedural contract rule with and without a patched Zig."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

from air_graph import FILES, U8, digest, identity, inst, lit, record, ref
from compiler.air_graph import load
from compiler.air_proof import Proof
from compiler.capture import Unsupported
from compiler.regions import verify

ROOT = Path(__file__).resolve().parents[1]
ZAG = ROOT / "zag"
NATIVE = os.environ.get("ZAG_NATIVE_TESTS") == "1"
AIR = os.environ.get("ZAG_AIR_ZIG")
U64 = dict(U8, bits=64)


def pointer(size, const=False):
    return dict(kind="pointer", child=U8, sentinel=None,
                layout=dict(kind="abi", bytes=8, alignment=8),
                pointeeLayout=dict(kind="abi", bytes=1, alignment=1),
                flags=dict(size=size, alignment=None, isConst=const, isVolatile=False,
                           allowZero=False, addressSpace="generic", vectorIndex=None,
                           hostSizeBytes=0, bitOffset=0))


def replay(work, p):
    lib = {n: (ROOT/"lib"/n).read_bytes() for n in ("Regions.zag", "Derive.zag", "Replay.lean")}
    return verify(work, {}, list(p.goals), shutil.which, lib, 180,
                  (ROOT/".zigversion").read_text().strip(), (ROOT/"lean-toolchain").read_text().strip(),
                  p.sites, trace=False)[1]


class AirContracts(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)
        self.leaf = record("root.fetch", 2, list(range(5)), [
            inst(0, "arg", pointer("many"), zirParameterIndex=0),
            inst(1, "arg", U64, zirParameterIndex=1),
            inst(2, "ptr_elem_ptr", pointer("one"), lhs=ref(0), rhs=ref(1)),
            inst(3, "load", U8, operand=ref(2)),
            inst(4, "ret", operand=ref(3)),
        ])
        self.entry = record("root.run", 1, list(range(4)), [
            inst(0, "arg", pointer("many"), zirParameterIndex=0),
            inst(1, "arg", U64, zirParameterIndex=1),
            inst(2, "call", U8, callee=dict(kind="function", identity=identity("root.fetch")),
                 arguments=[ref(0), ref(1)]),
            inst(3, "ret", operand=ref(2)),
        ])
        for d in (self.leaf, self.entry):
            d["signature"]["parameters"] = [pointer("many"), U64]
        self.spec = {"root.fetch": {"requires": ["p1 < n0"]},
                     "root.run": {"sizes": {"0": "8"}, "requires": ["p1 <= 7"]}}

    def prove(self, *, cycles=False):
        for d in (self.leaf, self.entry):
            (self.dir / (digest(d["name"].encode())+".json")).write_text(json.dumps(d))
        p = Proof()
        p.graph(load(self.dir, FILES, ["root.run"], allow_cycles=cycles), self.spec)
        return p

    def test_callee_precondition_is_goal_at_caller(self):
        p = self.prove()
        key = ("root.run", 2, "root.fetch")
        self.assertEqual(list(p.calls), [key])
        self.assertGreaterEqual(len(p.calls[key]), 3)
        site = next(s for s in p.sites if s["kind"] == "requires root.fetch")
        self.assertEqual(site["method"], "root.run")
        self.assertIn(site["goals"][0], p.calls[key])
        self.assertIn("<", site["goal"])
        self.assertTrue(any(s["kind"] == "read p0" for s in p.sites))

    def test_optional_result_requires_a_presence_proof(self):
        opt = dict(kind="optionalScalar", child=U8, layout=dict(kind="abi", bytes=2, alignment=1))
        none = dict(kind="optionalValue", type=opt, payload=None)
        boolean = dict(kind="bool")
        self.leaf = record("root.fetch", 2, [0, 1, 5], [
            inst(0, "arg", U8, zirParameterIndex=0),
            inst(1, "cmp_lte", boolean, lhs=ref(0), rhs=lit(32)),
            inst(2, "wrap_optional", opt, operand=ref(0)),
            inst(3, "ret", operand=ref(2)),
            inst(4, "ret", operand=none),
            inst(5, "cond_br", condition=ref(1), thenBody=[2, 3], elseBody=[4]),
        ])
        self.leaf["signature"]["returnType"] = opt
        self.entry = record("root.run", 1, [0, 1, 2, 6], [
            inst(0, "arg", U8, zirParameterIndex=0),
            inst(1, "call", opt, callee=dict(kind="function", identity=identity("root.fetch")),
                 arguments=[ref(0)]),
            inst(2, "is_non_null", boolean, operand=ref(1)),
            inst(3, "optional_payload", U8, operand=ref(1)),
            inst(4, "ret", operand=ref(3)),
            inst(5, "ret", operand=lit(0)),
            inst(6, "cond_br", condition=ref(2), thenBody=[3, 4], elseBody=[5]),
        ])
        self.spec = {"root.fetch": {"when": [[["result < 256"], ["result <= 32"]]]},
                     "root.run": {"ensures": ["result <= 32"]}}
        p = self.prove()
        self.assertTrue(any(s["kind"] == "optional payload present" for s in p.sites))
        if NATIVE:
            replay(self.dir, p)
            self.entry["instructions"][2]["tag"] = "is_null"
            with self.assertRaisesRegex(ValueError, "optional payload present"):
                replay(self.dir, self.prove())
            self.entry["instructions"][2]["tag"] = "is_non_null"
            self.leaf["instructions"][1]["rhs"] = lit(33)
            with self.assertRaisesRegex(ValueError, "conditional return"):
                replay(self.dir, self.prove())
        none["payload"] = dict(lit(1), type=U64)
        self.leaf["instructions"][4]["operand"] = none
        with self.assertRaisesRegex(Unsupported, "invalid optional byte"):
            self.prove()

    def test_refuse_vacuous_binding_errors(self):
        for spec in ({"requires": ["ｐ１ < n0"]}, {"requires": ["x < n0"]}, {"sizes": {"1": "8"}}, {"require": []},
                     {"loops": {"7": {}}}, {"writes": [2]}, {"ensures": ["o0 == 1"]}):
            with self.subTest(spec=spec), self.assertRaises(Unsupported):
                self.spec["root.fetch"] = spec
                self.prove()

    def test_shared_origin_needs_separation(self):
        a = pointer("many")
        self.leaf["signature"]["parameters"] = [a, a]
        self.leaf["instructions"][1]["type"] = a
        self.leaf["instructions"][2]["rhs"] = dict(lit(0), type=U64)
        self.entry["body"] = list(range(5))
        self.entry["instructions"][2:] = [
            inst(2, "ptr_add", a, lhs=ref(0), rhs=ref(1)),
            inst(3, "call_never_inline", U8, callee=dict(kind="function", identity=identity("root.fetch")),
                 arguments=[ref(0), ref(2)]),
            inst(4, "ret", operand=ref(3)),
        ]
        self.spec["root.fetch"] = {"sizes": {"0": "4", "1": "4"}}
        self.spec["root.run"]["requires"] = ["p1 == 4"]
        good = self.prove()
        sites = [s for s in good.sites if "disjoint" in s["kind"]]
        self.assertEqual(len(sites), 1)
        self.assertIn(sites[0]["goals"][0], good.calls["root.run", 3, "root.fetch"])
        self.entry["instructions"][3]["tag"] = "call_never_tail"
        self.spec["root.run"]["requires"] = ["p1 == 3"]
        bad = self.prove()
        if NATIVE:
            replay(self.dir, good)
            with self.assertRaisesRegex(ValueError, "root.run requires root.fetch disjoint"):
                replay(self.dir, bad)

    def test_stack_output_cannot_be_read_without_postcondition(self):
        cell = pointer("one")
        self.leaf["signature"]["parameters"] = [cell, U64]
        self.leaf["body"] = [0, 1, 2, 3]
        self.leaf["instructions"] = [
            inst(0, "arg", cell, zirParameterIndex=0),
            inst(1, "arg", U64, zirParameterIndex=1),
            inst(2, "store", dict(kind="void"), lhs=ref(0), rhs=lit(9)),
            inst(3, "ret", operand=lit(1)),
        ]
        self.entry["body"] = list(range(6))
        self.entry["instructions"][2:] = [
            inst(2, "alloc", cell, allocationKind="stack"),
            inst(3, "call", U8, callee=dict(kind="function", identity=identity("root.fetch")),
                 arguments=[ref(2), ref(1)]),
            inst(4, "load", U8, operand=ref(2)),
            inst(5, "ret", operand=ref(4)),
        ]
        self.spec["root.fetch"] = {"initial": {"0": "0"}}
        with self.assertRaisesRegex(Unsupported, "local load without initialization"):
            self.prove()
        self.spec["root.fetch"]["initialized"] = {"0": "1"}
        p = self.prove()
        self.assertTrue(any(s["kind"].endswith("initialized local 0") for s in p.sites))
        if NATIVE:
            replay(self.dir, p)
            del self.spec["root.fetch"]["initial"]
            with self.assertRaisesRegex(ValueError, "requires root.fetch initialized local"):
                replay(self.dir, self.prove())

    def test_undefined_requires_a_private_scalar_cell_and_preservation(self):
        self.entry["body"] = [0, 1, 2, 3, 4]
        self.entry["instructions"][2:] = [
            inst(2, "alloc", pointer("one"), allocationKind="stack"),
            inst(3, "store", dict(kind="void"), lhs=ref(2), rhs=lit(4)),
            inst(4, "loop", body=[5, 6]),
            inst(5, "store", dict(kind="void"), lhs=ref(2), rhs=dict(kind="undefined", type=U8)),
            inst(6, "repeat", target=4),
        ]
        del self.spec["root.fetch"]
        with self.assertRaisesRegex(Unsupported, "lost local initialization"):
            self.prove()
        self.entry["instructions"][5]["lhs"] = ref(0)
        with self.assertRaisesRegex(Unsupported, "private scalar"):
            self.prove()

    @unittest.skipUnless(AIR, "requires ZAG_AIR_ZIG")
    def test_real_stack_borrow(self):
        source = self.dir / "cell.zig"
        source.write_text("""
noinline fn fill(p: *u8, val: u8) void { p.* = val; }
export fn fetch(x: u8) u8 {
    var cell: u8 = undefined;
    fill(&cell, x);
    return cell;
}
""")
        policy = self.dir / "Cells.zag"
        policy.write_text("""
pub const units = .{.{
    .file = "cell.zig", .imports = .{}, .exports = .{"fetch"},
    .contracts = .{
        .@"cell.fill" = .{ .initial = .{ .@"0" = "0" }, .initialized = .{ .@"0" = "1" } },
    },
}};
""")
        cmd = [sys.executable, str(ZAG), "check-air", str(self.dir), "--policy", str(policy)]
        def run():
            return subprocess.run(cmd, text=True, capture_output=True, timeout=180)
        good = run()
        self.assertEqual(good.returncode, 0, good.stderr)
        source.write_text(source.read_text().replace("= undefined", "= 9"))
        policy.write_text(policy.read_text().replace(".contracts = .{", """
    .contracts = .{ .@"cell.fetch" = .{ .ensures = .{"result == 9"} },"""))
        bad = run()
        self.assertNotEqual(bad.returncode, 0)
        self.assertIn("cell.fetch return", bad.stderr)

    def test_mutual_recursion_requires_both_measures(self):
        self.leaf["instructions"] = [
            inst(0, "arg", pointer("many"), zirParameterIndex=0),
            inst(1, "arg", U64, zirParameterIndex=1),
            inst(2, "call", U8, callee=dict(kind="function", identity=identity("root.run")),
                 arguments=[ref(0), ref(1)]),
            inst(3, "ret", operand=ref(2)),
        ]
        self.leaf["body"] = [0, 1, 2, 3]
        self.spec = {"root.fetch": {"decreases": "p1"}}
        with self.assertRaisesRegex(Unsupported, "require a decreases"):
            self.prove(cycles=True)
        self.spec["root.run"] = {"decreases": "p1"}
        p = self.prove(cycles=True)
        self.assertEqual(2, sum(s["kind"].startswith("decreases ") for s in p.sites))
        if NATIVE:
            with self.assertRaisesRegex(ValueError, "decreases"):
                replay(self.dir, p)

    @unittest.skipUnless(AIR, "requires ZAG_AIR_ZIG")
    def test_live_recursive_calls(self):
        source = self.dir / "cycle.zig"
        source.write_text("""
noinline fn even(p: [*]const u8, n: usize) u8 {
    if (n == 0) return 0;
    return p[n-1] +% odd(p, n-1);
}
noinline fn odd(p: [*]const u8, n: usize) u8 {
    if (n == 0) return 0;
    return p[n-1] +% even(p, n-1);
}
export fn start(p: [*]const u8, n: usize) u8 { return even(p, n); }
""")
        policy = self.dir / "Cycle.zag"
        policy.write_text("""
const step = .{ .sizes = .{ .@"0" = "p1" }, .decreases = "p1" };
pub const units = .{.{
    .file = "cycle.zig", .imports = .{}, .exports = .{"start"},
    .contracts = .{
        .@"cycle.even" = step, .@"cycle.odd" = step,
        .@"cycle.start" = .{ .sizes = .{ .@"0" = "p1" } },
    },
}};
""")
        cmd = [sys.executable, str(ZAG), "check-air", str(self.dir), "--policy", str(policy)]
        def run():
            return subprocess.run(cmd, text=True, capture_output=True, timeout=180)
        good = run()
        self.assertEqual(good.returncode, 0, good.stderr)
        self.assertIn("3 calls", good.stdout)
        policy.write_text(policy.read_text().replace('decreases = "p1"', 'decreases = "0"'))
        bad = run()
        self.assertNotEqual(bad.returncode, 0)
        self.assertIn("decreases cycle.", bad.stderr)

    @unittest.skipUnless(AIR, "requires ZAG_AIR_ZIG")
    def test_recursive_borrow_initializes_at_base_case(self):
        source = self.dir / "output.zig"
        source.write_text("""
noinline fn even(out: *u8, n: usize) void {
    if (n == 0) { out.* = 2; return; }
    odd(out, n - 1);
}
noinline fn odd(out: *u8, n: usize) void {
    if (n == 0) { out.* = 3; return; }
    even(out, n - 1);
}
export fn read(n: usize) u8 {
    var out: u8 = undefined;
    even(&out, n);
    return out;
}
""")
        policy = self.dir / "Output.zag"
        policy.write_text("""
const step = .{
    .initial = .{ .@"0" = "0" }, .initialized = .{ .@"0" = "1" }, .decreases = "p1",
};
pub const units = .{.{
    .file = "output.zig", .imports = .{}, .exports = .{"read"},
    .contracts = .{ .@"output.even" = step, .@"output.odd" = step },
}};
""")
        def run():
            return subprocess.run([sys.executable, str(ZAG), "check-air", str(self.dir),
                                   "--policy", str(policy)], capture_output=True, text=True, timeout=180)
        good = run()
        self.assertEqual(good.returncode, 0, good.stderr)
        source.write_text(source.read_text().replace("out.* = 3;", ""))
        bad = run()
        self.assertNotEqual(bad.returncode, 0)
        self.assertIn("output.odd initialized return", bad.stderr)


    def test_initialized_extent_is_separate_from_capacity(self):
        self.spec["root.run"]["initial"] = {"0": "7"}
        p = self.prove()
        kinds = {s["kind"] for s in p.sites}
        self.assertIn("requires root.fetch initialized 0", kinds)
        self.assertIn("requires root.fetch capacity 0 p0", kinds)
        self.spec["root.fetch"]["initial"] = {"0": "p1"}
        self.assertTrue(any(s["kind"] == "initialized read p0" for s in self.prove().sites))

    def test_output_prefix_needs_a_write(self):
        self.leaf["instructions"][2]["rhs"] = dict(lit(0), type=U64)
        self.leaf["instructions"][3] = inst(3, "store", dict(kind="void"), lhs=ref(2), rhs=lit(1))
        self.leaf["instructions"][4]["operand"] = lit(1)
        self.spec["root.fetch"] = {"initial": {"0": "0"}, "initialized": {"0": "1"},
                                   "requires": ["n0 >= 1"]}
        self.spec["root.run"].update(initial={"0": "0"}, initialized={"0": "1"})
        p = self.prove()
        sites = [s for s in p.sites if s["kind"] == "initialized return p0"]
        self.assertEqual([s["method"] for s in sites], ["root.fetch", "root.run"])
        if NATIVE:
            replay(self.dir, p)
            self.leaf["instructions"][2]["rhs"] = dict(lit(1), type=U64)
            self.spec["root.fetch"]["requires"] = ["n0 >= 2"]
            with self.assertRaisesRegex(ValueError, "root.fetch initialized return"):
                replay(self.dir, self.prove())

    def test_undeclared_tracked_effect(self):
        self.leaf["instructions"][3] = inst(3, "store", dict(kind="void"), lhs=ref(2), rhs=lit(1))
        self.leaf["instructions"][2]["rhs"] = dict(lit(0), type=U64)
        self.leaf["instructions"][4]["operand"] = lit(1)
        self.spec["root.fetch"] = {"track": 0, "slots": 1}
        with self.assertRaisesRegex(Unsupported, "undeclared effect"):
            self.prove()
        self.spec["root.fetch"]["writes"] = [0]
        with self.assertRaisesRegex(Unsupported, "unmatched tracked"):
            self.prove()

    def test_callee_postcondition_checked_at_exit(self):
        self.spec["root.fetch"]["ensures"] = ["result <= 255"]
        p = self.prove()
        exit_site = next(s for s in p.sites if s["kind"] == "return")
        self.assertEqual((exit_site["line"], exit_site["method"]), (4, "root.fetch"))

    @unittest.skipUnless(NATIVE, "requires pinned Zig and Lean")
    def test_caller_kernel(self):
        p = self.prove()
        self.assertEqual(replay(self.dir, p), f"kernel replay accepted {len(p.goals)}")
        self.spec["root.run"]["initial"] = {"0": "7"}
        with self.assertRaisesRegex(ValueError, "root.run requires root.fetch initialized"):
            replay(self.dir, self.prove())
        del self.spec["root.run"]["initial"]
        self.spec["root.run"]["requires"] = ["p1 <= 8"]
        with self.assertRaisesRegex(ValueError, "root.run requires root.fetch"):
            replay(self.dir, self.prove())

    @unittest.skipUnless(AIR, "requires ZAG_AIR_ZIG")
    def test_independent_project_and_receipt(self):
        (self.dir/"source.zig").write_text("""
noinline fn pick(buf: [*]const u8, index: usize) u8 { return buf[index]; }
export fn first(buf: [*]const u8, n: usize) u8 {
    if (n == 0) return 0;
    return pick(buf, n - 1);
}
""")
        policy = self.dir/"Checks.zag"
        policy.write_text("""
pub const units = .{.{
    .file = "source.zig", .imports = .{}, .exports = .{"first"},
    .contracts = .{
        .@"source.pick" = .{ .requires = .{"p1 < n0"} },
        .@"source.first" = .{ .sizes = .{ .@"0" = "p1" } },
    },
}};
""")
        receipt = self.dir/"result.json"
        cmd = [sys.executable, str(ZAG), "check-air", str(self.dir), "--policy", str(policy)]
        def invoke(*args):
            return subprocess.run([*cmd, *args], capture_output=True, text=True, timeout=240)
        r = invoke("--record", str(receipt))
        self.assertEqual(r.returncode, 0, r.stderr)
        data = json.loads(receipt.read_bytes())
        self.assertEqual(data["calls"][0]["callee"], "source.pick")
        self.assertFalse(data["complete"])
        self.assertEqual(invoke("--against", str(receipt)).returncode, 0)
        strict = invoke("--check-arithmetic", "--json")
        self.assertEqual(strict.returncode, 0, strict.stderr)
        checked = json.loads(strict.stdout)
        self.assertTrue(checked["checkArithmetic"])
        self.assertIn("subtraction", {s["kind"] for s in checked["sites"]})
        policy.write_text(policy.read_text().replace("p1 < n0", "p1 + 1 < n0"))
        failed = invoke()
        self.assertNotEqual(failed.returncode, 0)
        self.assertIn("source.first requires source.pick", failed.stderr)


if __name__ == "__main__":
    unittest.main()
