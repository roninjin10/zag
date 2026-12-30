"""Ownership policy exercised against real Zig IR, with kernel replay."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from check import ROOT, ZAG, command


class Ownership(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.src = self.root / "proof.zag"
        self.obj = self.root / "gate.o"
        self.log = self.root / "result.json"

    def program(self, runtime, regions=".{ .index=0, .bytes=1 }", options=""):
        self.src.write_text(runtime + """
proof comptime (@flow(entry)) {
    const lib = @import("zag/Ownership");
    return &.{lib.prove(code.flow_entry, .{
        .regions = &.{ """ + regions + """ },
        """ + options + """
    })};
}
""")

    def accept(self):
        output = command(ZAG, "check", self.src)
        self.assertIn("kernel replay accepted 1", output)

    def reject(self, reason, *options):
        output = command(ZAG, "build", self.src, "--checked", "-c", "-o", self.obj,
                         "--record", self.log, *options, fails=reason)
        self.assertFalse(self.obj.exists() or self.log.exists(), output)

    def test_real_graph(self):
        source = ROOT / "examples/ownership"
        self.src.write_bytes((source / "main.zag").read_bytes())
        app = self.root / "Zig module"
        shutil.copytree(source / "src", app / "src")
        leaf = app / "src/operations.zig"
        opts = ("--zig-root", app)
        result = json.loads(command(ZAG, "check", self.src, *opts, "--json",
                                    "--emit-object", self.obj, "--record", self.log))
        self.assertEqual(result["status"], "accepted")
        self.assertIn("zag/Ownership", result["receipt"]["libraries"])
        self.assertEqual(result["receipt"]["flows"]["update"], {
            "paths": 2,
            "functions": ["src.operations.finish", "src.operations.lend", "src.operations.transfer",
                          "src.operations.update", "unit.update"],
        })
        self.assertEqual(result["receipt"]["goals"], ["Zag.Spec.Ownership Zag.Subject.flow_update"])
        plain = self.root / "plain.o"
        command(ZAG, "build", self.src, "-c", *opts, "-o", plain)
        self.assertEqual(self.obj.read_bytes(), plain.read_bytes())
        fresh = command(ZAG, "check", self.src, *opts, "--against", self.log)
        self.assertIn("kernel replay accepted 1", fresh)
        old = leaf.read_text()
        leaf.write_text(old.replace("finish(dst);", "finish(dst);\n    transfer(dst, src);"))
        command(ZAG, "check", self.src, *opts, "--against", self.log, fails="stale receipt")
        self.obj.unlink()
        self.log.unlink()
        self.reject("use after move at src.operations.transfer", *opts)
        # Only one of two control paths now conflicts with the live loan.
        leaf.write_text(old.replace("transfer(loan, src);", "transfer(dst, src);\n        transfer(loan, src);"))
        self.reject("conflicting exclusive access", *opts)

    def test_alternative_policy(self):
        outside = self.root / "separate"
        shutil.copytree(ROOT / "examples/ownership", outside)
        self.src = outside / "publish.zag"
        self.accept()
        impl = outside / "src/operations.zig"
        impl.write_text(impl.read_text().replace("finish(dst);", "finish(dst);\n    dst.* = 1;"))
        self.reject("write after publication")

    def test_borrows(self):
        helpers = """
fn shared(a: *const u8, b: *const u8) u8 { return a.* +% b.*; }
fn exclusive(a: *u8, b: *const u8) void { a.* = b.*; }
fn mutate(a: *u8) void { a.* = 3; }
"""
        def body(expr):
            self.program(helpers + "export fn entry(x: *u8) void { " + expr + " }\n")
        body("x.* = shared(x, x); mutate(x); mutate(x);")
        self.accept()
        body("exclusive(x, x);")
        self.reject("exclusive loan")
        self.program("export fn entry(x: *const u8) void { @as(*u8, @constCast(x)).* = 4; }\n")
        self.reject("conflicting exclusive access")

    def test_lifetime(self):
        self.program("export fn entry(x: *u8) *u8 { return x; }\n", options=".returns = 0,")
        self.accept()
        self.program("export fn entry(x: *u8) *u8 { return x; }\n")
        self.reject("matching returns parameter")
        self.program("""
fn choose(a: *u8, b: *u8, flag: bool) *u8 { return if (flag) a else b; }
export fn entry(a: *u8, b: *u8, flag: bool) *u8 { return choose(a, b, flag); }
""", ".{.index=0,.bytes=1}, .{.index=1,.bytes=1}", ".returns=0,")
        self.reject("matching returns parameter")
        self.program("""
fn identity(x: *u8) *u8 { return x; }
export fn entry(x: *u8) *u8 { var local = x.*; return identity(&local); }
""", options=".returns = 0,")
        self.reject("outlives its owner")

    def test_transfer_and_move_back(self):
        prefix = """
fn exchange(x: *u8) *u8 { x.* = 4; return x; }
export fn entry(x: *u8) void { const y = exchange(x); y.* = 8; """
        owned = ".{.index=0,.bytes=1,.owned=true}"
        move = '.moves=&.{.{.function="unit.exchange",.index=0}},'
        self.program(prefix + "}\n", owned, move)
        self.accept()
        self.program(prefix + "x.* = 2; }\n", owned, move)
        self.reject("use after move")
        self.program(prefix + "}\n", options=move)
        self.reject("move requires")

    def test_unsupported(self):
        self.program("""
export fn entry(x: [*]u8, n: usize) void {
    var i: usize = 0;
    while (i < n) : (i += 1) x[i] = 0;
}
""")
        self.reject("offset is not a nonnegative constant")
        self.program("""
extern fn other(x: *u8) void;
export fn entry(x: *u8) void { other(x); }
""")
        self.reject("callee other")

    def test_integer_regions(self):
        program = "export fn entry(a: [*]const u32) u32 { return a[1]; }\n"
        self.program(program, ".{.index=0,.bytes=8,.element=u32}")
        self.accept()
        self.program(program, ".{.index=0,.bytes=4,.element=u32}")
        self.reject("offset outside region")
        self.program(program, ".{.index=0,.bytes=6,.element=u32}")
        self.reject("region must contain whole elements")
        self.program(program, ".{.index=0,.bytes=8}")
        self.reject("access width does not match region element")
        self.program(program, ".{.index=0,.bytes=8,.element=u64}")
        self.reject("insufficient alignment")
        self.program("export fn entry(a: *u64) void { a.* = 0; }\n",
                     ".{.index=0,.bytes=8,.element=u16}")
        self.reject("access width does not match region element")

    def test_move_local(self):
        example = (ROOT / "examples/ownership/words.zag").read_text()
        self.src.write_text(example)
        self.assertIn("kernel replay accepted 2", command(ZAG, "check", self.src))
        self.src.write_text(example.replace("return total;", "return total +% x;"))
        self.reject("read or borrow after move")
        move = '.moves=&.{.{.function="unit.change",.index=0}},'
        self.program("""
fn change(x: *u32) *u32 { return x; }
export fn entry(a: u32) *u32 { var x = a; return change(&x); }
""", "", move)
        self.reject("outlives its owner")

    def test_bounds_and_session(self):
        program = "export fn entry(x: [*]u8) void { x[1] = x[0]; }\n"
        self.program(program, ".{.index=0,.bytes=2}")
        self.accept()
        session = json.loads(command(ZAG, "reflect", self.src, "--session"))
        self.assertIn("lib/Ownership.zag", session["bundled"])
        self.assertIn("Zag.walkFlow", session["script"])
        self.program(program)
        self.reject("offset outside region")

    def test_plain_zig_application(self):
        app = self.root / "standalone.zig"
        app.write_bytes((ROOT / "examples/ownership/app.zig").read_bytes())
        policy = ("--policy", "ownership")
        gate = (ZAG, "build", app, *policy, "--checked", "--json")
        plain = self.root / "plain"
        program = self.root / "program"
        result = json.loads(command(*gate, "-o", program))
        self.assertEqual(result["receipt"]["export_policy"], "zag/Ownership")
        self.assertEqual(set(result["receipt"]["flows"]), {"main", "compute"})
        self.assertEqual(len(result["claims"]), 2)
        self.assertEqual(command(program), "")
        command(ZAG, "build", app, "-o", plain)
        self.assertEqual(program.read_bytes(), plain.read_bytes())
        command(ZAG, "build", app, *policy, "-o", self.obj, fails="build --checked")
        command(ZAG, "check", app, fails="requires --policy")
        # Even a separate entry never called by main is part of the gate.
        app.write_text(app.read_text() + """
export fn another() void {
    var x: u8 = 5;
    assign(&x, &x);
}
""")
        failed = command(*gate, "-o", self.obj, "--record", self.log, fails="flow_another")
        self.assertIn("exclusive loan", json.loads(failed)["error"])
        self.assertFalse(self.obj.exists() or self.log.exists())
        app.write_text("pub fn nothing() void {}\n")
        command(ZAG, "check", app, *policy, fails="no exported functions")

    def test_consumer_policy(self):
        sample = ROOT / "examples/ownership"
        app = self.root / "project"
        app.mkdir()
        source = app / "library.zig"
        source.write_bytes((sample / "library.zig").read_bytes())
        shutil.copytree(sample / "src", app / "src")
        rules = self.root / "Rules.zag"
        rules.write_bytes((sample / "Rules.zag").read_bytes())
        original = {p: p.read_bytes() for p in app.rglob("*") if p.is_file()}
        opts = (source, "--policy", rules)
        result = json.loads(command(ZAG, "check", *opts, "--json", "--record", self.log))
        self.assertEqual(set(result["receipt"]["flows"]), {"update", "select"})
        self.assertIn("Rules.zag", result["receipt"]["libraries"])
        self.assertIn("flow_update", command(ZAG, "reflect", *opts))
        rules.write_text(rules.read_text().replace(".returns = 0,", ""))
        command(ZAG, "check", *opts, "--against", self.log, fails="stale receipt")
        command(ZAG, "check", *opts, fails="matching returns parameter")
        command(ZAG, "check", source, "--policy", "ownership", fails="missing or empty input region")
        self.assertEqual({p: p.read_bytes() for p in app.rglob("*") if p.is_file()}, original)
        source.write_text(source.read_text() + "\nexport fn extra() void {}\n")
        command(ZAG, "check", *opts, fails="missing ownership contract for flow_extra")

    def test_function_without_export(self):
        app = self.root / "pixels"
        app.mkdir()
        original = ROOT / "examples/pixel"
        shutil.copytree(original / "src", app / "src")
        source = app / "pixel.zig"
        source.write_bytes((original / "pixel.zig").read_bytes())
        rules = self.root / "Bounds.zag"
        rules.write_bytes((original / "Bounds.zag").read_bytes())
        before = {p: p.read_bytes() for p in app.rglob("*") if p.is_file()}
        opts = (source, "--function", "rgbaToBgra", "--policy", rules)
        output = json.loads(command(ZAG, "check", *opts, "--json", "--record", self.log))
        receipt = output["receipt"]
        self.assertEqual(receipt["source"], hashlib.sha256(before[source]).hexdigest())
        self.assertNotEqual(receipt["runtime"], receipt["source"])
        self.assertEqual(receipt["selected_function"], {
            "name": "rgbaToBgra", "symbol": "src.channels.rgbaToBgra", "policy": "Bounds.zag"})
        self.assertNotIn("export_policy", receipt)
        self.assertEqual(list(receipt["flows"]), ["rgbaToBgra"])
        self.assertIsNone(output["artifact"])
        self.assertIn("kernel replay accepted 1", command(ZAG, "check", *opts, "--against", self.log))
        self.assertIn("src.channels.rgbaToBgra", command(ZAG, "reflect", *opts))
        command(ZAG, "check", *opts, "--emit-object", self.obj, fails="analysis only")
        self.assertFalse(self.obj.exists())
        command(ZAG, "check", source, "--function", "argbToRgba", "--policy", rules,
                "--against", self.log, fails="stale receipt")
        command(ZAG, "check", source, "--function", "rgbaToBgra", fails="Pointer inputs need a contract")
        command(ZAG, "check", source, "--function", "missing", fails="missing")
        command(ZAG, "check", source, "--function", "channels", fails="function declaration")
        self.assertEqual(before, {p: p.read_bytes() for p in app.rglob("*") if p.is_file()})
        leaf = app / "src/channels.zig"
        leaf.write_text(leaf.read_text().replace("p[2] = red;", "p[4] = red;"))
        command(ZAG, "check", *opts, "--against", self.log, fails="stale receipt")
        command(ZAG, "check", *opts, fails="offset outside region")

    def test_function_default_policy(self):
        src = self.root / "math.zig"
        src.write_text("""
fn increment(p: *u32) void { p.* +%= 1; }
pub fn next(n: u32) u32 { var answer = n; increment(&answer); return answer; }
""")
        result = command(ZAG, "check", src, "--function", "next")
        self.assertIn("analysis only", result)
        self.assertIn("1 path · unit.increment, unit.next", result)
        self.assertIn("kernel replay accepted 1", result)
        command(ZAG, "check", src, "--function", "not.an.identifier", fails="top-level name")

    def test_external_policy_edit_during_replay(self):
        rules = self.root / "Rules.zag"
        sample = ROOT / "examples/ownership"
        rules.write_bytes((sample / "Rules.zag").read_bytes())
        args = [ZAG, "check", sample / "library.zig", "--policy", rules,
                "--record", self.log, "--emit-object", self.obj]
        with subprocess.Popen(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True) as child:
            self.assertIn("Zig 0.17.1", child.stdout.readline())
            rules.write_text(rules.read_text() + "\n// new consumer policy revision\n")
            output, _ = child.communicate(timeout=90)
            self.assertNotEqual(child.returncode, 0)
            self.assertIn("input changed during verification: Rules.zag", output)
            self.assertNotIn("kernel replay accepted", output)
            self.assertFalse(self.obj.exists() or self.log.exists())


if __name__ == "__main__":
    unittest.main(verbosity=2)
