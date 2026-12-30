"""Ownership policy exercised against real Zig IR, with kernel replay."""
import json
from pathlib import Path
import shutil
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

    def test_bounds_and_session(self):
        program = "export fn entry(x: [*]u8) void { x[1] = x[0]; }\n"
        self.program(program, ".{.index=0,.bytes=2}")
        self.accept()
        session = json.loads(command(ZAG, "reflect", self.src, "--session"))
        self.assertIn("lib/Ownership.zag", session["bundled"])
        self.assertIn("Zag.walkFlow", session["script"])
        self.program(program)
        self.reject("offset outside region")


if __name__ == "__main__":
    unittest.main(verbosity=2)
