"""Exercise imports and watch capture independently of the working directory."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from check import ROOT, ZAG, command
from compiler.project import watch_inputs, import_paths


class Project(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name).resolve()
        self.root = self.tmp / "app"
        shutil.copytree(ROOT / "examples/project", self.root)
        self.src = self.root / "main.zag"
        self.leaf = self.root / "src/detail/bytes.zig"
        self.policy = self.root / "Budget.zag"

    def test_session(self):
        out = subprocess.run([ZAG, "reflect", self.src, "--session"], cwd=self.tmp, check=True,
                             capture_output=True, text=True)
        self.assertEqual(out.stderr, "")
        data = json.loads(out.stdout)
        self.assertEqual(data["goals"], ["Zag.Spec.fivePerByte Zag.Subject.send"])
        line, label = data["spans"][0]
        self.assertIn("def Zag.Spec.fivePerByte", data["script"].splitlines()[line - 1])
        self.assertIn("Budget.zag via zag/ByteLoop.zag:", label)
        self.assertEqual(data["source"], hashlib.sha256(self.src.read_bytes()).hexdigest())
        for k, files, root in [
            ("libraries", ["Budget.zag"], self.root),
            ("bundled", ["lib/ByteLoop.zag"], ROOT),
            ("zig_inputs", ["src/detail/bytes.zig", "src/packet.zig", "src/label.txt"], self.root),
        ]:
            self.assertEqual(data[k], {f: hashlib.sha256((root / f).read_bytes()).hexdigest()
                                       for f in files})
        self.assertEqual(data["script"], command(ZAG, "reflect", self.src, "--backend"))
        self.leaf.unlink()
        deps = set(watch_inputs(self.src))
        self.assertTrue({self.src, self.leaf, self.policy, ROOT / "lib/ByteLoop.zag",
                         self.root / "src/label.txt"}.issubset(deps))
        command(ZAG, "reflect", self.src, "--session", fails="src/packet.zig:1: cannot find")
        command(ZAG, "reflect", ROOT / "examples/legacy/hello.zag", "--session",
                fails="session requires")

    def test_session_edit(self):
        wrapper = self.tmp / "zig"
        wrapper.write_text('''#!/bin/sh
if [ "$2" = "check.zig" ]; then
    echo "// in-flight edit" >> "$LEAF"
fi
exec "$REAL_ZIG" "$@"
''')
        wrapper.chmod(0o755)
        env = dict(os.environ, PATH=str(self.tmp) + os.pathsep + os.environ["PATH"],
                   REAL_ZIG=shutil.which("zig"), LEAF=str(self.leaf))
        command(ZAG, "reflect", self.src, "--session", env=env, fails="input changed during verification")

    def test_lexical_paths(self):
        text = r'''
// @import("missing.zig")
const example = "@embedFile(\"absent\")";
const multiline =
    \\@import("ignore.zig")
;
const std = @import("std");
const sub = @import (
    // documented module
    "sub-dir/file.zig",
);
const data = @embedFile("data file.bin");
'''
        self.assertEqual(list(import_paths(text)), ["sub-dir/file.zig", "data file.bin"])

    def test_check_many(self):
        starter = ROOT / "examples/start.zag"
        log = json.loads(command(ZAG, "check", self.src, starter, "--json"))
        self.assertEqual(log["status"], "accepted")
        self.assertEqual([item["file"] for item in log["checks"]], [str(self.src), str(starter)])
        self.assertEqual(len(log["checks"][0]["claims"]), 1)
        self.policy.write_text(self.policy.read_text().replace("add(z.num(2))", "add(z.num(4))"))
        failed = json.loads(command(ZAG, "check", self.src, starter, "--json",
                                    fails="advance did not restore"))
        self.assertEqual(failed["status"], "failed")
        self.assertEqual([r["status"] for r in failed["checks"]], ["failed", "accepted"])
        command(ZAG, "check", self.src, self.src, fails="duplicate proof driver")
        out = self.tmp / "many.o"
        command(ZAG, "check", self.src, starter, "--emit-object", out, fails="single proof driver")
        self.assertFalse(out.exists())

    def test_edit_between_drivers(self):
        # The second driver must never certify a superseded first one.
        starter = ROOT / "examples/start.zag"
        with subprocess.Popen([ZAG, "check", self.src, starter], stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True) as child:
            self.assertIn("Checking", child.stdout.readline())
            self.assertIn(str(starter), child.stdout.readline())
            self.leaf.write_bytes(self.leaf.read_bytes() + b"\n// changed after first replay\n")
            output, _ = child.communicate(timeout=90)
            self.assertIn("input changed during group check", output)
            self.assertNotEqual(child.returncode, 0)

    def test_reflect_ends_at_a_new_line(self):
        for src in (self.src, ROOT / "templates/starter/main.zag"):
            with self.subTest(source=src):
                result = subprocess.run([ZAG, "reflect", src], check=True, capture_output=True)
                self.assertTrue(result.stdout.endswith(b"};\n"), result.stdout[-20:])

    def test_linked_executable_erasure(self):
        # Compare intact Mach-O files, including UUID and ad hoc signature.
        # Both builds must invoke the same linker command in private directories.
        wrapper = self.tmp / "cc"
        wrapper.write_text('#!/bin/sh\nset -e\nprintf "%s\\n" "$@" >> "$LOG"\nexec "$CC" "$@"\n')
        wrapper.chmod(0o755)
        log = self.tmp / "link.log"
        env = dict(os.environ, LOG=str(log), CC=shutil.which("cc"),
                   PATH=str(self.tmp) + os.pathsep + os.environ["PATH"])
        outputs = []
        for name, flags in (("ordinary", []), ("checked", ["--checked"])):
            path = self.tmp / name / "same name"
            path.parent.mkdir()
            command(ZAG, "build", self.src, *flags, "-o", path, env=env)
            command("codesign", "--verify", path)
            self.assertEqual(command(path), "Packet copied.\n")
            outputs.append(path.read_bytes())
        self.assertEqual(log.read_text().splitlines(), ["unit.o", "-o", "program"] * 2)
        self.assertEqual(outputs[0], outputs[1])

    def test_program(self):
        exe = self.tmp / "demo"
        log = json.loads(command(ZAG, "build", self.src, "--checked", "-o", exe, "--json"))
        self.assertEqual(log["status"], "accepted")
        self.assertEqual(log["receipt"]["forwarding"], {"send": ["src.detail.bytes.transfer"]})
        self.assertEqual(log["artifact_sha256"], hashlib.sha256(exe.read_bytes()).hexdigest())
        self.assertEqual(command(exe), "Packet copied.\n")
        self.assertEqual(command(ZAG, "run", self.src), command(exe))


    def test_executable_uses_captured_object_once(self):
        # Log the real compiler and linker invocations and the actual linker input.
        log, digest = self.tmp / "zig.log", self.tmp / "link-input"
        for tool, body in [
            ("zig", 'echo "$1 $2" >> "$LOG"\nexec "$ZIG" "$@"'),
            ("cc", 'shasum -a 256 "$1" >> "$INPUT"\nexec "$CC" "$@"'),
        ]:
            wrapper = self.tmp / tool
            wrapper.write_text("#!/bin/sh\nset -e\n" + body + "\n")
            wrapper.chmod(0o755)
        env = dict(os.environ, LOG=str(log), INPUT=str(digest),
                   ZIG=shutil.which("zig"), CC=shutil.which("cc"),
                   PATH=str(self.tmp) + os.pathsep + os.environ["PATH"])
        exe, receipt = self.tmp / "demo", self.tmp / "receipt.json"
        command(ZAG, "build", "--checked", self.src, "-o", exe, "--record", receipt, env=env)
        invocations = log.read_text().splitlines()
        self.assertEqual(invocations.count("build-obj runtime/unit.zig"), 1)
        self.assertEqual(invocations.count("build-obj check.zig"), 1)
        self.assertEqual(len(digest.read_text().splitlines()), 1)
        self.assertEqual(digest.read_text().split()[0], json.loads(receipt.read_text())["object"])
        self.assertEqual(command(exe), "Packet copied.\n")
        old = exe.read_bytes()
        command(ZAG, "build", "--checked", self.src, "-o", exe, fails="already exists")
        self.assertEqual(exe.read_bytes(), old)
        # The bad policy must never reach the linker.
        self.policy.write_text(self.policy.read_text().replace("add(z.num(3))", "add(z.num(4))"))
        bad = self.tmp / "blocked"
        record = self.tmp / "blocked.json"
        result = command(ZAG, "build", "--checked", self.src, "--json", "-o", bad,
                         "--record", record, env=env, fails="advance did not restore")
        self.assertEqual(json.loads(result)["status"], "failed")
        self.assertIn("Budget.zag", json.loads(result)["error"])
        self.assertFalse(bad.exists())
        self.assertFalse(record.exists())
        self.assertEqual(len(digest.read_text().splitlines()), 1)
        self.assertEqual(command(ZAG, "run", self.src), "Packet copied.\n")
        self.policy.write_text(self.policy.read_text().replace("mul(z.num(5))", "mul(z.num(6))"))
        command(ZAG, "build", "--checked", self.src, "-o", bad)
        self.assertEqual(command(bad), "Packet copied.\n")

    def test_nested_import_changes(self):
        receipt, obj = self.tmp / "verified.json", self.tmp / "out.o"
        command(ZAG, "build", "--checked", self.src, "-c", "-o", obj, "--record", receipt)
        plain = self.tmp / "plain.o"
        command(ZAG, "build", self.src, "-c", "-o", plain)
        self.assertEqual(plain.read_bytes(), obj.read_bytes())
        original = self.leaf.read_bytes()
        self.leaf.write_bytes(original + b"\n// revision with identical code\n")
        candidate = self.tmp / "next"
        command(ZAG, "build", "--checked", self.src, "--against", receipt, "-o", candidate,
                fails="zig_inputs")
        self.assertFalse(candidate.exists())
        self.leaf.write_bytes(original)
        label = self.root / "src/label.txt"
        label.write_text("Next frame")
        command(ZAG, "check", self.src, "--against", receipt, fails="zig_inputs")
        self.assertEqual(command(ZAG, "run", self.src), "Next frame\n")
        command(ZAG, "build", self.src, "-c", "-o", self.leaf, fails="overwrite an input")
        self.assertEqual(self.leaf.read_bytes(), original)
        with subprocess.Popen([ZAG, "build", "--checked", self.src, "-o", candidate],
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True) as child:
            self.assertIn("Zig 0.17.1", child.stdout.readline())
            label.write_text("changed during replay")
            output, _ = child.communicate(timeout=90)
            self.assertIn("input changed during verification: src/label.txt", output)
            self.assertFalse(candidate.exists())
            self.assertNotEqual(child.returncode, 0)

    def test_one_off_bounds_guide(self):
        # The target contains only ordinary Zig sources and an embedded asset.
        app = self.tmp / "original project"
        shutil.copytree(self.root / "src", app / "src")

        def inputs():
            return {p.relative_to(app).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
                    for p in app.rglob("*") if p.is_file()}

        original = inputs()
        guide = (ROOT / "docs/one-off.md").read_text()
        driver = self.tmp / "Check.zag"
        driver.write_text(guide.split("```zig\n", 1)[1].split("```", 1)[0])
        policy = self.tmp / "Frame.zag"
        shutil.copyfile(ROOT / "examples/guillotine/Frame.zag", policy)
        check = (ZAG, "check", driver, "--zig-root", app, "--json")
        result = json.loads(command(*check))
        self.assertEqual(result["status"], "accepted")
        self.assertEqual(result["receipt"]["goals"], ["Zag.Spec.copyAndFrame Zag.Subject.copy"])
        self.assertEqual(result["receipt"]["forwarding"], {"copy": ["src.detail.bytes.transfer"]})
        self.assertEqual(result["receipt"]["zig_inputs"], original)
        self.assertEqual(inputs(), original)

        # Both permissions now cover only the first byte, regardless of n.
        policy.write_text(policy.read_text().replace("i.lt(n)", "i.lt(z.num(1))"))
        rejected = json.loads(command(*check, fails="copyAndFrame: proof not established"))
        self.assertEqual(rejected["status"], "failed")
        self.assertEqual(inputs(), original)

    def test_external_root(self):
        # Neither the driver nor the proof library needs to be inside the project.
        outside = self.tmp / "proof project"
        outside.mkdir()
        external = outside / "driver.zag"
        self.src.rename(external)
        self.policy.rename(outside / "Budget.zag")
        exe = outside / "packet"
        command(ZAG, "build", external, "--zig-root", self.root, "--checked", "-o", exe)
        self.assertEqual(command(exe), "Packet copied.\n")
        self.assertIn(self.leaf, set(watch_inputs(external, self.root)))
        self.assertIn(outside / "Budget.zag", set(watch_inputs(external, self.root)))
        message = command(ZAG, "check", external, fails="cannot find src/packet.zig")
        self.assertIn("driver.zag:1", message)

    def test_reject_unknown_inputs_and_calls(self):
        text = self.src.read_text()
        bad = self.tmp / "bad"
        for before, after, reason in [
            ('"src/packet.zig"', '"../out.zig"', "must stay under"),
            ('"src/packet.zig"', 'selected', "literal/path"),
            ('"src/packet.zig"', '"external_package"', "unsupported package"),
            ('packet.transfer(dst, src, n)', 'packet.transfer(dst, src, n +% 1)', "unsupported instruction"),
        ]:
            with self.subTest(after=after):
                self.src.write_text(text.replace(before, after))
                command(ZAG, "build", "--checked", self.src, "-o", bad, fails=reason)
                self.assertFalse(bad.exists())
        self.src.write_text(text)
        self.leaf.rename(self.root / "real.zig")
        self.leaf.symlink_to(self.root / "real.zig")
        command(ZAG, "check", self.src, fails="without symlinks")

    def test_output_collision(self):
        # A different build wins the destination while proof replay runs.
        exe, receipt = self.tmp / "race", self.tmp / "receipt.json"
        with subprocess.Popen([ZAG, "build", "--checked", self.src, "-o", exe, "--record", receipt],
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True) as child:
            self.assertIn("Zig 0.17.1", child.stdout.readline())
            exe.write_bytes(b"other build")
            child.communicate(timeout=90)
            self.assertNotEqual(child.returncode, 0)
        self.assertEqual(exe.read_bytes(), b"other build")
        self.assertFalse(receipt.exists())
        self.assertFalse(list(self.tmp.glob(".zag-*")))

    def test_source_locations(self):
        self.policy.unlink()
        line = next(i for i, s in enumerate(self.src.read_text().splitlines(), 1) if "Budget.zag" in s)
        command(ZAG, "check", self.src, fails=f"main.zag:{line}: cannot find Budget.zag")
        # A wrapper that permutes operands cannot be treated as an identity.
        self.src.write_text('''const math = @import("math.zig");
export fn diff(a:u32,b:u32) u32 { return math.sub(b,a); }

proof comptime (diff) {
    return &.{};
}
''')
        (self.root / "math.zig").write_text("pub fn sub(a:u32,b:u32) u32 { return a -% b; }\n")
        command(ZAG, "check", self.src, fails="main.zag:4: diff: only direct forwarding")

    def test_link_failure(self):
        exe, receipt = self.tmp / "missing", self.tmp / "missing.json"
        # A successfully proved object can lack an executable entry point.
        src = ROOT / "examples/guillotine/relay.zag"
        command(ZAG, "build", "--checked", src, "-o", exe, "--record", receipt, fails="cc failed")
        self.assertFalse(exe.exists())
        self.assertFalse(receipt.exists())


if __name__ == "__main__":
    unittest.main(verbosity=2)
