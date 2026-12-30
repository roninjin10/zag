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

    def test_program(self):
        exe = self.tmp / "demo"
        log = json.loads(command(ZAG, "build", self.src, "--checked", "-o", exe, "--json"))
        self.assertEqual(log["status"], "accepted")
        self.assertEqual(log["receipt"]["forwarding"], {"send": ["src.detail.bytes.transfer"]})
        self.assertEqual(log["artifact_sha256"], hashlib.sha256(exe.read_bytes()).hexdigest())
        self.assertEqual(command(exe), "Packet copied.\n")
        self.assertEqual(command(ZAG, "run", self.src), command(exe))


if __name__ == "__main__":
    unittest.main(verbosity=2)
