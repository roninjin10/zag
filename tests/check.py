"""End-to-end tests. All positive checks invoke real Zig and fresh kernel replay."""

import ctypes
import hashlib
import json
import os
from pathlib import Path
import shutil
import signal
import select
import time
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
ZAG = ROOT / "zag"
sys.path.insert(0, str(ROOT))
from compiler.capture import reflect, Unsupported, text_words


def command(*args, fails=None, env=None):
    p = subprocess.run(args, cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, timeout=120)
    if fails is None:
        if p.returncode:
            raise AssertionError(f"{args} failed\n{p.stdout}")
    elif p.returncode == 0 or fails.lower() not in p.stdout.lower():
        raise AssertionError(f"{args} expected failure containing {fails!r}\n{p.stdout}")
    return p.stdout


class ZagTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.src = self.tmp / "hello.zag"
        self.obj = self.tmp / "checked.o"
        self.receipt = self.tmp / "check.json"
        shutil.copytree(ROOT / "examples/legacy", self.tmp, dirs_exist_ok=True)

    def test_gate_and_erasure(self):
        self.assertEqual(command(ZAG, "run", self.src), "Hello, Zag!\n")
        # Count actual invocations without replacing the compiler.
        wrapper = self.tmp / "zig"
        wrapper.write_text('#!/bin/sh\necho "$1" >> "$LOG"\nexec "$REAL" "$@"\n')
        wrapper.chmod(0o755)
        log = self.tmp / "invocations"
        env = dict(os.environ, REAL=shutil.which("zig"), LOG=str(log),
                   PATH=str(self.tmp) + os.pathsep + os.environ["PATH"])
        report = command(ZAG, "check", self.src, "--record", self.receipt,
                         "--emit-object", self.obj, env=env)
        self.assertIn("kernel replay accepted 5", report)
        self.assertEqual(log.read_text().splitlines().count("build-obj"), 1)
        obj = self.obj.read_bytes()
        data = json.loads(self.receipt.read_text())
        self.assertEqual(hashlib.sha256(obj).hexdigest(), data["object"])
        exe = self.tmp / "hello"
        command("cc", self.obj, "-o", exe)
        self.assertEqual(command(exe), "Hello, Zag!\n")
        self.assertIn("kernel replay accepted 5",
                      command(ZAG, "check", self.src, "--against", self.receipt, env=env))
        command(ZAG, "check", self.src, "--against", self.receipt, fails="stale receipt: compiler")
        command(ZAG, "check", self.src, "--emit-object", self.obj, fails="already exists")
        self.assertEqual(self.obj.read_bytes(), obj)
        # Destroy all proof inputs. The runtime path must be oblivious.
        self.src.write_text(self.src.read_text().split("proof use")[0] + "proof broken;\n")
        (self.tmp / "Copy.lean").unlink()
        plain = self.tmp / "plain.o"
        command(ZAG, "build", self.src, "-c", "-o", plain)
        self.assertEqual(plain.read_bytes(), obj)
        command(ZAG, "build", self.src, "-o", exe)
        self.assertEqual(command(exe), "Hello, Zag!\n")
        command(ZAG, "check", self.src, fails="bad proof directive")

    def test_stale_and_budget(self):
        command(ZAG, "check", self.src, "--record", self.receipt)
        def stale(which):
            command(ZAG, "check", self.src, "--against", self.receipt,
                    "--emit-object", self.obj, fails="stale receipt: " + which)
            self.assertFalse(self.obj.exists())
        old = self.src.read_text()
        self.src.write_text(old + "// change\n")
        stale("source")
        self.src.write_text(old)
        model = self.tmp / "Meter.lean"
        model.write_text(model.read_text() + "\n-- new semantics revision\n")
        stale("libraries")
        command(ZAG, "check", self.src, "--timeout", "0.001",
                "--emit-object", self.obj, fails="unknown")
        self.assertFalse(self.obj.exists())

    def test_edited_during_replay(self):
        with subprocess.Popen([ZAG, "check", self.src, "--emit-object", self.obj],
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True) as child:
            header = child.stdout.readline()
            self.assertIn("Zig 0.17.1", header)
            with (self.tmp / "Copy.lean").open("a") as model:
                model.write("\n-- superseded\n")
            output, _ = child.communicate(timeout=90)
            self.assertNotEqual(0, child.returncode)
            self.assertIn("input changed", output)
            self.assertNotIn("kernel replay accepted", output)
            self.assertFalse(self.obj.exists())

    def test_watch(self):
        with subprocess.Popen([ZAG, "watch", self.src], stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, bufsize=0) as child:
            log = bytearray()

            def until(marker):
                deadline = time.monotonic() + 50
                while marker not in log:
                    ready, _, _ = select.select([child.stdout], [], [], max(0, deadline-time.monotonic()))
                    self.assertTrue(ready, log.decode())
                    data = os.read(child.stdout.fileno(), 16384)
                    self.assertTrue(data, log.decode())
                    log.extend(data)

            try:
                until(b" pending")
                model = self.tmp / "Meter.lean"
                old = model.read_text()
                model.write_text(old + "\nthis does not elaborate\n")
                until(b" failed")
                self.assertNotIn(b"kernel replay accepted", log)
                model.write_text(old)
                until(b" checked")
                self.assertIn(b"kernel replay accepted 5", log)
            finally:
                child.send_signal(signal.SIGINT)
                child.wait(timeout=5)

    def test_changed_program(self):
        old = self.src.read_text()
        for before, after in [("i < n", "i <= n"), ("dst[i] = src[i]", "dst[i] = src[i] +% 1"),
                              ("a +% b", "a -% b")]:
            with self.subTest(after=after):
                self.src.write_text(old.replace(before, after))
                command(ZAG, "check", self.src, "--emit-object", self.obj, fails="lean failed")
                self.assertFalse(self.obj.exists())
        self.src.write_text(old.replace("a +% b", "a ^ b"))
        command(ZAG, "build", self.src, "-c", "-o", self.tmp / "ok.o")
        command(ZAG, "check", self.src, "--emit-object", self.obj, fails="unsupported instruction")
        self.assertFalse(self.obj.exists())

    def test_reject_admissions_and_false_statement(self):
        self.src.write_text('export fn f(x: u32) u32 { return x; }\nproof use "Bad.lean";\n'
                            'proof Bad.claim(f) by exact Bad.arg;\n')
        for proof, reason in [
            ("theorem arg : claim Zag.Subject.f := by sorry", "sorry"),
            ("set_option warningAsError false\ntheorem arg : claim Zag.Subject.f := sorryAx _ true", "forbidden axiom"),
            ("axiom arg : claim Zag.Subject.f", "new axiom"),
            ("theorem arg : claim Zag.Subject.f := by unfold claim; decide", "false"),
            ("theorem arg : True := trivial", "type mismatch"),
        ]:
            with self.subTest(proof=proof):
                (self.tmp / "Bad.lean").write_text(
                    "namespace Bad\ndef claim (p : Zag.Fn) : Prop := p.blocks.length = 4\n" +
                    proof + "\nend Bad\n")
                command(ZAG, "check", self.src, "--emit-object", self.obj, fails=reason)
                self.assertFalse(self.obj.exists())

    def test_native_decide_is_not_a_proof(self):
        self.src.write_text('export fn f(x: u32) u32 { return x; }\nproof use "Bad.lean";\n'
                            'proof Bad.claim(f) by unfold Bad.claim; native_decide;\n')
        (self.tmp / "Bad.lean").write_text(
            "def Bad.claim (p : Zag.Fn) : Prop := p.blocks.length = 1\n")
        command(ZAG, "check", self.src, "--emit-object", self.obj, fails="axiom")
        self.assertFalse(self.obj.exists())

    def test_observation_policy(self):
        for name, count in [("gas", 2), ("arena", 3)]:
            path = self.tmp / (name + ".zag")
            self.assertIn("kernel replay accepted " + str(count), command(ZAG, "check", path))
            self.assertTrue(command(ZAG, "run", path))
        arena = self.tmp / "arena.zag"
        arena.write_text(arena.read_text().replace("AlwaysLive(restoreFirst)", "AlwaysLive(rewindFirst)"))
        command(ZAG, "check", arena, "--emit-object", self.obj, fails="type mismatch")
        self.assertFalse(self.obj.exists())

    def test_decoder(self):
        ir = """target triple = "aarch64-apple-macosx15.0.0-unknown"
@f = alias i32 (i32), ptr @unit.f
define private i32 @unit.f(i32 %0) unnamed_addr #0 {
1:
  %2 = add nuw i32 %0, 1
  ret i32 %2
}"""
        self.assertIn(".add 32 true", reflect(ir, "f"))
        for bad in ["add nsw i32 %0, 1", "add i32 %0, poison", "mul i8 %0, 1",
                    "add i32 %1, 1", "add i32 %0, 4294967296"]:
            with self.assertRaises(Unsupported):
                reflect(ir.replace("add nuw i32 %0, 1", bad), "f")
        with self.assertRaises(Unsupported):
            reflect(ir.replace("ret i32 %2", "br label %99"), "f")
        with self.assertRaises(Unsupported):
            reflect(ir.replace("ptr @unit.f", "ptr @unit.g"), "f")

    def test_differential(self):
        command(ZAG, "build", self.src, "-c", "-o", self.obj)
        self.assertEqual(len(text_words(self.obj.read_bytes(), "plus")), 2)
        with self.assertRaisesRegex(Unsupported, "relocation"):
            text_words(self.obj.read_bytes(), "main")
        dylib = self.tmp / "hello.dylib"
        command("cc", "-dynamiclib", self.obj, "-o", dylib)
        native = ctypes.CDLL(str(dylib))
        native.plus.argtypes = [ctypes.c_uint32, ctypes.c_uint32]
        native.plus.restype = ctypes.c_uint32
        native.copy.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_size_t]
        native.copy.restype = None
        script = self.tmp / "Diff.lean"
        script.write_text(command(ZAG, "reflect", self.src) + (ROOT / "tests/Diff.lean").read_text())
        (self.tmp / "lean-toolchain").write_text((ROOT / "lean-toolchain").read_text())
        lines = command("lean", "-j2", script).splitlines()
        results = []
        for n in range(17):
            src = (ctypes.c_uint8 * 16)(*(i*13+2 for i in range(16)))
            dst = (ctypes.c_uint8 * 18)(*([251]*18))
            native.copy(ctypes.byref(dst, 1), src, n)
            results.append(list(dst))
        for a in [0, 1, 255, 2147483648, 4294967295]:
            for b in [0, 1, 255, 2147483648, 4294967295]:
                results.append(native.plus(a, b))
        self.assertEqual([json.loads(line) for line in lines], results)


if __name__ == "__main__":
    unittest.main(verbosity=2)
