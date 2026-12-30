"""Real watch clients for correctness checks and save-to-result timings."""
import json
import os
from pathlib import Path
import re
import select
import shutil
import signal
import subprocess
import tempfile
import time
import unittest

from check import ROOT, ZAG, command
from compiler.session import Session


def save(path, text):
    new = path.with_name(path.name + ".new")
    new.write_text(text)
    new.replace(path)


class Watch:
    def __init__(self, source, *args, driver=ZAG, env=None):
        self.start = time.monotonic()
        self.proc = subprocess.Popen([driver, "watch", source, *args], stdout=subprocess.PIPE,
                                     stderr=subprocess.STDOUT, env=env, bufsize=0)
        self.buffer = b""

    def close(self):
        if self.proc.poll() is None:
            self.proc.send_signal(signal.SIGINT)
        try:
            self.proc.wait(timeout=5)
        finally:
            self.proc.stdout.close()
        if self.proc.returncode != 130:
            raise AssertionError(f"watch exited with {self.proc.returncode}")

    def until(self, marker):
        deadline = time.monotonic() + 60
        pattern = re.compile(marker, re.MULTILINE)
        while not (m := pattern.search(self.buffer)):
            ready, _, _ = select.select([self.proc.stdout], [], [], max(0, deadline-time.monotonic()))
            if not ready or not (data := os.read(self.proc.stdout.fileno(), 65536)):
                raise AssertionError(f"missing {marker!r} in {self.buffer.decode()}")
            self.buffer += data
        report, self.buffer = self.buffer[:m.end()], self.buffer[m.end():]
        return report.decode()

    def result(self, status, marker):
        report = self.until(rb"^[0-9a-f]{12} (?:checked|failed)[^\n]*\n")
        elapsed = round((time.monotonic() - self.start) * 1000)
        if status not in report.splitlines()[-1] or marker not in report:
            raise AssertionError(report)
        if status == "failed" and "kernel replay accepted" in report:
            raise AssertionError(report)
        return report, elapsed

    def edit(self, path, text, status, marker):
        self.start = time.monotonic()
        save(path, text)
        return self.result(status, marker)


class Edits(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name).resolve()
        self.src = self.dir / "demo.zag"
        self.starter = (ROOT / "examples/start.zag").read_text()
        self.src.write_text(self.starter)

    def watch(self, *args, env=None):
        w = Watch(self.src, *args, env=env)
        self.addCleanup(w.close)
        return w

    def test_same_worker_fresh_proofs_and_separate_gate(self):
        log = self.dir / "invocations"
        wrapper = self.dir / "lean"
        wrapper.write_text('#!/bin/sh\necho "$*" >> "$LOG"\nexec "$REAL_LEAN" "$@"\n')
        wrapper.chmod(0o755)
        env = dict(os.environ, LOG=str(log), REAL_LEAN=shutil.which("lean"),
                   PATH=str(self.dir) + os.pathsep + os.environ["PATH"])
        w = self.watch(env=env)
        report, _ = w.result("checked", "kernel replay accepted 1")
        self.assertIn("checked · session only", report)
        report, _ = w.edit(self.src, self.starter.replace("a.add(b)", "a.mul(b)"),
                           "failed", "wrapping: proof not established")
        self.assertIn("previous result invalid", report)
        self.assertIn("z.refl", report)
        w.edit(self.src, self.starter.replace("z.refl", "z.missing"),
               "failed", "comptime evaluation failed")
        w.edit(self.src, self.starter.replace("+%", "-%"), "failed", "proof not established")
        w.edit(self.src, self.starter.replace("proof comptime", "proof broken"),
               "failed", "bad proof directive")
        self.src.unlink()
        w.result("failed", "demo.zag")
        w.edit(self.src, self.starter, "checked", "kernel replay accepted 1")
        self.assertEqual(log.read_text().count("--run Worker.lean"), 1)
        self.assertNotIn("--run Replay.lean", log.read_text())
        self.assertEqual(list(self.dir.glob("*.o")), [])
        command(ZAG, "check", self.src, "--emit-object", self.dir / "gate.o", env=env)
        self.assertIn("-o Proof.olean", log.read_text())
        self.assertIn("--run Replay.lean", log.read_text())
        self.assertTrue((self.dir / "gate.o").is_file())

    def test_import_graph(self):
        app = self.dir / "app"
        shutil.copytree(ROOT / "examples/project", app)
        # Driver and proof modules live outside the Zig project.
        self.src.write_text((app / "main.zag").read_text())
        policy = self.dir / "Budget.zag"
        original = (app / policy.name).read_text()
        policy.write_text(original)
        w = self.watch("--zig-root", app)
        w.result("checked", "kernel replay accepted 1")
        leaf = app / "src/detail/bytes.zig"
        code = leaf.read_text()
        w.edit(leaf, code.replace("pos < length", "pos <= length"),
               "failed", "fivePerByte: proof not established")
        w.edit(leaf, code, "checked", "kernel replay accepted 1")
        asset = app / "src/label.txt"
        asset.unlink()
        w.result("failed", "cannot find label.txt")
        w.edit(asset, "updated", "checked", "kernel replay accepted 1")
        # Change the graph itself, then edit a newly referenced file.
        w.edit(policy, 'pub const Nested = @import("Nested.zag");', "failed", "cannot find Nested.zag")
        nested = self.dir / "Nested.zag"
        nested.write_text(original)
        w.result("failed", "comptime evaluation failed")
        w.edit(self.src, self.src.read_text().replace('Budget.zag"){}', 'Budget.zag").Nested{}'),
               "checked", "kernel replay accepted 1")
        w.edit(nested, original.replace("add(z.num(3))", "add(z.num(4))"),
               "failed", "advance did not restore")
        w.edit(nested, original, "checked", "kernel replay accepted 1")

    def test_cancel_in_flight(self):
        # Put the first worker behind a deterministic barrier, then replace
        # its input before it can run. No timing race with actual proof cost.
        pid = self.dir / "worker"
        wrapper = self.dir / "lean"
        wrapper.write_text("""#!/bin/sh
if [ ! -f "$PID_FILE" ]; then
    echo $$ > "$PID_FILE"
    exec sleep 60
fi
exec "$REAL_LEAN" "$@"
""")
        wrapper.chmod(0o755)
        env = dict(os.environ, PID_FILE=str(pid), REAL_LEAN=shutil.which("lean"),
                   PATH=str(self.dir) + os.pathsep + os.environ["PATH"])
        w = self.watch(env=env)
        w.until(b" captured ")
        deadline = time.monotonic() + 10
        while not pid.exists() and time.monotonic() < deadline:
            time.sleep(0.01)
        self.assertTrue(pid.is_file())
        report, _ = w.edit(self.src, self.starter.replace("a.add(b)", "a.mul(b)"),
                           "failed", "proof not established")
        self.assertNotIn(" checked", report)
        with self.assertRaises(ProcessLookupError):
            os.kill(int(pid.read_text()), 0)
        w.edit(self.src, self.starter, "checked", "kernel replay accepted 1")

    def test_no_declarations_leak(self):
        data = json.loads(command(ZAG, "reflect", self.src, "--session"))
        s = Session(self.dir)
        self.addCleanup(s.close)

        def verify(script, goals):
            return s.check(script, goals, data["spans"], lambda: None)

        script, goals = data["script"], data["goals"]
        self.assertEqual(verify(script, goals), "kernel replay accepted 1")
        proc = s.proc
        # Removing the theorem entirely cannot reuse the last edit's proof.
        with self.assertRaisesRegex(ValueError, "missing proof"):
            verify(script.split("theorem Zag.checked0")[0], goals)
        with self.assertRaisesRegex(ValueError, "statement mismatch"):
            verify(script, ["Zag.Spec.other Zag.Subject.plus"])
        self.assertEqual(verify(script, goals), "kernel replay accepted 1")
        self.assertIs(s.proc, proc)


if __name__ == "__main__":
    unittest.main(verbosity=2)
