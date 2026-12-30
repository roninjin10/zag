"""One read-only Lean session per watch. No object or receipt publication."""
import json
import os
from pathlib import Path
import select
import shutil
import signal
import subprocess
import time

from .capture import require
from .comptime import diagnose

ROOT = Path(__file__).resolve().parents[1]
WORKER = ROOT / "compiler/session/Worker.lean"
POLL = 0.020
TIMEOUT = 90

# Replace *only* the standalone checker's file-loading prologue. Keep its
# declaration checks, replay, expected statements and axiom audit verbatim.
# A change to the entry point requires an explicit update here.
LOADER = '''def main (goals : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (m, _) ← readModuleData "Proof.olean"
  let base ← importModules #[{module := `Init}] {}
'''
REPLAY = "def replay (goals : List String) (m : ModuleData) (base : Environment) : IO Unit := do\n"


def stop(proc):
    """Cancel the whole isolated tool invocation, including compiler children."""
    if proc.poll() is None:
        try:
            os.killpg(proc.pid, signal.SIGTERM)
            proc.wait(timeout=1)
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
    proc.wait()


def backend():
    lib = ROOT / "lib"
    core = (lib / "Core.lean").read_text() + (lib / "Exec.lean").read_text()
    checker = (lib / "Replay.lean").read_text()
    require(checker.count(LOADER) == 1, "watch replay interface changed. Run zag check.")
    worker = "import Lean.Elab.Frontend\n" + checker.replace(LOADER, REPLAY) + "\n" + WORKER.read_text()
    pin = (ROOT / "lean-toolchain").read_text().strip()
    require(":v" in pin, "invalid lean-toolchain pin")
    return core, worker, pin


class Session:
    def __init__(self, work):
        self.work = work
        self.proc = None
        self.sequence = 0

    def close(self):
        if self.proc is not None:
            stop(self.proc)
            self.proc.stdin.close()
            self.proc.stdout.close()
            self.proc = None

    def start(self, inputs):
        self.close()
        core, worker, pin = self.inputs = inputs
        (self.work / "Core.lean").write_text(core)
        (self.work / "Worker.lean").write_text(worker)
        (self.work / "lean-toolchain").write_text(pin + "\n")
        lean = shutil.which("lean")
        require(lean, "missing lean on PATH (see README.md)")
        env = {k: v for k, v in os.environ.items() if k not in ("LEAN_PATH", "LEAN_SRC_PATH")}
        self.proc = subprocess.Popen(
            [os.path.abspath(lean), "-j2", "--run", "Worker.lean", pin.split(":v")[1]],
            cwd=self.work, env=env, start_new_session=True, stdin=subprocess.PIPE,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, bufsize=0)

    def request(self, proof, goals, guard):
        # Send only a short notification through the pipe. A large proof must
        # never block the watcher's cancellation loop while Lean starts.
        self.sequence += 1
        token = str(self.sequence)
        data = json.dumps(dict(id=token, proof=proof, goals=goals))
        (self.work / "Request.json").write_text(data)
        self.proc.stdin.write((token + "\n").encode())
        deadline = time.monotonic() + TIMEOUT
        out = self.proc.stdout
        buf = bytearray()
        while not buf.endswith(b"\n"):
            guard()
            require(time.monotonic() < deadline, "unknown (watch verification timed out)")
            if select.select([out], [], [], POLL)[0]:
                chunk = os.read(out.fileno(), 65536)
                require(chunk, "Lean worker stopped. Run zag check. " + buf[:600].decode(errors="replace"))
                buf.extend(chunk)
        try:
            response = json.loads(buf)
        except ValueError as e:
            raise ValueError("Lean worker failed\n" + buf[:1200].decode(errors="replace")) from e
        require(isinstance(response, dict) and response.get("id") == token, "stale watch response")
        return response

    def check(self, script, goals, spans, guard):
        inputs = backend()
        core = inputs[0]
        require(script.startswith(core + "\n"), "stale: proof runtime changed")
        # Preserve the line numbers used by the existing source diagnostics.
        proof = "\n" * core.count("\n") + script[len(core):]
        if self.proc is None or self.proc.poll() is not None or self.inputs != inputs:
            self.start(inputs)
        try:
            response = self.request(proof, goals, guard)
        except BaseException:
            # In particular, an abandoned reply must never reach the next edit.
            self.close()
            raise
        if "error" in response:
            raise ValueError(diagnose(response["error"], spans, script.encode()))
        ack = f"kernel replay accepted {len(goals)}"
        require(goals and response.get("ok", "").strip() == ack, "missing replay acknowledgement")
        return ack
