"""Watch a whole input graph. Superseded generations publish no result."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

from .capture import require
from .project import watch_inputs
from .session import POLL, ROOT, TIMEOUT, WORKER, Session, stop


class Superseded(Exception):
    pass


def stamp(path):
    try:
        st = path.stat()
        return st.st_ino, st.st_ctime_ns, st.st_mtime_ns, st.st_size
    except OSError as e:
        return (e.errno,)


class Revision:
    def __init__(self, source, use):
        self.source = source = source.resolve()
        self.use = use
        paths = {source, WORKER, ROOT / "lean-toolchain", ROOT / ".zigversion",
                 ROOT / "lib/Core.lean", ROOT / "lib/Exec.lean", ROOT / "lib/Replay.lean",
                 ROOT / "lib/proof.zig"}
        paths.update(watch_inputs(source))
        try:
            lines = source.read_bytes().splitlines()
        except OSError:
            lines = []
        header = next((line for line in lines if line.startswith(b"proof ")), b"")
        self.comptime = header.startswith(b"proof comptime")
        for raw in lines:
            if match := use.fullmatch(raw.decode(errors="replace").strip()):
                path = (source.parent / match[1]).resolve()
                if source.parent in path.parents:
                    paths.add(path)

        self.stamps = {p: stamp(p) for p in paths}
        self.digests = {}
        h = hashlib.sha256()
        for path in sorted(paths):
            try:
                digest = hashlib.sha256(path.read_bytes()).hexdigest()
            except OSError as e:
                digest = f"unreadable:{e.errno}"
            self.digests[path] = digest
            h.update(os.fsencode(path) + b"\0" + digest.encode() + b"\0")
        self.version = h.hexdigest()

    def changed(self):
        return any(stamp(p) != old for p, old in self.stamps.items())

    def guard(self):
        if self.changed():
            raise Superseded

    def validate(self, data):
        # Match the actual files used by the compiler to this generation,
        # including nested imports. Never silently omit an untracked input.
        root = Path(os.environ.get("ZAG_WATCH_ZIG_ROOT") or self.source.parent).expanduser().resolve()
        require(data["source"] == self.digests[self.source], "stale: source changed")
        for key, base in (("libraries", self.source.parent), ("zig_inputs", root), ("bundled", ROOT)):
            for name, digest in data[key].items():
                require(self.digests.get(base / name) == digest,
                        f"stale or unwatched input: {name}. Run zag check.")


def snapshot(source, use):
    return Revision(source, use).version


def run_driver(driver, revision):
    args = ["reflect", revision.source, "--session"] if revision.comptime else ["check", revision.source]
    with tempfile.TemporaryDirectory(prefix="zag-edit-") as tmp, tempfile.TemporaryFile() as log:
        child = subprocess.Popen([driver, *args], stdout=log, stderr=subprocess.STDOUT,
                                 start_new_session=True, env=dict(os.environ, TMPDIR=tmp))
        try:
            deadline = time.monotonic() + TIMEOUT * (1 if revision.comptime else 3)
            while child.poll() is None:
                revision.guard()
                require(time.monotonic() < deadline, "unknown (watch capture timed out)")
                try:
                    child.wait(timeout=POLL)
                except subprocess.TimeoutExpired:
                    pass
            log.seek(0)
            report = log.read().decode(errors="replace").strip()
            require(child.returncode == 0, report or f"zag exited with status {child.returncode}")
            return report
        finally:
            stop(child)


def check_once(driver, revision, session, initial):
    started = time.monotonic()
    tag = revision.version[:12]
    notice = revision.source.name if initial else "previous result invalid"
    print(f"{tag} pending · {notice}", flush=True)
    try:
        report = run_driver(driver, revision)
        if revision.comptime:
            data = json.loads(report)
            revision.validate(data)
            revision.guard()
            for _, label in data["spans"]:
                print(f"  goal  {label}", flush=True)
            captured = round((time.monotonic() - started) * 1000)
            print(f"{tag} captured · {captured} ms · checking model claims", flush=True)
            report = session.check(data["script"], data["goals"], data["spans"], revision.guard)
        status = "checked · session only" if revision.comptime else "checked"
    except (OSError, ValueError, KeyError, TypeError) as e:
        report, status = str(e), "failed"

    revision.guard()
    if snapshot(revision.source, revision.use) != revision.version:
        raise Superseded
    revision.guard()
    elapsed = round((time.monotonic() - started) * 1000)
    print(f"{report}\n{tag} {status} · {elapsed} ms", flush=True)


def watch(source: Path, use, driver):
    with tempfile.TemporaryDirectory(prefix="zag-session-") as tmp:
        session = Session(Path(tmp))
        initial = True
        try:
            while True:
                revision = Revision(source, use)
                try:
                    check_once(driver, revision, session, initial)
                except Superseded:
                    continue
                finally:
                    initial = False
                while not revision.changed():
                    time.sleep(POLL)
        except KeyboardInterrupt:
            return 130
        finally:
            session.close()
