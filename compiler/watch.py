"""Discard stale generations, including diagnostics from a superseded Lean process."""
import hashlib
import os
from pathlib import Path
import signal
import subprocess
import tempfile
import time

from .comptime import IMPORT


def snapshot(source, use):
    source = source.resolve()
    h = hashlib.sha256()

    def consume(path):
        try:
            data = path.read_bytes()
        except OSError as e:
            data = str(e).encode()
        h.update(hashlib.sha256(data).digest())
        return data

    seen = set()

    def visit(path):
        seen.add(path)
        text = consume(path).decode(errors="replace")
        for lib in IMPORT.findall(text):
            child = (path.parent / lib).resolve()
            if source.parent in child.parents and child not in seen:
                visit(child)
        return text

    for line in visit(source).splitlines():
        match = use.fullmatch(line.strip())
        if match:
            path = (source.parent / match[1]).resolve()
            if source.parent in path.parents:
                consume(path)
    return h.hexdigest()


def check_once(source, use, driver, generation):
    with tempfile.TemporaryDirectory(prefix="zag-edit-") as tmp, tempfile.TemporaryFile() as log:
        child = subprocess.Popen([driver, "check", source], stdout=log, stderr=subprocess.STDOUT,
                                 start_new_session=True, env=dict(os.environ, TMPDIR=tmp))
        try:
            while child.poll() is None:
                if snapshot(source, use) != generation:
                    return
                time.sleep(0.04)
            log.seek(0)
            report = log.read().decode(errors="replace")
            if snapshot(source, use) == generation:
                print(report, end="", flush=True)
                status = "checked" if child.returncode == 0 else "failed"
                print(f"{generation[:12]} {status}", flush=True)
                return generation
        finally:
            if child.poll() is None:
                try:
                    os.killpg(child.pid, signal.SIGTERM)
                except ProcessLookupError:
                    pass
                child.wait()


def watch(source: Path, use, driver):
    try:
        previous = None
        while True:
            version = snapshot(source, use)
            if version != previous:
                print(f"{version[:12]} pending", flush=True)
                previous = check_once(source, use, driver, version)
            time.sleep(0.04)
    except KeyboardInterrupt:
        return 130
