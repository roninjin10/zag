#!/usr/bin/env python3
"""Package an exact, clean Zag checkout. No network or external archiver."""
import argparse
import gzip
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def snapshot(paths):
    def git(*args):
        return subprocess.check_output(["git", "-C", ROOT, *args])

    revision = git("rev-parse", "--verify", "HEAD").decode().strip()
    if git("status", "--porcelain", "--untracked-files=normal"):
        raise ValueError("use a clean checkout and write the package outside it")
    # Include whole tracked runtime directories, never generated files or caches.
    archive = git("-c", "tar.umask=0022", "archive", "--format=tar", "--prefix=zag/",
                  f"--add-virtual-file=zag/ZAG-REVISION:{revision}", revision, "--",
                  *paths)
    return revision, archive


def package(output):
    from install import PAYLOAD
    revision, archive = snapshot(PAYLOAD)
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        payload = Path(tmp) / "archive"
        with payload.open("wb") as out:
            with gzip.GzipFile(filename="", fileobj=out, mode="wb", mtime=0, compresslevel=9) as stream:
                stream.write(archive)
        checksum = hashlib.sha256(payload.read_bytes()).hexdigest()
        digest = Path(tmp) / "digest"
        digest.write_text(f"{checksum}  {output.name}\n")
        # Publish only complete files and never overwrite a prior handoff.
        os.link(payload, output)
        try:
            os.link(digest, output.with_name(output.name + ".sha256"))
        except OSError:
            output.unlink()
            raise
    print(f"Zag {revision}\n{output}\nSHA-256 {checksum}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, metavar="OUTPUT.tar.gz")
    try:
        package(parser.parse_args().output)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"zag package: {error}")
