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
import zipfile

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
    return revision, checksum


def preview(directory):
    """One private handoff folder with a byte-reproducible transport ZIP."""
    with tempfile.TemporaryDirectory(dir=directory.parent) as tmp:
        stage = Path(tmp)
        output = stage / "zag.tar.gz"
        revision, checksum = package(output)
        guide = subprocess.check_output(
            ["git", "-C", ROOT, "show", revision + ":tools/start-here.md"], text=True)
        start = stage / "START-HERE.md"
        start.write_text(guide.replace("@REVISION@", revision).replace("@SHA256@", checksum))
        name = "Zag-Preview-" + revision[:7]
        bundle = stage / (name + ".zip")
        files = (start, output, stage / "zag.tar.gz.sha256")
        with zipfile.ZipFile(bundle, "x") as archive:
            for file in files:
                entry = zipfile.ZipInfo(name + "/" + file.name)
                entry.external_attr = 0o100644 << 16
                archive.writestr(entry, file.read_bytes())
        directory.mkdir()
        for file in (*files, bundle):
            os.link(file, directory / file.name)
        print(f"ZIP {directory / bundle.name}\nZIP SHA-256 {hashlib.sha256(bundle.read_bytes()).hexdigest()}")
        return revision, checksum


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--preview", action="store_true",
                        help="create a new directory with setup notes, archive, checksum and ZIP")
    parser.add_argument("output", type=Path, metavar="OUTPUT", help="archive path or new preview directory")
    args = parser.parse_args()
    try:
        revision, checksum = (preview if args.preview else package)(args.output)
        print(f"Zag {revision}\n{args.output}\nArchive SHA-256 {checksum}")
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"zag package: {error}")
