#!/usr/bin/env python3
"""Install a private Zag checkout or extracted package without changing shell settings."""
import argparse
import io
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parents[1]
REVISION = r"[0-9a-f]{40}"
PAYLOAD = ("zag", ".zigversion", "lean-toolchain", "compiler", "lib", "templates",
           "tools/install.py", "docs/install.md", "docs/learn.md", "docs/authoring.md",
           "docs/projects.md", "docs/pixel.md", "examples/pixel", "examples/project", "examples/fee", "examples/policies",
           "docs/ownership.md", "examples/ownership", "examples/start.zag",
           "docs/air.md", "docs/air-scope.md", "examples/guillotine/Air.zag", "examples/guillotine/Native.zag",
           "examples/guillotine/LICENSE", "examples/guillotine/air-v3.json.gz", "examples/guillotine/evmc-air.json.gz",
           "examples/guillotine/evmc-callers.json.gz", "examples/guillotine/Shared.zag",
           "examples/guillotine/Host.zag", "docs/host-abi.md", "docs/air-access.md",
           "examples/guillotine/shared-air.json.gz", "examples/guillotine/shared-callers.json.gz",
           "tools/build-air", "tools/patch.py", "tools/air_focus.py", "tools/air_access.zig", "tools/guillotine_air.py", "tools/guillotine_modules.zig",
           "docs/accum-regions.md", "docs/entry-regions.md", "docs/operand-regions.md",
           "docs/foreign-regions.md", "docs/schedule-regions.md", "docs/caller-regions.md",
           "docs/view-regions.md", "docs/stackops-regions.md", "docs/fusion-regions.md",
           "docs/regions.md", "docs/word-regions.md", "docs/stack-regions.md",
           "docs/search-regions.md", "docs/reservation-regions.md", "docs/pool-regions.md",
           "docs/handler-regions.md", "docs/guard-regions.md", "docs/depth-regions.md",
           "docs/tier0-regions.md", "docs/pad-regions.md", "docs/code-store-regions.md", "docs/evmc-regions.md",
           "docs/baseline-regions.md", "docs/bytecode-regions.md",
           "docs/safe.md", "docs/safety-proofs.md", "examples/safe", "examples/safety-proofs")
LAUNCHER = """#!/bin/sh
set -eu
here=$(/bin/realpath "$0")
here=${here%/*}
export PATH="$here/bin:$PATH" PYTHONDONTWRITEBYTECODE=1 ZAG_LAUNCHER="$0"
exec "$here/bin/python3" "$here/zag" "$@"
"""


def revision_at(directory):
    revision = (directory / "ZAG-REVISION").read_text().strip()
    if not re.fullmatch(REVISION, revision):
        raise ValueError(f"invalid Zag revision in {directory}")
    return revision


def replace_link(link, target):
    with tempfile.TemporaryDirectory(dir=link.parent) as tmp:
        new = Path(tmp) / "new"
        new.symlink_to(target)
        os.replace(new, link)


def verify(directory, revision):
    output = subprocess.check_output([directory / "launch", "--version"], cwd=directory, text=True)
    if revision not in output:
        raise ValueError("driver did not report the packaged revision")


def stage(store):
    # Both paths install the very same Git snapshot. No Git needed in a package.
    with tempfile.TemporaryDirectory(dir=store) as tmp:
        if not (ROOT / "ZAG-REVISION").exists():
            from package import snapshot
            revision, data = snapshot(PAYLOAD)
            with tarfile.open(fileobj=io.BytesIO(data)) as archive:
                archive.extractall(tmp, filter="data")
            source = Path(tmp) / "zag"
        else:
            source = ROOT
            revision = revision_at(source)
        release = store / revision
        if not release.exists():
            staged = Path(tmp) / "install"
            staged.mkdir()
            for name in (*PAYLOAD, "ZAG-REVISION"):
                if (source / name).is_dir():
                    if (source / name) in staged.parents:
                        raise ValueError("choose a prefix outside the runtime directories")
                    shutil.copytree(source / name, staged / name, ignore=shutil.ignore_patterns("__pycache__"))
                else:
                    (staged / name).parent.mkdir(exist_ok=True)
                    shutil.copy2(source / name, staged / name)
            (staged / "bin").mkdir()
            (staged / "bin/python3").symlink_to(sys.executable)
            (staged / "launch").write_text(LAUNCHER)
            (staged / "launch").chmod(0o755)
            # Check the entry point before making this the active installation.
            verify(staged, revision)
            staged.rename(release)
        elif revision_at(release) != revision:
            raise ValueError(f"unexpected contents in {release}")
        else:
            replace_link(release / "bin/python3", sys.executable)
            verify(release, revision)
        return revision


def install(prefix, rollback=False, uninstall=False):
    prefix = prefix.expanduser().resolve()
    link = prefix / "bin/zag"
    store = prefix / "lib/zag"
    previous = store / "previous"
    current = None
    if os.path.lexists(link):
        match = link.is_symlink() and re.fullmatch(rf"\.\./lib/zag/({REVISION})/launch", os.readlink(link))
        if not match or revision_at(store / match[1]) != match[1]:
            raise ValueError(f"refusing to replace {link}. Choose another --prefix.")
        current = match[1]
    if uninstall:
        if current:
            link.unlink()
        print(f"Launcher removed. Retained versions in {store}. Your projects are unchanged.")
        return
    if os.path.lexists(previous) and not (previous.is_symlink() and re.fullmatch(REVISION, os.readlink(previous))):
        raise ValueError(f"unexpected file at {previous}")
    if rollback:
        if not current or not previous.is_symlink():
            raise ValueError("no previous Zag installation to restore")
        revision = os.readlink(previous)
        if revision_at(store / revision) != revision:
            raise ValueError("previous revision does not match the installation")
        verify(store / revision, revision)
    else:
        store.mkdir(parents=True, exist_ok=True)
        revision = stage(store)
    link.parent.mkdir(parents=True, exist_ok=True)
    target = f"../lib/zag/{revision}/launch"
    if not current:
        link.symlink_to(target)
    elif current != revision:
        replace_link(previous, current)
        replace_link(link, target)
    cli = shlex.quote(str(link))
    print(f"Zag {revision}\n  {cli} doctor\n  {cli} init counter")
    if shutil.which("zag") != str(link):
        print(f'Use the path above or add this to your shell profile once:\n  export PATH={shlex.quote(str(link.parent))}:"$PATH"')


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prefix", type=Path, default=Path.home() / ".local",
                        help="install bin/zag and lib/zag here (default ~/.local)")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--rollback", action="store_true", help="switch to the previous installation")
    mode.add_argument("--uninstall", action="store_true", help="remove the launcher and retain the versions")
    options = parser.parse_args()
    if sys.version_info < (3, 12):
        sys.exit("zag install: run with Python 3.12 or newer")
    try:
        install(options.prefix, options.rollback, options.uninstall)
    except (OSError, ValueError, tarfile.TarError, subprocess.CalledProcessError) as error:
        sys.exit(f"zag install: {error}")
