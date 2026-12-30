"""Exercise the public onboarding commands from outside a clean checkout."""
import hashlib
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch
from session import Watch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler.onboard import dispatch

ZAG = ROOT / "zag"
PYTHON = sys.executable
MESSAGE = "Two half turns landed on zero."


class Onboarding(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="zag setup ")
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name).resolve()
        self.env = dict(os.environ, GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1")

    def command(self, *args, fail=None, env=None):
        result = subprocess.run(args, cwd=self.work, env=env or self.env, timeout=150,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if fail is None:
            self.assertEqual(result.returncode, 0, (args, result.stdout))
        else:
            self.assertNotEqual(result.returncode, 0, args)
            self.assertIn(fail, result.stdout)
            self.assertNotIn("Traceback", result.stdout)
        return result.stdout

    def test_arguments_and_no_overwrites(self):
        self.assertEqual(self.command(ZAG, "version"), self.command(ZAG, "--version"))
        for args in [("init",), ("version", "extra"), ("doctor", "no"), ("init", "a", "b")]:
            self.command(ZAG, *args, fail="usage:")
        target = self.work / "empty"
        target.mkdir()
        link = self.work / "pointer"
        link.symlink_to(target)
        self.command(ZAG, "init", link, fail="already exists")
        keep = target / ".keep"
        keep.write_text("mine")
        self.command(ZAG, "init", target, fail="already exists")
        self.command(ZAG, "init", keep, fail="already exists")
        self.assertEqual(list(target.iterdir()), [keep])
        self.assertEqual(keep.read_text(), "mine")
        keep.unlink()
        self.command(ZAG, "init", target)
        (target / "main.zag").write_text("my edits")
        self.command(ZAG, "init", target, fail="already exists")
        self.assertEqual((target / "main.zag").read_text(), "my edits")

    def clean_env(self):
        home = self.work / "new home"
        home.mkdir()
        return dict(self.env, PATH="/usr/bin:/bin", HOME=str(home),
                    ELAN_HOME=str(home / ".elan"), MISE_DATA_DIR=str(home / "mise"))

    def test_missing_and_wrong_tools(self):
        env = self.clean_env()
        doctor = (PYTHON, ZAG, "doctor")
        missing = self.command(*doctor, env=env, fail="elan toolchain install")
        self.assertIn("zig-0.17.1", missing)
        self.assertNotIn("Ready", missing)
        for name in ("zig", "lean"):
            tool = self.work / name
            tool.write_text("#!/bin/sh\necho 1.0.0\n")
            tool.chmod(0o755)
        env["PATH"] = str(self.work) + ":" + env["PATH"]
        wrong = self.command(*doctor, env=env, fail="need 0.17.1, got 1.0.0")
        self.assertIn("need leanprover/lean4:v4.35.0", wrong)
        self.assertIn("export PATH=", wrong)
        (self.work / "elan").hardlink_to(self.work / "lean")
        self.command(*doctor, env=env, fail="skipped tool manager proxy")

    def fixture(self):
        # Isolate commits, upgrades and deliberate edits from the developer's tree.
        source = self.work / "private checkout"
        source.mkdir()
        for name in ("compiler", "lib", "templates", "tools", "docs"):
            shutil.copytree(ROOT / name, source / name,
                            ignore=shutil.ignore_patterns("__pycache__", "*.olean*", ".DS_Store"))
        for name in ("zag", ".zigversion", "lean-toolchain", ".gitignore"):
            shutil.copy2(ROOT / name, source)
        self.command("git", "-C", source, "init", "-q")
        self.commit(source)
        return source

    def commit(self, source):
        self.command("git", "-C", source, "add", ".")
        self.command("git", "-C", source, "-c", "user.name=Fixture", "-c", "user.email=test@example.invalid",
                     "commit", "-qm", "Isolated onboarding test")
        return self.command("git", "-C", source, "rev-parse", "HEAD").strip()

    def test_upgrade_and_rollback(self):
        source = self.fixture()
        before = self.command("git", "-C", source, "rev-parse", "HEAD").strip()
        prefix = self.work / "user prefix"
        launcher = prefix / "bin/zag"
        install = (PYTHON, source / "tools/install.py", "--prefix", prefix)
        launcher.parent.mkdir(parents=True)
        launcher.write_text("another tool")
        self.command(*install, fail="refusing to replace")
        self.assertEqual(launcher.read_text(), "another tool")
        launcher.unlink()
        self.command(*install)
        self.command(*install, "--rollback", fail="no previous")
        self.command(launcher, "init", "saved")
        sample = self.work / "saved/main.zag"
        original = sample.read_bytes()
        template = source / "templates/starter/README.md"
        template.write_text("Next version\n")
        self.command(*install, fail="clean checkout")
        self.assertIn(before, self.command(launcher, "version"))
        after = self.commit(source)
        self.command(*install)
        self.command(*install)
        self.assertIn(after, self.command(launcher, "--version"))
        self.command(launcher, "init", "next")
        self.assertEqual((self.work / "next/README.md").read_text(), "Next version\n")
        self.assertIn("kernel replay accepted 1", self.command(launcher, "check", sample))
        self.command(*install, "--rollback")
        self.assertIn(before, self.command(launcher, "version"))
        self.assertIn(MESSAGE, self.command(launcher, "run", sample))
        self.command(*install, "--uninstall")
        self.assertFalse(os.path.lexists(launcher))
        self.assertEqual(sample.read_bytes(), original)

    def test_offline_package_and_repair(self):
        source = self.fixture()
        package = (PYTHON, source / "tools/package.py")
        tar = self.work / "zag package.tar.gz"
        self.command(*package, tar)
        second = self.work / "second.tar.gz"
        self.command(*package, second)
        self.assertEqual(tar.read_bytes(), second.read_bytes())
        self.command(*package, second, fail="File exists")
        digest = hashlib.sha256(tar.read_bytes()).hexdigest()
        self.assertEqual(Path(str(tar) + ".sha256").read_text(), f"{digest}  {tar.name}\n")
        self.command("shasum", "-a", "256", "-c", tar.name + ".sha256")
        with tarfile.open(tar) as archive:
            archive.extractall(self.work, filter="data")
        unpacked = self.work / "zag"
        for name in ("compiler", "lib", "templates"):
            for path in (source / name).rglob("*"):
                if path.is_file() and "__pycache__" not in path.parts:
                    self.assertEqual(path.read_bytes(), (unpacked / path.relative_to(source)).read_bytes())
        rev = self.command("git", "-C", source, "rev-parse", "HEAD").strip()
        self.assertEqual((unpacked / "ZAG-REVISION").read_text(), rev)
        shutil.rmtree(source)
        prefix = self.work / "user tools"
        env = self.clean_env()
        self.command(PYTHON, unpacked / "tools/install.py", "--prefix", prefix, env=env)
        shutil.rmtree(unpacked)
        moved = self.work / "Zag's new path"
        prefix.rename(moved)
        launcher = moved / "bin/zag"
        self.assertIn(rev, self.command(launcher, "version", env=env))
        report = self.command(launcher, "init", "my counter", env=env)
        run, check = (shlex.split(line) for line in report.splitlines() if line.startswith("  "))
        self.assertEqual(run[0], str(launcher))
        opt = Path(env["HOME"]) / ".local/opt"
        opt.mkdir(parents=True)
        # Locate real compilers even when the developer relies on Zag's
        # automatic discovery. Keep that environment out of the fresh home.
        with patch.dict(os.environ):
            self.assertIsNone(dispatch(["check", "main.zag"], ROOT))
            zig = Path(shutil.which("zig")).resolve()
            lean = Path(shutil.which("lean")).resolve()
        (opt / "zig-0.17.1").symlink_to(zig.parent)
        self.assertIn(MESSAGE, self.command(*run, env=env))
        self.command(launcher, "doctor", env=env, fail="elan toolchain install")
        (opt / "lean-4.35.0").symlink_to(lean.parents[1])
        doctor = self.command(launcher, "doctor", env=env)
        self.assertIn("kernel replay accepted 1", doctor)
        self.assertIn("Ready", doctor)
        if "Stock Zig" in doctor:
            self.command(launcher, "doctor", "--air", env=env, fail="cannot export AIR")
        else:
            self.assertIn("Patched Zig exported AIR", doctor)
        entry = self.work / "my counter/main.zag"
        old = entry.read_text()
        entry.write_text(old.replace("position +% distance", "position -% distance"))
        self.assertIn(MESSAGE, self.command(*run, env=env))
        self.assertIn(".op = .sub", self.command(launcher, "reflect", entry, env=env))
        self.command(*check, env=env, fail="WrapsForward: proof not established")
        entry.write_text(old)
        self.assertIn("kernel replay accepted 1", self.command(*check, env=env))
        # A watch launched through the installed symlink must find its nested
        # Lean worker and keep resolving the local library after every edit.
        library = entry.with_name("Counter.zag")
        spec = library.read_text()
        watch = Watch(entry, driver=launcher, env=env)
        try:
            watch.result("checked", "kernel replay accepted 1")
            watch.edit(library, spec.replace("x.add(step)", "x.mul(step)"),
                       "failed", "WrapsForward: proof not established")
            watch.edit(library, spec, "checked", "kernel replay accepted 1")
        finally:
            watch.close()
        executable = self.work / "checked program"
        self.command(launcher, "build", entry, "--checked", "-o", executable, env=env)
        self.assertIn(MESSAGE, self.command(executable, env=env))


if __name__ == "__main__":
    unittest.main(verbosity=2)
