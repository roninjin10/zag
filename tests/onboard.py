"""Exercise the public onboarding commands from outside a clean checkout."""
import hashlib
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest
import zipfile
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
        for name in ("compiler", "lib", "templates", "tools", "docs", "examples"):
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

    def test_preview_guides_and_examples(self):
        source = self.fixture()
        target = self.work / "preview"
        package = (PYTHON, source / "tools/package.py", "--preview")
        self.command(*package, target)
        self.command(*package, target, fail="File exists")
        other = self.work / "duplicate"
        self.command(*package, other)
        first = next(target.glob("Zag-Preview-*.zip"))
        self.assertEqual(first.read_bytes(), (other / first.name).read_bytes())
        with zipfile.ZipFile(first) as bundle:
            names = ("START-HERE.md", "zag.tar.gz", "zag.tar.gz.sha256")
            self.assertEqual(set(bundle.namelist()), {first.stem + "/" + name for name in names})
            for name in names:
                self.assertEqual(bundle.read(first.stem + "/" + name), (target / name).read_bytes())
            bundle.extractall(self.work)
        home = self.work / first.stem
        shutil.rmtree(source)
        start = (home / "START-HERE.md").read_text()
        digest = hashlib.sha256((home / "zag.tar.gz").read_bytes()).hexdigest()
        self.assertIn(digest, start)
        for probe in ("uname -m", "sw_vers -productVersion", "python3 --version",
                      "xcode-select -p", "cc --version", "zig version", "lean --version"):
            self.assertIn(f"`{probe}`", start)
        self.assertIn((ROOT / ".zigversion").read_text().strip(), start)
        self.assertIn((ROOT / "lean-toolchain").read_text().strip().split(":v")[1], start)
        env = dict(self.env, PATH=str(Path(PYTHON).parent) + os.pathsep + self.env["PATH"])
        script = start.split("```sh\n")[1].split("```")[0]
        message = self.command("/bin/sh", "-ec", 'cd "$1" && ' + script, "sh", home, env=env)
        self.assertIn(MESSAGE, message)
        self.assertIn("kernel replay accepted 1", message)
        extracted = home / "zag"
        revision = (extracted / "ZAG-REVISION").read_text()
        self.assertIn(revision, start)
        self.assertIn(revision, message)
        self.assertFalse((extracted / "examples/guillotine").exists())
        self.assertFalse((extracted / "tests").exists())
        for page in [home / "START-HERE.md", *extracted.rglob("*.md")]:
            for link in re.findall(r"\]\(([^)]+)\)", page.read_text()):
                path = (page.parent / link.split("#")[0]).resolve()
                self.assertTrue(path.is_relative_to(extracted) and path.is_file(), (page, link))
        shutil.rmtree(extracted)

        launcher = home / "tools/bin/zag"
        self.command(launcher, "init", "missing", "--example", "typo", fail="unknown example")
        self.assertFalse((self.work / "missing").exists())
        self.command(launcher, "guide", "typo", fail="usage:")
        for topic in ("learn", "authoring", "projects", "pixel", "ownership", "safe", "safety-proofs", "regions", "install"):
            path = Path(self.command(launcher, "guide", topic, "--path").strip())
            self.assertTrue(path.is_relative_to(home / "tools"))
            self.assertEqual(self.command(launcher, "guide", topic), path.read_text())
        # Run the exact public example commands after removing all source trees.
        walkthrough = self.command(launcher, "guide")
        blocks = re.findall(r"```sh\n(.*?)```", walkthrough, re.S)
        self.assertEqual(len(blocks), 5)
        env["PATH"] = str(launcher.parent) + os.pathsep + env["PATH"]
        creation = self.command(launcher, "init", "ramp", "--example", "safe")
        self.assertIn("run --safe ramp/main.zig --entry checksum --arg 4", creation)
        self.assertEqual((self.work / "ramp/safe.zig").read_bytes(), (ROOT / "lib/safe.zig").read_bytes())
        self.assertTrue(self.command(launcher, "run", "--safe", "ramp/main.zig",
                                     "--entry", "checksum", "--arg", "4").endswith("20\n"))
        self.assertTrue(self.command(launcher, "run", "--safe", "ramp/bytes.zig", "--text", "abc").endswith("294\n"))
        self.assertIn("kernel replay accepted 4", self.command(launcher, "check", "--safe",
                      "ramp/main.zig", "--policy", "ramp/FirstFailure.zag"))
        sample = self.command(launcher, "init", "loans", "--example", "ownership")
        self.assertIn("check loans/app.zig --policy ownership", sample)
        self.assertIn("kernel replay accepted 2",
                      self.command(launcher, "check", "loans/app.zig", "--policy", "ownership"))
        self.assertIn("kernel replay accepted 2",
                      self.command(launcher, "check", "loans/library.zig", "--policy", "loans/Rules.zag"))
        self.assertIn("kernel replay accepted 2", self.command(launcher, "check", "loans/words.zag"))
        results = [self.command("/bin/sh", "-ec", block, env=env) for block in blocks]
        self.assertIn(MESSAGE, results[0])
        self.assertIn("Packet copied.", results[1])
        self.assertIn("kernel replay accepted 2", results[2])
        self.assertIn("3 drivers · accepted", results[3])
        self.assertIn("Same final arena.", results[3])
        self.assertIn("2 drivers · accepted", results[4])
        self.assertIn("Grey pixel preserved.", results[4])
        self.assertIn("kernel replay accepted 1", self.command(
            launcher, "check", "pixels/pixel.zig", "--function", "rgbaToBgra",
            "--policy", "pixels/Bounds.zag"))
        fee = self.work / "charges/Fee.zag"
        fee.write_text(fee.read_text().replace('z.use("double", .{rate})', "z.refl"))
        self.command(launcher, "check", "charges/touch.zag", fail="price: proof not established")
        policy = self.work / "packet/Budget.zag"
        policy.write_text(policy.read_text().replace("add(z.num(3))", "add(z.num(4))"))
        build = (launcher, "build", "packet/main.zag", "--checked", "-o", "changed")
        self.command(*build, fail="advance did not restore")
        self.assertFalse((self.work / "changed").exists())
        policy.write_text(policy.read_text().replace("mul(z.num(5))", "mul(z.num(6))")
                          .replace("fivePerByte", "sixPerByte"))
        self.assertIn("sixPerByte", self.command(*build))
        self.command(launcher, "check", "packet/main.zag", "--against", "send.json", fail="stale receipt")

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
        self.assertIn("--zig-air", self.command(launcher, "check-air", "--help", env=env))
        release = moved / "lib" / "zag" / rev
        for name in ("docs/air.md", "docs/air-scope.md", "tools/guillotine_air.py",
                     "tools/air_focus.py", "examples/guillotine/Native.zag", "examples/guillotine/evmc-air.json.gz",
                     "examples/guillotine/Shared.zag", "examples/guillotine/shared-air.json.gz",
                     "examples/guillotine/shared-callers.json.gz", "examples/guillotine/evmc-callers.json.gz",
                     "examples/guillotine/Air.zag", "examples/guillotine/air-v3.json.gz"):
            self.assertEqual((release/name).read_bytes(), (ROOT/name).read_bytes())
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
        reflected = self.command(launcher, "reflect", entry, env=env)
        self.assertIn(".op = .sub", reflected)
        self.assertTrue(reflected.endswith("};\n"))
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
