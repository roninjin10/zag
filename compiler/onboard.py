"""First-run commands. Keep installation and tool discovery local to Zag."""
import os
from pathlib import Path
import platform
import shlex
import shutil
import subprocess
import sys
import tempfile


def _pins(root):
    zig = (root / ".zigversion").read_text().strip()
    lean = (root / "lean-toolchain").read_text().strip()
    return zig, lean


def _version(root):
    revision = root / "ZAG-REVISION"
    identity = "source tree"
    if revision.is_file():
        identity = revision.read_text().strip()
    elif (root / ".git").exists() and shutil.which("git"):
        commit = subprocess.run(["git", "rev-parse", "HEAD"], cwd=root, text=True, capture_output=True)
        if commit.returncode == 0:
            identity = "checkout of " + commit.stdout.strip()
    zig, lean = _pins(root)
    print(f"Zag 0.2-dev ({identity})")
    print(f"Requires Zig {zig} and {lean} for proof checking")


def _cli():
    launcher = os.environ.get("ZAG_LAUNCHER", sys.argv[0])
    found = shutil.which("zag")
    if found and os.path.exists(launcher) and os.path.samefile(found, launcher):
        return "zag"
    return shlex.quote(launcher)


# Relative to the release root. The first file of each example is its entry.
# Copy only named sources, never the user's build outputs or edits elsewhere.
EXAMPLES = {
    "counter": ("templates/starter", ("main.zag", "Counter.zag", "README.md")),
    "packet": ("examples/project", ("main.zag", "Budget.zag", "src/packet.zig",
                                    "src/detail/bytes.zig", "src/label.txt")),
    "pixel": ("examples/pixel", ("swap.zag", "rotate.zag", "Pixel.zag", "pixel.zig",
                                 "src/channels.zig", "Bounds.zag")),
    "fee": ("examples/fee", ("touch.zag", "Fee.zag")),
    "copy": ("examples/policies", ("copy.zag", "Meter.zag")),
    "rollback": ("examples/policies", ("rollback.zag", "Arena.zag")),
    "batch": ("examples/policies", ("batch.zag", "Gas.zag")),
    "ownership": ("examples/ownership", ("app.zig", "library.zig", "Rules.zag", "main.zag",
                                          "publish.zag", "Freeze.zag", "words.zag", "src/operations.zig")),
    "safe": ("examples/safe", ("main.zig", "pixels.zig", "bytes.zig")),
}
GUIDES = ("learn", "safe", "air", "air-scope", "regions", "caller-regions", "evmc-regions",
          "code-store-regions", "pad-regions", "tier0-regions",
          "safety-proofs", "authoring", "projects", "pixel", "ownership", "install")


def _init(root, target, example):
    if example not in EXAMPLES:
        raise ValueError(f"unknown example {example!r}. Choose from " + ", ".join(EXAMPLES))
    if target.is_symlink() or target.exists() and (not target.is_dir() or any(target.iterdir())):
        raise ValueError(f"{target} already exists. Choose a new path or an empty directory.")
    folder, names = EXAMPLES[example]
    files = {name: (root / folder / name).read_bytes() for name in names}
    if example == "safe":
        files["safe.zig"] = (root / "lib/safe.zig").read_bytes()
        for name in ("FirstFailure.zag", "Resize.zig", "ResizeFailure.zag"):
            files[name] = (root / "examples/safety-proofs" / name).read_bytes()
    target.mkdir(parents=True, exist_ok=True)
    for name, data in files.items():
        path = target / name
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as out:
            out.write(data)
    cli = _cli()
    entry = shlex.quote(str(target / names[0]))
    print(f"Created {target} with " + ", ".join(files))
    if example == "safe":
        print(f"  {cli} run --safe {entry} --entry checksum --arg 4")
        print(f"  {cli} check --safe {entry} --policy {shlex.quote(str(target / 'FirstFailure.zag'))}")
        print(f"Read the safety contract with {cli} guide safe.")
        return
    if example != "fee":
        print(f"  {cli} run {entry}")
    if example == "ownership":
        print(f"  {cli} check {entry} --policy ownership")
        print(f"Read the tutorial with {cli} guide ownership.")
        return
    print(f"  {cli} check {entry}")
    if example == "counter":
        print("Try changing +% to -% in advance. Which command notices? See the project README.")
    elif example == "pixel":
        print(f"Check both drivers with {cli} check {entry} {shlex.quote(str(target / 'rotate.zag'))}")
        print(f"Read the tutorial with {cli} guide pixel.")
    else:
        print(f"Read the walkthrough with {cli} guide.")


def _installed(zig, lean):
    home = Path.home()
    mise = Path(os.environ.get("MISE_DATA_DIR", home / ".local/share/mise"))
    elan = Path(os.environ.get("ELAN_HOME", home / ".elan"))
    local = home / ".local/opt"
    return {
        "zig": [local / f"zig-{zig}", mise / "installs/zig" / zig],
        "lean": [local / ("lean-" + lean.split(":v")[1]) / "bin",
                 elan / "toolchains" / lean.replace("/", "--").replace(":", "---") / "bin"],
    }


def _proxy(path):
    # Avoid triggering a toolchain download just to query a version. Elan's
    # proxies can be hard links. A regular symlink to a real compiler is fine.
    if path.parent.name == "shims" or path.resolve().name in {"elan", "mise", "asdf"}:
        return True
    elan = path.with_name("elan")
    return path.name == "lean" and elan.is_file() and path.samefile(elan)


def _discover(root, names):
    """Prefer explicit PATH choices (including AIR Zig) over local installs."""
    installed = _installed(*_pins(root))
    search = os.environ.get("PATH", os.defpath).split(os.pathsep)
    extra = []
    skipped = {}
    for name in names:
        found = shutil.which(name, path=os.pathsep.join(search))
        while found and _proxy(Path(found)):
            skipped[name] = found
            search = [d for d in search if os.path.join(d, name) != found]
            found = shutil.which(name, path=os.pathsep.join(search))
        if found:
            skipped.pop(name, None)
            continue
        for directory in installed[name]:
            if shutil.which(name, path=str(directory)) and not _proxy(directory / name):
                extra.append(str(directory))
                skipped.pop(name, None)
                break
    os.environ["PATH"] = os.pathsep.join([*extra, *search])
    return skipped


def _probe(command, cwd, timeout=10):
    proc = subprocess.run(command, cwd=cwd, text=True, capture_output=True, timeout=timeout)
    if proc.returncode:
        raise ValueError((proc.stderr or proc.stdout).strip() or f"exited {proc.returncode}")
    return proc.stdout.strip()


def _doctor(root, require_air):
    zig, lean = _pins(root)
    skipped = _discover(root, ("zig", "lean"))
    # Child drivers run in the scratch directory. Preserve relative PATH entries.
    os.environ["PATH"] = os.pathsep.join(os.path.abspath(d) for d in os.environ["PATH"].split(os.pathsep))
    installed = _installed(zig, lean)
    mac, arch = platform.mac_ver()[0], platform.machine()
    healthy = True
    if not mac or arch != "arm64" or int(mac.split(".")[0]) < 15:
        print(f"FAIL  Need Apple Silicon, macOS 15+ and a native shell. Found {platform.system()} {mac} {arch}.")
        healthy = False
    else:
        print(f"  ok  macOS {mac} {arch}")
    print(f"      Python {platform.python_version()} at {sys.executable}")
    if sys.version_info < (3, 12):
        print("FAIL  Use Python 3.12 or newer to run Zag.")
        healthy = False
    fixes = {
        "zig": f"Extract the macOS arm64 Zig {zig} distribution into {installed['zig'][0]}",
        "lean": f"Run elan toolchain install {lean} or extract Lean into {installed['lean'][0].parent}",
        "cc": "Install Apple Command Line Tools with xcode-select --install",
    }
    with tempfile.TemporaryDirectory(prefix="zag-doctor-") as tmp:
        work = Path(tmp)
        for name in ("zig", "cc", "lean"):
            path = shutil.which(name)
            try:
                if name in skipped:
                    raise ValueError(f"skipped tool manager proxy {skipped[name]} to stay offline")
                if not path:
                    raise ValueError("missing from PATH")
                if name == "cc" and path == "/usr/bin/cc":
                    _probe(["/usr/bin/xcode-select", "-p"], work)
                actual = _probe([os.path.abspath(path), "version" if name == "zig" else "--version"], work)
                if name == "zig" and actual != zig:
                    raise ValueError(f"need {zig}, got {actual}")
                if name == "lean" and f"version {lean.split(':v')[1]}," not in actual:
                    raise ValueError(f"need {lean}, got {actual}")
                if name == "cc" and "Apple clang" not in actual:
                    raise ValueError(f"need Apple clang, got {actual}")
                print(f"  ok  {name}  {actual.splitlines()[0]}  ({path})")
            except (OSError, ValueError, subprocess.TimeoutExpired) as error:
                healthy = False
                print(f"FAIL  {name} ({path or 'not found'})  {error}")
                print(f"      {fixes[name]}.")
                if name in installed:
                    locations = installed[name]
                    directory = next((d for d in locations if shutil.which(name, path=str(d))), locations[0])
                    print(f'      export PATH={shlex.quote(str(directory))}:"$PATH"')
        if not healthy:
            print("Fix the failed checks and rerun zag doctor. See docs/install.md.")
            return 1

        # Exercise the public driver in an isolated directory, including the
        # native linker, actual comptime translation and fresh kernel replay.
        shutil.copytree(root / "templates" / "starter", work, dirs_exist_ok=True)
        entry = work / "main.zag"
        driver = [sys.executable, str(root / "zag")]
        for command, expected in (("run", "Two half turns landed on zero."),
                                  ("check", "kernel replay accepted 1")):
            report = _probe([*driver, command, entry], work, timeout=120)
            if expected not in report.splitlines():
                raise ValueError(f"{command} did not report {expected!r}\n{report}")
            print(f"  ok  {command}  {expected}")
        # Probe a separate AIR subject. Every requested subject must occur
        # in a claim, including when the only goal is toolchain diagnosis.
        prefix = entry.read_text().split("proof comptime", 1)[0]
        entry.write_text(prefix + """proof comptime (@air(advance)) {
    const body = code.air_advance;
    return &.{z.claim(@src(), "airAddition",
        body.matches().both(body.is(0, .add)), z.pair(z.refl, z.refl))};
}
""")
        try:
            report = _probe([*driver, "check", entry], work, timeout=120)
            if "airAddition" not in report or "kernel replay accepted 1" not in report.splitlines():
                raise ValueError("missing AIR addition check")
            print("  ok  Patched Zig exported AIR and Zag checked the addition in advance.")
        except ValueError as error:
            if "unrecognized parameter: --semantic-export" not in str(error):
                raise
            if require_air:
                print("FAIL  Stock Zig cannot export AIR. Put the patched compiler first on PATH (see zag guide install).")
                return 1
            print("      Stock Zig. Optional @air requires the patched compiler first on PATH (see zag guide install).")
    print(f"Ready. Try {_cli()} init counter")
    return 0


def dispatch(argv, root):
    """Handle onboarding, or leave argument parsing to the main driver."""
    if not argv:
        return None
    cmd, args = argv[0], argv[1:]
    usage = {"init": "init PATH [--example " + "|".join(EXAMPLES) + "]",
             "guide": "guide [" + "|".join(GUIDES) + "] [--path]",
             "doctor": "doctor [--air]", "version": "version", "--version": "--version"}
    if cmd not in usage:
        if cmd in {"run", "build", "reflect", "check", "watch", "check-native"} and not {"-h", "--help"}.intersection(args):
            checking = cmd in {"check", "watch", "check-native"} or (cmd == "build" and "--checked" in args) or "--safe" in args
            _discover(root, ("zig", "lean") if checking else ("zig",))
        return None
    if args in (["-h"], ["--help"]):
        print("usage: zag " + usage[cmd])
        return 0
    try:
        if cmd == "init" and len(args) == 3 and args[0] == "--example":
            args = [args[2], *args[:2]]
        if (cmd == "init" and (len(args) == 1 or len(args) == 3 and args[1] == "--example")
                and args[0] and not args[0].startswith("-")):
            _init(root, Path(args[0]), args[2] if len(args) == 3 else "counter")
        elif cmd == "guide" and len(args) <= 2 and args.count("--path") <= 1:
            topics = [arg for arg in args if arg != "--path"]
            if len(topics) > 1 or topics and topics[0] not in GUIDES:
                print("usage: zag " + usage[cmd], file=sys.stderr)
                return 2
            topic = topics[0] if topics else "learn"
            path = root / "docs" / (topic + ".md")
            if "--path" in args:
                print(path)
            else:
                print(path.read_text(), end="")
        elif cmd == "doctor" and args in ([], ["--air"]):
            return _doctor(root, bool(args))
        elif cmd in ("version", "--version") and not args:
            _version(root)
        else:
            print("usage: zag " + usage[cmd], file=sys.stderr)
            return 2
    except (ValueError, OSError, subprocess.TimeoutExpired) as error:
        print(f"zag {cmd}: {error}", file=sys.stderr)
        return 1
    return 0
