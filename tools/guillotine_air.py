#!/usr/bin/env python3
"""Inventory native Guillotine modules or verify selected compiled bodies with a Zag policy."""
import argparse
import gzip
import json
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
sys.path.insert(0, str(ROOT))
from compiler.air import digest
from compiler.air_native import verify
from compiler.air_check import encoded
from compiler.air_scope import compare_incoming, inventory
from compiler.capture import require


TARGETS = {
    "evmc": ("guillotine_evmc", ("evmc_c_api",)),
    "shared": ("guillotine_ffi", ("evm_c_api", "evm_c_api_chains")),
}


def export_names(project, target):
    roots = []
    for stem in TARGETS[target][1]:
        text = (project / "src" / (stem + ".zig")).read_text()
        names = re.findall(r"^(?:pub )?export fn (\w+)\(", text, re.M)
        require(names, f"expected exports in {stem}.zig")
        roots += [stem + "." + name for name in names]
    return roots


def recipe(log, target):
    name = TARGETS[target][0]
    matches = []
    for line in log.splitlines():
        if not line.startswith("info(verbose): ") or " build-lib " not in line:
            continue
        args = shlex.split(line)[1:]
        if len(args) > 2 and args[1] == "build-lib" and "--name" in args and args[args.index("--name")+1] == name:
            matches.append(args)
    require(len(matches) == 1, f"expected one compile for {name}")
    args, = matches
    require("-fno-emit-bin" in args and args.count("--listen=-") == 1 and
            f"-Mroot=src/{TARGETS[target][1][0]}.zig" in args, "unexpected root or linker invocation")
    args.remove("--listen=-")
    return args


def report(project, target, directory):
    sources = {p.relative_to(project/"src").as_posix(): digest(p.read_bytes())
               for p in (project/"src").rglob("*.zig") if p.is_file() and not p.is_symlink()}
    result = inventory(directory, export_names(project, target), sources)
    result["target"] = target
    return result


def emit_proof(opts, data):
    target = opts.target
    if opts.against_scope:
        raw = opts.against_scope.read_bytes()
        metrics = compare_incoming(json.loads(raw), data)
        data["population"] = dict(metrics, inventory=digest(raw))
        data["boundary"].append("Independent inventory counts cover observed direct incoming sites only. "
                                "Matching populations do not resolve unseen or indirect calls.")
        print(metrics["directSites"], "direct sites match inventory across", metrics["callers"], "caller groups")
    (opts.out / (target + "-proof.json")).write_bytes(encoded(data))
    print(target, len(data["records"]), "selected native bodies ·", data["replay"])
    if opts.prove_arguments:
        sites = data["incoming"]["sites"]
        print(len(sites), "incoming sites ·", sum(bool(s["scalarGoals"]) for s in sites),
              "with scalar requirements ·", sum(bool(s["unprovedRegions"]) for s in sites),
              "with open region requirements")
        count = sum(len(s["regionTransfers"]) for s in sites)
        if count:
            print(count, "slice transfers conditional on caller storage and preservation")
        links = data["incoming"]["forwarding"]
        if links:
            print(len(links), "scalar forwarding contracts ·",
                  sum(len(s["opaqueArguments"]) for s in sites), "opaque arguments remain open")
    print("Conditional scope")
    for assumption in data["boundary"]:
        print("  " + assumption)
    if opts.require_complete:
        require(data["complete"] is True, "whole-project proof required, selected bodies have open contracts")


def replay(opts, policy):
    require(policy is not None and not opts.capture, "replay requires --policy and excludes --capture")
    print("Offline AIR fixture · no fresh compiler capture", flush=True)
    snapshots = {}

    def read(kind):
        name = opts.target + "-" + kind + ".json.gz"
        raw = gzip.decompress((opts.replay / name).read_bytes())
        data = json.loads(raw)
        require(isinstance(data, dict) and data and encoded(data) == raw, "expected canonical snapshot")
        snapshots[name] = digest(raw)
        return data

    with tempfile.TemporaryDirectory(prefix="zag-native-replay-") as tmp:
        work = Path(tmp).resolve()
        directory = work / "air"
        directory.mkdir()
        for name, record in read("air").items():
            require(name == record["name"], "snapshot identity mismatch")
            (directory / (digest(name.encode()) + ".json")).write_bytes(encoded(record))
        if opts.prove_arguments:
            for name, raw in read("callers").items():
                require(re.fullmatch(r"[0-9]+\.caller", name) and isinstance(raw, str),
                        "invalid snapshot caller")
                (directory / name).write_text(raw)
        data = verify(opts.checkout.resolve()/"src", directory, work, policy, opts.timeout,
                      prove_arguments=opts.prove_arguments)
        data.update(target=opts.target, snapshots=snapshots, capture="offline")
        data["boundary"].append("Replay assumes the supplied snapshots accurately represent the indicated "
                                "build. Only the referenced Zig sources were matched to this checkout.")
        opts.out.mkdir(parents=True)
        emit_proof(opts, data)


def run(opts):
    require(not opts.against_scope or opts.prove_arguments, "inventory comparison requires --prove-arguments")
    require(not opts.require_complete or opts.policy, "whole-project gate requires a proof policy")
    require(not opts.policy or opts.target, "choose --target for a native proof")
    require(not opts.capture or opts.policy, "capture requires a successful proof")
    require(not opts.prove_arguments or opts.policy, "incoming proof requires a policy")
    policy = opts.policy.read_bytes() if opts.policy else None
    if opts.replay:
        return replay(opts, policy)
    rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=opts.checkout, text=True).strip()
    print(("Selected proof" if policy is not None else "Inventory only") + f" · {rev}", flush=True)
    compiler = shutil.which(opts.zig_air)
    require(compiler, "missing --zig-air compiler")
    compiler = os.path.abspath(compiler)
    for binary in ("zig", compiler):
        version = subprocess.check_output([binary, "version"], text=True).strip()
        require(version == (ROOT/".zigversion").read_text().strip(), "unexpected Zig version")
    opts.out.mkdir(parents=True)
    with tempfile.TemporaryDirectory(prefix="zag-native-") as tmp:
        work = Path(tmp).resolve()
        project = work / "source"
        project.mkdir()
        with subprocess.Popen(["git", "archive", rev], cwd=opts.checkout, stdout=subprocess.PIPE) as git:
            with tarfile.open(fileobj=git.stdout, mode="r|") as archive:
                archive.extractall(path=project, filter="data")
            require(git.wait() == 0, "could not stage tracked source")
        for name in ("check.zig", "check.zig.zon"):
            require(not (project/name).exists(), f"upstream already has {name}")
        driver = Path(__file__).with_name("guillotine_modules.zig")
        shutil.copyfile(driver, project/"check.zig")
        shutil.copyfile(project/"build.zig.zon", project/"check.zig.zon")
        targets = [opts.target] if opts.target else list(TARGETS)
        env = os.environ.copy()
        env.setdefault("SDKROOT", subprocess.check_output(["xcrun", "--show-sdk-path"], text=True).strip())
        args = ["zig", "build", "--build-file", "check.zig", *("capture-" + k for k in targets),
                "-j1", "-Doptimize=ReleaseFast", "-Dstrip=true", "--verbose"]
        build = subprocess.run(args, cwd=project, env=env, capture_output=True, text=True, timeout=opts.timeout)
        log = build.stderr + build.stdout
        require(not build.returncode, "module preparation failed\n" + log[-2500:])
        for target in targets:
            print(f"Capturing {target}", flush=True)
            argv = recipe(log, target)
            argv[0] = compiler
            with tempfile.TemporaryDirectory(dir=work) as step:
                directory = Path(step)/"air"
                directory.mkdir()
                for flag in ("--cache-dir", "--global-cache-dir"):
                    require(argv.count(flag) == 1, f"missing {flag}")
                    argv[argv.index(flag)+1] = str(Path(step)/flag[2:])
                argv += ["-fno-incremental", "--semantic-export=" + str(directory)]
                subprocess.run(argv, cwd=project, env=env, check=True, timeout=opts.timeout)
                if policy is not None:
                    data = verify(project/"src", directory, Path(step), policy, opts.timeout,
                                  prove_arguments=opts.prove_arguments)
                    data.update(target=target, revision=rev, adapter=digest(driver.read_bytes()), zig=version)
                    if opts.capture:
                        records = {n: json.loads((directory / (digest(n.encode()) + ".json")).read_bytes())
                                   for n in data["records"]}
                        (opts.out / (target + "-air.json.gz")).write_bytes(gzip.compress(encoded(records), mtime=0))
                        if opts.prove_arguments:
                            raw = {p.name: p.read_text() for p in sorted(directory.glob("*.caller"))}
                            (opts.out / (target + "-callers.json.gz")).write_bytes(gzip.compress(encoded(raw), mtime=0))
                    data["capture"] = "fresh"
                    emit_proof(opts, data)
                    return
                data = report(project, target, directory)
                data.update(revision=rev, adapter=digest(driver.read_bytes()), zig=version)
                with (opts.out / (target + ".json")).open("x") as f:
                    json.dump(data, f, sort_keys=True, separators=(",", ":"))
                print(target, json.dumps(data["counts"], sort_keys=True), flush=True)
    print("Coverage inventory only. No safety claim or caller contract is discharged.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("out", type=Path, help="new report directory")
    parser.add_argument("--zig-air", default=os.getenv("ZAG_AIR_ZIG", "zig"))
    parser.add_argument("--target", choices=TARGETS)
    parser.add_argument("--policy", type=Path, help="check selected native bodies with a focused exporter")
    parser.add_argument("--prove-arguments", action="store_true",
                        help="also check numeric preconditions at incoming direct calls")
    parser.add_argument("--replay", type=Path, help="check saved AIR records against local Zig sources")
    parser.add_argument("--capture", action="store_true", help="save focused records after verification")
    parser.add_argument("--against-scope", type=Path,
                        help="compare indexed direct caller populations to a compact inventory JSON")
    parser.add_argument("--require-complete", action="store_true",
                        help="write the report but fail if verification is conditional or incomplete")
    parser.add_argument("--timeout", type=int, default=3600, help="seconds per compiler invocation")
    try:
        run(parser.parse_args())
    except (ValueError, OSError, KeyError, TypeError, IndexError, EOFError, subprocess.SubprocessError) as e:
        sys.exit(f"Guillotine capture or proof incomplete. {str(e)[:3000]}")
