#!/usr/bin/env python3
"""Join a Guillotine receipt to a syntax inventory of all tracked Zig files.

This is an offline coverage report. It never infers callee identity, program
reachability or a safety grade from a call's presence or absence in a receipt.
"""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler import caller_contracts, region_calls
from compiler.capture import require


def load_files(root, report):
    names = caller_contracts.tracked_zig(root)
    require(names, "expected a Git checkout containing Zig sources")
    expected = (set(report["zig_inputs"]) | set(report["other_src_zig_files"])
                | set(report["scope"]["outside_src_inventory"]))
    require(set(names) == expected, "tracked source list differs from region receipt")
    files = {}
    for path in names:
        file = root / path
        require(file.resolve() == file and file.is_file() and file.is_relative_to(root),
                f"need all tracked Zig files in a regular checkout, missing {path}")
        raw = file.read_bytes()
        if path in report["zig_inputs"]:
            require(hashlib.sha256(raw).hexdigest() == report["zig_inputs"][path], f"stale input {path}")
        files[path] = raw
    return files


def link(files, report, syntax):
    order = report["call_profile_order"]
    profiles = report["profiles"]
    require(len(set(order)) == len(order) and set(order) == set(profiles), "invalid receipt profile order")
    edges = caller_contracts.all_edges({k: profiles[k] for k in order})
    sites = region_calls.bind(files, report["declarations"], edges, syntax)
    require(sites == report["call_syntax"], "call syntax differs from region receipt")
    return {(s["file"], s["start"], s["end"]): [edges[i] for i in s["implications"]] for s in sites}


def inventory(files, report, syntax, output):
    matched = link(files, report, syntax)
    fields = ("file", "bytes", "sha256", "profile_input", "functions", "tests", "calls",
              "builtin_calls", "attributed_calls", "implications")
    by_file = {p: dict.fromkeys(fields, 0) for p in files}
    for name, data in files.items():
        by_file[name].update(file=name, bytes=len(data), sha256=hashlib.sha256(data).hexdigest(),
                             profile_input=int(name in report["zig_inputs"]))
    with (output / "calls.csv").open("x", newline="", encoding="utf-8") as stream:
        writer = csv.writer(stream)
        writer.writerow(("file", "line", "start_byte", "end_byte", "syntax", "target_spelling",
                         "implications", "profiles", "goal_indices"))
        for path, span in region_calls.parse(files, syntax):
            counts = by_file[path]
            if span.kind == "decl":
                counts["tests" if span.name == "test" or span.name.startswith("test ") else "functions"] += 1
                continue
            edges = matched.pop((path, span.start, span.end), [])
            counts["calls"] += 1
            counts["builtin_calls"] += int(span.kind.startswith("@call"))
            counts["attributed_calls"] += int(bool(edges))
            counts["implications"] += len(edges)
            keys = sorted({e["profile"] for e in edges})
            goals = sorted({i for e in edges for i in e["goals"]})
            writer.writerow((path, span.line, span.start, span.end, span.kind, span.name,
                             len(edges), " ".join(keys), " ".join(map(str, goals))))
    require(not matched, "incomplete caller index")
    with (output / "files.csv").open("x", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=fields)
        writer.writeheader()
        writer.writerows(by_file.values())
    return {k: sum(row[k] for row in by_file.values()) for k in fields if k not in ("file", "sha256")}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("receipt", type=Path)
    parser.add_argument("output", type=Path, help="new directory for calls.csv and files.csv")
    args = parser.parse_args()
    require(not args.output.exists(), "choose a new inventory directory")
    report = json.loads(args.receipt.read_bytes())
    version = subprocess.check_output(["zig", "version"], text=True).strip()
    require(version == (ROOT / ".zigversion").read_text().strip() == report["zig"], "expected pinned Zig version")
    files = load_files(args.checkout.resolve(), report)
    with tempfile.TemporaryDirectory(prefix="zag-census-", dir=args.output.parent) as directory:
        work = Path(directory)
        tree = work / "inputs"
        tree.mkdir()
        for path, data in files.items():
            target = tree / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
        (work / "paths").write_bytes(b"\0".join(os.fsencode(k) for k in files))
        syntax = subprocess.check_output(["zig", "run", region_calls.PARSER, "-OReleaseSafe",
                                          "--", "../paths"], cwd=tree, text=True)
        output = work / "output"
        output.mkdir()
        totals = inventory(files, report, syntax, output)
        require(files == load_files(args.checkout.resolve(), report), "sources changed while indexing")
        args.output.mkdir()
        for name in ("calls.csv", "files.csv"):
            (output / name).rename(args.output / name)
    print(f"{len(files)} files · {totals['calls']} call expressions · {totals['attributed_calls']} "
          f"with caller evidence · {totals['implications']} implications")
    print("Syntax inventory only. Use zag check-regions --against for kernel replay.")


if __name__ == "__main__":
    try:
        main()
    except (KeyError, ValueError, OSError, subprocess.CalledProcessError) as err:
        sys.exit(f"caller inventory: {err}")
