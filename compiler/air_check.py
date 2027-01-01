"""Capture each compilation unit in isolation, then discharge the joint graph."""
from dataclasses import asdict
import gzip
import json
import math
from pathlib import Path
import re
import subprocess
import tempfile

from . import air_graph, regions
from .air_proof import Proof
from .capture import require
from .comptime import plan_section

BOUNDARY = [
    "Only the selected resolved bodies in the listed compilation units are in scope.",
    "External callers must establish all root requirements and at least one alternative where specified.",
    "Regions stay live, aligned and accessible without interference. Their declared input prefixes must be initialized (full extent by default). One-past addresses "
    "are representable. Each mutable region is writable and disjoint from every other argument.",
    "Sufficient live stack storage is available for each activation.",
    "Scalar evaluation is defined under Zig rules. AIR does not preserve all source validity conditions.",
    "The compiler, exporter, graph reader, symbolic execution and mapping to kernel goals are trusted.",
]


def encoded(data):
    return (json.dumps(data, sort_keys=True, separators=(",", ":")) + "\n").encode()


def stage(base, work, unit):
    require(isinstance(unit, dict) and set(unit) == {"file", "imports", "exports", "contracts"}
            and isinstance(unit["imports"], list) and isinstance(unit["exports"], list)
            and unit["exports"], "expected AIR file, imports, exports and contracts")
    files, hashes = {}, {}
    for name in [unit["file"], *unit["imports"]]:
        require(isinstance(name, str) and re.fullmatch(r"(?:[\w.-]+/)*[A-Za-z_]\w*\.zig", name)
                and not {".", ".."}.intersection(name.split("/")), "invalid AIR source path")
        p = base / name
        require(p.resolve() == p and p.is_file(), f"expected regular source {p}")
        require(p.name not in files, "duplicate staged Zig filename")
        files[p.name] = p.read_bytes()
        hashes[name] = regions.digest(files[p.name])
        (work / p.name).write_bytes(files[p.name])
    stem = Path(unit["file"]).stem
    require(all(isinstance(n, str) and re.fullmatch(r"[A-Za-z_]\w*", n) for n in unit["exports"]),
            "invalid AIR export")
    roots = [stem + "." + n for n in unit["exports"]]
    return files, hashes, roots


def run(opts, root, flags, zig_pin, lean_pin, tools, publish):
    require(math.isfinite(opts.timeout) and opts.timeout > 0, "expected positive timeout")
    require(not (opts.plan and (opts.against or opts.record or opts.capture)), "receipts require proof replay")
    base, policy = opts.checkout.resolve(strict=True), opts.policy.read_bytes()
    zig, air = tools("zig"), tools(opts.zig_air)
    libraries = {n: (root / "lib" / n).read_bytes() for n in
                 ("Air.zag", "Derive.zag", "Regions.zag", "Replay.lean")}

    def invoke(work, argv):
        proc = subprocess.run(argv, cwd=work, capture_output=True, text=True, timeout=opts.timeout)
        require(not proc.returncode, "AIR compilation failed. Use tools/build-air for --zig-air.\n"
                + (proc.stderr + proc.stdout)[:2400])
        return proc.stdout.strip()

    with tempfile.TemporaryDirectory(prefix="zag-air-") as tmp:
        work = Path(tmp).resolve()
        for exe in (zig, air):
            require(invoke(work, [exe, "version"]) == zig_pin, "expected Zig " + zig_pin)
        (work / "policy.zig").write_bytes(policy)
        mode = b"\npub const check_arithmetic = true;\n" if opts.check_arithmetic else b""
        (work / "plan.zig").write_bytes(libraries["Air.zag"] + mode)
        invoke(work, [zig, "build-obj", "plan.zig", *flags])
        units = plan_section((work / "plan.o").read_bytes())
        require(isinstance(units, list) and units, "empty AIR project")
        proof = Proof(check_arithmetic=opts.check_arithmetic)
        captures, names, records = [], set(), {}
        for j, unit in enumerate(units):
            here = work / str(j)
            here.mkdir()
            files, hashes, roots = stage(base, here, unit)
            directory = here / "air"
            directory.mkdir()
            # Reusing a ZIR cache can discard source bytes before the
            # exporter hashes them, leaving empty or incomplete AIR.
            invoke(here, [air, "build-obj", Path(unit["file"]).name, *flags,
                          "--cache-dir", str(here / "local"), "--global-cache-dir", str(here / "global"),
                          "-fno-incremental", "--semantic-export=" + str(directory), "-femit-bin=unit.o"])
            graph = air_graph.load(directory, files, roots, allow_cycles=True)
            require(names.isdisjoint(graph), "duplicate resolved identity across compilation units")
            names.update(graph)
            if opts.capture:
                records.update(graph)
            require(all(graph[n]["signature"]["callingConvention"] == air_graph._C_ABI for n in roots),
                    "expected C ABI export")
            proof.graph(graph, {} if unit["contracts"] == [] else unit["contracts"])
            captures.append(dict(roots=roots, sources=hashes, contracts=unit["contracts"],
                                 functions={n: regions.digest(encoded(r)) for n, r in graph.items()},
                                 signatures={n: graph[n]["signature"] for n in roots}))
        require(proof.goals, "no proof obligations in selected AIR")
        calls = [dict(caller=a, instruction=i, callee=b, goals=sorted(ids))
                 for (a, i, b), ids in sorted(proof.calls.items())]
        loops = [dict(function=a, instruction=i, entries=ns[0], backedges=ns[1])
                 for (a, i), ns in sorted(proof.loops.items())]
        receipt = dict(format="zag/air/1", zig=zig_pin, lean=lean_pin, flags=flags + ["-fno-incremental"],
                       policy=regions.digest(policy), libraries={k: regions.digest(v) for k, v in libraries.items()},
                       units=captures, calls=calls, loops=loops, complete=False, boundary=BOUNDARY,
                       goalCount=len(proof.goals), sitesDigest=regions.digest(encoded(proof.sites)),
                       goalDigest=regions.digest(encoded([asdict(g) for g in proof.goals])))
        if opts.check_arithmetic:
            receipt["checkArithmetic"] = True
        if opts.require_complete:
            raise ValueError("whole-project safety unproved. " + " ".join(BOUNDARY))
        if not opts.plan:
            theory = work / "theory"
            theory.mkdir()
            digest, replay, _ = regions.verify(theory, {}, list(proof.goals), tools,
                libraries, opts.timeout, zig_pin, lean_pin, proof.sites, trace=False)
            receipt.update(theory=digest, replay=replay)
            if opts.against:
                require(opts.against.read_bytes() == encoded(receipt), "AIR receipt mismatch")
            outputs = []
            if opts.record:
                outputs.append((opts.record, encoded(receipt), False))
            if opts.capture:
                outputs.append((opts.capture, gzip.compress(encoded(records), mtime=0), False))
            if outputs:
                publish(outputs)
        if opts.json:
            print(encoded(dict(receipt, sites=proof.sites, goals=[asdict(g) for g in proof.goals],
                               status="plan" if opts.plan else "conditional")).decode(), end="")
        else:
            exports = sum(len(u["roots"]) for u in captures)
            print(f"Resolved AIR · {exports} roots · {len(names)} bodies · {len(calls)} calls · {len(loops)} loops")
            print(f"{len(proof.goals)} distinct goals · " + receipt.get("replay", "plan only, no proof"))
            if opts.callers:
                for c in calls:
                    print(f"  {c['caller']} %{c['instruction']} → {c['callee']}   goals {c['goals']}")
            print("Conditional scope")
            for reason in BOUNDARY:
                print("  " + reason)
    return 0
