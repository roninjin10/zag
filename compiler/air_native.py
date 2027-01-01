"""Conditional contract replay for selected symbols from a native module graph."""
from dataclasses import asdict
import gzip
import json
import math
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import zlib

from . import air_graph, regions
from .air_check import BOUNDARY, encoded
from .air_proof import Proof
from .capture import require
from .comptime import plan_section

ROOT = Path(__file__).resolve().parents[1]


def read_policy(work, policy, timeout):
    (work/"plan.zig").write_bytes((ROOT/"lib/Air.zag").read_bytes() + b"\npub const check_arithmetic = true;\n")
    (work/"policy.zig").write_bytes(policy)
    subprocess.run(["zig", "build-obj", "plan.zig", "-OReleaseFast", "-fstrip", "-fllvm"],
                   cwd=work, check=True, timeout=timeout)
    units = plan_section((work/"plan.o").read_bytes())
    require(isinstance(units, list) and units, "empty native policy")
    contracts = {}
    for unit in units:
        require(isinstance(unit, dict) and unit.keys() == {"file", "symbol", "contract"},
                "expected native file, symbol and contract")
        file, symbol = unit["file"], unit["symbol"]
        require(re.fullmatch(r"(?:[\w-]+/)*[\w-]+\.zig", file) and
                re.fullmatch(r"[A-Za-z_]\w*", symbol), "invalid native selector")
        key = file, symbol
        require(key not in contracts, "duplicate native selector")
        contracts[key] = unit["contract"] or {}
    return contracts


def check(src, directory, contracts, *, prove_arguments=False):
    selected, files, bindings = {}, {}, {}
    wrappers = {k: v for k, v in contracts.items() if "forward" in v}
    require(not wrappers or prove_arguments, "forwarding requires incoming caller proofs")
    contracts = {k: v for k, v in contracts.items() if k not in wrappers}
    ids, schemas = set(), set()
    for p in sorted(directory.glob("*.json")):
        require(p.is_file() and not p.is_symlink(), "expected ordinary record")
        r = json.loads(p.read_bytes(), object_pairs_hook=air_graph._object)
        schemas.add(r["schema"])
        require(len(schemas) == 1 and r["schema"] in ("zag.air-focus.v1", "zag.air-focus.v2"),
                "expected focused proof capture")
        name, file = r["name"], r["sourceFile"]
        require(p.name == regions.digest(name.encode()) + ".json", "record identity mismatch")
        display = name
        if r["schema"] == "zag.air-focus.v2":
            display, sep, index = name.rpartition("#")
            require(display and sep and re.fullmatch(r"0|[1-9][0-9]*", index) and index not in ids,
                    "invalid or duplicate native function index")
            ids.add(index)
        key = file, display.rsplit(".", 1)[-1]
        if key in contracts:
            if file not in files:
                path = src / file
                require(path.is_file() and path.resolve() == path, "invalid native source")
                files[file] = path.read_bytes()
            selected[name] = r["configuration"]
            bindings[name] = key
    require(set(bindings.values()) == contracts.keys(), "unmatched native policy entry")
    proof = Proof(check_arithmetic=True)
    hashes, roots = {}, {}
    for name, config in selected.items():
        # The same declaration can have several distinct compiled bodies.
        # Each identity is checked independently in its own closed graph.
        graph = air_graph.load(directory, files, [name], allow_cycles=True, focus_config=config,
                               indexed="zag.air-focus.v2" in schemas)
        require(graph.keys() <= selected.keys(), "uncontracted native callee")
        specs = {n: contracts[bindings[n]] for n in graph}
        proof.graph(graph, specs)
        hashes[name] = regions.digest(encoded(graph[name]))
        roots[name] = graph[name]
    require(proof.goals, "no native obligations")
    evidence = dict(records=hashes, configurations=selected,
                    sources={k: regions.digest(v) for k, v in files.items()})
    if prove_arguments:
        from .air_arguments import project
        evidence["incoming"] = project(proof, src, directory, contracts, roots, wrappers=wrappers)
    return proof, evidence


def verify(src, directory, work, policy, timeout, *, prove_arguments=False):
    contracts = read_policy(work, policy, timeout)
    proof, evidence = check(src, directory, contracts, prove_arguments=prove_arguments)
    libs = {n: (ROOT/"lib"/n).read_bytes() for n in
            ("Air.zag", "Regions.zag", "Derive.zag", "Replay.lean")}
    theory, replay, _ = regions.verify(work, {}, list(proof.goals), shutil.which, libs, timeout,
                                     (ROOT/".zigversion").read_text().strip(),
                                     (ROOT/"lean-toolchain").read_text().strip(),
                                     proof.sites, trace=False)
    boundary = list(BOUNDARY)
    if prove_arguments:
        boundary.append("Incoming proofs cover the scalar requirements of the listed calls assuming defined "
                        "caller execution and well-typed operands. The enclosing callers and the indicated "
                        "pointer and slice regions remain unverified.")
        if evidence["incoming"].get("forwarding"):
            boundary.append("Forwarded conditions apply only along the listed direct paths into each wrapper. "
                            "Other entries and opaque arguments remain unverified.")
        if evidence["incoming"]["frameReview"]:
            boundary.append("Each slice transfer needs the listed entry bounds and live initialized storage. "
                            "A conditional frame assumes defined sequential execution, fresh local storage, "
                            "ordinary memory and any listed separation from the actual return area. "
                            "An open frame also requires preservation across the caller prefix. "
                            "The separate frame review is a diagnostic index.")
    return dict(format="zag/air-native/1", complete=False, status="conditional", boundary=boundary,
                policy=regions.digest(policy), libraries={n: regions.digest(b) for n, b in libs.items()},
                goals=[asdict(g) for g in proof.goals], sites=proof.sites, theory=theory, replay=replay,
                calls=[dict(caller=a, instruction=i, callee=b, goals=sorted(ids))
                       for (a, i, b), ids in sorted(proof.calls.items())], **evidence)


def supplied(src, air, projections, policy, timeout, *, prove_arguments=False):
    """Verify an existing compiler capture, without trusting an earlier receipt."""
    require(math.isfinite(timeout) and timeout > 0, "expected a positive timeout")
    snapshots = {}

    def read(path):
        raw = gzip.decompress(path.read_bytes())
        data = json.loads(raw, object_pairs_hook=air_graph._object)
        require(isinstance(data, dict) and data and encoded(data) == raw, "expected canonical snapshot")
        require(path.name not in snapshots, "ambiguous snapshot names")
        snapshots[path.name] = regions.digest(raw)
        return data

    with tempfile.TemporaryDirectory(prefix="zag-native-replay-") as tmp:
        work = Path(tmp).resolve()
        if air.is_dir():
            require(projections is None, "place caller projections in the AIR directory")
            directory = air.resolve()
            prove_arguments = prove_arguments or any(directory.glob("*.caller"))
        else:
            require(not prove_arguments or projections, "supply the matching --projections snapshot")
            directory = work / "air"
            directory.mkdir()
            for name, record in read(air).items():
                require(name == record["name"], "snapshot identity mismatch")
                path = directory / (regions.digest(name.encode()) + ".json")
                path.write_bytes(encoded(record))
            if projections:
                prove_arguments = True
                for name, raw in read(projections).items():
                    require(re.fullmatch(r"[0-9]+\.caller", name) and isinstance(raw, str),
                            "invalid snapshot caller")
                    (directory / name).write_text(raw)
        data = verify(src.resolve(strict=True), directory, work, policy, timeout,
                      prove_arguments=prove_arguments)
        data.update(snapshots=snapshots, capture="offline")
        data["boundary"].append("Replay assumes the supplied AIR accurately represents the indicated "
                                "build. Only the referenced Zig sources were matched to this checkout.")
        return data


def run(opts, publish):
    require(not (opts.record and opts.against), "choose --record or --against")
    try:
        data = supplied(opts.source, opts.air, opts.projections, opts.policy.read_bytes(), opts.timeout,
                        prove_arguments=opts.prove_arguments)
    except (KeyError, TypeError, IndexError, AttributeError, EOFError, RecursionError, zlib.error) as e:
        raise ValueError(f"incomplete native capture or policy: {e}") from e
    raw = encoded(data)
    if opts.against:
        require(raw == opts.against.read_bytes(), "native AIR receipt mismatch")
    if opts.record:
        publish([(opts.record, raw, False)])
    if opts.json:
        print(raw.decode(), end="")
    else:
        print(f"Supplied AIR · bodies {len(data['records'])} · {data['replay']}")
        if "incoming" in data:
            calls = data["incoming"]["sites"]
            scalar = sum(bool(s["scalarGoals"]) for s in calls)
            pending = sum(len(s["unprovedRegions"]) for s in calls)
            print(f"Incoming calls {len(calls)} · with numerical requirements {scalar} · open regions {pending}")
            frames = [t["frame"] for s in calls for t in s["regionTransfers"]]
            if frames:
                passed = sum(f["status"] == "conditional" for f in frames)
                print(f"Caller prefixes · {passed} conditional frames · {len(frames) - passed} open")
        print("Conditional scope")
        for reason in data["boundary"]:
            print("  " + reason)
    return int(opts.require_complete and not data["complete"])
