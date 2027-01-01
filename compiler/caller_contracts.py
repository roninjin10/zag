"""Provenance of call-site implications, separate from open entry premises.

A binding names emitted checks from a single reader. Their goal numbers are
resolved before cross-profile deduplication, so another reader cannot supply
a missing check just by using the same function or kind.
"""
from collections import Counter, defaultdict
import subprocess

from .capture import require
from .frame_syntax import tokenize


def bind(files, profile, paths, pending, contracts):
    goals = defaultdict(set)
    for method, line, kind, goal, _ in pending:
        goals[method, line, kind].add(goal)
        goals[method, None, kind].add(goal)
    lines = {}
    bound = []
    for edge in contracts:
        caller, callee, line = edge["caller"], edge["callee"], edge["line"]
        path = paths.get(caller)
        require(path in files and type(line) is int and line > 0, f"{profile}: unbound caller {caller}")
        if path not in lines:
            lines[path] = files[path].split(b"\n")
        name = callee.split(".")[-1]
        require(line <= len(lines[path]) and name in {t for t, _ in tokenize(lines[path][line - 1])},
                f"{path}:{line}: missing call target {callee}")
        kinds = list(dict.fromkeys(edge["checks"]))
        require(kinds and edge["requirement"].strip(), f"{path}:{line}: empty caller implication")
        at = line if edge.get("same_line") else None
        evidence = {}
        for kind in kinds:
            ids = sorted(goals[caller, at, kind])
            require(ids, f"{path}:{line}: no evidence for {caller} → {callee} ({kind})")
            evidence[kind] = ids
        bound.append(dict(caller=caller, callee=callee, file=path, line=line,
                          requirement=edge["requirement"], evidence=evidence,
                          goals=sorted(set().union(*evidence.values()))))
    return bound


def bind_returns(profiles, pending):
    """Require checked return facts for each flat-frame transition we use."""
    from .frame_regions import ABI, STEP, STEP_SPACE
    frame = profiles["frame"]
    required = {}
    for name, (arguments, _) in ABI.items():
        params = arguments.split()
        facts = []
        if "regs" in params:
            facts.extend(["exit invariant"] * 2)
            for key in ("stack", "mem"):
                if key in params:
                    facts.append("initialized " + key + " on return")
        if name in STEP_SPACE:
            facts.extend(("step pc advance", "step stack footprint"))
        if name in (*STEP, "evmRun", "evmStep"):
            facts.extend(("ret initialized range", "revert initialized range", "running pc invariant"))
        if name == "chargeGasAndGrowMem":
            facts.extend(("growth postcondition", "growth never publishes output", "growth never publishes output"))
        if name == "markJumpDests":
            facts.append("bitmap fully initialized")
        required[name] = facts
    # Check each modeled exit before merging IDs. Repeated paths and the
    # two frame inequalities must survive even when goals deduplicate.
    sites, counts, paths = defaultdict(set), Counter(), defaultdict(list)
    stop = 0
    for method, line, start, end in frame["return_spans"]:
        require(method in required and stop <= start <= end <= len(pending), "invalid return span")
        stop = end
        checks = pending[start:end]
        require(all((m, at) == (method, line) for m, at, *_ in checks)
                and Counter(k for _, _, k, *_ in checks) == Counter(required[method]),
                f"{method}:{line}: incomplete return obligations")
        counts[method] += 1
        path = {}
        for _, _, kind, goal, _ in checks:
            sites[method, kind].add(goal)
            path.setdefault(kind, []).append(goal)
        paths[method].append(dict(line=line, evidence=path))
    require(dict(counts) == frame["exit_counts"] and all(counts[m] for m in required),
            "missing modeled frame return")
    del frame["return_spans"]
    frame["return_paths"] = dict(paths)
    for key in ("frame", "local_frame", "local_steps", "local_arrays"):
        for edge in profiles.get(key, {}).get("caller_contracts", []):
            callee = edge["callee"].split(".")[-1]
            require(callee in required, f"unknown pointer callee {callee}")
            evidence = {}
            for fact in required[callee]:
                ids = sorted(sites[callee, fact])
                require(ids, f"no checked return fact for {callee}: {fact}")
                evidence[fact] = ids
            if evidence:
                edge["return_evidence"] = evidence


def check_direct_calls(files, reports, stack_files, copy_files, frame_files=()):
    """Count direct spellings in selected modules independently of the readers.

    No resolution of aliases, function pointers or generic instantiations is
    implied. A second call on the same line is still a second obligation.
    """
    from .frame_regions import ABI

    def selected(path, name):
        return ((path in frame_files and name in ABI)
                or (path in stack_files and name.endswith("_unsafe"))
                or (path in copy_files and name in {"copySmall", "copyEnds"}))

    calls = Counter()
    for path in sorted(set(stack_files) | set(copy_files) | set(frame_files)):
        ts = tokenize(files[path])
        for i, ((name, line), (punct, _)) in enumerate(zip(ts, ts[1:])):
            if punct == "(" and selected(path, name) and (not i or ts[i-1][0] != "fn"):
                calls[path, line, name] += 1
    evidence = Counter()
    for edge in all_edges(reports):
        path, name = edge["file"], edge["callee"].split(".")[-1]
        if selected(path, name):
            evidence[path, edge["line"], name] += 1
    require(calls == evidence,
            f"direct caller coverage differs: missing {dict(calls - evidence)}, extra {dict(evidence - calls)}")


def all_edges(profiles):
    return [dict(profile=key, **edge) for key, p in profiles.items()
            for edge in p.get("caller_contracts", [])]


def tracked_zig(root):
    """Count the entire Git index, including sparse paths. Never infer checking from this."""
    if not (root / ".git").exists():
        return None
    try:
        rows = subprocess.run(["git", "-C", str(root), "ls-files", "--cached", "-z", "--", "*.zig"],
                              capture_output=True, timeout=15, check=True).stdout.split(b"\0")
    except (FileNotFoundError, subprocess.CalledProcessError):
        return None
    return sorted({p.decode("utf-8", "surrogateescape") for p in rows if p})


def scope(root, index, files, declarations, profiles):
    tracked = tracked_zig(root)
    others = [] if tracked is None else sorted(set(tracked) - set(index))
    obligations = {key: p["external_preconditions"] for key, p in profiles.items() if p["external_preconditions"]}
    missing = sum(d["mode"] == "uncovered" for group in declarations.values() for d in group)
    partial = sum(d["mode"] == "partial" for group in declarations.values() for d in group)
    reasons = []
    if tracked is None:
        reasons.append("repository-wide Git inventory unavailable")
    if others:
        reasons.append(f"{len(others)} tracked Zig files outside the current src inventory")
    if len(index) != len(files):
        reasons.append(f"{len(index) - len(files)} other src Zig files are outside this profile")
    if missing or partial:
        reasons.append(f"{missing} uncovered and {partial} partially checked declarations in selected files")
    if obligations:
        reasons.append(f"{sum(map(len, obligations.values()))} outstanding profile premises (some shared)")
    # An inventory does not resolve comptime instantiations, indirect calls or
    # caller-supplied foreign functions. Never infer closure from zero counters.
    reasons.append("no whole-build call graph or proof of external callers and host memory")
    return dict(tracked_zig_count=None if tracked is None else len(tracked),
                outside_src_inventory=others, open_premises=obligations, blockers=reasons)
