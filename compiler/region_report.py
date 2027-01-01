"""Self-contained, offline view of a single region plan or verified receipt."""
import json
from pathlib import Path


def exact(term):
    # JavaScript Numbers would silently round e.g. the u64 upper bound.
    if isinstance(term, (tuple, list)):
        return [exact(x) for x in term]
    return str(term)


def render(report, files, paths_by_site, focus=None):
    # Embed only source lines attributed to a check. Never interpolate Zig,
    # paths or reader messages directly into HTML or executable JavaScript.
    lines = {path: data.decode().split("\n") for path, data in files.items()}
    data = {}
    for k in ("declarations", "other_src_zig_files", "trace_theorems",
              "zig_inputs", "call_syntax", "replay", "zig", "lean", "proof", "trusted"):
        if k in report:
            data[k] = report[k]
    data["profiles"] = {
        name: {k: p[k] for k in ("external_preconditions", "limits")}
        for name, p in report["profiles"].items()
    }
    data["obligations"] = [{k: exact(v) for k, v in goal.items()} for goal in report["obligations"]]
    data["sites"] = [
        [s["file"], s["method"], s["line"], s["kind"], s["goals"]]
        for s in report["sites"]
    ]
    # Intern the source conditions shared by many paths in a basic block.
    facts = {}
    data["paths"] = [
        [[goal, profile, [facts.setdefault(f, len(facts)) for f in assumptions], conclusion]
         for goal, profile, assumptions, conclusion in paths_by_site[path, method, line, kind]]
        for path, method, line, kind, _ in data["sites"]
    ]
    data["facts"] = list(facts)
    data["source"] = {f"{p}:{n}": lines[p][n - 1].strip() for p, _, n, *_ in data["sites"]}
    data["callers"] = [dict(profile=key, **edge) for key, profile in report["profiles"].items()
                       for edge in profile.get("caller_contracts", ())]
    for edge in data["callers"]:
        path, line = edge["file"], edge["line"]
        data["source"][f"{path}:{line}"] = lines[path][line-1].strip()
    data["blockers"] = report.get("scope", {}).get("blockers", [])
    if focus:
        data["focus"] = [focus["file"], focus["line"]]
    payload = json.dumps(data, ensure_ascii=True, separators=(",", ":")).replace("<", "\\u003c")
    template = Path(__file__).with_name("region_report.html").read_text(encoding="utf-8")
    return template.replace("{{REPORT}}", payload).encode("utf-8")
