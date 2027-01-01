"""Coverage accounting only. Never authorize calls based on this inventory."""
from collections import Counter
from pathlib import Path
import json
import re

from .air import digest
from .air_graph import DIRECT_CALLS, _signature, _object, _PAYLOAD
from .capture import require

CALLS = DIRECT_CALLS | {"call_always_tail"}


def scan(record, raw_hash):
    require(record["schema"] in ("oksolc.fresh-air.v3", "zag.air-inventory.v2") and
            record["capturePoint"] == "after-sema-before-legalize", "expected fresh AIR v3")
    signature = None
    try:
        _signature(record)
    except ValueError as e:
        signature = str(e)
    calls, unknown, unsupported = [], [], Counter()
    for i in record["instructions"]:
        tag = i["tag"]
        if not i["payloadVisited"]:
            # May include descendants of opaque containers. Never count as proved.
            if tag in CALLS:
                unknown.append(i["index"])
            continue
        if tag not in _PAYLOAD or i.get("unsupportedPayload"):
            unsupported[tag] += 1
        if tag not in CALLS:
            continue
        callee = i.get("callee", {})
        identity = callee.get("identity", {})
        if callee.get("kind") == "function" and "name" in identity:
            calls.append((i["index"], identity["name"], identity["sourceFile"], identity["sourceSha256"]))
        else:
            unknown.append(i["index"])
    return dict(source=record["sourceFile"], sourceHash=record["sourceSha256"],
                recordHash=raw_hash, signatureBlock=signature, unmodeledTags=dict(unsupported),
                calls=calls, unknownCalls=unknown, generic=record["signature"]["genericInstance"])


def inventory(directory, roots, source_hashes):
    nodes, configurations, schemas = {}, {}, set()
    for p in sorted(Path(directory).glob("*.json")):
        require(not p.is_symlink() and p.is_file() and p.stat().st_size, f"empty or missing AIR record {p.name}")
        data = p.read_bytes()
        r = json.loads(data, object_pairs_hook=_object)
        schemas.add(r["schema"])
        name = r["name"]
        require(p.name == digest(name.encode()) + ".json" and name not in nodes,
                "record identity mismatch")
        row = nodes[name] = scan(r, digest(data))
        config = r["configuration"]
        key = digest(json.dumps(config, sort_keys=True).encode())
        configurations[key] = config
        row["configuration"] = key
        row["sourceBound"] = source_hashes.get(row["source"]) == row["sourceHash"]
        del r, data
    require(len(schemas) == 1, "empty or mixed AIR schemas")
    require(nodes and roots and len(set(roots)) == len(roots), "empty inventory or duplicate root")
    if "zag.air-inventory.v2" in schemas:
        by_name = {}
        ids = set()
        for name in nodes:
            display, sep, index = name.rpartition("#")
            require(display and sep and re.fullmatch(r"0|[1-9][0-9]*", index) and index not in ids,
                    "invalid or duplicate build-local function id")
            ids.add(index)
            by_name.setdefault(display, []).append(name)
        for root in roots:
            require(len(by_name.get(root, [])) == 1, f"missing or ambiguous export {root}")
        roots = [by_name[root][0] for root in roots]
    for root in roots:
        require(root in nodes and nodes[root]["sourceBound"], f"missing source-bound export {root}")
    for node in nodes.values():
        resolved, missing = [], []
        for idx, name, file, sha in node["calls"]:
            if name not in nodes:
                missing.append([idx, name])
                continue
            target = nodes[name]
            require(target["source"] == file and target["sourceHash"] == sha,
                    f"conflicting direct target identity {name}")
            resolved.append([idx, name])
        node["calls"] = resolved
        node["missing"] = missing
    seen, todo = set(), list(roots)
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(target for _, target in nodes[name]["calls"])

    def counts(selection):
        rows = [nodes[n] for n in selection]
        return dict(bodies=len(rows), directSites=sum(len(n["calls"]) for n in rows),
                    unresolvedSites=sum(len(n["unknownCalls"]) + len(n["missing"]) for n in rows),
                    sourceBound=sum(n["sourceBound"] for n in rows), generic=sum(n["generic"] for n in rows),
                    unsupportedSignatures=sum(n["signatureBlock"] is not None for n in rows),
                    unmodeledBodies=sum(bool(n["unmodeledTags"]) for n in rows))
    return dict(format="zag/air-scope/1", complete=False, proof=False, roots=roots, schema=schemas.pop(),
                configurations=configurations, records=nodes, directClosure=sorted(seen),
                counts=dict(all=counts(nodes), directClosure=counts(seen), entries=counts(roots)))


def compare_incoming(scope, proof):
    """Audit the population, without using an inventory fact to prove a call.

    Index numbers change between builds. Compare multisets, retaining each
    caller's instruction positions and the multiplicity of indistinguishable
    display names. Restrict this comparison to single-configuration captures.
    """
    require(scope["format"] == "zag/air-scope/1" and scope["schema"] == "zag.air-inventory.v2"
            and proof["format"] == "zag/air-native/1" and scope["target"] == proof["target"],
            "wrong population or target")
    if proof["capture"] == "fresh":
        require(all(scope[k] == proof[k] for k in ("revision", "adapter", "zig")),
                "inventory revision or build adapter mismatch")
    configs = scope["configurations"]
    require(all(digest(json.dumps(c, sort_keys=True).encode()) == k for k, c in configs.items()),
            "incorrect inventory configuration identity")
    require(len(configs) == 1 and proof["configurations"] and all(
        digest(json.dumps(c, sort_keys=True).encode()) in configs for c in proof["configurations"].values()),
        "population configuration mismatch")
    inc = proof["incoming"]
    files = dict(proof["sources"])
    for path, sha in inc["sources"].items():
        require(files.setdefault(path, sha) == sha, "conflicting caller and body sources")

    def display(name):
        label, sep, suffix = name.rpartition("#")
        require(label and sep and suffix.isdecimal(), "population comparison requires indexed records")
        return label

    def key(name):
        label = display(name)
        origins = [f for f in files if label.startswith(f[:-4].replace("/", ".") + ".")]
        require(len(origins) == 1, "ambiguous population source")
        return origins[0], label.rsplit(".", 1)[-1]

    nodes = scope["records"]
    def bound(name):
        n = nodes[name]
        require(n["sourceBound"] and files.get(n["source"]) == n["sourceHash"]
                and n["configuration"] in configs and key(name)[0] == n["source"],
                "unbound population member")
        return display(name)

    targets = list(proof["records"]) + list(inc.get("forwarding", {}))
    selectors = set(map(key, targets))
    members = {n for n, row in nodes.items() if
               (row["source"], display(n).rsplit(".", 1)[-1]) in selectors}
    expected = Counter(bound(n) for n in members)
    require(expected == Counter(map(display, targets)), "selected body or wrapper population changed")
    bodies = set(map(key, proof["records"]))
    callers = Counter()
    for name, row in nodes.items():
        edges = tuple(sorted((i, display(t)) for i, t in row["calls"] if t in members))
        if edges and not (name in members and key(name) in bodies):
            callers[bound(name), edges] += 1
    incoming = {}
    for site in inc["sites"]:
        incoming.setdefault(site["caller"], []).append((site["instruction"], display(site["callee"])))
    observed = Counter((display(n), tuple(sorted(v))) for n, v in incoming.items())
    require(callers == observed, f"incoming population mismatch: {(callers-observed).total()} missing, "
            f"{(observed-callers).total()} extra or changed caller groups")
    return dict(targets=expected.total(), distinctTargetNames=len(expected), callers=observed.total(),
                directSites=len(inc["sites"]), revision=scope["revision"], complete=False)
