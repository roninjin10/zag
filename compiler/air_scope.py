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
