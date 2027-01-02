"""Transport defined struct values through ordinary typed return instructions."""
from graphlib import CycleError, TopologicalSorter

from . import access_fill, access_result, access_text
from .access_body import STORE, analyze
from .access_evidence import prefix_record
from .access_graph import prefixes
from .air_check import encoded
from .capture import require


BOUNDARY = (
    "All normal exits return a constructed value or the exact result of a checked call. "
    "The structural checker binds exits, types, stores and dependencies to trusted AIR. Given those "
    "field copies, the kernel proves that any finite chain preserves initialized logical fields. "
    "This grants no permission on padding or on memory reached through a pointer field.")


def describe(b):
    return dict(type=b.result_type[0], calls=sorted(b.relay_exits),
                constructors=sorted(b.direct_returns, key=lambda r: r["at"]))


def derive(bodies, active, graph):
    results = {k: describe(bodies[k]) for k in sorted(active) if bodies[k].post == "forwarded"}
    if not results:
        return {}
    copies = uses = 0
    for row in graph.values():
        scope = row.get("prefix", row)
        if "open" not in scope:
            uses += sum(target in results for _, target in scope["calls"])
            copies += len(scope.get("forwardedStores", []))
    return dict(forwardedResults=results, forwardedUses=uses, forwardedCopies=copies,
                forwardedBoundary=BOUNDARY)


def bind_returns(graph, bodies, active, proofs, claims):
    """Rebuild producers in dependency order. No circular return hypotheses."""
    deps = {k: {dst for _, _, dst, _ in proof["calls"]} for k, proof in proofs.items()}
    try:
        order = list(TopologicalSorter(deps).static_order())
    except CycleError:
        require(False, "cyclic struct return proof")
    require(active.keys() >= set(order), "unresolved struct source")
    summaries = {k: (bodies[k].params, bodies[k].post) for k in active if bodies[k].post is not None}
    writers = {k: bodies[k].writer for k in active if bodies[k].writer}
    types = {k: bodies[k].result_type for k in active}
    established, arities = {}, {}
    for k in order:
        b = bodies[k]
        r = access_text.capture(b)
        check = analyze(r, b.record, summaries, b.scalar_sites, writers, result_types=types)
        access_result.recognize(r, check)
        access_fill.recognize(r, check)
        require(not check.barrier and check.post == b.post and check.result_type == b.result_type and
                b.result_type[1] == "struct" and check.params == b.params and
                check.local == b.local and check.events == b.events and check.instantiations == b.instantiations and
                encoded(check.direct_returns) == encoded(b.direct_returns) and
                encoded(check.construction) == encoded(b.construction) and encoded(check.fill) == encoded(b.fill),
                "changed struct source")
        ty = b.result_type[0]
        for item in check.direct_returns:
            require(arities.setdefault(ty, item["arity"]) == item["arity"], "inconsistent struct field count")
        if k not in proofs:
            require((b.post == "aggregate" and b.construction) or (b.post == "record" and b.direct_returns),
                    "unconstructed struct source")
        else:
            proof = proofs[k]
            require(proof["calls"] and encoded(describe(check)) == encoded(proof), "changed return paths")
            pcs = {pc: n[1] for pc, n in enumerate(r["instructions"])
                   if n and n[0] in ("ret", "ret_safe", "ret_load")}
            exits = []
            for pc, source, target, post in proof["calls"]:
                require(established.get(target) == (ty, post) and pcs.get(pc) == source and
                        [source, target] in graph[k]["calls"] and graph[k]["instantiations"].get(source) == post,
                        "wrong struct call identity or type")
                exits.append(pc)
                claims[f"Return{k}At{pc}From{source}Target{target}"] = ("copy", established[target][0], ty)
            for item in proof["constructors"]:
                require(pcs.get(item["at"]) == item["constructor"] and item["type"] == ty,
                        "wrong struct constructor")
                exits.append(item["at"])
            count = len(pcs)
            require(sorted(exits) == list(pcs), "uncovered struct exit")
            position = {pc: i for i, pc in enumerate(pcs)}
            claims[f"Return{k}Selection"] = ("choice", count, [position[pc] for pc in sorted(exits)])
        established[k] = (ty, b.post)


def audit_consumers(graph, bodies, active, consumers):
    """Replay even when the receipt claims no stores from the forwarded call."""
    summaries = {k: (b.params, b.post) for k, b in bodies.items() if b.post is not None}
    writers = {k: b.writer for k, b in bodies.items() if b.writer}
    for k in consumers:
        row, b = graph[k], bodies[k]
        if "control" in row:
            # access_control.recheck reconstructs this cut from raw AIR.
            continue
        require(b.returned, "missing forwarded caller AIR")
        r = access_text.capture(b)
        fresh = analyze(r, b.record, summaries, b.scalar_sites, writers)
        selected = row.get("prefix", row)
        calls = {pc for pc, _ in selected["calls"]}
        events = {pc for pc, _, _ in selected["local"]}
        stores = [s for s in fresh.relay_stores if s[0] in events]
        actual = {pc for pc, post in fresh.instantiations.items() if pc in calls and post == "forwarded"}
        require([[e.pc, e.target] for e in fresh.calls] == row["calls"] and
                actual == {pc for pc, post in selected["instantiations"].items() if post == "forwarded"} and
                encoded(stores) == encoded(selected.get("forwardedStores", [])) and
                fresh.events[:len(selected["local"])] == selected["local"] and
                (k not in active or (not fresh.barrier and fresh.events == selected["local"])),
                "changed forwarded caller AIR")


def bindings(data, bodies):
    graph = data["records"]
    keys = ("forwardedResults", "forwardedUses", "forwardedCopies", "forwardedBoundary")
    claimed = {key: data[key] for key in keys if key in data}
    active = {i: r["requires"] for i, r in graph.items() if "open" not in r}
    expected = derive(bodies, active, graph) if bodies else {}
    proofs = expected.get("forwardedResults", {})
    require(encoded(expected) == encoded(claimed) and
            {k for k, row in graph.items() if row.get("result") == "forwarded"} == proofs.keys(),
            "unbound forwarded struct returns")
    roots, consumers = set(proofs), set()
    claims = {}
    for k, row in graph.items():
        scope = row.get("prefix", row)
        require("forwardedStores" not in row or k in active, "store outside checked scope")
        if "open" in scope:
            continue
        calls = {pc: target for pc, target in scope["calls"] if target in proofs}
        used = {pc for pc, v in scope.get("instantiations", {}).items() if v == "forwarded"}
        require(calls.keys() == used, "unmatched forwarded call")
        if not used:
            require("forwardedStores" not in scope, "store without forwarded call")
            continue
        consumers.add(k)
        b = bodies[k]
        if k in active:
            roots.add(k)
        elif "control" not in row:
            # Projected prefixes are rechecked in access_control.recheck.
            cut = prefixes(bodies, active, candidates={k: b}).get(k)
            require(cut and encoded(scope) == encoded(prefix_record(bodies, active, b, cut)),
                    "wrong forwarded prefix")
        events = {pc: (mode, root) for pc, mode, root in scope["local"]}
        for pc, src, dst, root, path, ty in scope.get("forwardedStores", ()):
            mode = "initialize" if root < 0 else STORE
            require(src in calls and events.get(pc) == (mode, root) and proofs[calls[src]]["type"] == ty,
                    "unmatched forwarded store")
            claims[f"Return{k}Store{pc}At{dst}From{src}"] = ("copy", proofs[calls[src]]["type"], ty)
    if proofs:
        access_text.audit_dependencies(graph, bodies, roots)
        audit_consumers(graph, bodies, active, consumers)
        bind_returns(graph, bodies, active, proofs, claims)
        claims["FieldPreservation"] = ("relay", None, None)
    return claims
