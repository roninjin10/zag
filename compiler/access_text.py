"""Prove static terminated text at every normal exit, including forwarded calls.

None of the returned addresses is registered as an ordinary region. The
separate result contract covers a read through the first zero only.
"""
import zlib

from . import access_capture
from .air import digest
from .air_check import encoded
from .capture import require


# Exact pinned Zig 0.17.1 InternPool types. A bare type is never a proof.
POINTER = (48, "many", 2, True, False, False)
SLICE = 50
BOUNDARY = (
    "Defined Zig evaluation includes a valid enum tag. Direct foreign enum arguments are excluded. "
    "The compiler supplies exhaustive enum names and immutable, initialized array storage, including "
    "the zero sentinel, valid while the image is loaded. The checker requires a defined enum, exact "
    "spill and reload or direct pointer extraction, and covers every normal exit and forwarded call. "
    "The structural checker supplies all operand and exit identities. The kernel proves preservation "
    "for matching spill slots and bounds a scan through the first zero even with interior zeros. "
    "No write, free, arbitrary "
    "index or post-unload access is authorized. Ordinary entry and scalar premises still apply.")


def word(x):
    return type(x) is int and 0 <= x < 2**64


def candidate(r):
    return (tuple(r["result"]) == POINTER or
            (not r["parameters"] and r["body"] == [0] and len(r["instructions"]) == 1))


def validate(r):
    tab = r["instructions"]
    result = r["result"]
    optional = result[1] == "optional" or (len(result) == 6 and result[4] is True)
    last = -1
    require(isinstance(r["returnConstants"], list), "missing return constants")
    for pc, tag, v in r["returnConstants"]:
        require(word(pc) and last < pc < len(tab) and tab[pc] == ["ret", -3] and
                ((tag == "null" and word(v) and optional) or
                 (tag == "bool" and type(v) is bool and r["result"] == [33, "bool"])),
                "invalid constant return")
        last = pc


def extent(data):
    return all(map(word, data)) and data[-3] + 1 == data[-2] and data[-1] == 0


def named(t, node, choices):
    """A defined enum input or a join of guarded, typed optional payloads."""
    if len(node) != 8:
        return False
    _, source, enum, view, pointer, count, names, backing = node
    if not (all(map(word, (source, enum, view, pointer, count, backing))) and
            (view, pointer) == (SLICE, POINTER[0]) and isinstance(names, list) and
            count == len(names) > 0 and all(isinstance(row, list) and len(row) == 5 and
            row[0] == i and extent(row) for i, row in enumerate(names)) and
            len({row[1] for row in names}) == count):
        return False
    origin = t[source]
    # An external enum argument needs an independent proof of membership.
    # For now require a checked payload on every incoming edge.
    guarded = {q[1]: q[2] for q in choices if q[0] == "arm" and q[6:8] == ("optional", True)}

    def payload(k):
        return k in guarded and t[k] == ["optional_payload", guarded[k], [enum, "enum"]]

    if payload(source):
        return True
    return origin[0] == "block" and any(
        q[0] == "join" and q[1] == source and q[2] and all(payload(k) for _, k in q[2])
        for q in choices)


def slot(ty, child, const):
    return (isinstance(ty, list) and len(ty) == 6 and word(ty[0]) and ty[1] == "one" and
            word(ty[2]) and ty[2] == child and ty[3] is const and ty[4] is False and ty[5] is True)


def projection(t, seq, b):
    """Consume the end of one basic block, with no intervening use or escape."""
    pcs = seq[:-1]
    if len(pcs) >= 2:
        name, ptr = pcs[-2:]
        if t[name][0] == "tag_name" and t[ptr] == ["slice_ptr", name, list(POINTER)]:
            return dict(name=name, projection=ptr, fields=t[name][1:])
    if len(pcs) < 5:
        return None
    read = pcs[-1]
    field = pcs[-2]
    cast = pcs[-3] if t[pcs[-3]][0] == "ptr_cast" else None
    i = -6 if cast is not None else -5
    if len(pcs) < -i:
        return None
    name, alloc, store = pcs[i:i+3]
    root = -alloc-1
    if not (t[name][0] == "tag_name" and t[alloc][0] == "alloc" and slot(t[alloc][1], SLICE, False) and
            t[store] == ["store", alloc, name] and (store, "initialize", root) in b.events and
            t[read] == ["load", field, list(POINTER)] and (read, "read", root) in b.events):
        return None
    if cast is not None and not (t[cast][1] == alloc and slot(t[cast][2], SLICE, True)):
        return None
    base = alloc if cast is None else cast
    if not (t[field][:2] == ["ptr_slice_ptr_ptr", base] and slot(t[field][2], POINTER[0], cast is not None)):
        return None
    return dict(name=name, fields=t[name][1:], slot=alloc, store=store, cast=cast,
                projection=field, read=read, loadedFrom=t[base][1] if cast is not None else base)


def exits(r, b):
    from .access_body import children
    t = r["instructions"]
    # Terminal instructions are reconciled with the entire table below.
    todo = [r["body"]]
    evidence = {}
    names = set()
    while todo:
        seq = todo.pop()
        for i, pc in enumerate(seq):
            node = t[pc]
            todo.extend(children(node))
            if node[0] != "ret":
                continue
            if i + 1 != len(seq):
                return None
            value = node[1]
            if value == -1 and len(node) == 3 and isinstance(node[2], list):
                desc = node[2]
                if len(desc) != 7 or not extent(desc) or desc[1] != POINTER[0]:
                    return None
                evidence[pc] = dict(literal=desc)
            elif not word(value) or len(node) != 2:
                return None
            elif b.instantiations.get(value) == "static-z" and t[value][0] == "call":
                evidence[pc] = dict(call=value, target=t[value][1])
            elif len(seq) > 1 and value == seq[-2] and (info := projection(t, seq, b)):
                names.add(info["name"])
                evidence[pc] = info
            else:
                return None
    expected = {i for i, n in enumerate(t) if n and n[0] in ("ret", "ret_load", "ret_safe")}
    if (not 0 < len(expected) <= 64 or evidence.keys() != expected or
            names != {i for i, n in enumerate(t) if n and n[0] == "tag_name"}):
        return None
    return sorted(evidence.items())


def capture(body):
    raw = zlib.decompress(body.returned)
    require(digest(raw) == body.record, "changed return AIR")
    r = access_capture.decode(raw)
    require(r["name"] == body.name and r["sourceSha256"] == body.sha and r["sourceFile"] == body.source and
            access_capture.version(r) >= 10, "changed return identity")
    return r


def derive(bodies, active):
    proofs = {}
    for k in sorted(active):
        b = bodies[k]
        if b.post != "static-z":
            continue
        r = capture(b)
        rows = exits(r, b)
        require(rows and tuple(r["result"]) == POINTER, "missing static text exits")
        proofs[k] = dict(record=b.record, exits=rows)
    if not proofs:
        return {}
    uses = sum(e.target in proofs for k in active for e in bodies[k].calls)
    return dict(staticText=proofs, staticTextUses=uses, textBoundary=BOUNDARY)



def bindings(data, bodies):
    """Rebuild local derivations and check all uses against the closed graph.

    Acyclic forwarding must bottom out at concrete objects. This condition
    is independent of the order in which return summaries were discovered.
    """
    from .access_body import analyze
    from .access_evidence import postcondition

    g = data["records"]
    keys = ("staticText", "staticTextUses", "textBoundary")
    claimed = {name: data[name] for name in keys if name in data}
    marked = {k for k, row in g.items() if row.get("result") == "static-z"}
    active = {k for k, rec in g.items() if "open" not in rec}
    require(bodies or not (claimed or marked), "missing original static text AIR")
    expected = derive(bodies, active) if bodies else {}
    proofs = expected.get("staticText", {})
    require(marked == proofs.keys() and encoded(expected) == encoded(claimed), "unbound static text results")
    for k, rec in g.items():
        row = rec.get("prefix", rec)
        if "open" in row:
            continue
        calls = dict(row["calls"])
        used = {pc for pc, fact in row["instantiations"].items() if fact == "static-z"}
        require(used == {pc for pc, target in calls.items() if target in proofs}, "missing static text call")
        if used:
            targets = {e.pc: e.target for e in bodies[k].calls}
            require(rec["record"] == bodies[k].record and all(targets.get(pc) == calls[pc] for pc in used),
                    "changed static text call")
    if not proofs:
        return {}
    audit_dependencies(g, bodies, proofs)
    summaries = {k: (bodies[k].params, bodies[k].post) for k in active if bodies[k].post is not None}
    writers = {k: bodies[k].writer for k in active if bodies[k].writer}
    groups = {}
    pending = {}
    for k, proof in proofs.items():
        body, row = bodies[k], g[k]
        r = capture(body)
        rechecked = analyze(r, body.record, summaries, body.scalar_sites, writers)
        require(rechecked.barrier is None and rechecked.post == "static-z" and
                row["record"] == body.record and row["name"] == r["name"] and
                row["sourceSha256"] == r["sourceSha256"] and row["source"] == r["sourceFile"] and
                row["instructions"] == rechecked.instructions and
                row["calls"] == [[e.pc, e.target] for e in rechecked.calls] and
                row["instantiations"] == {pc: postcondition(x) for pc, x in rechecked.instantiations.items()} and
                row["local"] == rechecked.events and row.get("selections", []) == rechecked.choices and
                encoded(exits(r, rechecked)) == encoded(proof["exits"]), "changed static text trace")
        for e in rechecked.calls:
            if e.pc in rechecked.scalar_sites:
                continue
            dst = e.target
            require(dst in active and g[dst]["record"] == bodies[dst].record and
                    g[dst]["result"] == postcondition(bodies[dst].post), "unbound static text dependency")
        pending[k] = set()
        count = len(proof["exits"])
        groups[f"TextExits{count}"] = ("choice", count, list(range(count)))
        for _, item in proof["exits"]:
            if "call" in item:
                dst = item["target"]
                require(dst in proofs and (item["call"], dst) in map(tuple, row["calls"]),
                        "unresolved static text forwarding")
                pending[k].add(dst)
                groups["TextPointer"] = ("copy", capture(bodies[dst])["result"][0], r["result"][0])
                continue
            if "literal" in item:
                alternatives = [item["literal"]]
            else:
                alternatives = item["fields"][5]
                if "slot" in item:
                    written, loaded = item["slot"], item["loadedFrom"]
                    groups[f"TextSpill{written}At{loaded}"] = ("spill", written, loaded)
            for desc in alternatives:
                end, size, sentinel = desc[-3:]
                groups[f"ZeroAt{end}In{size}"] = ("scanZero", (end, size), sentinel)
    while pending:
        ready = {k for k, deps in pending.items() if not deps}
        require(ready, "cyclic static text forwarding")
        pending = {k: deps-ready for k, deps in pending.items() if k not in ready}
    return groups


def audit_dependencies(graph, bodies, roots):
    """A receipt must keep the proofs used to establish every return.

    Rebuild the entire dependency footprint from trusted bodies. In
    particular removing a table and its index bound together cannot erase
    the obligation that proves the optional payload used by a tag name.
    """
    from .access_evidence import metadata, postcondition, spans
    from .access_graph import audit_obligations

    todo, seen = list(roots), set()
    active = {i: row["requires"] for i, row in graph.items() if "open" not in row}
    while todo:
        k = todo.pop()
        if k in seen:
            continue
        seen.add(k)
        b, row = bodies[k], graph[k]
        require(k in active and not b.barrier, "open return dependency")
        audit_obligations(bodies, active, b, active[k], b.local, b.calls)
        expected = dict(name=b.name, record=b.record, source=b.source, sourceSha256=b.sha,
                        sourceBound=b.source_bound, instructions=b.instructions,
                        calls=[[e.pc, e.target] for e in b.calls], result=postcondition(b.post),
                        instantiations={pc: postcondition(v) for pc, v in b.instantiations.items()},
                        bounds=b.bounds, local=b.events, requires=active[k],
                        **spans(bodies, active, b, active[k], b.calls, len(b.events)))
        transfers = []
        for e in b.calls:
            if e.pc not in b.scalar_sites:
                todo.append(e.target)
                transfers.extend([e.pc, p, e.actual[p].root, mode] for p, mode in sorted(active[e.target].items()))
        expected["transfers"] = transfers
        if b.scalar_sites:
            expected["scalarInvocations"] = {pc: dict(trace, claim=row["scalarInvocations"][pc]["claim"])
                                             for pc, trace in b.scalar_sites.items()}
        if b.fill:
            expected["arrayFill"] = b.fill
        if b.construction:
            expected["construction"] = b.construction
        if b.post == "tagged":
            expected.update(taggedReturns=sorted(b.tagged_returns), taggedExits=b.tag_exits)
        if b.post == "record":
            expected.update(directReturns=b.direct_returns, normalExits=b.direct_exits)
        if "wholeStore" in row:
            expected["wholeStore"] = b.writer
        metadata(b, expected, complete=True)
        require(encoded(row) == encoded(expected), "changed return dependency evidence")
