"""Erased object types are caller obligations, never host grants.

Match a typed formal immediately erased into one direct call. The callee
recovers exactly the same type at entry. Alternatively a caller can pass
on its own typed premise to a direct cast-and-return helper. Pointer casts
are modeled as preserving the address and the borrow generation.
"""
from .access_body import Origin, READ, UPDATE, integer, kind, parameter_positions, single
from .access_capture import version
from .access_text import capture
from .air_check import encoded
from .capture import require

# Pinned Zig 0.17.1 InternPool.Index.anyopaque_type, just before bool_type.
OPAQUE = 32


def compatible(typed, erased):
    return (single(typed) and single(erased) and not typed[4] and not erased[4] and
            typed[2] != OPAQUE == erased[2] and typed[3] == erased[3])


def first_use(r, args, params):
    """After formal spills, possibly at the start of an unconditional block."""
    if version(r) < 13 or r["varargs"] or not args:
        return
    t, main = r["instructions"], r["body"]
    if len(args) >= len(main) or set(main[:len(args)]) != set(args):
        return
    # Frontend spills of other formals are private, and rechecked by
    # the ordinary initialization logic. No calls or branches may intervene.
    start, spilled = len(args), set()
    while start + 3 < len(main) and t[main[start]][0] == "alloc":
        slot, store, cast = main[start:start+3]
        node = t[store]
        if (not node or node[0] != "store" or node[1] != slot or
                node[2] not in args or node[2] in spilled):
            return
        src = node[2]
        ty = params[args[src]][0]
        if (kind(t[slot][1])[1:] != ("one", ty, False, False, True) or
                not t[cast] or t[cast][:2] != ["ptr_cast", slot] or
                kind(t[cast][2])[1:] != ("one", ty, True, False, True)):
            return
        spilled.add(src)
        start += 3
    pc = main[start]
    if t[pc] and t[pc][0] == "block" and t[pc][1]:
        pc = t[pc][1][0]
    return pc, spilled


def entry(r, args, params):
    first = first_use(r, args, params)
    if not first:
        return
    t, main = r["instructions"], r["body"]
    pc, spilled = first
    node = t[pc]
    if not node or node[0] != "ptr_cast" or node[1] not in args or node[1] in spilled:
        return
    src, ty = node[1], kind(node[2])
    p = args[src]
    if t[src][0] == "arg" and kind(t[src][1]) == params[p] and compatible(ty, params[p]):
        need = dict(position=p, source=src, at=pc, opaque=params[p], object=ty)
        if (not spilled and len(args) == len(params) == 1 and len(main) == len(t) == 3 and
                t[main[-1]] == ["ret", pc] and kind(r["result"]) == ty):
            need["returnAt"] = main[-1]
        return need


def erasure(t, args, params, cast, nxt):
    n = t[cast]
    if nxt is None or n[1] not in args or not t[nxt] or t[nxt][0] != "call":
        return
    call = t[nxt]
    if not integer(call[1]) or call[3] != -1 or call[2].count(cast) != 1:
        return
    src = n[1]
    root = args[src]
    obj, ty = params[root], kind(n[2])
    if t[src][0] == "arg" and kind(t[src][1]) == obj and compatible(obj, ty):
        return dict(root=root, argument=cast, position=call[2].index(cast), source=src, object=obj,
                    opaque=ty, call=nxt, target=call[1])


def returned(need):
    if need and "returnAt" in need:
        return Origin(need["position"], need["object"], ("context",))


def forwarding(r, args, params, pc, post):
    """Infer a premise, never an unconditional cast, at a direct accessor."""
    if not isinstance(post, Origin) or post.root != 0 or post.path != ("context",):
        return
    first = first_use(r, args, params)
    if not first or first[0] != pc:
        return
    call = r["instructions"][pc]
    if (call[0] != "call" or not integer(call[1]) or call[3] != -1 or len(call[2]) != 1 or
            call[2][0] not in args or call[2][0] in first[1]):
        return
    src = call[2][0]
    p = args[src]
    if compatible(post.ty, params[p]):
        return dict(position=p, source=src, at=pc, opaque=params[p], object=post.ty, via=call[1])


def passes(body, edge, callee):
    need, dest = body.context, callee.context
    return bool(need and "via" in need and returned(dest) and need["via"] == edge.target and
                need["at"] == edge.pc and not edge.erasure and edge.pc not in body.dispatch and
                need["object"] == dest["object"] and need["opaque"] == dest["opaque"] and
                edge.actual == (Origin(need["position"], need["opaque"]),))


def supplies(edge, callee, body=None):
    if body and passes(body, edge, callee):
        return True
    site, need = edge.erasure, callee.context
    if not site or not need:
        return not site and not need
    p = need["position"]
    return (site["call"] == edge.pc and site["target"] == edge.target and site["position"] == p and
            site["object"] == need["object"] and site["opaque"] == need["opaque"] == callee.params[p] and
            integer(site["root"]) and p < len(edge.actual) and
            edge.actual[p] == Origin(site["root"], site["opaque"], ("erased",)))


def replay_call(b, edge, need):
    """Recover the witness from original AIR, including exact adjacency."""
    r = capture(b)
    t = r["instructions"]
    pc = edge.pc
    p = need["position"]
    call = t[pc]
    require(call[0] == "call" and call[1] == edge.target and call[3] == -1 and
            p < len(call[2]) and integer(call[2][p]), "not a direct context argument")
    cast = call[2][p]
    args = parameter_positions(t, r["body"], b.params)
    require(args and t[cast][0] == "ptr_cast", "missing typed erasure")
    # Check execution order rather than relying on numerical SSA order.
    from .access_body import children
    from .access_control import HIDDEN
    sequences = [r["body"]]
    for n in t:
        if n and n[0] not in HIDDEN:
            sequences.extend(children(n))
    require(sum(a == cast and b == pc for seq in sequences for a, b in zip(seq, seq[1:])) == 1,
            "nonadjacent context erasure")
    raw = erasure(t, args, b.params, cast, pc)
    require(raw and raw == edge.erasure and raw["object"] == need["object"] and
            raw["opaque"] == need["opaque"] and raw["position"] == p and
            edge.actual[p] == Origin(raw["root"], raw["opaque"], ("erased",)),
            "wrong erased argument")
    return raw


BOUNDARY = (
    "Recovery at entry needs an initialized, aligned and live object of the exact recorded type "
    "and a stable borrow with the required access. Host declarations cannot supply this premise. "
    "A checked call either erases a typed parameter or passes its own typed premise to a "
    "direct cast-and-return helper. Only that exact helper supplies a recovered pointer result. "
    "The kernel checks type equality and transports a grant in a model where these casts "
    "preserve address and borrow token. Return identity is checked structurally. "
    "The AIR binding and cast semantics are trusted. "
    "Byte validity, lifetime, separation and the caller's own permission remain required.")


def derive(bodies, data, projections):
    graph = data["records"]
    required, sites = {}, []
    for k, b in sorted(bodies.items()):
        if not b.context:
            continue
        r = capture(b)
        args = parameter_positions(r["instructions"], r["body"], b.params)
        need = entry(r, args, b.params)
        if "via" in b.context:
            helper = bodies.get(b.context["via"])
            require(helper and returned(helper.context) and helper.post == returned(helper.context),
                    "missing context result")
            need = forwarding(r, args, b.params, b.context["at"], helper.post)
        require(need and need == b.context and not b.inverses and
                (b.post == returned(need) if returned(need) else
                 not isinstance(b.post, Origin) or ("context" not in b.post.path and "erased" not in b.post.path)),
                "changed context entry")
        row = graph[k]
        scope = row.get("prefix", row)
        if "requires" in scope:
            p = need["position"]
            require(scope["requires"].get(p) in (READ, UPDATE), "missing typed context premise")
            if "via" in need:
                require([need["at"], 0, p, READ] in scope["transfers"], "missing context forwarding")
            else:
                require((need["at"], READ, p) in scope["local"], "missing typed context read")
        required[k] = need
    if not required:
        return {}
    for k, b in sorted(bodies.items()):
        row = graph[k]
        checked = dict(row["calls"] if "open" not in row else row.get("prefix", {}).get("calls", ()))
        proof = projections[k][0] if k in projections else b
        accepted = {e.pc: e for e in proof.calls if e.pc in checked}
        for e in b.calls:
            if e.target not in required:
                continue
            need = required[e.target]
            pos = need["position"]
            site = dict(caller=k, at=e.pc, target=e.target, position=pos, status="open")
            if e.pc in checked:
                edge = accepted.get(e.pc)
                require(edge and edge.target == checked[e.pc] == e.target and e.pc not in proof.scalar_sites
                        and e.pc not in proof.dispatch, "changed context edge")
                if passes(proof, edge, bodies[e.target]):
                    src = required[k]
                    require(src == proof.context and src["via"] == e.target and src["at"] == e.pc,
                            "changed context forwarding")
                    claim = dict(root=src["position"], argument=src["source"], object=src["object"],
                                 opaque=src["opaque"], forwarded=True)
                else:
                    claim = replay_call(b, edge, need)
                if returned(need):
                    from .access_evidence import postcondition
                    actual = edge.actual[pos]
                    result = Origin(actual.root, need["object"], actual.path + ("context",))
                    require(graph[e.target]["result"] == postcondition(returned(need)) and
                            row.get("prefix", row)["instantiations"].get(e.pc) == postcondition(result),
                            "changed context pointer result")
                    site["returned"] = postcondition(result)
                site.update(evidence=claim, status="body" if "open" not in row else "prefix",
                            claim=f"Context{k}At{e.pc}To{e.target}")
            sites.append(site)
    expected = {(k, pc, target) for k, row in graph.items()
                for pc, target in (row["calls"] if "open" not in row else row.get("prefix", {}).get("calls", ()))
                if target in required}
    require(expected == {(s["caller"], s["at"], s["target"]) for s in sites if "claim" in s},
            "missing context transfer")
    return dict(contextRequirements=required, contextCalls=sites, contextBoundary=BOUNDARY)


def bindings(data, bodies, projections):
    expected = derive(bodies, data, projections) if bodies else {}
    actual = {k: data[k] for k in ("contextRequirements", "contextCalls", "contextBoundary") if k in data}
    require(encoded(actual) == encoded(expected), "changed context evidence")
    claims = {}
    for row in expected.get("contextCalls", ()):
        if "evidence" not in row:
            continue
        val, need = row["evidence"], expected["contextRequirements"][row["target"]]
        claims[row["claim"]] = ("typedContext", (val["object"][0], val["opaque"][0]),
                                (need["object"][0], need["opaque"][0]))
    return claims
