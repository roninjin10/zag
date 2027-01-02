"""Bind a complete array search and its callers to the finite Zag model."""
from .access_body import literal, integer
from .access_request import ANY, WORD, U64, Sequence, check, Different, matches
from .access_text import audit_dependencies, capture, derive as text_results, POINTER
from .air_check import encoded
from .capture import require


BYTE = [2, "int"]
C_INT = [20, "int"]
BOUNDARY = (
    "The structural checker matches the full AIR loop to the fold, typed immutable byte table, private "
    "counter, optional exits and listed caller bodies. The kernel evaluates a bounded search for any "
    "key and table, proves that earlier comparisons failed, every read and increment fits and a "
    "nonterminal index after the full budget is a match. The computed optional selects the membership "
    "flag and preserves a predicate shared by names and fallback. Each listed caller forwards its exact input "
    "and inspects the corresponding optional result or forwards a checked reply. Table contents, "
    "typed AIR, tag representation, stack availability and lowering are trusted. No contract is "
    "assumed for unlisted callers.")


def candidate(r):
    ty = r["result"]
    return (r["parameters"] == [BYTE] and (ty == C_INT or ty[1] == "optional" or tuple(ty) == POINTER))


def search(r, b):
    """No instruction number, compiler-issued object ID or symbol is fixed."""
    t = r["instructions"]
    seq = Sequence(t, r["body"])
    arg = seq.take("arg", BYTE, ANY)
    private = seq.take("alloc", [ANY, "one", 15, False, False, True])
    zero = seq.take("store", private, -4)
    done, outer = seq.block()
    header = outer.take("loop", ANY)
    outer.done()
    body = Sequence(t, t[header][1])
    index = body.take("load", private, WORD)
    resume, bound = body.block()
    wide = bound.take("bit_cast", index, U64)
    test = bound.take("cmp_lt", wide, ANY)
    count = literal(t[test][2])
    check(count is not None and 0 < count < 2**64)
    read, empty = bound.branch(test)
    empty.take("br", done, -3)
    empty.done()
    at = read.take("slice_elem_val", -1, index, ANY, None)
    storage = t[at][3]
    check(isinstance(storage, list) and len(storage) == 6 and all(integer(x) for x in storage))
    _, enum, length, capacity, stride, size = storage
    check(count == length <= capacity == size < 2**64 and stride == 1)
    skip, cmp = read.block()
    code = cmp.take("bit_cast", at, BYTE)
    equal = cmp.take("cmp_eq", code, arg)
    yes, no = cmp.branch(equal)
    present = yes.take("wrap_optional", at, r["result"])
    hit = yes.take("ret", present)
    yes.done()
    no.take("br", skip, -3)
    no.done()
    read.take("br", resume, -3)
    read.done()
    successor = body.take("add", index, -5)
    update = body.take("store", private, successor)
    body.take("repeat", header)
    body.done()
    miss = seq.take("ret", -3)
    seq.done()
    root = -private-1
    check(matches(r["returnConstants"], [[miss, "null", enum]]) and b.post == "tagged" and
          b.static_tables == {at: storage} and b.bounds == [(at, "bounded", count-1, count)] and
          b.events == [(zero, "initialize", root), (index, "read", root), (update, "initialize", root)] and
          not b.calls)
    return dict(kind="search", key=arg, slot=private, initialize=zero, header=header, guard=test, index=index,
                access=at, table=storage, compare=equal, increment=successor, store=update, hit=hit, miss=miss,
                claim=f"Search{count}Within{capacity}")


def use(r, b, searches, text, k):
    """Match the exact dispatch from a search result to a scalar or a name."""
    t = r["instructions"]
    seq = Sequence(t, r["body"])
    arg = seq.take("arg", BYTE, ANY)
    join, block = seq.block()
    call = block.take("call", ANY, [arg], -1)
    target = t[call][1]
    check(integer(target) and target in searches and b.instantiations.get(call) == "tagged")
    enum = searches[target]["table"][1]
    guard = block.take("is_non_null", call)
    yes, no = block.branch(guard)
    payload = yes.take("optional_payload", call, [enum, "enum"])
    check(("arm", payload, call, guard, "is_non_null", True, "optional", True, call) in b.choices)
    if r["result"] == C_INT and b.post == "scalar":
        kind = "membership"
        yes.take("br", join, -3)
        failure = no.take("ret", -4)
        success = seq.take("ret", -5)
        seq.done()
    else:
        check(k in text and b.post == "static-z")
        kind = "name"
        yes.take("br", join, payload)
        failure = no.take("ret", -1, ANY)
        exits = dict(text[k]["exits"])
        check(len(exits) == 2 and "literal" in exits[failure])
        success = r["body"][-1]
        evidence = exits.get(success, {})
        check("name" in evidence and evidence["fields"][:2] == [join, enum] and evidence["fields"][-1] == 2)
        check(seq.take("tag_name", *evidence["fields"]) == evidence["name"])
        # The static text checker consumed this entire contiguous tail.
        check(len(r["body"]) == (5 if "slot" not in evidence else 8 + int(evidence["cast"] is not None)))
    yes.done()
    no.done()
    return dict(kind=kind, target=target, at=call, key=arg, guard=guard, payload=payload,
                absent=failure, present=success, enum=enum)


def derive(bodies, active, data):
    searches, callers, forward = {}, {}, {}
    text = data.get("staticText", {})
    for k in sorted(active):
        b = bodies[k]
        if active[k] or not b.returned or b.barrier or b.params != (tuple(BYTE),):
            continue
        r = capture(b)
        if r["result"][1] == "optional" and b.static_tables and not b.calls:
            try:
                searches[k] = dict(record=b.record, **search(r, b))
            except Different:
                continue
    if not searches:
        return {}
    for k in sorted(active):
        b = bodies[k]
        if active[k] or not b.returned or b.params != (tuple(BYTE),) or len(b.calls) != 1:
            continue
        r = capture(b)
        target = b.calls[0].target
        try:
            if target in searches:
                callers[k] = dict(record=b.record, **use(r, b, searches, text, k))
            elif (r["result"] == C_INT and b.post == "scalar") or k in text:
                seq = Sequence(r["instructions"], r["body"])
                arg = seq.take("arg", BYTE, ANY)
                call = seq.take("call", target, [arg], -1)
                end = seq.take("ret", call)
                seq.done()
                check(b.instantiations.get(call) == b.post)
                forward[k] = dict(record=b.record, kind="forward", key=arg, at=call, target=target, exit=end)
        except Different:
            continue
    # No circular proof through a forwarding cycle.
    while additions := {k: v for k, v in forward.items() if v["target"] in callers}:
        callers.update(additions)
        for k in additions:
            del forward[k]
    other = sorted((k, e.pc, e.target) for k, b in bodies.items() for e in b.calls
                   if e.target in searches and k not in callers)
    return dict(tableSearches=searches, searchCallers=callers, otherSearchCalls=other, searchBoundary=BOUNDARY)


def bindings(data, bodies):
    graph = data["records"]
    keys = ("tableSearches", "searchCallers", "otherSearchCalls", "searchBoundary")
    claimed = {key: data[key] for key in keys if key in data}
    require(bodies or not claimed, "missing original search AIR")
    if not bodies:
        return {}
    active = {k: row["requires"] for k, row in graph.items() if "open" not in row}
    trusted_text = text_results(bodies, active)
    require(encoded(trusted_text.get("staticText", {})) == encoded(data.get("staticText", {})),
            "unbound name lookup")
    expected = derive(bodies, active, trusted_text)
    require(encoded(expected) == encoded(claimed), "unmatched search proof")
    if not expected:
        return {}
    audit_dependencies(graph, bodies, set(expected["searchCallers"]) | set(expected["tableSearches"]))
    groups = {}
    for item in expected["tableSearches"].values():
        count, capacity = item["table"][2:4]
        groups[item["claim"]] = ("search", count, capacity)
    for k, item in expected["searchCallers"].items():
        target = item["target"]
        if item["kind"] == "forward":
            before = capture(bodies[target])["result"][0]
            after = capture(bodies[k])["result"][0]
            groups[f"SearchReturn{before}To{after}"] = ("copy", before, after)
        else:
            groups["SearchPresent"] = ("arm", (True, True), True)
            groups["SearchAbsent"] = ("arm", (True, False), False)
    return groups
