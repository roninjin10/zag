"""Where did this enclosing pointer come from?

A guarded read is a consumer. Infer its producers separately from the
same compiler population. Never assume an invariant across every value
of the same Zig type. Summaries stop at the instruction or return named.
"""
from dataclasses import replace

from . import access_control, access_parent
from .access_body import FIELDS, integer, kind, single
from .access_callback import index
from .access_capture import version
from .access_request import ANY, WORD, U64, Different, Sequence, check
from .access_route import intervals
from .access_text import capture
from .air_check import encoded
from .capture import require


def constants(r):
    """Bind opaque reference codes to a unique instruction and operand."""
    if version(r) < 13:
        require(not {"booleanOperands", "methodArguments"}.intersection(r), "unexpected constant metadata")
        return {}, ()
    t = r["instructions"]
    flags = {}
    previous = (-1, -1)
    require(isinstance(r["booleanOperands"], list) and isinstance(r["methodArguments"], list),
            "missing constant inventory")
    for pc, p, val in r["booleanOperands"]:
        require(index(pc) and index(p) and type(val) is bool and previous < (pc, p) and
                pc < len(t) and t[pc], "invalid boolean operand")
        previous = (pc, p)
        n = t[pc]
        if n[0] in ("store", "store_safe", "br"):
            require(p == int(n[0] != "br") and n[2] == -3, "unmatched boolean constant")
        else:
            require(n[0] in ("call", "aggregate_init"), "unknown constant location")
            args = n[2] if n[0] == "call" else n[1]
            require(p < len(args) and args[p] == -3, "unmatched boolean argument")
        flags[pc, p] = val
    previous = (-1, -1, -1)
    methods = []
    for pc, p, ref, value, ty, field, key, target, pointer in r["methodArguments"]:
        require(all(map(index, (pc, p, ref, value, field, key, target))) and
                previous < (pc, p, field) and pc < len(t) and t[pc] and t[pc][0] == "call" and
                p < len(t[pc][2]) and t[pc][2][p] == -1, "unmatched immutable method argument")
        previous = (pc, p, field)
        table, method = kind(ty), kind(pointer)
        require(all(single(typ) and typ[3:] == (True, False, True) for typ in (table, method)),
                "expected immutable table and method pointers")
        methods.append((pc, p, ref, value, table, field, key, target, method))
    return flags, tuple(methods)


def candidate(r):
    flags, methods = constants(r)
    if version(r) < 13:
        return False
    t, main = r["instructions"], r["body"]
    if methods:
        return True
    if not main or not t[main[-1]] or t[main[-1]][0] != "ret":
        return False
    # Keep typed exits with nested projections, tables published via
    # aggregates, and transfers that have both scalar and pointer stores.
    return bool((len(main) >= 5 and t[main[-2]][0] == "wrap_errunion_payload"
                 and t[main[-3]][0] in FIELDS) or
                (len(main) >= 2 and t[main[-2]][0] == "aggregate_init" and flags and r["fieldLayouts"]) or
                (flags and r["fieldLayouts"] and any(n and n[0] == "store" for n in t)))


def bindings_table(bodies):
    links = []
    constants_by_ref, by_arg, members, functions, owners = {}, {}, {}, {}, {}
    for body in bodies.values():
        for _, key, target, _, method, _ in body.function_stores:
            require(functions.setdefault(key, (target, method)) == (target, method),
                    "conflicting stored method constant")
    for k, b in sorted(bodies.items()):
        if not b.issuer:
            continue
        r = capture(b)
        _, rows = constants(r)
        for pc, p, ref, value, table, field, key, target, method in rows:
            dst = r["instructions"][pc][1]
            require((pc, p) not in b.immutable and ref not in functions and ref != key and
                    key not in constants_by_ref and
                    constants_by_ref.setdefault(ref, (value, table)) == (value, table) and
                    owners.setdefault(value, table[2]) == table[2] and
                    by_arg.setdefault((k, pc, p), ref) == ref and
                    members.setdefault((value, field), (key, target, method)) == (key, target, method) and
                    functions.setdefault(key, (target, method)) == (target, method),
                    "conflicting immutable method constant")
            row = dict(caller=k, at=pc, position=p, pointer=ref, backing=value, table=table, field=field,
                       address=key, target=target, method=method, callee=dst, dispatch="open")
            if target in bodies:
                require(bodies[target].function_type == method[2], "changed immutable method signature")
                row["record"] = bodies[target].record
            if dst in bodies:
                callee = bodies[dst]
                if not callee.convention or p >= len(callee.params) or callee.params[p] != table:
                    row["parameter"] = "open"
                else:
                    row["parameter"] = "exact"
            links.append(row)
    return links


def field_at(t, fields, pc, parent, ty, *, write=False):
    check(integer(pc) and pc in fields and t[pc][0] in FIELDS and t[pc][1] == parent)
    layout, outer, inner = fields[pc]
    check(outer == ty and (not write or (not outer[3] and not inner[3])))
    return layout, inner


def project(seq, fields, src, ty, *, write=False):
    k = next(seq.it, None)
    layout, ptr = field_at(seq.table, fields, k, src, ty, write=write)
    return k, layout, ptr


def spills(t, pc, ty):
    check(integer(pc) and t[pc] and t[pc][0] == "ptr_cast" and
          kind(t[pc][2])[1:] == ("one", ty[0], True, False, True))
    slot = t[pc][1]
    check(integer(slot) and t[slot] and t[slot][0] == "alloc" and
          kind(t[slot][1])[1:] == ("one", ty[0], False, False, True))
    return slot


def success(r, cases):
    """Classify *all* exits, including early errors. Check the normal
    return's exact nested projection from the slot selected at the exit.
    """
    main, t = r["body"], r["instructions"]
    check(not r["varargs"] and r["result"][1] == "error_union" and len(main) >= 5)
    origin, parent, child, payload, finish = main[-5:]
    check(t[finish] == ["ret", payload] and t[payload] == ["wrap_errunion_payload", child, r["result"]]
          and t[origin][0] == "load")
    outer = kind(t[origin][2])
    check(single(outer) and not outer[4])
    fields = access_parent.layouts(r)
    embedding, container = field_at(t, fields, parent, origin, outer)
    layout, ptr = field_at(t, fields, child, parent, container)
    check((layout, container, ptr) in cases and embedding[5] == layout[4] and
          embedding[7] == layout[6])
    storage = t[origin][1]
    slot = spills(t, storage, outer)
    # A wrapper can transfer this postcondition only if it describes
    # every normal success, not just one convenient return.
    check(not any(n and n[0] in access_control.HIDDEN for n in t))
    start, graph = access_control.inventory(r)
    incoming = access_control.reverse(graph)
    check(finish in access_control.flood(graph, [start]))
    for a, b in zip(main[-5:], main[-4:]):
        check(incoming[b] == [a] and graph[a] == (b,))
    errors = []
    for pc, n in enumerate(t):
        if n is None or pc == finish:
            continue
        check(n[0] not in ("ret_load", "ret_safe"))
        if n[0] != "ret":
            continue
        if n == ["ret", -1, "OutOfMemory"]:
            errors.append((None, pc))
            continue
        src = n[1]
        check(len(n) == 2 and integer(src) and t[src] and t[src][0] == "wrap_errunion_err" and
              t[src][2] == r["result"] and graph[src] == (pc,) and incoming[pc] == [src])
        errors.append((src, pc))
    return dict(slot=slot, storage=storage, origin=origin, owner=outer, parent=parent,
                embedding=embedding, container=container, projection=child, layout=layout, field=ptr,
                payload=payload, finish=finish, errors=errors, loan="open")


def wrap(r, source, issuer):
    """A cast of a context remains an explicit premise on every wrapper."""
    t, main = r["instructions"], r["body"]
    check(not r["varargs"] and len(r["parameters"]) == len(source.params) == 1 and
          r["result"][1] == "error_union" and single(kind(r["parameters"][0])) and
          single(source.params[0]) and not r["parameters"][0][4] and not source.params[0][4])
    check(sum(n is not None for n in t) == (16 if len(main) == 7 else 12))
    seq = Sequence(t, main)
    ctx = seq.take("arg", r["parameters"][0], 0)
    view = seq.take("ptr_cast", ctx, list(source.params[0]))
    storage = seq.spill(view, source.params[0][0]) if len(main) == 7 else None
    block, body = seq.block()
    arg = body.take("load", storage, list(source.params[0])) if storage is not None else view
    call = body.take("call", issuer["body"], [arg], -1)
    test = body.take("is_non_err", call)
    yes, no = body.branch(test)
    value = yes.take("unwrap_errunion_payload", call, list(issuer["field"]))
    payload = yes.take("wrap_errunion_payload", value, r["result"])
    branch = yes.take("br", block, payload)
    yes.done()
    err = no.take("unwrap_errunion_err", call, [ANY, "error_set"])
    no.take("ret", -1, "OutOfMemory")
    no.done()
    finish = seq.take("ret", block)
    seq.done()
    return dict(context=ctx, cast=view, type=source.params[0], slot=storage, argument=arg,
                call=call, target=issuer["body"], test=test, value=value, payload=payload,
                branch=branch, finish=finish, error=err, failure="OutOfMemory", permission="open")


def select(r, result, flags):
    """The same selected element reaches the nested success projection.

    This proof starts *after* capacity growth or reuse. Slot liveness,
    access to the slice, available capacity and noninterference remain
    obligations of the preceding code.
    """
    t, main = r["instructions"], r["body"]
    fields = access_parent.layouts(r)
    check(len(r["parameters"]) == 1 and len(main) > 10)
    pool = kind(r["parameters"][0])
    check(single(pool) and not pool[3] and not pool[4])
    seq = Sequence(t, main[:-5])
    arg = seq.take("arg", list(pool), 0)
    cached = seq.spill(arg, pool[0])
    seq.take("block", ANY)
    begin = seq.take("load", cached, list(pool))
    owner, items, arr = project(seq, fields, begin, pool)
    first, slice_field, ptr = project(seq, fields, owner, arr)
    def get_index():
        src = seq.take("load", cached, list(pool))
        at, layout, ty = project(seq, fields, src, pool, write=True)
        check(ty[2] == WORD[0] and intervals(layout, items))
        return at, layout, seq.take("load", at, WORD)
    _, count, index = get_index()
    element = result["owner"]
    array = seq.take("load", first, [ptr[2], "slice", element[0], False, False, True])
    address = seq.take("slice_elem_ptr", array, index, [ANY, "one", element[0], False, False, True])
    chosen = seq.take("load", address, list(element))
    saved = seq.spill(chosen, element[0])
    check(result["storage"] == saved)
    at, layout, before = get_index()
    check(layout == count)
    increment = seq.take("add", before, -5)
    update = seq.take("store", at, increment)
    flag_src = seq.take("load", cached, list(pool))
    flag, marked, fp = project(seq, fields, flag_src, pool, write=True)
    check(fp[2] == 33 and intervals(marked, items) and intervals(marked, count))
    mark = seq.take("store", flag, -3)
    check(flags.get((mark, 1)) is True)
    def reload():
        item = seq.take("load", saved, list(element))
        p, outer, ty = project(seq, fields, item, element, write=True)
        check(outer == result["embedding"] and ty == result["container"])
        return p, ty
    cell, container = reload()
    inner, nested, ty = project(seq, fields, cell, container, write=True)
    check(nested == result["layout"] and ty == result["field"])
    data, buf, ptr2 = project(seq, fields, inner, ty, write=True)
    check(single(ptr2))
    length = seq.take("ptr_slice_len_ptr", data, [ANY, "one", WORD[0], False, False, True])
    reset = seq.take("store", length, -4)
    # Two comparisons may be present even when diagnostics were erased.
    # They are reads. Neither is used as a guard.
    _, again, size = get_index()
    check(again == count)
    obj = seq.take("load", cached, list(pool))
    member, outer, pp = project(seq, fields, obj, pool)
    view, part, vp = project(seq, fields, member, pp)
    check(outer == items and part == slice_field and pp == arr and vp == ptr)
    end = seq.take("ptr_slice_len_ptr", view, [ANY, "one", WORD[0], False, False, True])
    total = seq.take("load", end, WORD)
    x = seq.take("bit_cast", size, U64)
    y = seq.take("bit_cast", total, U64)
    seq.take("cmp_lte", x, y)
    again, _ = reload()
    reserve, extra, ty = project(seq, fields, again, container)
    check(ty[2] == WORD[0] and intervals(extra, nested))
    val = seq.take("load", reserve, WORD)
    reg = seq.take("bit_cast", val, U64)
    cmp = seq.take("cmp_eq", reg, ANY)
    check(type(t[cmp][2]) is int and t[cmp][2] <= -4)
    seq.done()
    return dict(begin=begin, pool=pool, items=items, count=count, mark=marked, index=index,
                array=array, address=address, chosen=chosen, slot=saved, advance=update,
                flag=mark, cleared=reset, buffer=buf, reserve=extra, comparedTo=-4-t[cmp][2],
                obligation="open stable pool, spare slot, disjoint header, slice storage and selected object")


def suffix(r, contracts, flags):
    """Whole assignment, then a fresh projection *from the destination*.

    Any following store must be to a separate Boolean field of the same
    receiver. There is no intervening call, jump, or unrelated store.
    """
    t, main = r["instructions"], r["body"]
    fields = access_parent.layouts(r)
    check(not r["varargs"] and len(main) >= 14 and t[main[-1]] in (["ret", -1], ["ret", -3]))
    check(not any(n and n[0] in access_control.HIDDEN for n in t))
    # Starting from the return, find the link store just before the
    # maximal trailing sequence of literal flag updates.
    end = len(main)-1
    while end >= 3 and (main[end-1], 1) in flags:
        end -= 3
    check(end >= 10 and end < len(main)-1)
    seq = Sequence(t, main[end-10:])
    # A value copied from a formal may already have been read before
    # computing the destination. Require these operations to be adjacent.
    early = t[main[end-9]][0] == "load"
    if early:
        value = seq.take("load", ANY, ANY)
    load = seq.take("load", ANY, ANY)
    outer = kind(t[load][2])
    check(single(outer) and not outer[4])
    backing = t[load][1]
    source_slot = spills(t, backing, outer)
    dest, location, parent = project(seq, fields, load, outer, write=True)
    if early:
        check(t[value][2] == [parent[2], "struct"])
    else:
        value = seq.take("load", ANY, [parent[2], "struct"])
    local = t[value][1]
    check(integer(local) and t[local] and (t[local] == ["alloc", list(parent)] or
          (t[local][0] == "arg" and kind(t[local][1])[1:] == ("one", parent[2], True, False, True))))
    put = seq.take("store", dest, value)
    recv = seq.take("load", ANY, ANY)
    reference = t[recv][1]
    receiver = kind(t[recv][2])
    check(single(receiver) and not receiver[4])
    check(len({source_slot, spills(t, reference, receiver), local}) == 3)
    cell, link, ptr = project(seq, fields, recv, receiver, write=True)
    again = seq.take("load", backing, list(outer))
    final, position, other = project(seq, fields, again, outer, write=True)
    check(position == location and other == parent)
    child, projection, field = project(seq, fields, final, parent, write=True)
    check(ptr[2] == field[0] and location[5] == projection[4] and location[7] == projection[6])
    publish = seq.take("store", cell, child)
    writes = []
    while seq.peek("load"):
        sender = seq.take("load", reference, list(receiver))
        mark, desc, ty = project(seq, fields, sender, receiver, write=True)
        check(ty[2] == 33 and intervals(desc, link) and all(intervals(desc, v["layout"]) for v in writes))
        pc = seq.take("store", mark, -3)
        check((pc, 1) in flags)
        writes.append(dict(at=pc, projection=mark, layout=desc, value=flags[pc, 1]))
    finish = seq.take("ret", t[main[-1]][1])
    seq.done()
    # Match the exact consumer type, layouts, and logical flag, regardless
    # of physical field order or the const view used by that consumer.
    matches = [(key, w) for (f, l, q, p), key in contracts.items() for w in writes
               if w["layout"] == f and l == link and q == projection and p == parent and w["value"]]
    check(len(matches) == 1)
    rule, guard = matches[0]
    return dict(begin=main[end-10], backing=backing, owner=outer, location=location, destination=dest,
                source=local, value=value, store=put, receiver=reference, link=link, field=cell,
                reload=again, parent=final, projection=projection, child=child, publish=publish,
                writes=writes, guard=guard["at"], finish=finish, consumer=rule,
                obligation="open source validity, disjoint storage and parent lifetime")


BOUNDARY = (
    "A success projection starts with a live initialized selected owner and authority for its embedded "
    "parent. Selection requires stable initialized pointer spills, used < size <= 2^64-1, "
    "a valid pool with no interference, and mutually disjoint slots, header, slice storage and frame. "
    "An error wrapper preserves success or returns OutOfMemory under the callee contract and a valid "
    "typed context. A receiver update requires a defined source and stable, disjoint, writable objects "
    "and slots throughout that suffix. Retention and all preceding instructions remain open. "
    "Immutable members are compiler evidence at one call operand only. Unrecognized producers and "
    "unresolved members may be absent. No absence establishes safety, dispatch or permission.")


def derive(bodies, data):
    if not any(b.issuer for b in bodies.values()):
        return {}
    methods = bindings_table(bodies)
    inverses = data.get("inverseReturns", {})
    cases = {(s["layout"], s["container"], s["field"]) for s in inverses.values()}
    contracts = {(s["flag"], s["link"], s["layout"], inverses[s["inverse"]]["container"]): s["claim"]
                 for s in data.get("guardedParents", ())}
    results, wrappers, other, updates = {}, {}, [], {}
    for k, b in sorted(bodies.items()):
        if not b.issuer or not cases:
            continue
        r = capture(b)
        t, main = r["instructions"], r["body"]
        flags, _ = constants(r)
        if len(main) >= 5 and t[main[-2]][0] == "wrap_errunion_payload":
            try:
                result = success(r, cases)
            except Different:
                continue
            results[k] = dict(result, body=k, claim=f"NestedResult{k}")
            try:
                results[k]["selection"] = select(r, result, flags)
            except Different:
                pass
        elif flags and contracts:
            try:
                update = suffix(r, contracts, flags)
            except Different:
                continue
            updates[k] = dict(update, claim=f"PublishParent{k}")
    for k, row in sorted(data["records"].items()):
        for pc, target in row["calls"]:
            if target not in results:
                continue
            b = bodies[k]
            try:
                check(b.control and k not in wrappers)
                info = wrap(capture(replace(b, returned=b.control)), bodies[target], results[target])
                check(info["call"] == pc)
                wrappers[k] = dict(info, claim="PreserveProjectionOrOOM")
            except Different:
                other.append((k, pc, target))
    return dict(methodArguments=methods, projectionResults=results, projectionWrappers=wrappers,
                projectionOthers=other, receiverUpdates=updates, issuerBoundary=BOUNDARY)


def bindings(data, bodies):
    keys = ("methodArguments", "projectionResults", "projectionWrappers", "projectionOthers",
            "receiverUpdates", "issuerBoundary")
    expected = derive(bodies, data) if bodies else {}
    require(encoded(expected) == encoded({k: data[k] for k in keys if k in data}),
            "changed enclosing producer inventory")
    claims = {}
    for result in expected.get("projectionResults", {}).values():
        label = result["claim"]
        claims[label] = ("nestedProjection", result["embedding"], result["layout"])
        if selection := result.get("selection"):
            for a, b in (("items", "count"), ("items", "mark"), ("count", "mark")):
                x, y = selection[a], selection[b]
                claims[label+a+b] = ("fieldPair", intervals(x, y), x[4])
            claims[label+"Advance"] = ("selectSlot", 1, 2**64-1)
    for wrapper in expected.get("projectionWrappers", {}).values():
        claims[wrapper["claim"]] = ("forwardProjection", 0, 1)
    for u in expected.get("receiverUpdates", {}).values():
        label = u["claim"]
        claims[label] = ("nestedProjection", u["location"], u["projection"])
        writes = [(u["publish"], u["link"][2], u["child"])]
        for step in u["writes"]:
            field = step["layout"]
            claims[label+"Apart"+str(step["at"])] = ("fieldPair", intervals(u["link"], field), field[4])
            writes.append((step["at"], field[2], int(step["value"])))
            if step["at"] == u["guard"]:
                guard = field[2]
        # Other fields may even be assigned arbitrary values.
        def installed(slot, value):
            updates = [(pc, key, v if key == slot else None) for pc, key, v in writes]
            return ("installed", (slot, updates), value)
        claims[label+"Link"] = installed(u["link"][2], u["child"])
        claims[label+"Flag"] = installed(guard, 1)
    return claims
