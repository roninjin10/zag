"""Compose checked length changes through calls, including failed growth.

A reservation is a range of writable slots. Adding one to the length
does not initialize a slot. Only a caller that writes the returned cell
can discharge that part of the next reader's contract.
"""
from dataclasses import replace

from . import access_control, access_parent
from .access_body import integer, kind, single
from .access_capture import version
from .access_issuer import project
from .access_request import ANY, U64, WORD, Different, Sequence, check
from .access_route import intervals
from .access_text import capture
from .air_check import encoded
from .capture import require

MAX = 2**64 - 1
BOOL, VOID = [33, "bool"], [34, "void"]


def candidate(r):
    """Capture possible callees independently of intern IDs and names."""
    if version(r) < 13 or r["varargs"]:
        return False
    args, result = r["parameters"], r["result"]
    if args == [BOOL] and result == VOID:
        return True
    if args == [WORD, WORD] and result[1] == "error_union":
        return any(n and n[0] == "add_with_overflow" for n in r["instructions"])
    if not args or not single(kind(args[0])):
        return False
    if len(args) == 2 and result == VOID:
        return len(r["body"]) == 9 and len(args[1]) == 6
    if len(args) == 3 and args[2] == WORD and result[1] == "error_union":
        return len(r["body"]) == 15
    return (len(args) == 1 and single(kind(result)) and
            any(n and n[0] == "slice_elem_ptr" for n in r["instructions"]))


def direct(s, argv):
    pc = s.take("call", ANY, argv, -1)
    target = s.table[pc][1]
    check(integer(target))
    return pc, target


def follow(bodies, edge, args, result):
    pc, k = edge
    check(k in bodies)
    b = bodies[k]
    check(b.growth and b.convention == "auto" and b.params == tuple(args) and
          (b.result_type[1] == "error_union" if result is None else b.result_type == result))
    r = capture(replace(b, returned=b.growth))
    check(not any(n and n[0] in access_control.HIDDEN for n in r["instructions"]))
    check(not r["varargs"] and tuple(map(kind, r["parameters"])) == b.params and
          kind(r["result"]) == b.result_type)
    return r, dict(call=pc, target=k, record=b.record)


def trace(r):
    return Sequence(r["instructions"], r["body"])


def assertion(bodies, edge):
    """On a true argument the only executed arm is pure and returns."""
    r, link = follow(bodies, edge, (tuple(BOOL),), tuple(VOID))
    s = trace(r)
    x = s.take("arg", BOOL, 0)
    block, arm = s.block()
    test = arm.take("not", x, BOOL)
    bad, good = arm.branch(test)
    bad.take("unreach")
    bad.done()
    good.take("br", block, -3)
    good.done()
    link.update(test=test, finish=s.take("ret", -3))
    s.done()
    return link


def cell(bodies, edge, header, element, member):
    """Check the spare-capacity precondition and the returned address."""
    r, link = follow(bodies, edge, (header,), member)
    s, fields = trace(r), access_parent.layouts(r)
    arg = s.take("arg", list(header), 0)
    slot = s.spill(arg, header[0])

    def base():
        return s.take("load", slot, list(header))

    def items():
        return project(s, fields, base(), header, write=True)

    def length(p):
        addr = s.take("ptr_slice_len_ptr", p, [ANY, "one", WORD[0], False, False, True])
        return addr, s.take("load", addr, WORD)

    first, layout, ptr = items()
    _, old = length(first)
    cap, room, ct = project(s, fields, base(), header)
    check(intervals(layout, room) and ct[2] == WORD[0] and single(ct) and not ct[4])
    capacity = s.take("load", cap, WORD)
    x = s.take("bit_cast", old, U64)
    y = s.take("bit_cast", capacity, U64)
    test = s.take("cmp_lt", x, y)
    guard = assertion(bodies, direct(s, [test]))

    def same():
        p, at, ty = items()
        check(at == layout and ty == ptr)
        return p

    where, before = length(same())
    inc = s.take("add", before, -5)
    store = s.take("store", where, inc)
    new = same()
    _, after = length(same())
    at = s.take("sub", after, -5)
    view = s.take("load", new, [ptr[2], "slice", element[0], False, False, True])
    out = s.take("slice_elem_ptr", view, at, list(member))
    finish = s.take("ret", out)
    s.done()
    link.update(items=layout, capacity=room, guard=guard, test=test, increment=inc, store=store,
                index=at, view=view, address=out, finish=finish, initialized=False)
    return link


def append(bodies, edge, header, element):
    r, link = follow(bodies, edge, (header, element), tuple(VOID))
    s = trace(r)
    receiver = s.take("arg", list(header), 0)
    value = s.take("arg", list(element), 1)
    slot = s.spill(receiver, header[0])
    view = s.take("load", slot, list(header))
    inner = direct(s, [view])
    check(inner[1] in bodies)
    member = bodies[inner[1]].result_type
    check(single(member) and member[2:] == (element[0], False, False, True))
    got = cell(bodies, inner, header, element, member)
    store = s.take("store", inner[0], value)
    finish = s.take("ret", -3)
    s.done()
    link.update(cell=got, value=value, store=store, finish=finish, requires="defined value and spare capacity")
    return link


def checked_sum(bodies, edge):
    """The low word cannot escape on the overflow arm."""
    r, link = follow(bodies, edge, (tuple(WORD), tuple(WORD)), None)
    s = trace(r)
    a = s.take("arg", WORD, 0)
    b = s.take("arg", WORD, 1)
    low = s.take("alloc", [ANY, "one", WORD[0], False, False, True])
    bit = s.take("alloc", [ANY, "one", 1, False, False, True])
    pair = s.take("add_with_overflow", a, b, WORD)
    for dest, ordinal in ((low, 0), (bit, 1)):
        val = s.take("agg_field_val", pair, ordinal, True)
        s.take("store", dest, val)
    value = s.take("ptr_cast", low, [ANY, "one", WORD[0], True, False, True])
    flag = s.take("ptr_cast", bit, [ANY, "one", 1, True, False, True])
    block, arm = s.block()
    overflow = arm.take("load", flag, [1, "int"])
    test = arm.take("cmp_neq", overflow, -4)
    bad, good = arm.branch(test)
    failure = bad.take("ret", -1, "OutOfMemory")
    bad.done()
    good.take("br", block, -3)
    good.done()
    total = s.take("load", value, WORD)
    payload = s.take("wrap_errunion_payload", total, r["result"])
    finish = s.take("ret", payload)
    s.done()
    link.update(pair=pair, overflow=overflow, failure=failure, total=total, finish=finish)
    return link


def attempt(s, call, result, cleanup=None):
    ok = s.take("try", ANY, call)
    failure = Sequence(s.table, s.table[ok][1])
    code = failure.take("unwrap_errunion_err", call, [ANY, "error_set"])
    if cleanup:
        cleanup(failure)
    wrap = failure.take("wrap_errunion_err", code, result)
    end = failure.take("ret", wrap)
    failure.done()
    return ok, (wrap, end)


def reserve(bodies, edge, header, allocator, items):
    r, link = follow(bodies, edge, (header, allocator, tuple(WORD)), None)
    s, fields = trace(r), access_parent.layouts(r)
    first = s.take("arg", list(header), 0)
    alloc = s.take("arg", list(allocator), 1)
    delta = s.take("arg", WORD, 2)
    slot = s.spill(first, header[0])
    receiver = s.take("load", slot, list(header))
    obj = s.take("load", slot, list(header))
    view, layout, _ = project(s, fields, obj, header)
    check(items == layout and items[5] == 16 and items[7] == 8)
    loc = s.take("ptr_slice_len_ptr", view, [ANY, "one", WORD[0], False, False, True])
    n = s.take("load", loc, WORD)
    add = direct(s, [n, delta])
    total = checked_sum(bodies, add)
    length, failure = attempt(s, add[0], r["result"])
    more, dst = direct(s, [receiver, alloc, length])
    finish = s.take("ret", more)
    s.done()
    link.update(sum=total, failure=failure, requested=length, ensure=(more, dst), finish=finish)
    return link


def compose(bodies, r, result):
    """Cut the proof at the four explicitly named helper obligations."""
    sel = result["selection"]
    s, fields = trace(r), access_parent.layouts(r)
    pool, owner = sel["pool"], result["owner"]
    arg = s.take("arg", list(pool), 0)
    saved = s.spill(arg, pool[0])
    block, arm = s.block()
    check(next(s.it, None) == sel["begin"])

    def field(seq):
        base = seq.take("load", saved, list(pool))
        return project(seq, fields, base, pool, write=True)

    used, count, word = field(arm)
    check(count == sel["count"] and word[2] == WORD[0] and single(word) and not word[4])
    i = arm.take("load", used, WORD)
    vector, items, header = field(arm)
    check(items == sel["items"] and single(header) and not header[4])
    view, member, ref = project(arm, fields, vector, header)
    # The load after the join must use the same logical list field.
    later = r["instructions"][sel["array"]][1]
    check(later in fields and fields[later] == (member, header, ref) and single(ref) and not ref[4])
    ptr = arm.take("ptr_slice_len_ptr", view, [ANY, "one", WORD[0], False, False, True])
    n = arm.take("load", ptr, WORD)
    x = arm.take("bit_cast", i, U64)
    y = arm.take("bit_cast", n, U64)
    full = arm.take("cmp_eq", x, y)
    yes, no = arm.branch(full)
    reuse = no.take("br", block, -3)
    no.done()

    def same(seq, expected, ty):
        addr, f, p = field(seq)
        check(f == expected and ty == p)
        return addr

    recv = same(yes, items, header)
    a, location, ty = field(yes)
    allocator = (ty[2], "struct")
    check(single(ty) and not ty[4] and intervals(count, location) and intervals(items, location) and
          intervals(sel["mark"], location))
    source = yes.take("load", a, list(allocator))
    request = direct(yes, [recv, source, -5])
    extra = reserve(bodies, request, header, allocator, member)
    _, err1 = attempt(yes, request[0], r["result"])

    def current(seq):
        return seq.take("load", same(seq, location, ty), list(allocator))

    create = direct(yes, [current(yes)])
    element, err2 = attempt(yes, create[0], r["result"])
    obj, obj_layout, obj_type = project(yes, fields, element, owner, write=True)
    check(obj_layout == result["embedding"] and obj_type == result["container"])
    init = direct(yes, [-4-sel["comparedTo"]])
    cleanup = []

    def release(fail):
        cleanup.append(direct(fail, [current(fail), element]))

    parent, err3 = attempt(yes, init[0], r["result"], release)
    check(set(result["errors"]) == {err1, err2, err3} and len(result["errors"]) == 3)
    put = yes.take("store", obj, parent)
    siblings = []
    for _ in range(2):
        dst, layout, scalar = project(yes, fields, element, owner, write=True)
        check(single(scalar) and not scalar[4] and scalar[2] == WORD[0] and intervals(layout, obj_layout) and
              all(intervals(layout, f) for f, _ in siblings))
        siblings.append((layout, yes.take("store", dst, -4)))
    final = same(yes, items, header)
    push = append(bodies, direct(yes, [final, element]), header, owner)
    check(push["cell"]["items"] == member)
    grown = yes.take("br", block, -3)
    yes.done()
    return dict(used=i, length=n, view=member, full=full, reused=reuse, grown=grown,
                consumedBy=arm.table[cleanup[0][0]][2][1], publishedBy=arm.table[push["call"]][2][1],
                reserve=extra, allocation=element, parent=put, siblings=siblings, append=push,
                join=sel["begin"], errors=[err1[1], err2[1], err3[1]],
                requires=dict(ensure=extra["ensure"], create=create, initialize=init, destroy=cleanup[0]),
                obligations="open helper contracts, stable pool and validity of every slot")


BOUNDARY = (
    "Length composition needs used <= length <= capacity, initialized elements, disjoint live storage, "
    "and stable spills. Successful capacity growth must retain used, length and the logical prefix and "
    "supply enough writable cells. It may relocate the buffer. Element validity must be preserved "
    "through reserve, create, initialize and append. Successful creation and initialization "
    "must preserve used, length, capacity, buffer and existing elements until append. "
    "Creation must supply fresh storage, initialization a "
    "defined parent, and destruction must consume that same live slot on failure. Errors need preservation "
    "of logical length, used and existing elements. Header address, byte extents, permissions and all "
    "listed helper contracts stay open. No call is admitted by these conditional arithmetic results.")


def derive(bodies, data):
    results = {}
    for k, row in data.get("projectionResults", {}).items():
        if "selection" not in row:
            continue
        try:
            result = compose(bodies, capture(bodies[k]), row)
        except Different:
            continue
        results[k] = dict(result, claim=f"Growth{k}")
    return dict(capacityPaths=results, capacityBoundary=BOUNDARY) if results else {}


def bindings(data, bodies):
    expected = derive(bodies, data) if bodies else {}
    require(encoded(expected) == encoded({k: data[k] for k in ("capacityPaths", "capacityBoundary") if k in data}),
            "changed growth path")
    claims = {}
    for row in expected.get("capacityPaths", {}).values():
        label = row["claim"]
        cell = row["append"]["cell"]
        claims[label+"Apart"] = ("fieldPair", intervals(cell["items"], cell["capacity"]), cell["items"][4])
        claims[label+"Append"] = ("appendOne", 1, MAX)
        claims[label+"Request"] = ("capacityRequest", 1, MAX)
        claims[label] = ("growthJoin", 1, MAX)
        claims[label+"Read"] = ("growthRead", 1, MAX)
        claims[label+"Cleanup"] = ("growthCleanup", (row["consumedBy"], row["publishedBy"]), row["allocation"])
    return claims
