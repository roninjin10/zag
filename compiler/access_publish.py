"""Normalize field stores to an embedded table on the successful return path.

The premise starts at a live, writable object, not at an assumed-successful
allocation. Nothing in this analysis discharges the preceding allocation.
"""
from .access_body import FIELDS, integer, kind, single


class Outside(Exception):
    pass


def need(condition):
    if not condition:
        raise Outside


def member(n):
    if n[0] == "struct_field_ptr":
        need(len(n) == 4 and integer(n[3]) and n[3] < 2**32)
        return n[3]
    need(n[0] in FIELDS and n[0].startswith("struct_field_ptr_index_"))
    return int(n[0][-1])


def plain(ty):
    return single(ty) and not ty[3] and not ty[4]


def receiver_table(r):
    """A fallible constructor returns a projected pointer, or null."""
    try:
        return match(r)
    except Outside:
        return None


def match(r):
    t, main = r["instructions"], r["body"]
    need(not r["varargs"] and not r["parameters"] and len(main) >= 7)
    block, home, spill, narrow, *body, ret = main
    need(t[block][0] == "block" and len(t[block][1]) == 3)
    call, test, branch = t[block][1]
    need(t[call][0] == "call" and t[test] == ["is_non_err", call] and t[branch][:2] == ["cond_br", test])
    yes, no = t[branch][2:]
    need(len(yes) == len(no) == 2)
    val, escape = yes
    err, fail = no
    need(t[val][:2] == ["unwrap_errunion_payload", call] and t[escape] == ["br", block, val] and
         t[err][:2] == ["unwrap_errunion_err", call] and t[fail] == ["ret", -3] and
         t[ret][0] == "ret" and len(t[ret]) == 2)
    root = kind(t[val][2])
    result = kind(r["result"])
    need(plain(root) and single(result) and result[4] and not result[3] and len(r["returnConstants"]) == 1)
    need(r["returnConstants"][0][:2] == [fail, "null"])
    need(t[home][0] == "alloc" and t[spill] == ["store", home, block] and t[narrow][:2] == ["ptr_cast", home])
    slot, view = kind(t[home][1]), kind(t[narrow][2])
    need(plain(slot) and slot[2] == root[0] and view[1:] == ("one", root[0], True, False, True))
    # Only the exact stack slot can recover the successful result. All
    # other writes must be projections from that result, never a stack alias.
    refs = {block: ((), root)}
    writes = []
    maybe = {}
    constants = {s[0]: s for s in r["functionStores"]}
    for pc in body:
        n = t[pc]
        if n[0] == "load":
            need(n == ["load", narrow, list(root)])
            refs[pc] = refs[block]
        elif n[0] in FIELDS:
            need(n[1] in refs)
            path, parent = refs[n[1]]
            child = kind(n[2])
            need(plain(parent) and child[1] == "one" and not child[3] and not child[4])
            refs[pc] = path + (member(n),), child
        elif n[0] == "store":
            need(n[1] in refs)
            path, ty = refs[n[1]]
            need(path)
            writes.append((pc, path, ty, n[2]))
        elif n[0] == "ptr_cast":
            need(n[1] in refs and kind(n[2]) == result)
            path, ty = refs[n[1]]
            need(plain(ty) and ty[1:4] == result[1:4] and r["returnConstants"][0][2] == ty[0])
            maybe[pc] = (path, ty)
        else:
            raise Outside
    need(t[ret][1] in maybe and len(maybe) == 1)
    table, ty = maybe[t[ret][1]]
    need(table and constants)
    steps, methods = [], {}
    for pc, path, child, value in writes:
        # A write to an ancestor invalidates every descendant. Accept only
        # direct child writes or siblings outside the returned table.
        need(table[:len(path)] != path)
        if path[:len(table)] != table:
            need(pc not in constants)
            continue
        need(len(path) == len(table)+1)
        field = path[-1]
        if pc in constants:
            _, ptr, target, sig, source, dest = constants[pc]
            need(kind(dest) == child and plain(child) and value == -1 and kind(source)[3] and kind(source)[5])
            methods[field] = dict(store=pc, target=target, signature=sig, pointer=ptr, optional=source[4])
            steps.append((pc, field, target))
        else:
            methods.pop(field, None)
            steps.append((pc, field, None))
    need(methods and constants.keys() <= {pc for pc, *_ in writes})
    return dict(call=call, success=val, failure=fail, root=root, path=table, receiver=ty,
                steps=steps, slots=methods, finish=ret)
