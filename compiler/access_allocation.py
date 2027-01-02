"""Local control after a call that produces a fallible slice.

These are separate, conditional post-call properties. An open callee
never becomes usable by the typed-access solver through this analysis.
"""
from collections import defaultdict, deque

from .access_body import children, integer, literal, parameter_positions
from .access_request import ANY, WORD, Different, Sequence, check, matches
from .capture import require


def failure(t, site, seq, propagated):
    error = Sequence(t, seq)
    operand = error.take("unwrap_errunion_err", site, [ANY, "error_set"])
    code = operand
    if propagated:
        if error.peek("error_cast"):
            code = error.take("error_cast", code, [ANY, "error_set"])
        wrapped = error.take("wrap_errunion_err", code, [ANY, "error_union"])
        end = error.take("ret", wrapped)
    else:
        # An immediate return independent of the payload. Its value is
        # not a guarantee about the status of the containing function.
        check(len(seq) == 2)
        node = t[seq[1]]
        check((matches(node, ["ret", -1, ANY]) and isinstance(node[2], str) and node[2]) or
              (matches(node, ["ret", ANY]) and type(node[1]) is int and node[1] <= -3))
        end = error.take(*node)
    error.done()
    return dict(error=operand, failureSource=t[operand][1], exit=end)


def fill(t, tail, value):
    # A local debug spill may precede the two operations. It must be
    # private and contain the selected value, with no intervening effects.
    q = Sequence(t, tail)
    try:
        if q.peek("alloc"):
            q.spill(value)
        length = q.take("slice_len", value, WORD)
        store = q.take("memset", value, ANY)
        src = t[store][2]
        check(type(src) is int and src <= -3)
        return dict(lengthAt=length, memsetAt=store, slice=value)
    except Different:
        return None


def site(t, pc, seq, i, parent, continuation, breaks):
    _, target, (owner, count), _ = t[pc]
    check(integer(owner) and owner < len(t) and t[owner])
    check((integer(count) and count < len(t) and t[count]) or
          (literal(count) is not None and literal(count) < 2**64))
    at = seq[i+1]
    node = t[at]
    if node[0] in ("try", "try_cold"):
        check(node[2] == pc)
        fail = failure(t, pc, node[1], True)
        use = dict(kind="try", test=at, testSource=node[2], payload=at, payloadSource=node[2])
        value, tail = at, seq[i+2:i+7]
    else:
        check(node == ["is_non_err", pc] and i+3 == len(seq) and parent is not None)
        branch = seq[i+2]
        check(t[branch][:2] == ["cond_br", at])
        yes, no = t[branch][2:]
        payload, done = yes
        check(matches(t[payload], ["unwrap_errunion_payload", pc, [ANY, "slice", ANY, False, False, ANY]])
              and t[done] == ["br", parent, payload] and breaks[parent] == [done])
        fail = failure(t, pc, no, False)
        use = dict(kind="catch", test=at, testSource=node[1], payload=payload, payloadSource=t[payload][1],
                   branch=branch, join=parent, jump=done, element=t[payload][2][2])
        value, tail = parent, continuation
    extra = fill(t, tail, value)
    if extra:
        use["fill"] = extra
    return dict(at=pc, target=target, receiver=owner, count=count, **use, **fail)


def wrapper(r, t, item):
    """A complete two-argument pass-through, optionally initializing first."""
    params = r["parameters"]
    check(len(params) == 2 and params[0][1] == "struct" and params[1] == WORD and
          r["result"][1] == "error_union" and item["kind"] == "try")
    body = Sequence(t, r["body"])
    owner = body.take("arg", params[0], ANY)
    count = body.take("arg", WORD, ANY)
    if body.peek("alloc"):
        owner = body.take("load", body.spill(owner, params[0][0]), params[0])
    check(owner == item["receiver"] and count == item["count"])
    check(body.take("call", item["target"], [owner, count], -1) == item["at"])
    selected = body.take("try_cold" if body.peek("try_cold") else "try", ANY, item["at"])
    check(selected == item["payload"])
    if "fill" in item:
        body.take("slice_len", selected, WORD)
        body.take("memset", selected, ANY)
    out = body.take("wrap_errunion_payload", selected, r["result"])
    end = body.take("ret", out)
    body.done()
    return dict(receiver=owner, count=count, payload=selected, wrap=out, end=end)


def duplicate(r, t, item):
    """Consume both the error exit and the whole successful copy."""
    allocator, view = r["parameters"]
    check(allocator[1] == "struct" and matches(view, [ANY, "slice", ANY, True, False, True])
          and item["kind"] == "try" and r["result"][1] == "error_union")
    seq = Sequence(t, r["body"])
    owner = seq.take("arg", allocator, ANY)
    source = seq.take("arg", view, ANY)
    saved = seq.spill(owner, allocator[0])
    descriptor = seq.spill(source, view[0])
    receiver = seq.take("load", saved, allocator)
    cell = seq.take("ptr_slice_len_ptr", descriptor, [ANY, "one", WORD[0], True, False, True])
    length = seq.take("load", cell, WORD)
    send = seq.take("call", item["target"], [receiver, length], -1)
    check((send, receiver, length) == (item["at"], item["receiver"], item["count"]))
    value = seq.take("try_cold" if seq.peek("try_cold") else "try", ANY, send)
    check(value == item["payload"])
    to_len = seq.take("slice_len", value, WORD)
    from_len = seq.take("slice_len", source, WORD)
    ptr = seq.take("slice_ptr", source, [ANY, "many", view[2], True, False, True])
    move = seq.take("memcpy", value, ptr)
    wrap = seq.take("wrap_errunion_payload", value, r["result"])
    end = seq.take("ret", wrap)
    seq.done()
    return dict(formal=view, source=source, count=length, receiver=receiver,
                fromLen=(from_len, t[from_len][1]), toLen=(to_len, t[to_len][1]), ptr=ptr, read=t[ptr][1], write=t[move][1], copyAt=move,
                returned=t[wrap][1], end=end)


def identify(r, body):
    if (r["schema"] not in {"zag.air-access.v7", "zag.air-access.v8"} or r["varargs"] or
            not any(e.target is not None and len(e.actual) == 2 for e in body.calls)):
        return {}
    t = r["instructions"]
    breaks = defaultdict(list)
    for p, inst in enumerate(t):
        if inst and inst[0] == "br":
            breaks[inst[1]].append(p)
        if inst == ["opaque_call"]:
            return {}
    found = {}
    todo = [(r["body"], None, ())]
    while todo:
        seq, parent, continuation = todo.pop()
        for i, pc in enumerate(seq):
            x = t[pc]
            if x[0] == "block":
                todo.append((x[1], pc, seq[i+1:i+6]))
            else:
                todo.extend((arm, None, ()) for arm in children(x))
            if not (i+1 < len(seq) and x[0] == "call" and integer(x[1]) and len(x[2]) == 2 and x[3] == -1):
                continue
            try:
                found[pc] = site(t, pc, seq, i, parent, continuation, breaks)
            except (Different, TypeError, IndexError, ValueError):
                continue
    if (len(body.calls) == len(found) == 1 and
            parameter_positions(t, r["body"], body.params) == dict(zip(r["body"][:2], range(2))) and
            all(integer(t[p][2]) for p in r["body"][:2]) and t[r["body"][0]][2] < t[r["body"][1]][2]):
        item = next(iter(found.values()))
        try:
            if r["schema"] == "zag.air-access.v8" and len(body.params) == 2 and body.params[1][1] == "slice":
                item["duplicate"] = duplicate(r, t, item)
            else:
                item["forward"] = wrapper(r, t, item)
        except (Different, TypeError, IndexError, ValueError):
            pass
    return found


def connect(bodies, layouts):
    """Start only at verified slice layouts. No recursive assumptions."""
    users = defaultdict(list)
    for caller, b in bodies.items():
        for edge in b.calls:
            if edge.target is not None:
                users[edge.target].append((caller, edge.pc))
    queue = deque((key, key) for key in sorted(layouts))
    selected, pending, wrappers = [], [], {}
    while queue:
        target, root = queue.popleft()
        for k, pc in users[target]:
            item = bodies[k].allocations.get(pc)
            if not item or item.get("element", layouts[root]["element"]) != layouts[root]["element"]:
                pending.append((k, pc, target))
                continue
            require(item["target"] == target and item["at"] == pc, "changed allocation target")
            use = dict(item, caller=k, layout=root)
            if ("forward" in use and bodies[k].params == bodies[target].params and k not in layouts):
                require(k not in wrappers, "duplicate forwarded allocation")
                wrappers[k] = root
                queue.append((k, root))
            else:
                use.pop("forward", None)
            if "duplicate" in use:
                copy = use["duplicate"]
                if (copy["formal"][2] != layouts[root]["element"] or
                        bodies[k].params[0] != bodies[target].params[0]):
                    del use["duplicate"]
            selected.append(use)
    if not selected and not pending:
        return {}
    return dict(allocationUses=sorted(selected, key=lambda u: (u["caller"], u["at"])),
                otherAllocationCalls=sorted(pending), allocationWrappers=wrappers)
