"""Check exact pairing of direct counted loans at ordinary caller exits.

The raw bodies stay in the call graph. No lifetime or storage authority
is created here. This projection checks the caller's direct actions only.
"""
from .access_body import FIELDS, SCALAR, children, integer
from .access_request import ANY, WORD, Different, check, matches
from .air_graph import DIRECT_CALLS

# A closed alphabet of fallthrough steps. Nested calls may have effects of
# their own. Normal paths here consider only their ordinary continuations.
LINEAR = (SCALAR | DIRECT_CALLS | FIELDS | set("""
    arg alloc store store_safe load ptr_cast bit_cast optional_payload
    optional_payload_ptr is_non_null_ptr ptr_add ptr_sub slice slice_elem_ptr
    slice_elem_val ptr_elem_val ptr_elem_ptr aggregate_init get_union_tag
    tag_name error_name memcpy memset int_from_ptr array_elem_val ret_ptr
""".split())) - {"repeat", "ret", "ret_safe"}
EXITS = {"ret", "ret_safe", "ret_load"}


def field_id(node, receiver):
    check(node[1] == receiver and matches(node[2], [ANY, "one", 15, False, False, True]))
    if node[0] == "struct_field_ptr":
        check(integer(node[3]))
        return node[3]
    check(node[0] in {f"struct_field_ptr_index_{i}" for i in range(4)})
    return int(node[0][-1])


def counter(r, up):
    """Match the explicit load, unit change and store on the same field.

    Only recover an address from a fresh private spill through a read-only
    alias with a straight-line prefix. Other calls, locks, registry storage
    and the validity of the box are separate obligations.
    """
    t, main = r["instructions"], r["body"]
    typ = r["result"] if up else r["parameters"][0]
    check(matches(typ, [ANY, "one", ANY, False, up, True]))
    if up:
        cast, end = main[-2:]
        check(matches(t[cast], ["ptr_cast", ANY, typ]) and t[end] == ["ret", cast])
        token = t[cast][1]
        check(token in main and t[token][0] == "block")
        # Defined optional pointer constants in this projection can only
        # be null. Pointer-valued constants are otherwise opaque.
        check(all(not n or n[0] not in EXITS or i == end or n == ["ret", -3] for i, n in enumerate(t)))
    else:
        token = main[0]
        check(matches(t[token], ["arg", typ, ANY]) and r["result"][1] == "void")
    op = "add" if up else "sub"
    changes = [pc for pc in main if t[pc][0] == op]
    check(len(changes) == 1)
    pos = main.index(changes[0])
    check(6 <= pos < len(main)-1)
    load, field, word, change, store = main[pos-3:pos+2]
    check(matches(t[load], ["load", ANY, [ANY, "one", typ[2], False, False, True]]))
    receiver = t[load][2]
    check(up or receiver == typ)
    ordinal = field_id(t[field], load)
    check(t[word] == ["load", field, WORD] and t[change] == [op, word, -5]
          and t[store] == ["store", field, change])
    alias = t[load][1]
    start = main.index(alias) - 2
    check(start == main.index(token) + 1 and start + 2 < pos-3)
    slot, save = main[start:start+2]
    check(matches(t[slot], ["alloc", [ANY, "one", receiver[0], False, False, True]]) and
          t[save] == ["store", slot, token] and
          matches(t[alias], ["ptr_cast", slot, [ANY, "one", receiver[0], True, False, True]]))
    simple = {"load", "not", "bit_cast", "cmp_gt", "struct_field_ptr"} | FIELDS
    for pc in main[start+3:pos-3]:
        if t[pc][0] in simple or matches(t[pc], ["call", ANY, [], -1]):
            continue
        # Passing a field of the box cannot expose the private spill.
        check(matches(t[pc], ["call", ANY, [ANY], -1]))
        address, = t[pc][2]
        check(address in main[start+3:pos-3] and t[address][0] in FIELDS)
        owner = t[address][1]
        check(owner in main[start+3:pos-3] and t[owner] == ["load", alias, receiver])
    if up:
        check(all(t[pc][0] in LINEAR for pc in main[pos+2:-2]))
    return dict(action=op, receiver=receiver, token=token, field=ordinal, update=change, store=store)


def guarded(t, block):
    """The only success exit of this block yields that call's payload."""
    call, test, branch = t[block][1]
    check(t[call][0] in DIRECT_CALLS and integer(t[call][1]) and t[call][3] == -1)
    check(t[test] == ["is_non_null", call] and
          matches(t[branch], ["cond_br", test, [ANY, ANY], [ANY]]))
    payload, forward = t[branch][2]
    failure, = t[branch][3]
    check(matches(t[payload], ["optional_payload", call, [ANY, "one", ANY, False, False, True]])
          and t[forward] == ["br", block, payload] and t[failure][0] in EXITS)
    return dict(acquire=t[call][1], acquireAt=call, token=block, receiver=t[payload][2],
                guard=test, payload=payload, failure=failure)


def exits(t, seq, blocks=(), loops=()):
    """Enumerate the structured suffix, including arms and back edges.

    No branches into the middle of a sequence are representable. A br
    resumes after its enclosing block, a repeat goes to its loop's head.
    Neither can skip a return's immediately preceding call.
    """
    check(seq)
    for i, pc in enumerate(seq):
        n = t[pc]
        op = n[0]
        if op in LINEAR:
            continue
        if op in {"block", "loop", "try", "try_cold"}:
            bs = blocks + (pc,) if op == "block" else blocks
            ls = loops + (pc,) if op == "loop" else loops
            yield from exits(t, n[1], bs, ls)
            if i == len(seq)-1 and op in {"loop", "block"}:
                # A terminal nested block may only leave via an outer
                # destination. There is no continuation for a local break.
                if op == "block":
                    check(not any(row and row[:2] == ["br", pc] for row in t))
                return
            continue
        check(i == len(seq)-1)
        if op in EXITS:
            check(i > 0 and t[seq[i-1]][0] in DIRECT_CALLS)
            yield "return", seq[i-1], pc
        elif op == "unreach":
            yield "unreachable", pc, None
        elif op == "br":
            check(n[1] in blocks)
        elif op == "repeat":
            check(n[1] in loops)
            yield "repeat", pc, n[1]
        elif op in {"cond_br", "switch_br"}:
            for arm in children(n):
                yield from exits(t, arm, blocks, loops)
        else:
            raise Different
        return
    raise Different


def caller(t, main, pos, spec):
    # Positioning the guarded call on the outer spine makes the success
    # continuation single-entry. Exclude all other calls to either endpoint.
    events = list(exits(t, main[pos+1:]))
    pairs = [(site, end) for tag, site, end in events if tag == "return"]
    check(pairs)
    release = t[pairs[0][0]][1]
    check(integer(release) and release != spec["acquire"])
    for pc, end in pairs:
        check(t[pc][1:] == [release, [spec["token"]], -1])
    return dict(**spec, release=release, exits=[(pc, end, t[pc][2][0]) for pc, end in pairs],
                unresolved=[pc for tag, pc, _ in events if tag == "unreachable"],
                repeats=[(pc, loop) for tag, pc, loop in events if tag == "repeat"])


def recognize(r):
    if r["schema"] not in {"zag.air-access.v5", "zag.air-access.v6", "zag.air-access.v7", "zag.air-access.v8"} or r["varargs"]:
        return None
    t, main = r["instructions"], r["body"]
    if any(n and n[0] == "opaque_call" for n in t):
        return None
    if len(r["parameters"]) == 1 and len(main) >= 9:
        for up in (True, False):
            try:
                return counter(r, up)
            except (Different, ValueError, IndexError, TypeError):
                pass
    for pos, pc in enumerate(main):
        if t[pc][0] == "block" and len(t[pc][1]) == 3:
            try:
                spec = guarded(t, pc)
                return caller(t, main, pos, spec)
            except (Different, ValueError, IndexError, TypeError):
                pass
    return None


def link(bodies):
    """Link counter updates and retain every unmatched observed direct site."""
    result, index = {}, {}
    for k, b in bodies.items():
        s = b.loan
        if not s or "acquire" not in s:
            continue
        a, r = s["acquire"], s["release"]
        if a not in bodies or r not in bodies or k in (a, r):
            continue
        inc, dec = bodies[a].loan, bodies[r].loan
        if not inc or not dec or inc.get("action") != "add" or dec.get("action") != "sub":
            continue
        if inc["receiver"] != s["receiver"] or dec["receiver"] != s["receiver"] or inc["field"] != dec["field"]:
            continue
        wanted = [(s["acquireAt"], a), *((pc, r) for pc, _, _ in s["exits"])]
        found = [(e.pc, e.target) for e in b.calls if e.target in (a, r)]
        if sorted(wanted) != sorted(found):
            continue
        result[k] = s
        index[a], index[r] = inc, dec
    if not result:
        return {}
    other = [[k, e.pc, e.target] for k, b in sorted(bodies.items()) for e in b.calls
             if e.target in index and (k not in result or e.target not in (result[k]["acquire"], result[k]["release"]))]
    return dict(countedLoans=result, counterOperations=index, otherCounterCalls=other,
                loanBoundary="For each listed successful acquisition, every normal return in this caller directly "
                "invokes the matched decrement once on the same SSA result. The structural checker establishes "
                "which exits and transitions follow the kernel's balance rule. Counter capacity, box validity, "
                "retirement, interference, lock behavior, indirect or nested effects and paths ending in "
                "unreachable remain open. No lifetime or dereference permission is supplied.")
