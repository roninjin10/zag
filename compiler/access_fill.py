"""Recognize full initialization of a private array, followed by its return.

The complete loop and both exits are matched against resolved AIR. Scalar
calculations may branch within the expression. No path may skip the store,
read the incomplete buffer or change the counter within that expression.
"""
from .access_body import BINARY, integer, kind, literal, single, parameter_positions
from .access_result import layouts

# Zig 0.17.1 InternPool.Index, Apple Silicon.
WIDTH = {2: 1, 4: 2, 7: 4, 9: 8, 15: 8}
WORD = (15, "int")


class Outside(Exception):
    pass


def check(condition):
    if not condition:
        raise Outside


def mutable(t):
    p = kind(t)
    check(single(p) and not p[3] and not p[4])
    return p


def expression(t, code, available, output):
    """Prove only defined scalar flow, retaining scalar evaluation premises."""
    def valid(x, known):
        return type(x) is int and (x in known or x <= -3)

    def walk(seq, known, parents):
        for i, pc in enumerate(seq):
            op, *args = t[pc]
            if op in BINARY:
                x, y = args
                check(valid(x, known) and valid(y, known))
            elif op in {"bit_cast", "int_cast", "trunc", "not"}:
                x, ty = args
                check(valid(x, known) and kind(ty)[1] in ("int", "bool"))
            elif op == "block":
                # Every branch within the expression must stay internal.
                # An outer break may return a value without finishing a
                # nested expression. Explicit no-value paths cannot feed
                # a later scalar instruction in well-typed AIR.
                arms, = args
                destinations = walk(arms, known.copy(), parents | {pc})
                if pc not in destinations:
                    raise Outside
                for ancestor in destinations - {pc}:
                    check(ancestor in parents)
            elif op == "br":
                dst, v = args
                check(i == len(seq)-1 and dst in parents and valid(v, known))
                return {dst}
            elif op == "cond_br":
                test, a, b = args
                check(i == len(seq)-1 and valid(test, known))
                left = walk(a, known.copy(), parents)
                right = walk(b, known.copy(), parents)
                check(left and right)
                return left | right
            else:
                raise Outside
            known.add(pc)
        return set()

    defined = set(available)
    check(not walk(code, defined, set()) and valid(output, defined))


def derive(r, b):
    t, main = r["instructions"], r["body"]
    check(b.barrier and not b.calls and len(b.fresh) == 1 and b.instructions <= 256)
    args = parameter_positions(t, main, b.params)
    check(args is not None and len(args) == len(b.params))
    check(all(p[1] in ("int", "bool") for p in b.params))
    array, decl, counter, zero, outer, slot, field, load, finish, ret = main[len(args):]
    check(t[array][0] == t[counter][0] == "alloc")
    array_ty = mutable(t[array][1])
    check(b.fresh == {-array-1: (array, decl, array_ty[0])})
    check(mutable(t[counter][1])[2] == WORD[0] and t[zero] == ["store", counter, -4])
    check(t[outer][0] == "block")
    loop, = t[outer][1]
    check(t[loop][0] == "loop")
    index, inner, inc, advance, back = t[loop][1]
    check(t[index] == ["load", counter, list(WORD)] and t[inner][0] == "block")
    check(t[inc] == ["add", index, -5] and t[advance] == ["store", counter, inc] and
          t[back] == ["repeat", loop])
    cast, cmp, branch = t[inner][1]
    check(t[cast] == ["bit_cast", index, [9, "int"]] and t[cmp][:2] == ["cmp_lt", cast])
    limit = literal(t[cmp][2])
    check(t[branch][:2] == ["cond_br", cmp])
    item, *code, write, done = t[branch][2]
    exit_pc, = t[branch][3]
    check(t[done] == ["br", inner, -3] and t[exit_pc] == ["br", outer, -3])
    # Refine only the two obligations discharged by this rule. Never
    # clear an independent rejection such as a parameter identity error.
    check(b.barrier in ((write, "unproved stack initialization"), (slot, "ret_ptr")))
    check(t[item][:3] == ["ptr_elem_ptr", array, index] and t[write][:2] == ["store", item])
    length = t[item][4]
    elem = mutable(t[item][3])[2]
    check(elem in WIDTH and integer(length) and 0 < length < 2**64 and length == limit)
    expression(t, code, (*args, index), t[write][2])

    # Return exactly this array in the sole runtime field of a fresh result.
    check(t[slot][0] == "ret_ptr" and kind(r["result"])[1] == "struct")
    dest = mutable(t[slot][1])
    cells = {}
    check(layouts(t[slot][2], 0, (), cells) and set(cells) == {(), (0,)})
    check(dest[2] == kind(r["result"])[0] == cells[()][0])
    check(t[field] == ["struct_field_ptr_index_0", slot, list(array_ty)])
    check(t[load] == ["load", array, [array_ty[2], "array"]] and
          t[finish] == ["store", field, load] and t[ret] == ["ret_load", slot])
    child, start, width = cells[(0,)]
    check(child == array_ty[2] and width == length * WIDTH[elem])
    construction = dict(slot=slot, bytes=cells[()][2], leaves=[(0,)],
                        stores=[[finish, start, width, (0,)]], load=ret)
    events = [(decl, "declare", -array-1), (zero, "initialize", -counter-1),
              (index, "read", -counter-1), (write, "initialize-element", -array-1),
              (advance, "initialize", -counter-1), (load, "read", -array-1),
              (finish, "initialize-result", -slot-1), (ret, "read-result", -slot-1)]
    fill = dict(array=array, declaration=decl, counter=counter, zero=zero, loop=loop,
                index=index, comparison=cmp, bound=limit, length=length, stride=WIDTH[elem],
                bytes=width, offset=start, arrayPointer=array_ty[0], elementType=elem,
                element=item, store=write, step=inc, advance=advance, back=back,
                load=load, finish=finish, exit=exit_pc)
    return construction, events, fill


def recognize(r, b):
    if r.get("schema") not in {"zag.air-access.v7", "zag.air-access.v8"} or r["varargs"] or not b.fresh:
        return
    try:
        construction, events, fill = derive(r, b)
    except (Outside, ValueError, IndexError, TypeError, KeyError, RecursionError):
        return
    b.construction = construction
    b.events = events
    b.fill = fill
    b.barrier = None
    b.post = "aggregate"
    b.ceilings = {fill["element"]: (fill["index"], fill["bound"]-1, fill["comparison"], True, fill["bound"])}
    b.bounds = [(fill["element"], "bounded", fill["bound"]-1, fill["length"])]
