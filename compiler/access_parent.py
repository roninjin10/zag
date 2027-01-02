"""Prove each use of a field as an enclosing object under an explicit contract.

An inverse projection on a formal introduces a stronger entry premise.
Only a matching forward projection from the same live object can discharge
it at a call site. A nominal pointer type or a foreign grant cannot.
"""
from .access_body import FIELDS, kind, single, integer, parameter_positions
from .access_capture import version
from .access_text import capture, word
from .air_check import encoded
from .capture import require


BOUNDARY = (
    "A parent requirement refers to the same live, suitably aligned enclosing object throughout "
    "the access. It includes the access mode on that entire object and separation at that extent. "
    "A field permission, a coincident address or a matching signature cannot supply it. The "
    "compiler supplies field ordinals, types and layout. The kernel checks forward and inverse "
    "agreement, field bounds and preservation of a predicate on the same allocation and base. "
    "A factory link requires a successful allocation and the exact returned receiver still live "
    "at entry. It grants no host or dispatch permissions.")


def layouts(r):
    if version(r) < 12:
        require("fieldLayouts" not in r, "unexpected field layout metadata")
        return {}
    tab = r["instructions"]
    rows = r["fieldLayouts"]
    require(type(rows) is list, "missing field layouts")
    out = {}
    last = -1
    for pc, src, back, idx, outer, inner, off, size, width, pa, ca, oa, ia in rows:
        require(integer(pc) and last < pc < len(tab) and tab[pc] and type(src) is int and
                type(back) is bool and integer(idx) and idx < 2**32 and
                all(map(word, (off, size, width))) and width and off + width <= size and
                all(word(a) and a and not a & (a-1) for a in (pa, ca, oa, ia)),
                "bad field layout")
        last = pc
        n = tab[pc]
        if back:
            node = ["field_parent_ptr", src, outer, idx]
        elif idx < 4 and n[0] == "struct_field_ptr_index_" + str(idx):
            node = [n[0], src, inner]
        else:
            node = ["struct_field_ptr", src, inner, idx]
        require(n == node and type(n[1]) is int and (len(n) == 3 or integer(n[3])), "wrong field operand")
        parent, child = kind(outer), kind(inner)
        require(len(parent) == len(child) == 6 and parent[1] == child[1] == "one" and
                not parent[4] and not child[4] and (not parent[5] or pa == oa) and
                (not child[5] or ca == ia), "bad projection pointer")
        # The exporter excludes every non-standard qualifier other than
        # alignment. Even an intermediate cast must be justified by the
        # natural alignment of the original object and the field offset.
        if pa % oa or pa % ia or off % ia or pa % ca or off % ca:
            continue
        if back and child[3] and not parent[3]:
            continue
        if not back and (not single(parent) or (parent[3] and not child[3])):
            continue
        out[pc] = (parent[2], child[2], idx, off, size, width, pa, ca), parent, child
    return out


def cancellation(tab, fields, pc):
    """The inverse consumes the exact SSA value of the forward projection."""
    if pc not in fields or tab[pc][0] != "field_parent_ptr":
        return
    src = tab[pc][1]
    if src not in fields or tab[src][0] not in FIELDS:
        return
    out, parent, inner = fields[src]
    back, raw, field = fields[pc]
    if (out != back or field != inner or parent[1:5] != raw[1:5]):
        return
    return dict(at=pc, projection=src, base=tab[src][1], layout=out, inverse=back)


def receiver(r, fields):
    """An argument, possibly selected by an early return on null."""
    return direct(r, fields) or guarded(r, fields)


def guarded(r, fields):
    """Recognize the sole continuing value of a pointer orelse return.

    The proof is conditional on reaching the inverse. The branch may
    contain an unverified direct call followed by return on the null path.
    That call and every effect before recovery retain their obligations.
    """
    if r["varargs"]:
        return
    t, main = r["instructions"], r["body"]
    params = tuple(map(kind, r["parameters"]))
    positions = parameter_positions(t, main, params)
    if not positions or len(main) <= len(positions):
        return
    block = main[len(positions)]
    if t[block][0] != "block" or len(t[block][1]) != 2:
        return
    test, split = t[block][1]
    if t[test][0] != "is_non_null" or t[split][:2] != ["cond_br", test]:
        return
    src = t[test][1]
    if src not in positions:
        return
    p = positions[src]
    param = params[p]
    yes, no = t[split][2:]
    if (not single(param) or not param[4] or len(yes) != 2 or not no or
            t[no[-1]][0] != "ret" or any(t[i][0] != "call" for i in no[:-1])):
        return
    val, br = yes
    if t[val][:2] != ["optional_payload", src] or t[br] != ["br", block, val]:
        return
    inner = kind(t[val][2])
    if not single(inner) or inner[4] or inner[1:4] != param[1:4]:
        return
    # No other branch can contribute a value to the selected block.
    if [i for i, n in enumerate(t) if n and n[:2] == ["br", block]] != [br]:
        return
    matching = [i for i in main if i in fields and t[i][:2] == ["field_parent_ptr", block]]
    if len(matching) != 1:
        return
    pc = matching[0]
    j = main.index(pc)
    if j <= len(positions) or j + 1 >= len(main):
        return
    layout, raw, child = fields[pc]
    use = main[j+1]
    if child != inner or t[use][:2] != ["ptr_cast", pc]:
        return
    view = kind(t[use][2])
    if not single(view) or view[1:5] != raw[1:5]:
        return
    guard = dict(test=test, branch=split, block=block, value=val, exit=br, nullReturn=no[-1])
    return dict(at=pc, source=src, cast=None, position=p, layout=layout, parent=view,
                normalized=use, field=inner, guard=guard)


def direct(r, fields):
    tab, main = r["instructions"], r["body"]
    if r["varargs"]:
        return
    j = 0
    while j < len(main) and tab[main[j]] and tab[main[j]][0] == "arg":
        j += 1
    if not j or j == len(main):
        return
    args = main[:j]
    cast = None
    if tab[main[j]][0] == "ptr_cast":
        cast = main[j]
        j += 1
    if j == len(main):
        return
    pc = main[j]
    if tab[pc][0] != "field_parent_ptr" or pc not in fields:
        return
    layout, raw, inner = fields[pc]
    operand = tab[pc][1]
    src = operand
    if cast is not None:
        if operand != cast or kind(tab[cast][2]) != inner:
            return
        src = tab[cast][1]
    if src not in args:
        return
    positions = parameter_positions(tab, main, tuple(map(kind, r["parameters"])))
    if positions is None:
        return
    p = positions[src]
    param = kind(tab[src][1])
    if (not integer(p) or p >= len(r["parameters"]) or r["parameters"][p] != list(param) or
            not single(param) or param[1:5] != inner[1:5] or (cast is None and param != inner)):
        return
    view, use = raw, pc
    if j + 1 < len(main) and tab[main[j+1]][:2] == ["ptr_cast", pc]:
        use = main[j+1]
        view = kind(tab[use][2])
    if not single(view) or view[1:5] != raw[1:5]:
        return
    return dict(at=pc, source=src, cast=cast, position=p, layout=layout, parent=view,
                normalized=use, field=param)


def forward(tab, fields, arg):
    if not integer(arg):
        return
    src = arg
    if tab[arg][0] == "ptr_cast":
        src = tab[arg][1]
    if src not in fields or tab[src][0] not in FIELDS:
        return
    layout, parent, raw = fields[src]
    child = raw if src == arg else kind(tab[arg][2])
    if single(child) and child[1:5] == raw[1:5]:
        return layout, parent, child, src


def projections(tab, fields, args, actual, origins):
    result = {}
    for p, arg in enumerate(args):
        if not actual[p] or not (item := forward(tab, fields, arg)):
            continue
        layout, parent, child, src = item
        base = origins.get(tab[src][1])
        if (base and base.ty == parent and actual[p] == base.project(child, layout[2]) and
                origins.get(src) == base.project(fields[src][2], layout[2])):
            result[p] = item
    return result or None


def projected(item, desc, ptr):
    """Only a forward SSA projection can supply an enclosing object."""
    return bool(item and ptr and ptr.root >= 0 and ptr.path and item[0] == desc["layout"] and
                ptr.path[-1] == item[0][2] and ptr.ty == desc["field"] == item[2] and
                item[1] == desc["parent"])


def supplies(edge, callee):
    need = callee.enclosing
    if not need:
        return True
    p = need["position"]
    return p < len(edge.actual) and projected((edge.projections or {}).get(p), need, edge.actual[p])


def factory_links(bodies, data, required):
    links = []
    for k, table in sorted(data.get("returnedTables", {}).items()):
        r = capture(bodies[k])
        if version(r) < 12 or len(table["path"]) != 1:
            continue
        t = r["instructions"]
        # A table currently matches one optional wrapping cast at exit.
        cast = t[table["finish"]][1]
        field = t[cast][1]
        item = layouts(r).get(field)
        if (not item or t[field][0] not in FIELDS or item[1:] != (table["root"], table["receiver"])
                or (item[0][2],) != table["path"]):
            continue
        for slot, method in sorted(table["slots"].items()):
            target = method["target"]
            inv = required.get(target)
            if (inv and inv["position"] == 0 and item == (inv["layout"], inv["parent"], inv["field"])):
                links.append(dict(factory=k, target=target, projection=field, slot=slot, layout=item[0],
                                  at=inv["at"], claim=f"Parent{k}Slot{slot}To{target}",
                                  installation=f"Install{k}Field{slot}To{target}", dispatch="open"))
    return links


def derive(bodies, data, projections):
    required, local, opaque = {}, [], []
    for key, b in sorted(bodies.items()):
        if not (b.inverses or b.enclosing or b.cancellations):
            continue
        r = capture(b)
        tab, fields = r["instructions"], layouts(r)
        sites = tuple(i for i, n in enumerate(tab) if n and n[0] == "field_parent_ptr")
        require(sites == b.inverses, "changed inverse inventory")
        inverse = receiver(r, fields) if fields else None
        require(inverse == b.enclosing, "changed inverse projection")
        if inverse:
            required[key] = inverse
        selected = set(projections[key][1]["selected"]) if key in projections else set()
        for pc in sites:
            if inverse and pc == inverse["at"]:
                continue
            proof = projections[key][0] if pc in selected else b
            if pc in proof.cancellations:
                pair = cancellation(tab, fields, pc)
                require(pair and pair == proof.cancellations[pc], "changed local parent projection")
                local.append(dict(pair, body=key, claim=f"ParentLocal{key}At{pc}"))
            else:
                require(pc not in selected and "open" in data["records"][key],
                        "unaccounted enclosing projection on checked path")
                opaque.append((key, pc))
    if not required and not local and not opaque:
        return {}
    calls = []
    graph = data["records"]
    for caller, b in sorted(bodies.items()):
        row = graph[caller]
        selected = {e.pc: e for e in projections[caller][0].calls} if caller in projections else {}
        for e in b.calls:
            if e.target not in required:
                continue
            callee = bodies[e.target]
            inv = required[e.target]
            p = inv["position"]
            status = ("body" if "open" not in row else "prefix" if
                      dict(row.get("prefix", {}).get("calls", ())).get(e.pc) == e.target else "open")
            # The scalar interpreter does not accept any pointer formal.
            require(e.pc not in b.scalar_sites, "scalar shortcut for enclosing receiver")
            site = dict(caller=caller, at=e.pc, target=e.target, position=p, status=status)
            if status != "open":
                if status == "prefix" and caller in projections:
                    e = selected[e.pc]
                    require(e.target == site["target"], "changed projected parent target")
                require(supplies(e, callee), "unproved enclosing receiver")
                r = capture(b)
                call = r["instructions"][e.pc]
                src = call[2][p]
                item = forward(r["instructions"], layouts(r), src)
                target = call[1]
                if target is None and e.pc in b.dispatch:
                    # Callback replay binds this exact store, load,
                    # signature and call to the resolved body.
                    target = b.dispatch[e.pc]["target"]
                    require(any(dispatch["caller"] == caller and dispatch["at"] == e.pc and
                                dispatch["checked"] and dispatch["target"] == target
                                for dispatch in data["resolvedDispatch"]), "missing parent dispatch")
                require(item and item == e.projections[p]
                        and target == e.target and projected(item, inv, e.actual[p]),
                        "missing parent projection")
                site.update(projection=item[3], argument=src, layout=item[0], root=e.actual[p].root,
                            claim=f"Parent{caller}At{e.pc}To{e.target}")
            calls.append(site)
    # Account for projected call paths independently of the original
    # traversal. A resolved site cannot survive without its own proof.
    checked = {(caller, at, target) for caller, row in graph.items()
               for at, target in (row["calls"] if "open" not in row else row.get("prefix", {}).get("calls", ()))
               if target in required}
    require(checked == {(s["caller"], s["at"], s["target"]) for s in calls if "claim" in s},
            "missing checked parent transfer")
    return dict(parentRequirements=required, parentCalls=calls, parentFactories=factory_links(bodies, data, required),
                localParents=local, openParents=opaque,
                parentBoundary=BOUNDARY)


def bindings(data, bodies, projections):
    keys = ("parentRequirements", "parentCalls", "parentFactories", "parentBoundary", "localParents", "openParents")
    observed = {k: data[k] for k in keys if k in data}
    expected = derive(bodies, data, projections) if bodies else {}
    require(encoded(expected) == encoded(observed), "changed enclosing object evidence")
    claims = {}
    if expected:
        required = expected["parentRequirements"]
        for pair in expected["localParents"]:
            claims[pair["claim"]] = ("embedding", pair["layout"], pair["inverse"])
        for k, inv in required.items():
            claims[f"ParentEntry{k}"] = ("embedding", inv["layout"], inv["layout"])
            if "guard" in inv:
                claims[f"ParentPresent{k}"] = ("arm", (True, True), True)
                claims[f"ParentJoin{k}"] = ("choice", 1, [0])
        for name in ("parentCalls", "parentFactories"):
            for site in expected[name]:
                if "claim" in site:
                    inv = required[site["target"]]
                    claims[site["claim"]] = ("embedding", site["layout"], inv["layout"])
    return claims
