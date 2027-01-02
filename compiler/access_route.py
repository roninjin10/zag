"""Compose field origins across calls and guarded loads in open AIR bodies.

A route proves a local implication, never supplies its own antecedent. The
ordinary fixed point remains responsible for admitting complete callers.
"""
from collections import defaultdict
from dataclasses import replace

from . import access_parent as parent
from .access_body import FIELDS, Origin, READ, analyze, kind, parameter_positions
from .access_text import capture, slot
from .air_check import encoded
from .capture import require


BOUNDARY = (
    "A route covers only the listed instructions on reaching the site. Each guard requires "
    "defined scalar arguments, a stable initialized receiver slot and a live initialized receiver. "
    "If its flag is true, its link must be the indicated projection of a live initialized readable parent "
    "with the same allocation identity and borrow generation. These premises must hold throughout "
    "the segment including the final read. Forwarding requires that parent at entry. The structural "
    "checker binds the read-only prefix, SSA identities and spill. The kernel checks recovery, field "
    "separation and bounds for every subrange. Writes, releases, lifetime and interference stay open. "
    "No proof of a whole caller, a write, or an indirect call follows from a route.")


def inverse(b, desc):
    """Only a complete, pure projection inverse may return this authority."""
    r = capture(b)
    t, seq = r["instructions"], r["body"]
    if (b.barrier or b.calls or len(b.params) != 1 or desc["position"] != 0 or
            "guard" in desc or desc["cast"] is not None or b.result_type != desc["parent"]):
        return
    src, at, out = desc["source"], desc["at"], desc["normalized"]
    steps = [src, at] + ([out] if at != out else [])
    if (seq[:-1] == steps and t[seq[-1]] == ["ret", out] and
            parent.direct(r, parent.layouts(r)) == desc):
        return dict(argument=src, inverse=at, result=out, finish=seq[-1],
                    field=desc["field"], container=desc["parent"], layout=desc["layout"])


def relay(b, targets):
    """A checked first call, reached without writing through a formal.

    The prefix checker has already validated loads, initialization, and
    stack lifetime. Only ordinary scalar arguments may accompany the
    pointer. Nothing after the call is used to justify its precondition.
    """
    if not b.prefix or not b.returned or b.enclosing:
        return
    e, local, nevents, nbounds = b.prefix[0]
    if (e.target not in targets or not e.actual or not e.actual[0] or
            e.pc in b.dispatch or nbounds or e.actual[0].root < 0):
        return
    requirement = targets[e.target]
    p = e.actual[0].root
    if (e.actual != (Origin(p, requirement["field"]),) or
            b.params[p] != requirement["field"] or
            any(ty[1] not in ("int", "bool") for j, ty in enumerate(b.params) if j != p) or
            any(i != p or m != READ for i, m in local.items())):
        return
    r = capture(b)
    t, main = r["instructions"], r["body"]
    src = t[e.pc][2][0]
    # Replay from raw AIR without later result summaries or projections.
    checked = analyze(r, b.record)
    if not checked.prefix or checked.prefix[0] != b.prefix[0]:
        return
    if (e.pc not in main or t[e.pc] != ["call", e.target, [src], -1] or
            (parameter_positions(t, main, b.params) or {}).get(src) != p or
            any(m != READ and root >= 0 for _, m, root in b.events[:nevents])):
        return
    return dict(at=e.pc, target=e.target, argument=src, position=p, field=requirement["field"],
                container=requirement["container"], layout=requirement["layout"],
                requires=local, prefix=b.events[:nevents], signature=b.params, obligation="open entry")


def intervals(a, b):
    """Adjacent half-open fields are permitted in either physical order."""
    if a[0] != b[0] or a[2] == b[2] or a[4] != b[4] or a[6] != b[6]:
        return
    lo, hi = sorted((r[3], r[3]+r[5]) for r in (a, b))
    if lo[1] <= hi[0]:
        return (*lo, *hi)


def scalar_read(t, rest, layouts, call, container, enclosing):
    """Check the exact fresh spill, reload and immediate read of a sibling."""
    if len(rest) < 6:
        return
    alloc, store, cast, reload, field, read = rest[:6]
    if (not all(t[i] for i in rest[:6]) or t[alloc][0] != "alloc" or not slot(t[alloc][1], container[0], False) or
            t[store] != ["store", alloc, call] or t[cast][:2] != ["ptr_cast", alloc] or
            not slot(t[cast][2], container[0], True) or t[reload] != ["load", cast, list(container)] or
            field not in layouts or t[field][0] not in FIELDS or t[field][1] != reload or
            t[read][:2] != ["load", field]):
        return
    layout, outer, ptr = layouts[field]
    ty = kind(t[read][2])
    if (outer != container or not intervals(layout, enclosing) or
            ptr[2] != ty[0] or ty[1] not in ("bool", "int")):
        return
    return dict(slot=alloc, store=store, cast=cast, reload=reload, projection=field, load=read,
                layout=layout, type=ty)


def guarded(t, layouts, block, target, need, pos):
    seq = t[block][1]
    if len(seq) != 4:
        return
    a, guard, test, branch = seq
    if (not all(t[i] for i in seq) or t[branch][:2] != ["cond_br", test] or len(t[branch][2]) < 4 or
            guard not in layouts or t[guard][0] not in FIELDS or t[guard][1] != a or
            t[test] != ["load", guard, [33, "bool"]]):
        return
    yes = t[branch][2]
    b, link, value, call = yes[:4]
    if (not all(t[i] for i in yes[:4]) or t[a][0] != "load" or t[b] != t[a] or t[a][1] < 0 or
            link not in layouts or t[link][0] not in FIELDS or t[link][1] != b or
            t[value] != ["load", link, list(need["field"])] or
            t[call][:2] != ["call", target] or t[call][3] != -1 or
            len(t[call][2]) != len(need.get("signature", (need["field"],))) or t[call][2][pos] != value or
            any(type(arg) is not int or arg in (-1, -2) for arg in t[call][2])):
        return
    flag, receiver, gp = layouts[guard]
    field, other, fp = layouts[link]
    storage = t[a][1]
    s = t[storage]
    if (not s or s[0] != "ptr_cast" or not slot(s[2], receiver[0], True) or
            s[1] < 0 or not t[s[1]] or t[s[1]][0] != "alloc" or not slot(t[s[1]][1], receiver[0], False) or
            receiver != other or kind(t[a][2]) != receiver or gp[2] != 33 or
            fp[2] != need["field"][0] or not intervals(flag, field)):
        return
    return dict(block=block, slot=s[1], storage=storage, receiver=receiver, loads=(a, b), guard=guard,
                test=test, branch=branch, flag=flag, projection=link, link=field,
                argument=value, arguments=tuple(t[call][2]), at=call, target=target, position=pos, layout=need["layout"],
                obligation="open receiver invariant")


def identify(b, pending, targets, forwards):
    """Match in structured execution order. Never infer order from AIR ids."""
    if not b.control:
        return {}
    r = capture(replace(b, returned=b.control))
    t, layouts = r["instructions"], parent.layouts(r)
    found = {}
    for block, node in enumerate(t):
        if not node or node[0] != "block" or len(node[1]) != 4:
            continue
        arm = t[node[1][-1]]
        if not arm or arm[0] != "cond_br" or len(arm[2]) < 4:
            continue
        call = arm[2][3]
        if call not in pending:
            continue
        target = pending[call]
        need = targets.get(target) or forwards[target]
        site = guarded(t, layouts, block, target, need, need.get("position", 0))
        if not site:
            continue
        if target in targets:
            read = scalar_read(t, arm[2][4:], layouts, call, need["container"], need["layout"])
            if read:
                site["read"] = read
        require(call not in found, "ambiguous guarded receiver")
        found[call] = site
    return found


def derive(bodies, data):
    targets = {}
    for k, desc in sorted(data.get("parentRequirements", {}).items()):
        if "open" not in data["records"][k] and (info := inverse(bodies[k], desc)):
            targets[k] = info
    if not targets:
        return {}
    forwards, users = {}, defaultdict(dict)
    for k, b in sorted(bodies.items()):
        if (b.prefix and b.prefix[0][0].target in targets and
                (link := relay(b, targets))):
            forwards[k] = link
    for k, b in sorted(bodies.items()):
        for e in b.calls:
            if e.target in targets or e.target in forwards:
                require(e.pc not in users[k], "duplicate enclosing call")
                users[k][e.pc] = e.target
    routes, other = [], []
    for k, pending in users.items():
        sites = identify(bodies[k], pending, targets, forwards)
        for pc, dst in sorted(pending.items()):
            if k in forwards and forwards[k]["at"] == pc:
                continue
            if pc not in sites:
                reason = "unsupported route" if bodies[k].control else "no conditional capture"
                other.append((k, pc, dst, reason))
                continue
            site = sites[pc]
            flag, link, layout = site["flag"], site["link"], site["layout"]
            rule = f"Guard{flag[0]}Field{flag[2]}Link{link[2]}Parent{layout[0]}Field{layout[2]}"
            site.update(caller=k, claim=rule, inverse=forwards[dst]["target"] if dst in forwards else dst)
            if "read" in site:
                site["read"]["claim"] = rule + "Read" + str(site["read"]["layout"][2])
            routes.append(site)
    observed = {(s["caller"], s["at"], s["target"]) for s in routes}
    observed.update((k, row["at"], row["target"]) for k, row in forwards.items())
    observed.update((k, pc, dst) for k, pc, dst, _ in other)
    expected = {(k, pc, dst) for k, r in data["records"].items() for pc, dst in r["calls"]
                if dst in targets or dst in forwards}
    require(observed == expected and len(observed) == len(routes)+len(forwards)+len(other),
            "incomplete enclosing caller inventory")
    return dict(inverseReturns=targets, forwardedParents=forwards, guardedParents=routes,
                otherParentRoutes=other, routeBoundary=BOUNDARY)


def bindings(data, bodies):
    keys = ("inverseReturns", "forwardedParents", "guardedParents", "otherParentRoutes", "routeBoundary")
    observed = {k: data[k] for k in keys if k in data}
    expected = derive(bodies, data) if bodies else {}
    require(encoded(expected) == encoded(observed), "changed enclosing caller route")
    claims = {}

    def bind(label, spec):
        require(claims.setdefault(label, spec) == spec, "conflicting enclosing layout")

    for k, row in expected.get("forwardedParents", {}).items():
        target = expected["inverseReturns"][row["target"]]
        arg = row["argument"]
        # The call consumes the same SSA register as the formal. No
        # allocation is invented here. The entry proof covers the inverse.
        raw = capture(bodies[k])
        formal = parameter_positions(raw["instructions"], raw["body"], row["signature"])
        src = next(pc for pc, p in formal.items() if p == row["position"])
        require(src == arg and row["field"] == target["field"], "changed forwarded parent formal")
        bind(f"ForwardParent{k}To{row['target']}", ("copy", src, raw["instructions"][row["at"]][2][0]))
    for site in expected.get("guardedParents", ()):
        desc = expected["inverseReturns"][site["inverse"]]
        require(site["link"][1] == desc["field"][0], "unmatched guarded inverse field")
        bind(site["claim"], ("guardedParent", (site["flag"], site["link"]), desc["layout"]))
        bind(site["claim"]+"Apart", ("fieldPair", intervals(site["flag"], site["link"]), site["flag"][4]))
        if "read" in site:
            field = site["read"]["layout"]
            bind(site["read"]["claim"], ("field", (field[3], field[5]), desc["layout"][4]))
            bind(site["read"]["claim"]+"Apart", ("fieldPair", intervals(field, desc["layout"]), field[4]))
    return claims
