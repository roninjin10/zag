"""Defined by-value struct arguments. A descriptor is never a capability."""
from .access_body import integer
from .access_capture import version
from .access_text import capture
from .air_check import encoded
from .capture import require


def index(x):
    # Zig reserves maxInt(u32) for .none.
    return integer(x) and x < 2**32-1


def operands(r):
    if version(r) < 14:
        require("structArguments" not in r, "unexpected struct argument evidence")
        return {}
    items, tab = r.get("structArguments"), r["instructions"]
    require(type(items) is list, "missing struct arguments")
    facts = {}
    previous = (-1, -1)
    for pc, p, value, ty, fields, observed in items:
        require(all(map(index, (pc, p, value, ty))) and previous < (pc, p)
                and pc < len(tab) and tab[pc] and tab[pc][0] == "call", "invalid struct argument")
        previous = pc, p
        call = tab[pc]
        require(p < len(call[2]) and type(call[2][p]) is int and call[2][p] == -1,
                "wrong struct argument position")
        require(type(fields) is list and type(observed) is list and 0 < len(fields) == len(observed),
                "incomplete struct argument")
        slices = 0
        for i, (decl, got) in enumerate(zip(fields, observed)):
            require(type(decl) is list and len(decl) == 3 and all(map(index, decl)) and
                    decl[0] == i and decl[2] in (0, 1), "invalid struct field declaration")
            require(type(got) is list and len(got) == 3+3*decl[2] and got[:2] == decl[:2] and
                    all(map(index, got[:5])), "wrong struct field value")
            if decl[2]:
                require(integer(got[5]) and got[5] < 2**64, "invalid slice descriptor")
                slices += 1
        require(slices, "missing descriptor")
        facts.setdefault(pc, {})[p] = dict(type=ty, value=value, fields=fields, observed=observed)
    return facts


def supplies(body, edge, callee):
    args = body.struct_args.get(edge.pc)
    if not args:
        return True
    return (edge.pc not in body.dispatch and edge.pc not in body.scalar_sites and
            all(p < len(callee.params) and callee.params[p] == (op["type"], "struct") and
                edge.actual[p] is None and (edge.pc, p) not in body.immutable for p, op in args.items()))


BOUNDARY = (
    "The compiler checks constant field values and both components of each slice descriptor. "
    "The kernel compares exact formal types and the ordered field inventory, including the number "
    "of present operand identities per field. The checker binds each witness to one actual argument. "
    "Padding, pointer lifetime, dereference permissions and slice backing are outside this result. "
    "An open call receives no proof. Counts include only emitted witnesses. Missing witnesses "
    "are listed separately for opaque arguments of resolved direct calls with a struct formal.")


def register(info, types, records, values, lengths):
    """Interned constants and declared fields must agree across this compilation."""
    ty, value = info["type"], info["value"]
    require(types.setdefault(ty, info["fields"]) == info["fields"], "conflicting struct declaration")
    require(records.setdefault(value, info) == info, "conflicting struct constant")
    for row in info["observed"]:
        _, field_type, key, *components = row
        require(values.setdefault(key, (field_type, components)) == (field_type, components),
                "conflicting field constant")
        if components:
            _, length, count = components
            require(lengths.setdefault(length, count) == count, "conflicting slice length")


def derive(bodies, data, projections):
    sites, missing = [], []
    descriptors = {}, {}, {}, {}
    for k, body in sorted(bodies.items()):
        if not body.struct_args and not body.missing_args:
            continue
        row = data["records"][k]
        scope = row.get("prefix", row)
        checked = dict(scope["calls"]) if "requires" in scope else {}
        for pc, target, position in body.missing_args:
            callee = bodies.get(target)
            if callee and position < len(callee.params) and callee.params[position][1] == "struct":
                require(pc not in checked, "missing struct argument evidence")
                missing.append((k, pc, target, position))
        if not body.struct_args:
            continue
        raw = capture(body)
        recorded = operands(raw)
        require(encoded(recorded) == encoded(body.struct_args), "changed struct argument origin")
        proof = projections[k][0] if k in projections else body
        edges = {e.pc: e for e in proof.calls}
        for pc, args in recorded.items():
            target = raw["instructions"][pc][1]
            if pc in checked:
                e = edges.get(pc)
                require(e and target == e.target == checked[pc] and
                        proof.struct_args.get(pc) == args and supplies(proof, e, bodies[target]),
                        "changed struct transfer")
            for p, info in args.items():
                register(info, *descriptors)
                site = dict(caller=k, at=pc, position=p, target=target, evidence=info, status="open")
                if pc in checked:
                    require(p not in data["records"][target]["requires"], "struct argument access")
                    site.update(status="body" if scope is row else "prefix", formal=bodies[target].params[p][0],
                                claim=f"Struct{k}At{pc}Arg{p}")
                sites.append(site)
    if sites or missing:
        return dict(structArguments=sites, missingStructArguments=sorted(missing), structBoundary=BOUNDARY)
    return {}


def bindings(data, bodies, projections):
    expected = derive(bodies, data, projections) if bodies else {}
    actual = {k: data[k] for k in ("structArguments", "missingStructArguments", "structBoundary") if k in data}
    require(encoded(actual) == encoded(expected), "changed struct argument evidence")
    claims = {}
    for site in expected.get("structArguments", ()):
        if "claim" not in site:
            continue
        fact = site["evidence"]
        required = tuple((i, t, 3 if sliced else 1) for i, t, sliced in fact["fields"])
        observed = tuple(tuple(row[:5]) for row in fact["observed"])
        claims[site["claim"]] = ("structArgument", (site["formal"], required), (fact["type"], observed))
    return claims
