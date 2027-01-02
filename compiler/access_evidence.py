"""Encode an access scope identically at inference and at AIR replay."""
from .access_body import Origin, counted


def postcondition(post):
    if isinstance(post, Origin):
        return dict(root=post.root, type=post.ty, path=post.path)
    return post


def spans(bodies, active, body, required, edges, nevents):
    edges = [e for e in edges if e.pc not in body.scalar_sites]
    extent = {p: p+1 for p in required if counted(body.params, p)}
    substitutions = [[e.pc, p, e.counts[p+1]] for e in edges
                     for p in sorted(active[e.target]) if counted(bodies[e.target].params, p)]
    row = dict(extents=extent, countSubstitutions=substitutions)
    guards = [[e.pc, p, e.actual[p].root+1, *e.floors[p]] for e in edges
              for p in sorted(bodies[e.target].minima) if e.actual[p].root in extent]
    if guards:
        row["minimumGuards"] = guards
    if body.minima:
        row.update(minimumElements=body.minima, minimumAccesses=[
            [pc, p, size] for i, pc, p, size in body.minimum_sites if i < nevents])
    return row


def metadata(b, scope, *, complete):
    if b.fresh:
        fresh = {root: b.fresh[root] for _, op, root in scope["local"] if op == "declare"}
        if fresh:
            scope["freshSlots"] = fresh
        selected = {pc for pc, _ in scope["calls"]}
        writes = {e.pc: e.output for e in b.calls if e.output and e.pc in selected}
        if writes:
            scope["outputSlots"] = writes
    if b.choices:
        size = len(b.choices) if complete else b.choice_cutoffs.get(scope["calls"][-1][0], 0)
        if size:
            scope["selections"] = b.choices[:size]
    if b.relay_stores:
        events = {pc for pc, _, _ in scope["local"]}
        stores = [item for item in b.relay_stores if item[0] in events]
        if stores:
            scope["forwardedStores"] = stores
    if b.direct_stores:
        events = {pc for pc, _, _ in scope["local"]}
        stores = [item for item in b.direct_stores if item[0] in events]
        if stores:
            scope["directStores"] = stores
    if (b.static_tables or b.ceilings or b.reduced_indices):
        pcs = {q[0] for q in scope["bounds"]}
        for name, facts in (("staticTables", b.static_tables), ("guardCeilings", b.ceilings),
                            ("reducedIndices", b.reduced_indices)):
            selected = {pc: value for pc, value in facts.items() if pc in pcs}
            if selected:
                scope[name] = selected


def prefix_record(bodies, active, b, item):
    edges, needed, _, nevents, nbounds = item
    scope = dict(**spans(bodies, active, b, needed, edges, nevents), requires=needed, local=b.events[:nevents],
                 bounds=b.bounds[:nbounds],
                 instantiations={e.pc: postcondition(b.instantiations[e.pc])
                                 for e in edges if e.pc in b.instantiations},
                 calls=[[e.pc, e.target] for e in edges], transfers=[
                     [e.pc, p, e.actual[p].root, mode]
                     for e in edges if e.pc not in b.scalar_sites for p, mode in sorted(active[e.target].items())])
    metadata(b, scope, complete=False)
    return scope
