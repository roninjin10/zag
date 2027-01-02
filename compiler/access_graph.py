"""Least requirements and greatest closed subgraph for typed AIR accesses.

Requirements grow monotonically. An unmodelled effect or untransferable
requirement removes the body and all callers relying on it. The host policy
is intentionally absent here, including when a Zig call targets an export.
"""
from collections import defaultdict, deque

from . import access_argument, access_context, access_parent, access_scalar
from .access_body import READ, WRITE, STORE, UPDATE, merge, region, counted, fixed_span
from .capture import require


def enough(body, edge, position, callee):
    actual = edge.actual[position]
    if actual is None or actual.path:
        return False
    root = actual.root
    if fixed_span(body, root):
        return body.params[root][4] == callee.params[position][4]
    if not counted(body.params, root) or len(edge.floors) != len(edge.actual):
        return False
    guard = edge.floors[position]
    return bool(guard and 0 < callee.minima.get(position, 0) <= guard[0] < 2**64)


def whole_output(body, edge, callee, position, mode):
    """One unconditional leaf store to a fresh, unaliased output slot."""
    ptr = edge.actual[position]
    if not ptr or not edge.output or not callee.writer or mode != STORE:
        return False
    p, root, ty, store = edge.output
    fresh = body.fresh.get(root)
    return bool(fresh and p == position and ptr.root == root == -fresh[0]-1 and not ptr.path and
                ty == fresh[2] == ptr.ty[0] and callee.writer == (p, ty, store) and not callee.calls and
                callee.events == [(store, STORE, p)] and callee.local == {p: STORE} and
                sum(1 for v in edge.actual if v and v.root == root) == 1)


def immutable_slot(body, edge, callee, p, mode):
    """Immutable argument IDs are separate from all u32 stack slots."""
    actual = edge.actual[p]
    info = body.immutable.get((edge.pc, p))
    if info is None:
        return actual is None or actual.root >= -(2**32)
    ptr, facts = info
    return (mode in (None, READ) and actual == ptr and ptr.ty == callee.params[p]
            and ptr.ty[1] == "slice" and ptr.ty[3:] == (True, False, True)
            and ptr.root == -(2**32)-1-facts[0] and ptr.path == ("immutable",))


def transfer(body, edge, callee, needs):
    """Return the caller premises, or the reason the implication stays open.

    Distinct formals participating in an access must be disjoint if either
    is a writer. Multiple readers may alias. Two subfields of a single
    receiver are not presumed separate. A private slot can supply an
    initialized read, or receive one checked whole-object output.
    """
    if len(edge.actual) != len(callee.params):
        return None, "argument count"
    if ((callee.context or edge.erasure) and (edge.pc in body.scalar_sites or edge.pc in body.dispatch
            or not access_context.supplies(edge, callee, body))):
        return None, "unproved typed context"
    if body.struct_args and not access_argument.supplies(body, edge, callee):
        return None, "unproved struct argument"
    if callee.enclosing and not access_parent.supplies(edge, callee):
        return None, "unproved enclosing object"
    if body.immutable and any(not immutable_slot(body, edge, callee, p, needs.get(p))
                              for p in range(len(edge.actual))):
        return None, "unproved immutable operand"
    incoming = {}
    for i, mode in needs.items():
        param = callee.params[i]
        actual = edge.actual[i]
        if not actual or not region(param) or actual.ty != param:
            return None, "unproved pointer argument " + str(i)
        k = actual.root
        if param[1] == "many":
            if fixed_span(callee, i):
                if not enough(body, edge, i, callee):
                    return None, "unproved minimum substitution " + str(i)
            elif (not counted(callee.params, i) or not counted(body.params, k) or actual.path
                    or len(edge.counts) != len(edge.actual) or edge.counts[i+1] != k+1):
                return None, "unproved count substitution " + str(i)
        if k < -(2**32):
            if not immutable_slot(body, edge, callee, i, mode):
                return None, "unproved immutable argument"
            continue
        if k < 0:
            if mode != READ and not whole_output(body, edge, callee, i, mode):
                return None, "mutable stack argument"
            continue
        if k >= len(body.params) or not region(body.params[k]):
            return None, "unknown caller region"
        if mode != READ and body.params[k][3]:
            return None, "read-only caller region"
        if k in incoming and (incoming[k] != READ or mode != READ):
            return None, "aliased mutable arguments"
        incoming[k] = mode
    return incoming, None


def solve(bodies):
    needs = {i: dict(b.local) for i, b in bodies.items()}
    rejected = {}
    callers = defaultdict(list)
    for i, body in bodies.items():
        if body.scalar_sites:
            access_scalar.audit(bodies, body)
        if body.barrier is not None:
            rejected[i] = body.barrier
        for e in body.calls:
            if e.pc in body.scalar_sites:
                continue
            if e.target in bodies:
                callers[e.target].append((i, e))
            else:
                reason = "missing compiled target" if e.target is not None else "indirect or foreign call"
                rejected.setdefault(i, (e.pc, reason))

    propagate_minima(bodies, callers)
    pending = deque(bodies)
    queued = set(bodies)
    while pending:
        k = pending.popleft()
        queued.remove(k)
        for i, edge in callers.get(k, ()):
            if i in rejected:
                continue
            changed = False
            if k in rejected:
                rejected[i] = edge.pc, "open callee"
            else:
                extra, why = transfer(bodies[i], edge, bodies[k], needs[k])
                if why:
                    rejected[i] = edge.pc, why
                else:
                    for p, mode in extra.items():
                        old = needs[i].get(p)
                        combined = merge(old, mode)
                        if not combined:
                            rejected[i] = edge.pc, "mixed region effects"
                            break
                        if combined != old:
                            needs[i][p] = combined
                            changed = True
            if (i in rejected or changed) and i not in queued:
                pending.append(i)
                queued.add(i)
    active = {k: v for k, v in needs.items() if k not in rejected}
    audit(bodies, active)
    return active, rejected


def local_minima(body, end):
    result = {}
    for event, _, root, size in body.minimum_sites:
        if event < end:
            result[root] = max(size, result.get(root, 0))
    return result


def propagate_minima(bodies, callers):
    """Demand the maximum over local element ends and all callees.

    A transfer can only rename a formal at zero displacement. Values
    therefore come from a finite set of observed literal ends. Start at
    local requirements, so recursion never creates a new source of facts.
    """
    pending = deque()
    for i, b in bodies.items():
        b.minima = local_minima(b, len(b.events))
        if b.minima:
            pending.append(i)
    queued = set(pending)
    while pending:
        k = pending.popleft()
        queued.remove(k)
        for i, edge in callers.get(k, ()):
            needs = bodies[i].minima
            # This can be a self-call that permutes its arguments.
            for p, size in tuple(bodies[k].minima.items()):
                ptr = edge.actual[p] if p < len(edge.actual) else None
                if not ptr or ptr.path or not fixed_span(bodies[i], ptr.root):
                    continue
                actual = ptr.root
                if needs.get(actual, 0) < size:
                    needs[actual] = size
                    if i not in queued:
                        pending.append(i)
                        queued.add(i)


def audit(bodies, active):
    """Recheck the inductive invariant independently of worklist scheduling."""
    for k, required in active.items():
        body = bodies[k]
        if body.scalar_sites:
            access_scalar.audit(bodies, body)
        require(body.barrier is None, "unverified local effect in access certificate")
        audit_obligations(bodies, active, body, required, body.local, body.calls)


def audit_obligations(bodies, active, body, required, local, calls, end=None):
    # Independently enumerate entailment rather than repeating merge().
    entails = {READ: {READ}, WRITE: {WRITE, STORE}, STORE: {STORE}, UPDATE: {READ, STORE, UPDATE}}
    minimum = body.minima
    require(set(minimum) == {p for p in required if fixed_span(body, p)},
            "missing minimum span in access certificate")
    limit = len(body.events) if end is None else end
    if body.fresh or any(e.output for e in calls):
        covered = {}
        for i, (pc, op, root) in enumerate(body.events[:limit]):
            if op != "initialize-call":
                continue
            require(root in body.fresh and root not in covered and i > 0 and
                    body.events[i-1] == (body.fresh[root][1], "declare", root),
                    "unverified private output order")
            covered[root] = pc
        expected = [(e.output[1], e.pc) for e in calls if e.output]
        require(len(expected) == len(covered) and dict(expected) == covered, "unverified private output sites")
    for idx, pc, root, n in body.minimum_sites:
        if idx < limit:
            require(body.events[idx] == (pc, READ, root) and 0 < n <= minimum.get(root, 0) < 2**64,
                    "missing local minimum span")
    for p, mode in required.items():
        require(type(p) is int and 0 <= p < len(body.params) and region(body.params[p]) and
                (body.params[p][1] != "many" or counted(body.params, p) or p in minimum) and
                mode in entails and (mode == READ or not body.params[p][3]),
                "invalid permission in access certificate")
    require(all(p in required and m in entails[required[p]] for p, m in local.items()),
            "missing local permission")
    for e in calls:
        if e.pc in body.scalar_sites:
            require(not e.erasure and not bodies[e.target].context and e.pc not in body.struct_args,
                    "unsupported scalar transfer")
            continue
        require(e.target in active, "certificate is not closed under calls")
        callee = bodies[e.target]
        require(len(e.actual) == len(callee.params), "certificate arity mismatch")
        if body.struct_args:
            require(access_argument.supplies(body, e, callee), "missing struct argument at call")
        if callee.context or e.erasure:
            require(access_context.passes(body, e, callee) or
                    (callee.context and e.erasure and e.pc not in body.dispatch and
                     access_context.supplies(e, callee) and e.erasure["root"] < len(body.params) and
                     body.params[e.erasure["root"]] == callee.context["object"]),
                    "missing typed context at call")
        if callee.enclosing:
            require(access_parent.supplies(e, callee), "missing enclosing object at call")
        require(all(immutable_slot(body, e, callee, p, active[e.target].get(p))
                    for p in range(len(e.actual))), "missing immutable argument")
        groups = defaultdict(list)
        for p, mode in active[e.target].items():
            ptr = e.actual[p]
            require(ptr is not None and ptr.ty == callee.params[p], "missing typed argument origin")
            if fixed_span(callee, p):
                require(not ptr.path and p in callee.minima, "missing callee minimum")
                if counted(body.params, ptr.root):
                    require(len(e.floors) == len(e.actual) and e.floors[p] is not None and
                            0 < callee.minima[p] <= e.floors[p][0] < 2**64, "missing lower bound")
                else:
                    require(ptr.root in minimum and body.params[ptr.root][4] == callee.params[p][4] and
                            0 < callee.minima[p] <= minimum[ptr.root] < 2**64,
                            "insufficient caller minimum")
            elif callee.params[p][1] == "many":
                require(not ptr.path and counted(callee.params, p) and counted(body.params, ptr.root)
                        and len(e.counts) == len(e.actual) and e.counts[p+1] == ptr.root+1,
                        "counted parameter does not forward the same count")
            if ptr.root < -(2**32):
                require(mode == READ and (e.pc, p) in body.immutable, "unverified immutable read")
            elif ptr.root < 0:
                if mode != READ:
                    require(whole_output(body, e, callee, p, mode) and
                            (e.pc, "initialize-call", ptr.root) in body.events[:limit],
                            "unverified private output")
                else:
                    require(not e.output or e.output[1] != ptr.root, "private output also read")
            else:
                require(ptr.root in required and mode in entails[required[ptr.root]],
                        "missing transferred permission")
            groups[ptr.root].append(mode)
        require(all(len(g) == 1 or set(g) == {READ} for g in groups.values()),
                "missing argument separation")


def prefixes(bodies, active, *, candidates=None):
    """Check calls before the first unsupported effect in an open function.

    Stops before entering any loop or any callee outside the closed set.
    Demand the conjunction of all prior reads and writes across arms. A
    proof here only covers these sites and never enters the fixed point.
    """
    selected = {}
    for i, b in (bodies if candidates is None else candidates).items():
        if i in active:
            continue
        calls, previous = [], {}
        for site in b.prefix:
            edge, local, nevents, nbounds = site
            if edge.pc in b.scalar_sites:
                extra = {}
            else:
                if edge.target not in active:
                    break
                extra, why = transfer(b, edge, bodies[edge.target], active[edge.target])
                if why:
                    break
            required = dict(previous)
            for p, mode in [*local.items(), *extra.items()]:
                joined = merge(required.get(p), mode)
                if not joined:
                    break
                required[p] = joined
            else:
                calls.append(edge)
                previous = required
                selected[i] = calls, required, local, nevents, nbounds
                continue
            break
        if calls:
            _, required, local, end, _ = selected[i]
            b.minima = local_minima(b, end)
            if b.scalar_sites:
                access_scalar.audit(bodies, b)
            for e in calls:
                if e.pc in b.scalar_sites:
                    continue
                for p, size in bodies[e.target].minima.items():
                    root = e.actual[p].root
                    if fixed_span(b, root):
                        b.minima[root] = max(size, b.minima.get(root, 0))
            audit_obligations(bodies, active, b, required, local, calls, end)
    return selected



def reachable(bodies, roots):
    seen, pending = set(), list(roots)
    while pending:
        k = pending.pop()
        if k in seen:
            continue
        seen.add(k)
        pending.extend(edge.target for edge in bodies[k].calls if edge.target in bodies)
    return seen


def scope_counts(bodies, bound, entries, active, partial, projections):
    """Measure entire call inventories separately from checked prefixes."""
    def counts(keys):
        closed = keys & active.keys()
        sites = known = checked = transferred = byvalue = 0
        for k in keys:
            for edge in bodies[k].calls:
                sites += 1
                if edge.target in bodies:
                    known += 1
                if k in closed:
                    checked += 1
                    byvalue += len(edge.actual)
                    if edge.pc not in bodies[k].scalar_sites and active[edge.target]:
                        transferred += 1
        pieces = [partial[k][0] for k in keys if k in partial]
        prefix_calls = sum(map(len, pieces))
        prefix_transfer = sum(bool(active[e.target]) for k in keys if k in partial
                              for e in partial[k][0] if e.pc not in bodies[k].scalar_sites)
        coverage = {}
        if projections:
            paths = [projections[k][1] for k in keys if k in projections]
            coverage.update(projectedBodies=len(paths), projectedSites=sum(len(p["additional"]) for p in paths))
        scalar = sum(len(bodies[k].scalar_sites) for k in keys)
        if scalar:
            coverage.update(scalarSites=scalar, admittedScalarSites=sum(len(bodies[k].scalar_sites) for k in closed),
                            prefixScalarSites=sum(e.pc in bodies[k].scalar_sites for k in keys
                                                  if k in partial for e in partial[k][0]))
        tables = sum(len(bodies[k].static_tables) for k in closed)
        early_tables = 0
        for k in keys & partial.keys():
            current = projections[k][0] if k in projections else bodies[k]
            early_tables += sum(pc in current.static_tables for pc, *_ in current.bounds[:partial[k][4]])
        if tables or early_tables:
            coverage.update(tableReads=tables, prefixTableReads=early_tables)
        return dict(**coverage, bodies=len(keys), sourceBound=len(keys & bound), admitted=len(closed),
                    open=len(keys) - len(closed), withEntryRequirements=sum(bool(active[k]) for k in closed),
                    withLocalAccesses=sum(bool(bodies[k].events or bodies[k].static_tables) for k in closed),
                    accesses=tables + sum(len(bodies[k].events) for k in closed),
                    bounds=sum(len(bodies[k].bounds) for k in closed), directSites=known,
                    unresolvedSites=sites-known, admittedDirectSites=checked, withPermissionTransfer=transferred,
                    definedActuals=byvalue, resultSummaries=sum(bodies[k].post is not None for k in closed),
                    instantiatedResults=sum(len(bodies[k].instantiations) for k in closed),
                    prefixBodies=len(pieces), prefixDirectSites=prefix_calls,
                    prefixTransfers=prefix_transfer, prefixBounds=sum(partial[k][4] for k in keys if k in partial),
                    openDirectSites=known-checked-prefix_calls)
    metrics = dict(all=counts(set(bodies)), source=counts(bound))
    if entries:
        keys = set(k for k, _ in entries.values())
        metrics.update(entries=counts(keys), directClosure=counts(reachable(bodies, keys)))
    return metrics
