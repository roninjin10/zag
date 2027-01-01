"""Least requirements and greatest closed subgraph for typed AIR accesses.

Requirements grow monotonically. An unmodelled effect or untransferable
requirement removes the body and all callers relying on it. The host policy
is intentionally absent here, including when a Zig call targets an export.
"""
from collections import defaultdict, deque

from .access_body import READ, WRITE, STORE, UPDATE, merge, region, counted
from .capture import require


def transfer(body, edge, callee, needs):
    """Return the caller premises, or the reason the implication stays open.

    Distinct formals participating in an access must be disjoint if either
    is a writer. Multiple readers may alias. Two subfields of a single
    receiver are not presumed separate. A private initialized slot can
    supply a read but cannot be written through a call.
    """
    if len(edge.actual) != len(callee.params):
        return None, "argument count"
    incoming = {}
    for i, mode in needs.items():
        param = callee.params[i]
        actual = edge.actual[i]
        if not actual or not region(param) or actual.ty != param:
            return None, "unproved pointer argument " + str(i)
        k = actual.root
        if param[1] == "many":
            if (not counted(callee.params, i) or not counted(body.params, k) or actual.path
                    or len(edge.counts) != len(edge.actual) or edge.counts[i+1] != k+1):
                return None, "unproved count substitution " + str(i)
        if k < 0:
            if mode != READ:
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
        if body.barrier is not None:
            rejected[i] = body.barrier
        for e in body.calls:
            if e.target in bodies:
                callers[e.target].append((i, e))
            else:
                reason = "missing compiled target" if e.target is not None else "indirect or foreign call"
                rejected.setdefault(i, (e.pc, reason))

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


def audit(bodies, active):
    """Recheck the inductive invariant independently of worklist scheduling."""
    for k, required in active.items():
        body = bodies[k]
        require(body.barrier is None, "unverified local effect in access certificate")
        audit_obligations(bodies, active, body, required, body.local, body.calls)


def audit_obligations(bodies, active, body, required, local, calls):
    # Independently enumerate entailment rather than repeating merge().
    entails = {READ: {READ}, WRITE: {WRITE, STORE}, STORE: {STORE}, UPDATE: {READ, STORE, UPDATE}}
    for p, mode in required.items():
        require(type(p) is int and 0 <= p < len(body.params) and region(body.params[p]) and
                (body.params[p][1] != "many" or counted(body.params, p)) and
                mode in entails and (mode == READ or not body.params[p][3]),
                "invalid permission in access certificate")
    require(all(p in required and m in entails[required[p]] for p, m in local.items()),
            "missing local permission")
    for e in calls:
        require(e.target in active, "certificate is not closed under calls")
        callee = bodies[e.target]
        require(len(e.actual) == len(callee.params), "certificate arity mismatch")
        groups = defaultdict(list)
        for p, mode in active[e.target].items():
            ptr = e.actual[p]
            require(ptr is not None and ptr.ty == callee.params[p], "missing typed argument origin")
            if callee.params[p][1] == "many":
                require(not ptr.path and counted(callee.params, p) and counted(body.params, ptr.root)
                        and len(e.counts) == len(e.actual) and e.counts[p+1] == ptr.root+1,
                        "counted parameter does not forward the same count")
            if ptr.root < 0:
                require(mode == READ, "private slots can only be borrowed for reading")
            else:
                require(ptr.root in required and mode in entails[required[ptr.root]],
                        "missing transferred permission")
            groups[ptr.root].append(mode)
        require(all(len(g) == 1 or set(g) == {READ} for g in groups.values()),
                "missing argument separation")


def prefixes(bodies, active):
    """Check calls before the first unsupported effect in an open function.

    Stops before entering any loop or any callee outside the closed set.
    Demand the conjunction of all prior reads and writes across arms. A
    proof here only covers these sites and never enters the fixed point.
    """
    selected = {}
    for i, b in bodies.items():
        if i in active:
            continue
        calls, previous = [], {}
        for site in b.prefix:
            edge, local, nevents, nbounds = site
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
            _, required, local, _, _ = selected[i]
            audit_obligations(bodies, active, b, required, local, calls)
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
