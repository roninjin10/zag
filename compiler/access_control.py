"""Check prefixes that are closed under control-flow predecessors.

A single caller demand covers every retained arm. Projection never changes
the population, postconditions or the whole-function fixed point. We may
only discard an instruction if it cannot precede *any* selected call.
"""
from collections import defaultdict
import zlib

from . import access_capture
from .access_body import CALL, analyze, children
from .air import digest
from .access_evidence import prefix_record
from .access_graph import prefixes
from .capture import require


# These can redirect execution or hide nested instructions absent from
# this projection of AIR. An opaque call has no known enclosing region.
HIDDEN = frozenset({"opaque_call", "loop_switch_br", "switch_dispatch", "assembly",
                    "try_ptr", "try_ptr_cold", "dbg_inline_block"})


def inventory(r):
    """Compile nested AIR to instruction edges in execution order.

    A break continues *after* its named block. A try has both a normal
    continuation and an error body. Unknown switch cases are all possible.
    We refuse non-structured transfers. No projection includes a loop.
    """
    table = r["instructions"]
    outgoing = {}
    labels, loops = {}, set()

    def walk(seq, after):
        for pc in reversed(seq):
            n = table[pc]
            tag = n[0]
            if tag in ("ret", "ret_safe", "ret_load"):
                dest = ()
            elif tag == "br":
                require(n[1] in labels, "unknown control label")
                dest = (labels[n[1]],)
            elif tag == "block":
                labels[pc] = after
                dest = (walk(n[1], after),)
                del labels[pc]
            elif tag == "loop":
                loops.add(pc)
                dest = (walk(n[1], pc), after)
                loops.remove(pc)
            elif tag == "repeat":
                require(n[1] in loops, "unknown loop label")
                dest = (n[1],)
            elif tag in ("try", "try_cold"):
                dest = (walk(n[1], after), after)
            elif tag in ("cond_br", "switch_br"):
                dest = tuple(walk(arm, after) for arm in children(n))
            else:
                dest = (after,)
            require(pc not in outgoing, "duplicate control instruction")
            outgoing[pc] = tuple(sorted({d for d in dest if d is not None}))
            after = pc
        return after

    start = walk(r["body"], None)
    require(len(outgoing) == sum(n is not None for n in table), "incomplete control inventory")
    return start, outgoing


def flood(graph, seeds):
    seen = set(seeds)
    pending = list(seen)
    while pending:
        for pc in graph.get(pending.pop(), ()):
            if pc not in seen:
                seen.add(pc)
                pending.append(pc)
    return seen


def reverse(graph):
    incoming = defaultdict(list)
    for src, edges in graph.items():
        for dst in edges:
            incoming[dst].append(src)
    return incoming


def audit(start, graph, selected, calls):
    """Validate the cut by scanning *all* outgoing edges, including omitted
    nodes. Then independently reconstruct its exact membership from roots.
    """
    require(calls and start in selected and set(calls) <= selected <= graph.keys(),
            "unbound control target")
    require(not any(dst in selected for src, edges in graph.items() if src not in selected for dst in edges),
            "open predecessor")
    require(flood(reverse(graph), calls) == selected and selected <= flood(graph, [start]),
            "unreachable or extraneous predecessor")


def project(k, body, old, bodies, active, summaries, writers):
    base = {edge.pc for edge in old[0]} if old else set()
    eligible = {e.pc for e in body.calls if e.target in active or e.pc in body.scalar_sites}
    if not eligible - base:
        return
    r = access_capture.decode(zlib.decompress(body.control))
    tab = r["instructions"]
    if r["varargs"] or any(n and n[0] in HIDDEN for n in tab):
        return
    start, edges = inventory(r)
    blocked = {e.pc for e in body.calls if e.pc not in eligible}
    blocked.update(pc for pc in edges if tab[pc][0] in ("loop", "repeat"))
    if body.barrier:
        stop = body.barrier[0]
        if stop not in edges:
            return
        blocked.add(stop)
    reached = flood(edges, [start])
    goals = (eligible & reached) - flood(edges, blocked | (edges.keys() - reached))
    incoming = reverse(edges)
    while goals - base and base <= goals:
        keep = flood(incoming, goals)
        # Never import a fact from a previous projection. Recompute
        # initialization, guards, joins, and capabilities in this exact cut.
        scalar = {pc: body.scalar_sites[pc] for pc in goals & body.scalar_sites.keys()}
        proof = analyze(r, body.record, summaries, scalar, writers, selected=keep)
        if proof.barrier:
            stop = proof.barrier[0]
            if stop not in keep:
                return
        else:
            require({e.pc for e in proof.calls} == goals and
                    len(proof.prefix) == len(goals), "incomplete projected calls")
            item = prefixes(bodies, active, candidates={k: proof}).get(k)
            n = len(item[0]) if item else 0
            if n == len(goals):
                audit(start, edges, keep, goals)
                return proof, item, dict(start=start, selected=sorted(keep), additional=sorted(goals-base),
                                         successors=sorted(edges.items()))
            stop = proof.prefix[n][0].pc
        # A local barrier or failed transfer invalidates every continuation
        # through it. This removes at least one goal on each iteration.
        remove = flood(edges, [stop])
        require(not goals.isdisjoint(remove), "ineffective predecessor cut")
        goals -= remove


def extend(bodies, active, partial):
    summaries = {k: (b.params, b.post) for k, b in bodies.items() if k in active and b.post is not None}
    writers = {k: b.writer for k, b in bodies.items() if k in active and b.writer}
    improved = {}
    for k, b in bodies.items():
        if k not in active and b.control:
            replacement = project(k, b, partial.get(k), bodies, active, summaries, writers)
            if replacement:
                proof, partial[k], evidence = replacement
                improved[k] = proof, evidence
    return improved


def check_edges(r, cert):
    """Independently check every outgoing edge against raw AIR.

    The builder folds sequences backwards. Here walk forwards with an
    explicit continuation and label environment, including excluded arms.
    """
    table = r["instructions"]
    listed = dict(cert["successors"])
    require(cert["start"] == r["body"][0] and not r["varargs"], "wrong control entry")
    require(not any(n and n[0] in HIDDEN for n in table), "hidden control effects")
    visited = set()

    def visit(seq, follow, labels):
        for i, pc in enumerate(seq):
            then = seq[i+1] if i+1 < len(seq) else follow
            node = table[pc]
            op = node[0]
            expect = {then}
            if op in {"ret", "ret_load", "ret_safe"}:
                expect = set()
            if op == "br":
                expect = {labels[node[1]]}
            if op == "repeat":
                expect = {node[1]}
            if op in {"loop", "block", "cond_br", "switch_br", "try", "try_cold"}:
                if op == "cond_br":
                    arms = node[2:4]
                elif op == "switch_br":
                    arms = node[1:]
                else:
                    arms = [node[1]]
                if op not in {"loop", "try", "try_cold"}:
                    expect.clear()
                tail = pc if op == "loop" else then
                for arm in arms:
                    expect.add(arm[0] if arm else tail)
                    visit(arm, tail, {**labels, pc: then} if op == "block" else labels)
            expect.discard(None)
            require(pc not in visited and listed.get(pc) == tuple(sorted(expect)), "wrong control edge")
            visited.add(pc)
    visit(r["body"], None, {})
    require(visited == listed.keys() and len(listed) == len(cert["successors"]), "missing control edge")


def recheck(k, bodies, row, active, summaries, writers):
    """Bind the projected event and call inventory back to the pinned AIR."""
    body = bodies[k]
    require(body.control, "missing projected AIR")
    raw = zlib.decompress(body.control)
    require(digest(raw) == row["record"] == body.record, "wrong projected AIR")
    r = access_capture.decode(raw)
    cert, scope = row["control"], row["prefix"]
    check_edges(r, cert)
    keep = set(cert["selected"])
    calls = {pc: n[1] for pc, n in enumerate(r["instructions"]) if n and n[0] in CALL}
    require(calls == dict(row["calls"]) and len(calls) == len(row["calls"]), "wrong control calls")
    scalar = {pc: trace for pc, trace in body.scalar_sites.items() if pc in keep}
    checked = analyze(r, body.record, summaries, scalar, writers, selected=keep)
    require(not checked.barrier and len(checked.prefix) == len(checked.calls)
            and [[e.pc, e.target] for e, *_ in checked.prefix] == scope["calls"]
            and checked.events == scope["local"] and checked.bounds == scope["bounds"]
            and checked.choices[:checked.choice_cutoffs.get(scope["calls"][-1][0], 0)] == scope.get("selections", []),
            "incomplete projected effect evidence")
    require(all(r["instructions"][pc][0] not in {"loop", "repeat"} for pc in keep), "loop in projected prefix")
    baseline = prefixes(bodies, active, candidates={k: body}).get(k)
    before = {e.pc for e in baseline[0]} if baseline else set()
    now = {e.pc for e in checked.calls}
    require(before < now and sorted(now - before) == cert["additional"], "wrong control site delta")
    proof = prefixes(bodies, active, candidates={k: checked}).get(k)
    require(proof and len(proof[0]) == len(now) and
            prefix_record(bodies, active, checked, proof) == scope, "incorrect projected evidence")
