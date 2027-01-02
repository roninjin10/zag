"""Replay the universal call-walk rules. The graph checker supplies the premises."""
import hashlib
import json
import math
from pathlib import Path
import subprocess
import tempfile

from . import (access_argument, access_callback, access_context, access_control, access_frame, access_growth, access_issuer, access_parent, access_relay,
               access_route, access_search, access_text, access_total)
from .access_fill import WIDTH as FILL_WIDTH
from .capture import require
from .comptime import plan_section
from .project import LIB
from .safe_policy import Lower


CLAIMS = ("CallClosure", "CapabilityTransfer", "InitializedReads")


def expected():
    """Pin both propositions independently of the Zag declarations and tactics."""
    def app(*terms):
        return ["app", list(terms)]

    def arrow(*terms):
        result = terms[-1]
        for premise in reversed(terms[:-1]):
            result = ["implies", [premise, result]]
        return result

    def both(left, right):
        return ["both", [left, right]]

    def forall(params, body):
        return ["all", [app(*(app(k, v) for k, v in params)), body]]

    def covers(body, caps):
        return forall([("k", "Nat")], arrow(app("needs", body, "k"), app(caps, "k")))

    pred = arrow("Nat", "Prop")
    relation = arrow("Nat", pred)
    pair = [("a", "Nat"), ("b", "Nat")]
    source, edge = app("member", "a"), app("edge", "a", "b")
    closed = forall(pair, arrow(source, edge, app("member", "b")))
    graph = [("edge", relation), ("member", pred)]
    path = [("walk", arrow("Nat", "Nat")), ("n", "Nat")]
    start = app("member", app("walk", 0))
    i = ("i", "Nat")
    nxt = app("Nat.succ", "i")
    here, there = app("walk", "i"), app("walk", nxt)
    call = app("edge", here, there)

    def prefixes(step, conclusion):
        follows = forall([i], arrow(app("LT.lt", "i", "n"), step))
        result = arrow(app("LE.le", "i", "n"), both(app("member", here), conclusion))
        return arrow(follows, forall([i], result))

    checked = forall([("a", "Nat")], arrow(source, app("holds", "a")))
    local = graph + [("holds", pred)] + path
    closure = forall(local, arrow(closed, checked, start, prefixes(call, app("holds", here))))
    step = arrow("Nat", "Nat", pred, pred, "Prop")
    transfer = forall(pair + [("before", pred), ("after", pred)],
                      arrow(source, edge, app("step", "a", "b", "before", "after"),
                            covers("a", "before"), covers("b", "after")))
    state = graph + [("needs", relation), ("step", step)] + path + [("caps", relation)]
    initial = covers(app("walk", 0), app("caps", 0))
    actual = app("step", here, there, app("caps", "i"), app("caps", nxt))
    result = prefixes(both(call, actual), covers(here, app("caps", "i")))
    capabilities = forall(state, arrow(closed, transfer, start, initial, result))
    x = [("x", "Nat")]
    event = [i, *x]
    permit = app("readable", "x")
    ruin = app("maySpoil", "x")
    ready = app("ready", "i", "x")
    lost = app("spoils", "i", "x")
    load = app("loads", "i", "x")
    time = app("LT.lt", "i", "n")
    trace = [("readable", pred), ("maySpoil", pred), ("ready", relation), ("spoils", relation),
             ("loads", relation), ("n", "Nat")]
    separate = forall(x, arrow(permit, ruin, "False"))
    entry = forall(x, arrow(permit, app("ready", 0, "x")))
    reads = forall(event, arrow(time, load, permit))
    writes = forall(event, arrow(time, lost, ruin))
    update = forall(event, arrow(time, ready, arrow(lost, "False"), app("ready", nxt, "x")))
    conclusion = forall(event, arrow(app("LE.le", "i", "n"), both(arrow(permit, ready), arrow(time, load, ready))))
    initialized = forall(trace, arrow(separate, entry, reads, writes, update, conclusion))
    return [["define", key, app(), "Prop", goal]
            for key, goal in zip(CLAIMS, (closure, capabilities, initialized), strict=True)]


MODES = {"read": "read", "preserving-store": "store", "write": "write", "update": "update"}


def scalar_paths(graph, counts):
    """Bind an exact invocation and its nested calls. Share arithmetic only."""
    traces = {}
    total = complete = partial = 0
    for k, node in sorted(graph.items()):
        invocations = node.get("scalarInvocations", {})
        if not invocations:
            continue
        sites = dict(node["calls"])
        prefix = dict(node.get("prefix", {}).get("calls", ()))
        require(len(sites) == len(node["calls"]), "duplicate scalar site")
        for pc, trace in sorted(invocations.items()):
            target = trace["target"]
            require(sites.get(pc) == target and target in graph and trace["branches"] and trace["steps"]
                    and any(type(a) is int for a in trace["inputs"]), "unmatched scalar site")
            for src, site, dst in trace["calls"]:
                require(dst in graph and [site, dst] in graph[src]["calls"], "unmatched nested scalar call")
            key = tuple(tuple(row[2:]) for row in trace["steps"])
            choices = [(src, site, z, i) for i, (src, site, op, x, y, z, a, b)
                       in enumerate(trace["steps"], 1) if op == "choose"]
            require(all(type(truth) is bool for _, _, _, truth, _ in trace["branches"]) and
                    choices == [(src, site, int(truth), step) for src, site, _, truth, step in trace["branches"]],
                    "wrong scalar branch")
            name = traces.setdefault(key, f"ScalarPath{len(traces)}")
            require(trace["claim"] == name, "wrong scalar claim")
            total += 1
            complete += "open" not in node
            partial += pc in prefix
    require((total, complete, partial) == tuple(counts.get(k, 0) for k in
            ("scalarSites", "admittedScalarSites", "prefixScalarSites")), "scalar invocation count mismatch")
    return {name: ("scalar", steps, None) for steps, name in traces.items()}


def loan_paths(data):
    """Partition all observed direct calls to the counter endpoints."""
    if "countedLoans" not in data:
        return {}
    counters, records = data["counterOperations"], data["records"]
    proofs = {"LoanBalance": ("loan", None, None)}
    observed = [(k, pc, dst) for k, rec in records.items() for pc, dst in rec["calls"] if dst in counters]
    sites = set(observed)
    require(len(sites) == len(observed), "duplicate direct counter call")
    for k, path in sorted(data["countedLoans"].items()):
        a, r = path["acquire"], path["release"]
        acq, rel = counters[a], counters[r]
        require(acq["action"] == "add" and rel["action"] == "sub" and
                path["receiver"] == acq["receiver"] == rel["receiver"], "inconsistent loan counter")
        claim = (k, path["acquireAt"], a)
        require(claim in sites and path["exits"], "missing loan acquisition")
        sites.remove(claim)
        args, returns = [], set()
        for site, end, token in path["exits"]:
            require((k, site, r) in sites and end not in returns, "unmatched release or return")
            sites.remove((k, site, r))
            returns.add(end)
            args.append(token)
        require(not any(key == k and dst in (a, r) for key, _, dst in sites), "unpaired loan call")
        ids = acq["field"], rel["field"], path["token"]
        proofs[f"Loan{k}At{path['acquireAt']}From{a}To{r}"] = ("loan", ids, args)
    require(sorted(sites) == sorted(map(tuple, data["otherCounterCalls"])), "missing counter call")
    return proofs


def choice_paths(data):
    result = {}
    tagged = uses = selections = 0

    def coverage(expected, incoming, named=False):
        count = len(expected)
        require(0 < count <= 64 and len(incoming) == count, "invalid incoming count")
        ordinal = {tuple(edge): i for i, edge in enumerate(expected)}
        require(len(ordinal) == count, "repeated predecessor")
        pcs = set()
        selected = []
        for entry in incoming:
            pc, value = entry[:2]
            require(type(pc) is int and pc >= 0 and pc not in pcs and type(value) is int and
                    (value not in (-1, -2) or (value == -1 and named and
                     isinstance(entry[2], str) and entry[2])), "unproved incoming value")
            pcs.add(pc)
            require((pc, value) in ordinal, "wrong predecessor operand")
            selected.append(ordinal[pc, value])
        name = f"Select{count}"
        rule = ("choice", count, sorted(selected))
        require(result.setdefault(name, rule) == rule, "inconsistent predecessor selection")

    graph = data["records"]
    for rec in graph.values():
        if rec.get("result") == "tagged":
            tagged += 1
            coverage(rec.get("taggedExits", ()), rec.get("taggedReturns", ()), True)
        else:
            require("taggedReturns" not in rec and "taggedExits" not in rec, "unexpected tag returns")
        body = rec.get("prefix", rec)
        if "open" in body:
            continue
        for pc, dst in body["calls"]:
            supplied = graph[dst].get("result") == "tagged"
            require(supplied == (body["instantiations"].get(pc) == "tagged"), "missing tagged result")
            uses += int(supplied)
        for entry in body.get("selections", ()):
            selections += 1
            if entry[0] == "join":
                coverage(entry[3], entry[2])
                continue
            mode, pc, src, test, tag, taken, variant, need, subject = entry
            tags = {"optional": {"is_non_null", "is_null"},
                    "error_union": {"is_non_err", "is_err", "try", "try_cold"}}
            require(mode == "arm" and tag in tags.get(variant, ()) and
                    all(type(i) is int and i >= 0 for i in (pc, test)) and
                    type(subject) is type(src) is int and subject == src and src >= 0 and
                    type(taken) is type(need) is bool,
                    "invalid variant arm")
            positive = tag in {"is_non_null", "is_non_err", "try", "try_cold"}
            label = f"Arm{int(positive)}Select{int(taken)}For{int(need)}"
            result[label] = ("arm", (positive, taken), need)
    require((tagged, uses, selections) == tuple(data.get(key, 0) for key in
            ("taggedResults", "taggedUses", "selectedValues")), "missing selections or tagged calls")
    return result


def allocation_paths(data):
    """Cover every edge to a slice or a proved forwarding wrapper once."""
    graph = data["records"]
    layouts = data.get("requestedSlices", {})
    uses = data.get("allocationUses", [])
    wrappers = data.get("allocationWrappers", {})
    pending = data.get("otherAllocationCalls", [])
    if not layouts:
        require(not uses and not wrappers and not pending, "orphan allocation evidence")
        return {}
    require(bool(layouts) and layouts.keys().isdisjoint(wrappers), "ambiguous allocation root")
    endpoints = layouts.keys() | wrappers.keys()
    observed = [(k, p, dst) for k, body in graph.items() for p, dst in body["calls"] if dst in endpoints]
    supplied = [(v["caller"], v["at"], v["target"]) for v in uses] + list(pending)
    require(len(set(observed)) == len(observed) and sorted(observed) == sorted(supplied),
            "missing or duplicate allocation caller")
    forward = {v["caller"]: v for v in uses if "forward" in v}
    require(len(forward) == sum("forward" in v for v in uses) and wrappers.keys() == forward.keys(),
            "unmatched allocation wrapper")
    known = {k: k for k in layouts}
    for k in wrappers:
        path = []
        node = k
        while node not in known:
            require(node in forward and node not in path, "recursive allocation assumption")
            path.append(node)
            node = forward[node]["target"]
        for v in path:
            require(wrappers[v] == known[node], "changed allocation origin")
            known[v] = known[node]
    groups = {"AllocationRule": ("allocation", None, None)} if uses else {}
    for v in uses:
        k, pc, dst = v["caller"], v["at"], v["target"]
        require(known[dst] == v["layout"] and (pc == v["testSource"] == v["payloadSource"] == v["failureSource"]),
                "allocation result mismatch")
        view = layouts[known[dst]]
        require(v.get("element", view["element"]) == view["element"] and
                type(v["receiver"]) is int and v["receiver"] >= 0 and
                type(v["count"]) is int and (v["count"] >= 0 or -4-(2**64-1) <= v["count"] <= -4),
                "unmatched allocation operands")
        if "forward" in v:
            w = v["forward"]
            require(isinstance(w, dict) and set(w) == {"receiver", "count", "payload", "wrap", "end"} and
                    all(type(a) is int and a >= 0 for a in w.values()) and
                    v["kind"] == "try" and graph[k]["calls"] == [[pc, dst]] and
                    all(w[p] == v[p] for p in ("receiver", "count", "payload")), "changed allocation wrapper")
        if v["kind"] == "try":
            require("join" not in v and v["test"] == v["payload"], "wrong allocation try")
            value = v["payload"]
        else:
            require(v["kind"] == "catch" and "element" in v, "wrong allocation catch")
            value = v["join"]
        if "fill" in v:
            require(v["fill"]["slice"] == value, "wrong allocation fill")
        factor = data["byteRequests"][view["target"]]["caller"]["scale"]
        name = f"Allocation{k}At{pc}To{dst}Via{known[dst]}"
        ids = (pc, v["testSource"], v["payloadSource"], v["failureSource"])
        groups[name] = ("allocation", ids, (view["stride"], factor))
    return groups


def immutable_paths(data):
    graph = data["records"]
    static = {}
    groups = {}
    sites = {}
    for k, pc, dst, p, root, ty, formal, table in data.get("immutableArguments", ()):
        if k not in sites:
            sites[k] = dict(graph[k]["calls"])
        require((k, pc, p) not in static and sites[k].get(pc) == dst and dst in graph and
                all(type(a) is int and 0 <= a < 2**32 for a in (pc, p, dst)) and
                len(ty) == 6 and ty == formal and ty[1] == "slice" and ty[3:] == (True, False, True)
                and len(table) == 6 and all(type(n) is int and 0 <= n < 2**64 for n in table),
                "unbound immutable slice")
        ptr, elem, size, cap, stride, width = table
        require(ptr < 2**32 and root == -(2**32)-1-ptr and ty[2] == elem and 0 < size <= cap and
                stride > 0 and stride * cap <= width, "wrong immutable storage")
        static[k, pc, p] = (root, ty, table)
        # Identical numerical facts share a proof, never a permission.
        groups[f"Storage{size}In{cap}By{stride}Bytes{width}"] = ("table", (size, cap, stride), width)

    copies = {}
    for use in data.get("allocationUses", ()):
        if "duplicate" not in use:
            continue
        k, dst = use["caller"], use["target"]
        dup = use["duplicate"]
        layout = data["requestedSlices"][use["layout"]]
        scale = data["byteRequests"][layout["target"]]["caller"]["scale"]
        require(k not in copies and use["kind"] == "try" and
                not {"forward", "fill"}.intersection(use) and graph[k]["calls"] == [[use["at"], dst]]
                and use["count"] == dup["count"] and use["receiver"] == dup["receiver"]
                and dup["formal"][1:] == ["slice", layout["element"], True, False, True]
                and dup["fromLen"][0] != dup["toLen"][0]
                and dup["source"] == dup["read"] == dup["fromLen"][1]
                and use["payload"] == dup["write"] == dup["returned"] == dup["toLen"][1],
                "wrong slice duplication")
        copies[k] = (tuple(dup["formal"]), layout["stride"])
        ids = dup["source"], dup["read"], use["payload"], dup["write"], dup["returned"]
        name = f"Duplicate{k}At{dup['copyAt']}From{use['at']}To{dst}"
        groups[name] = ("duplicate", ids, (layout["stride"], scale))
    borrowed = dict(data.get("duplicateBorrows", {}))
    supported, pending = [], []
    if copies:
        for k, rec in graph.items():
            for pc, dst in rec["calls"]:
                if dst not in copies:
                    continue
                arg = static.get((k, pc, 1))
                if arg and (arg[1], arg[2][4]) == copies[dst]:
                    supported.append((k, pc, dst))
                elif k in borrowed and pc == borrowed[k]["at"]:
                    b = borrowed.pop(k)
                    root, length, incoming, view = b["root"], b["length"], b["input"], b["view"]
                    required = b["requires"]
                    require(type(root) is int and root >= 0 and length == root + 1 and dst == b["target"]
                            and incoming[1] == "many" and incoming[2] == view[2] and incoming[4:] == (False, True)
                            and view == copies[dst][0] and not arg and required.get(root) == "read"
                            and set(required.values()) == {"read"} and
                            {i for _, mode, i in b["events"] if mode == "read" and i >= 0} == required.keys()
                            and all(mode == "read" or (mode == "initialize" and i < 0)
                                    for _, mode, i in b["events"]), "invalid copy source borrow")
                    groups[f"Borrow{k}At{pc}To{dst}Span"] = ("count", root + 1, length)
                    groups[f"Borrow{k}At{pc}To{dst}Read"] = [(2*root, MODES["read"], MODES["read"])]
                else:
                    pending.append((k, pc, dst))
    require(not borrowed and sorted(supported) == data.get("duplicateSources", []) and
            sorted(pending) == data.get("otherDuplicateCalls", []), "wrong duplication caller coverage")
    return static, groups


def predecessor_paths(data, bodies):
    count = sites = 0
    active = summaries = writers = None
    for k, body in data["records"].items():
        if "control" not in body:
            continue
        require("open" in body and "prefix" in body, "projection outside open caller")
        cert, scope = body["control"], body["prefix"]
        graph = dict(cert["successors"])
        require(len(graph) == len(cert["successors"]) == body["instructions"] and
                all(type(pc) is int and pc >= 0 and set(edges) <= graph.keys()
                    for pc, edges in graph.items()), "incomplete control edges")
        selected, extra = set(cert["selected"]), set(cert["additional"])
        require(sorted(selected) == cert["selected"] and extra and sorted(extra) == cert["additional"],
                "duplicate or missing control evidence")
        calls = {pc: dst for pc, dst in body["calls"] if pc in selected}
        require(calls == dict(scope["calls"]) and len(calls) == len(scope["calls"]) and
                extra <= calls.keys() and all(pc in selected for pc, *_ in scope["local"] + scope["bounds"]),
                "unbound projected instruction")
        access_control.audit(cert["start"], graph, selected, calls)
        require(bodies and k in bodies, "missing original projected caller")
        if active is None:
            active = {i: r["requires"] for i, r in data["records"].items() if "open" not in r}
            summaries = {i: (bodies[i].params, bodies[i].post) for i in active if bodies[i].post is not None}
            writers = {i: bodies[i].writer for i in active if bodies[i].writer}
        access_control.recheck(k, bodies, body, active, summaries, writers)
        count += 1
        sites += len(extra)
    totals = data["counts"]["all"]
    require((count, sites) == (totals.get("projectedBodies", 0), totals.get("projectedSites", 0)),
            "wrong projected site count")
    return {"PredecessorClosure": ("predecessors", None, None)} if count else {}


def check_population(data, bodies, entries):
    """Recompute admission from the captured graph, never from a receipt flag."""
    from .access_graph import prefixes, scope_counts, solve
    from .access_body import STORE, WRITE
    from .access_evidence import prefix_record
    from .air_check import encoded

    graph = data["records"]
    require(graph.keys() == bodies.keys(), "changed AIR body population")
    active, stopped = solve(bodies)
    partial = prefixes(bodies, active)
    projections = access_control.extend(bodies, active, partial)
    bound = {k for k, b in bodies.items() if b.source_bound}
    require(encoded(data["conditionalBodies"]) == encoded(sorted(active)), "changed admitted bodies")
    for k, b in bodies.items():
        row = graph[k]
        require(row["sourceBound"] is b.source_bound and row["record"] == b.record and
                row["name"] == b.name and row["source"] == b.source and row["sourceSha256"] == b.sha,
                "changed source binding")
        require(type(row["instructions"]) is int and row["instructions"] == b.instructions and
                encoded(row["calls"]) == encoded([[e.pc, e.target] for e in b.calls]),
                "changed AIR instruction or call inventory")
        require(("prefix" in row) == (k in partial) and ("control" in row) == (k in projections),
                "changed checked prefix population")
        if k in partial:
            proof = b
            if k in projections:
                proof, control = projections[k]
                require(encoded(control) == encoded(row["control"]), "changed control footprint")
            require(encoded(prefix_record(bodies, active, proof, partial[k])) == encoded(row["prefix"]),
                    "incorrect projected evidence" if k in projections else "changed checked prefix")
        if k in active:
            require("open" not in row and encoded(row["requires"]) == encoded(active[k]),
                    "changed admission or requirements")
            expected_transfers = [[e.pc, pos, e.actual[pos].root, mode]
                                  for e in b.calls if e.pc not in b.scalar_sites
                                  for pos, mode in sorted(active[e.target].items())]
            require(encoded(row.get("transfers")) == encoded(expected_transfers),
                    "changed call permission transfers")
        else:
            require("requires" not in row and encoded(row["open"]) == encoded(stopped[k]),
                    "changed open effect")
    require(encoded(data["counts"]) == encoded(scope_counts(bodies, bound, entries, active, partial, projections)),
            "changed AIR coverage counts")
    if entries is None:
        # Unit-level callers without a host policy must not supply roots.
        require(not data["entries"], "missing independent export bindings")
        return projections
    roots = {}
    for name, (k, grant) in entries.items():
        if k not in active:
            roots[name] = dict(id=k, status="open body")
            continue
        need = active[k]
        missing = {p: m for p, m in need.items()
                   if p in bodies[k].minima or (bodies[k].enclosing and p == bodies[k].enclosing["position"])
                   or (bodies[k].context and p == bodies[k].context["position"])
                   or grant.get(p) != (WRITE if m == STORE else m)}
        verdict = "missing foreign premise" if missing else "conditional typed accesses"
        roots[name] = dict(id=k, status=verdict, missing=missing, supplied=grant, requires=need)
    require(encoded(roots) == encoded(data["entries"]), "changed export bindings")
    return projections


def bindings(data, bodies=None, entries=None, *, project_scope=None):
    """Independently reconstruct each renaming from the checked graph."""
    projected = {}
    if bodies is not None:
        projected = check_population(data, bodies, entries)
        immutable = []
        for k, caller in bodies.items():
            if not caller.immutable:
                continue
            calls = {edge.pc: edge.target for edge in caller.calls}
            for (pc, p), (origin, table) in caller.immutable.items():
                target = calls[pc]
                if target in bodies:
                    immutable.append((k, pc, target, p, origin.root, origin.ty, bodies[target].params[p], table))
        require(sorted(immutable) == data.get("immutableArguments", []), "unmatched immutable inventory")
        for use in data.get("allocationUses", ()):
            if "duplicate" in use:
                observed = bodies[use["caller"]].allocations.get(use["at"], {})
                require(observed.get("duplicate") == use["duplicate"], "unbound copy site")
    static, storage = immutable_paths(data)
    graph = data["records"]
    result, spans = {}, {}
    direct_uses = direct_copies = 0
    fresh_count = output_count = 0
    targets = set()

    def cover(want, have):
        require(type(want) is int and type(have) is int and 0 < want <= have < 2**64,
                "unproved required extent")
        # The one-past end of the last required element is the required
        # span end. Share only identical numerical inequalities.
        spans[f"Minimum{want}Within{have}"] = ("array", want-1, have)

    for k in sorted(graph):
        body = graph[k]
        if "open" in body:
            if "prefix" not in body:
                continue
            body = body["prefix"]
            origin = "Prefix"
        else:
            origin = "Transfer"
        if "directStores" in body:
            calls = dict(body["calls"])
            stored = {(pc, root) for pc, mode, root in body["local"] if mode in ("initialize", "preserving-store")}
            seen = set()
            for pc, source, root, ty in body["directStores"]:
                require((pc, root) in stored and pc not in seen and source in calls and
                        body["instantiations"].get(source) == "record", "unbound direct result store")
                direct_copies += 1
                seen.add(pc)
                callee = graph[calls[source]]
                require(callee.get("directReturns") and type(ty) is int and ty >= 0, "missing store source")
                result_type = callee["directReturns"][0]["type"]
                spans[f"Copy{result_type}Into{ty}"] = ("copy", result_type, ty)
        minima = body.get("minimumElements", {})
        guards = {(pc, p): (slot, size, test) for pc, p, slot, size, test in body.get("minimumGuards", ())}
        require(len(guards) == len(body.get("minimumGuards", ())), "duplicate minimum guard")
        reads = {tuple(event) for event in body.get("local", ())} if minima else set()
        for pc, p, size in body.get("minimumAccesses", ()):
            require((pc, "read", p) in reads and p in body["requires"],
                    "unbound minimum access")
            cover(size, minima.get(p))
        fresh = body.get("freshSlots", {})
        outputs = dict(body.get("outputSlots", {}))
        local = {pc: (mode, root) for pc, mode, root in body["local"]}
        written = set()
        for i, (pc, mode, root) in enumerate(body["local"]):
            if mode == "initialize-call":
                require(i > 0 and root in fresh and root not in written and
                        body["local"][i-1] == (fresh[root][1], "declare", root),
                        "wrong private output order")
                written.add(root)
        for root, (slot, decl, ty) in fresh.items():
            require(root == -slot-1 and local.get(decl) == ("declare", root)
                    and type(ty) is int and ty >= 0, "missing fresh declaration")
            fresh_count += 1
        require(sum(m == "declare" for _, m, _ in body["local"]) == len(fresh) and
                sum(m == "initialize-call" for _, m, _ in body["local"]) == len(outputs),
                "incomplete private initialization")
        transfers = {(pc, p): (root, mode) for pc, p, root, mode in body["transfers"]}
        require(len(transfers) == len(body["transfers"]), "duplicate permission")
        substitutions = {(pc, p): word for pc, p, word in body["countSubstitutions"]}
        require(len(substitutions) == len(body["countSubstitutions"]), "duplicate count substitution")
        for pc, target in body["calls"]:
            trace = graph[k].get("scalarInvocations", {}).get(pc)
            if trace is not None:
                expected = None if trace["resultKind"] == "void" else "specialized"
                require(trace["target"] == target and body["instantiations"].get(pc) == expected,
                        "unmatched scalar instantiation")
                continue
            require(body.get("instantiations", {}).get(pc) != "specialized" and "open" not in graph[target],
                    "missing scalar invocation")
            use = body["instantiations"].get(pc) == "record"
            require(use == (graph[target].get("result") == "record"), "missing direct result binding")
            direct_uses += int(use)
            rows = []
            for p, need in sorted(graph[target]["requires"].items()):
                root, m = transfers.pop((pc, p))
                require(m == need, "wrong callee permission")
                if p in graph[target].get("minimumElements", {}):
                    want = graph[target]["minimumElements"][p]
                    if root in body["extents"]:
                        guard = guards.pop((pc, p), None)
                        require(guard and guard[0] == root+1 == body["extents"][root] and
                                type(guard[2]) is int and guard[2] >= 0, "missing minimum guard")
                        spans[f"Guard{k}At{pc}Arg{p}"] = ("floor", want, guard[1])
                    else:
                        cover(want, minima.get(root))
                if p in graph[target]["extents"]:
                    require(graph[target]["extents"][p] == p + 1 and body["extents"].get(root) == root + 1,
                            "missing extent relation")
                    spans[f"Count{k}At{pc}Arg{p}"] = ("count", root + 1, substitutions.pop((pc, p)))
                if root < -(2**32) or (k, pc, p) in static:
                    require((k, pc, p) in static and static[k, pc, p][0] == root and
                            need == "read" and pc not in outputs, "invalid immutable transfer")
                    have, key = "read", -2*root-1
                elif root < 0:
                    if need != "read":
                        writer = graph[target].get("wholeStore")
                        require(need == "preserving-store" and writer and pc in outputs and root in fresh,
                                "missing private output")
                        arg, slot_root, ty, store = outputs.pop(pc)
                        slot, decl, supplied = fresh[root]
                        require((arg, slot_root, ty) == (p, root, supplied) and
                                writer[0] == p and writer[2] == store and
                                local.get(pc) == ("initialize-call", root) and
                                graph[target]["local"] == [(store, need, p)] and
                                graph[target]["requires"] == {p: need} and not graph[target]["calls"],
                                "wrong output binding")
                        targets.add(target)
                        output_count += 1
                        label = f"Output{k}At{pc}To{target}Store{store}"
                        spans[label] = ("output", (slot, -slot_root-1), (supplied, writer[1]))
                    have = need
                    key = -2*root - 1
                else:
                    have = body["requires"][root]
                    key = 2*root
                rows.append((key, MODES[have], MODES[need]))
            if rows:
                name = f"{origin}{k}At{pc}To{target}"
                require(name not in result, "duplicate call proof")
                result[name] = rows
        require(not outputs, "unmatched private output")
        require(not transfers and not substitutions and not guards, "unmatched permission or count")
    counts = data["counts"]["all"]
    require(len(result) == counts["withPermissionTransfer"] + counts["prefixTransfers"], "transfer count mismatch")
    require(fresh_count == data.get("freshDeclarations", 0) and output_count == data.get("outputCalls", 0)
            and targets == {k for k, rec in graph.items() if "wholeStore" in rec}, "private output count mismatch")
    result.update(spans)
    result.update(scalar_paths(graph, counts))
    result.update(predecessor_paths(data, bodies))
    result.update(loan_paths(data))
    result.update(choice_paths(data))
    result.update(access_relay.bindings(data, bodies))
    result.update(access_text.bindings(data, bodies))
    result.update(access_total.bindings(data, bodies))
    result.update(access_callback.bindings(data, bodies))
    result.update(access_parent.bindings(data, bodies, projected))
    result.update(access_route.bindings(data, bodies))
    result.update(access_argument.bindings(data, bodies, projected))
    result.update(access_context.bindings(data, bodies, projected))
    result.update(access_issuer.bindings(data, bodies))
    result.update(access_growth.bindings(data, bodies))
    if project_scope or "projectInventory" in data or "evmcMethods" in data:
        from . import access_project
        access_project.audit(data, bodies, project_scope)
    result.update(access_search.bindings(data, bodies))
    for name, spec in access_frame.bindings(data, bodies).items():
        require(result.setdefault(name, spec) == spec, "conflicting record theorem")
    require(direct_copies == data.get("directCopies", 0), "missing direct result store")
    require(direct_uses == data.get("directUses", 0), "wrong direct use count")
    direct_results = fills = 0
    ceiling_count = reduced_count = 0
    for k in sorted(graph):
        rec = graph[k]
        if "open" in rec:
            rec = rec.get("prefix", {})
        if "construction" in rec:
            obj = rec["construction"]
            require(rec.get("result") == "aggregate", "missing aggregate result summary")
            result[f"Initialize{k}At{obj['load']}"] = ("leaves", obj["leaves"], [v[3] for v in obj["stores"]])
            for pc, start, size, _ in obj["stores"]:
                # Identical offsets and extents share a universal theorem.
                label = f"Field{start}Size{size}In{obj['bytes']}"
                result[label] = ("field", (start, size), obj["bytes"])
        initialized = sum(op == "initialize-element" for _, op, _ in rec.get("local", ()))
        require(initialized == int("arrayFill" in rec), "array fill missing or spurious")
        if "arrayFill" in rec:
            f = rec["arrayFill"]
            fills += 1
            arr, counter = -f["array"]-1, -f["counter"]-1
            obj = rec.get("construction")
            require(obj and rec.get("result") == "aggregate" and not rec["calls"] and not rec["requires"] and
                    arr != counter and rec["freshSlots"] == {arr: (f["array"], f["declaration"], f["arrayPointer"])} and
                    FILL_WIDTH.get(f["elementType"]) == f["stride"] and
                    rec.get("guardCeilings") == {f["element"]: (f["index"], f["bound"]-1,
                                                               f["comparison"], True, f["bound"])} and
                    obj["leaves"] == [(0,)] and len(obj["stores"]) == 1 and
                    obj["stores"][0] == [f["finish"], f["offset"], f["bytes"], (0,)],
                    "unbound array fill")
            require(rec["local"] == [(f["declaration"], "declare", arr), (f["zero"], "initialize", counter),
                                     (f["index"], "read", counter), (f["store"], "initialize-element", arr),
                                     (f["advance"], "initialize", counter), (f["load"], "read", arr),
                                     (f["finish"], "initialize-result", -obj["slot"]-1),
                                     (obj["load"], "read-result", -obj["slot"]-1)] and
                    rec["bounds"] == [(f["element"], "bounded", f["bound"]-1, f["length"])],
                    "array fill event mismatch")
            label = f"Fill{k}Loop{f['loop']}Write{f['store']}Read{f['load']}"
            result[label] = ("fill", (f["bound"], f["length"], f["stride"]), f["bytes"])
        if rec.get("result") == "record":
            direct_results += 1
            returns = rec.get("directReturns", [])
            require(returns, "missing direct result")
        else:
            require("directReturns" not in rec and "normalExits" not in rec, "unmatched direct result")
            returns = data.get("forwardedResults", {}).get(k, {}).get("constructors", [])
        if returns:
            require(returns and len({r["at"] for r in returns}) == len(returns) and
                    len({(r["type"], r["arity"]) for r in returns}) == 1,
                    "missing or inconsistent direct returns")
            exits = sorted((r["at"], r["constructor"]) for r in returns)
            if rec.get("result") == "record":
                require(tuple(exits) == rec.get("normalExits"), "incomplete normal return coverage")
            for r in returns:
                positions = [pos for pos, v in r["operands"] if type(v) is int and v not in {-1, -2}]
                require(len(positions) == len(r["operands"]), "undefined aggregate operand")
                sizes = []
                for pos, pointer, child, count in r["emptyViews"]:
                    require(all(type(i) is int and 0 <= i < 2**64 for i in (pointer, child, count)),
                            "invalid empty view")
                    positions.append(pos)
                    sizes.append(count)
                name = f"Direct{k}At{r['at']}From{r['constructor']}Type{r['type']}"
                require(all(type(r[a]) is int and r[a] >= 0 for a in ("at", "constructor", "type")),
                        "invalid direct return identity")
                result[name] = ("direct", (r["arity"], sorted(positions)), sizes)
        tables = dict(rec.get("staticTables", {}))
        guards = dict(rec.get("guardCeilings", {}))
        ceiling_count += len(guards)
        reductions = dict(rec.get("reducedIndices", {}))
        reduced_count += len(reductions)
        require(guards.keys().isdisjoint(reductions), "ambiguous upper guard")

        def upper_claim(pc, word, test, strict, end, high):
            require(all(type(v) is int and v >= 0 for v in (word, test)) and
                    type(strict) is bool and type(end) is int and 0 <= end < 2**64,
                    "wrong comparison operands")
            result[f"Upper{k}At{pc}Word{word}Test{test}"] = ("upper", (strict, end), high)

        for pc, kind, pos, length in rec.get("bounds", ()):
            if pc in reductions:
                word, how, source, divisor, high, test, strict, end = reductions.pop(pc)
                require(how in ("quotient", "remainder") and kind == "bounded" and
                        ((how == "remainder" and test is strict is end is None and high == 2**64-1) or
                         (how == "quotient" and type(test) is int and test >= 0)) and
                        all(type(z) is int and z >= 0 for z in (word, source)), "wrong reduced index")
                if how == "quotient":
                    upper_claim(pc, source, test, strict, end, high)
                result[f"Reduce{k}At{pc}Word{word}From{source}"] = (how, (divisor, high), pos)
            if pc in guards:
                word, ceiling, test, strict, end = guards.pop(pc)
                upper_claim(pc, word, test, strict, end, ceiling)
                require(kind == "bounded" and ceiling == pos and all(type(z) is int and z >= 0
                        for z in (word, test)), "wrong upper guard")
            if pc in tables:
                backing, _, size, capacity, stride, width = tables.pop(pc)
                require(kind in {"array", "bounded"} and size == length, "wrong table length")
                result[f"Table{k}At{pc}Of{backing}"] = ("table", (size, capacity, stride), width)
            require(kind in ("array", "guard", "bounded"), "unrecognised bound")
            name = f"Element{k}At{pc}"
            require(name not in result, "duplicate element proof")
            result[name] = (kind, pos, length) if kind != "guard" else (kind, 0, 0)
        require(not tables and not guards and not reductions, "unmatched table, reduction or upper guard")
    require(fills == data.get("arrayFills", 0), "missing array fill")
    require(direct_results == data.get("directResults", 0), "missing direct result")
    require(reduced_count == data.get("reducedIndices", 0), "missing index reduction")
    require(ceiling_count == data.get("guardCeilings", 0), "missing upper guard")
    require(sum(name.startswith("Table") for name in result) == data.get("staticTables", 0),
            "missing static table binding")
    for entry in data["entries"].values():
        if entry["status"] == "conditional typed accesses" and entry["requires"]:
            result[f'Foreign{entry["id"]}'] = [
                (2*p, MODES[entry["supplied"][p]], MODES[need]) for p, need in sorted(entry["requires"].items())]
    if "byteRequests" in data:
        result["RequestRule"] = ("request", None, None)
        for k, chain in sorted(data["byteRequests"].items()):
            caller = chain["caller"]
            mul, dst = caller["multiply"], caller["bytes"]
            transfer = caller["sendAt"]
            raw = chain["dispatch"]["callbackAt"]
            require("open" not in graph[mul] and
                    graph[k]["calls"] == [[caller["multiplyAt"], mul], [transfer, dst]] and
                    graph[dst]["calls"] == [[raw, None]], "wrong byte request binding")
            result[f"Request{k}Mul{mul}At{transfer}To{dst}At{raw}"] = ("request", caller["scale"], None)
        for k, view in sorted(data.get("requestedSlices", {}).items()):
            dst, site = view["target"], view["callAt"]
            factor = data["byteRequests"][dst]["caller"]["scale"]
            require(graph[k]["calls"] == [[site, dst]], "wrong typed request binding")
            result[f"Layout{k}At{site}To{dst}"] = ("layout", factor, view["stride"])
    result.update(allocation_paths(data))
    result.update(storage)
    # Keep the entire admitted record tied to AIR, including callers
    # without any string, allocation or return-specific obligation.
    if bodies is not None:
        access_text.audit_dependencies(graph, bodies, data["conditionalBodies"])
    return result


def request_statement(scale):
    """Reconstruct the required trace, including overflow and a null response."""
    def op(tag, *args):
        return [tag, list(args)]

    def app(*args):
        return op("app", *args)

    def eq(a, b):
        return op("eq", a, b)

    def both(a, b):
        return op("both", a, b)

    def choose(p, a, b):
        return op("if", p, a, b)

    def decision(count):
        ok = eq(app("reply", count), "true")
        return choose(eq(count, 0), 0, choose(ok, 1, 2))

    stride = "scale" if scale is None else scale
    total = app("Nat.mul", stride, "count")
    modulus = app("Nat.succ", 2**64-1)
    low = app("HMod.hMod", total, modulus)
    fits = app("LT.lt", total, modulus)
    sent = choose(fits, low, 0)
    path = choose(fits, decision(low), 2)
    filled = choose(eq(path, 1), app("Nat.sub", sent, 0), 0)
    exact = both(eq(sent, total), eq(path, decision(total)))
    end = app("Nat.mul", stride, app("Nat.succ", "i"))
    covers = op("all", app(app("i", "Nat")),
                op("implies", app("LT.lt", "i", "count"), app("LE.le", end, sent)))
    invalidated = eq(filled, choose(eq(decision(total), 1), total, 0))
    overflow = both(eq(sent, 0), both(eq(path, 2), eq(filled, 0)))
    args = app(app("count", "Nat"), app("reply", op("implies", "Nat", "Bool")))
    contract = op("all", args, choose(fits, both(exact, both(invalidated, covers)), overflow))
    return op("all", app(app("scale", "Nat")), contract) if scale is None else contract


def statement(rows):
    def app(*args):
        return ["app", list(args)]

    def mk(op, *args):
        return [op, list(args)]

    if isinstance(rows, tuple):
        kind, pos, length = rows
        if kind == "relay":
            natmap = mk("implies", "Nat", "Nat")
            pred = mk("implies", "Nat", "Prop")
            args = app(app("ty", natmap), app("field", mk("implies", "Nat", natmap)),
                       app("active", pred), app("valid", mk("implies", "Nat", mk("implies", "Nat", pred))),
                       app("n", "Nat"))
            item, slot = app(app("i", "Nat")), app(app("j", "Nat"))
            nxt = app("Nat.succ", "i")

            def each(term):
                return mk("all", slot, mk("implies", app("active", "j"), term))

            def same(a, b):
                return mk("eq", app("field", a, "j"), app("field", b, "j"))

            def ready(i):
                return app("valid", app("ty", i), "j", app("field", i, "j"))

            step = mk("both", mk("eq", app("ty", nxt), app("ty", "i")), each(same(nxt, "i")))
            links = mk("all", item, mk("implies", app("LT.lt", "i", "n"), step))
            kept = mk("both", mk("eq", app("ty", "i"), app("ty", 0)), each(mk("both", same("i", 0), ready("i"))))
            goal = mk("all", item, mk("implies", app("LE.le", "i", "n"), kept))
            return mk("all", args, mk("implies", each(ready(0)), mk("implies", links, goal)))
        if kind == "search":
            args = app(app("table", mk("implies", "Nat", "Nat")), app("key", "Nat"))
            hit = mk("eq", app("table", "p"), "key")
            compare = mk("if", hit, "p", app("Nat.succ", "p"))
            step = mk("lambda", app("p", ["hole"]), mk("if", app("LT.lt", "p", pos), compare, "p"))
            at = app("List.foldl", step, 0, app("List.range", "i"))
            valid = mk("eq", app("table", at), "key")
            room = mk("both", app("LT.lt", at, length), app("LE.le", app("Nat.succ", at), 2**64-1))
            read = mk("implies", app("LT.lt", at, pos), mk("both", room, mk("implies", mk("eq", "i", pos), valid)))
            miss = mk("implies", mk("eq", app("table", "j"), "key"), "False")
            skipped = mk("all", app(app("j", "Nat")), mk("implies", app("LT.lt", "j", at), miss))
            within = app("LT.lt", at, pos)
            reply = mk("if", within, app("Option.some", app("table", at)), "Option.none")
            bit = mk("if", mk("eq", app("Option.isSome", reply), "true"), 1, 0)
            flag = mk("eq", bit, mk("if", within, 1, 0))
            params = app(app("nameOf", mk("implies", "Nat", "Nat")), app("fallback", "Nat"),
                         app("valid", mk("implies", "Nat", "Prop")))
            chosen = app("Option.getD", app("Option.map", "nameOf", reply), "fallback")
            item = app("valid", app("nameOf", app("table", "j")))
            items = mk("all", app(app("j", "Nat")), mk("implies", app("LT.lt", "j", pos), item))
            text = mk("all", params, mk("implies", app("valid", "fallback"), mk("implies", items, app("valid", chosen))))
            callers = mk("implies", mk("eq", "i", pos), mk("both", flag, text))
            state = mk("both", app("LE.le", at, "i"), mk("both", skipped, mk("both", read, callers)))
            invariant = mk("all", app(app("i", "Nat")), mk("implies", app("LE.le", "i", pos), state))
            return mk("both", app("LE.le", pos, length), mk("all", args, invariant))
        if kind == "structArgument":
            def fields(xs):
                out = "List.nil"
                for value in reversed(xs):
                    out = app("List.cons", value, out)
                return out

            required = fields([app("Prod.mk", app("Prod.mk", i, ty), arity) for i, ty, arity in pos[1]])
            actual = fields([app("Prod.mk", app("Prod.mk", i, ty), fields(ids)) for i, ty, *ids in length[1]])
            present = mk("lambda", app("v"), app("Nat.blt", "v", 2**32-1))
            values = app("Prod.snd", "f")
            defined = mk("eq", app("List.all", values, present), "true")
            width = mk("if", defined, app("List.length", values), 0)
            decode = mk("lambda", app("f"), app("Prod.mk", app("Prod.fst", "f"), width))
            return mk("both", mk("eq", length[0], pos[0]), mk("eq", app("List.map", decode, actual), required))
        if kind == "typedContext":
            relation = mk("implies", "Nat", mk("implies", "Nat", "Prop"))
            args = app(app("address", "Nat"), app("token", "Nat"), app("grant", mk("implies", "Nat", relation)))
            opaque, precise = mk("eq", pos[1], length[1]), mk("eq", pos[0], length[0])
            pair = app("Prod.mk", "address", "token")
            decoded = mk("if", opaque, pair, app("Prod.mk", 0, 0))
            pre = app("grant", pos[0], "address", "token")
            post = app("grant", length[0], app("Prod.fst", decoded), app("Prod.snd", decoded))
            transfer = mk("implies", pre, mk("both", mk("eq", decoded, pair), post))
            return mk("both", opaque, mk("both", precise, mk("all", args, transfer)))
        if kind == "appendOne":
            args = app(app("len", "Nat"), app("cap", "Nat"), app("cells", mk("implies", "Nat", "Nat")),
                       app("input", "Nat"), app("valid", mk("implies", "Nat", "Prop")))
            grown = app("HAdd.hAdd", "len", pos)
            slot = app("HSub.hSub", grown, 1)
            index = app(app("i", "Nat"))
            old = app("cells", "i")
            prior = mk("all", index, mk("implies", app("LT.lt", "i", "len"), app("valid", old)))
            val = mk("if", mk("eq", "i", slot), "input", old)
            written = mk("all", index, mk("implies", app("LT.lt", "i", grown), app("valid", val)))
            fits = mk("both", mk("eq", slot, "len"), app("LT.lt", slot, grown))
            bounds = mk("both", app("LE.le", grown, "cap"), app("LE.le", grown, length))
            post = mk("both", bounds, mk("both", fits, written))
            return mk("all", args, mk("implies", app("LT.lt", "len", "cap"),
                      mk("implies", app("LE.le", "cap", length),
                      mk("implies", prior, mk("implies", app("valid", "input"), post)))))
        if kind == "capacityRequest":
            total = app("Nat.add", "len", pos)
            modulus = app("Nat.succ", length)
            fits = app("LT.lt", total, modulus)
            call = mk("if", fits, 1, 0)
            sent = mk("if", fits, app("HMod.hMod", total, modulus), 0)
            ok = mk("both", mk("eq", call, 1), mk("both", mk("eq", sent, total), app("LE.le", total, length)))
            err = mk("both", mk("eq", call, 0), mk("eq", sent, 0))
            return mk("all", app(app("len", "Nat")), mk("if", fits, ok, err))
        if kind == "growthRead":
            mapping = mk("implies", "Nat", "Nat")
            args = app(app("used", "Nat"), app("len", "Nat"), app("cap", "Nat"), app("afterCap", "Nat"),
                       app("before", mapping), app("after", mapping), app("item", "Nat"),
                       app("valid", mk("implies", "Nat", "Prop")))
            full = mk("eq", "used", "len")
            index = app(app("i", "Nat"))
            old = app("LT.lt", "i", "len")
            before, after = app("before", "i"), app("after", "i")
            initialized = mk("all", index, mk("implies", old, app("valid", before)))
            total = app("HAdd.hAdd", "len", pos)
            modulus = app("Nat.succ", length)
            fits = app("LT.lt", total, modulus)
            low = app("HMod.hMod", total, modulus)
            frame = mk("all", index, mk("implies", old, mk("eq", after, before)))
            grants = mk("implies", full, mk("both", fits, mk("both", app("LE.le", low, "afterCap"),
                        mk("both", frame, app("valid", "item")))))
            cap = mk("if", full, "afterCap", "cap")
            size = mk("if", full, total, "len")
            last = app("HSub.hSub", total, 1)
            write = mk("if", mk("eq", "i", last), "item", after)
            at = mk("if", full, write, before)
            ready = mk("all", index, mk("implies", app("LT.lt", "i", size), app("valid", at)))
            bound = mk("both", app("LT.lt", "used", size),
                       mk("both", app("LE.le", size, cap), app("LE.le", size, length)))
            post = mk("both", bound, ready)
            pre = mk("implies", app("LE.le", "len", "cap"), mk("implies", app("LE.le", "cap", length),
                     mk("implies", initialized, mk("implies", grants, post))))
            return mk("all", args, mk("implies", app("LE.le", "used", "len"), pre))
        if kind == "growthCleanup":
            args = app(app("reserve", "Bool"), app("create", "Bool"), app("init", "Bool"),
                       app("token", mk("implies", "Nat", "Nat")))
            room, made, ready = (mk("eq", arg, "true") for arg in ("reserve", "create", "init"))
            issued = mk("if", room, mk("if", made, 1, 0), 0)
            destroyed = mk("if", room, mk("if", made, mk("if", ready, 0, 1), 0), 0)
            appended = mk("if", room, mk("if", made, mk("if", ready, 1, 0), 0), 0)
            accounted = mk("eq", app("HAdd.hAdd", destroyed, appended), issued)
            token = app("token", length)
            freed = mk("implies", mk("eq", destroyed, 1), mk("eq", app("token", pos[0]), token))
            sent = mk("implies", mk("eq", appended, 1), mk("eq", app("token", pos[1]), token))
            selected = mk("eq", appended, mk("if", mk("both", room, mk("both", made, ready)), 1, 0))
            return mk("all", args, mk("both", accounted, mk("both", freed, mk("both", sent, selected))))
        if kind == "growthJoin":
            args = app(app("used", "Nat"), app("len", "Nat"), app("capacityAfter", "Nat"))
            full = mk("eq", "used", "len")
            grown = app("HAdd.hAdd", "len", pos)
            demand = mk("implies", full, app("LE.le", grown, "capacityAfter"))
            size = mk("if", full, grown, "len")
            read = app("LT.lt", "used", size)
            advance = app("LE.le", app("Nat.succ", "used"), size)
            post = mk("both", read, mk("both", advance, app("LE.le", size, "capacityAfter")))
            return mk("all", args, mk("implies", app("LE.le", "used", "len"),
                      mk("implies", app("LE.le", "len", "capacityAfter"),
                      mk("implies", app("LE.le", "capacityAfter", length),
                      mk("implies", demand, mk("both", post, app("LE.le", size, length)))))))
        if kind == "nestedProjection":
            relation = mk("implies", "Nat", mk("implies", "Nat", "Prop"))
            args = app(app("token", "Nat"), app("base", "Nat"), app("limit", "Nat"), app("need", relation))
            parent = app("HAdd.hAdd", "base", pos[3])
            addr = app("HAdd.hAdd", parent, length[3])
            recovered = app("HSub.hSub", addr, length[3])
            fits = app("LE.le", app("HAdd.hAdd", "base", pos[4]), "limit")
            within = app("LE.le", app("HAdd.hAdd", parent, length[4]), "limit")
            bound = app("LE.le", app("HAdd.hAdd", addr, length[5]), "limit")
            transfer = mk("implies", app("need", "token", parent), app("need", "token", recovered))
            effect = mk("both", within, mk("both", bound, mk("both", mk("eq", recovered, parent), transfer)))
            return mk("both", mk("eq", pos[1], length[0]), mk("both", mk("eq", pos[5], length[4]),
                      mk("all", args, mk("implies", fits, effect))))
        if kind == "forwardProjection":
            relation = mk("implies", "Nat", mk("implies", "Nat", "Prop"))
            args = app(app("status", "Nat"), app("token", "Nat"), app("addr", "Nat"), app("valid", relation))
            ok = mk("eq", "status", pos)
            result = mk("if", ok, pos, length)
            address = mk("if", ok, "addr", 0)
            token = mk("if", ok, "token", 0)
            needs = mk("implies", ok, app("valid", "token", "addr"))
            kept = mk("both", ok, mk("both", mk("eq", address, "addr"),
                      mk("both", mk("eq", token, "token"), app("valid", token, address))))
            failed = mk("both", mk("eq", result, length), mk("both", mk("eq", address, 0), mk("eq", token, 0)))
            return mk("all", args, mk("implies", needs, mk("if", mk("eq", result, pos), kept, failed)))
        if kind == "selectSlot":
            nxt = app("HAdd.hAdd", "used", pos)
            covered = app("Or", app("LT.lt", "j", "used"), mk("eq", "j", "used"))
            issued = app("LT.lt", "j", nxt)
            split = mk("all", app(app("j", "Nat")), mk("both", mk("implies", issued, covered),
                       mk("implies", covered, issued)))
            bounds = mk("both", app("LE.le", nxt, "size"), mk("both", app("LE.le", nxt, length), split))
            args = app(app("used", "Nat"), app("size", "Nat"))
            return mk("all", args, mk("implies", app("LT.lt", "used", "size"),
                      mk("implies", app("LE.le", "size", length), bounds)))
        if kind == "guardedParent":
            flag, link = pos
            unary = mk("implies", "Nat", "Nat")
            binary = mk("implies", "Nat", unary)
            relation = mk("implies", "Nat", mk("implies", "Nat", "Prop"))
            args = app(app("slot", "Nat"), app("load", unary), app("test", relation), app("address", binary),
                       app("token", binary), app("base", "Nat"), app("limit", "Nat"), app("need", relation))
            receiver = app("load", "slot")
            selected = app("test", receiver, flag[3])
            addr = app("address", receiver, link[3])
            token = app("token", receiver, link[3])
            source = mk("eq", addr, app("HAdd.hAdd", "base", length[3]))
            fits = app("LE.le", app("HAdd.hAdd", "base", length[4]), "limit")
            inv = mk("implies", selected, mk("both", source, mk("both", fits, app("need", token, "base"))))
            result = app("HSub.hSub", addr, length[3])
            inside = app("LE.le", app("HAdd.hAdd", addr, length[5]), "limit")
            span = app("LE.le", app("HAdd.hAdd", "start", "width"), length[4])
            finish = app("HAdd.hAdd", app("HAdd.hAdd", result, "start"), "width")
            subrange = mk("all", app(app("start", "Nat"), app("width", "Nat")),
                          mk("implies", span, app("LE.le", finish, "limit")))
            recovered = mk("both", mk("eq", result, "base"), mk("both", app("need", token, result), subrange))
            step = mk("all", args, mk("implies", inv, mk("implies", selected, mk("both", inside, recovered))))
            guard = app("LE.le", app("HAdd.hAdd", flag[3], flag[5]), flag[4])
            field = app("LE.le", app("HAdd.hAdd", link[3], link[5]), flag[4])
            return mk("both", guard, mk("both", field, step))
        if kind == "embedding":
            def descriptor(fields):
                term = fields[7]
                for f in reversed(fields[:7]):
                    term = app("Prod.mk", f, term)
                return term
            relation = mk("implies", "Nat", mk("implies", "Nat", "Prop"))
            args = app(app("token", "Nat"), app("base", "Nat"), app("limit", "Nat"), app("need", relation))
            addr = app("HAdd.hAdd", "base", pos[3])
            recovered = app("HSub.hSub", addr, length[3])
            fits = app("LE.le", app("HAdd.hAdd", "base", pos[4]), "limit")
            bound = app("LE.le", app("HAdd.hAdd", addr, pos[5]), "limit")
            same = mk("implies", app("need", "token", "base"), app("need", "token", recovered))
            effect = mk("both", bound, mk("both", mk("eq", recovered, "base"), same))
            return mk("both", mk("eq", descriptor(pos), descriptor(length)),
                      mk("all", args, mk("implies", fits, effect)))
        if kind == "installed":
            slot, writes = pos
            fn = mk("implies", "Nat", "Nat")
            args = app(app("initial", fn), app("other", fn), app("later", fn))
            at = app("initial", slot)
            for pc, key, target in writes:
                value = app("other", pc) if target is None else target
                at = mk("if", mk("eq", key, slot), value, at)
            read = app("later", slot)
            kept = mk("implies", mk("eq", read, at), mk("eq", read, length))
            return mk("all", args, mk("both", mk("eq", at, length), kept))
        if kind == "receiver":
            expected, actual, ty, code = pos
            args = app(app("receiver", "Nat"), app("mem", mk("implies", "Nat", "Nat")), app("trace", app("List", "Nat")))

            def execution(status, value):
                state = app("Prod.mk", "mem", "trace")
                return app("Prod.mk", status, app("Prod.mk", 2*status, app("Prod.mk", value, state)))

            stuck = execution(0, 0)
            fits = mk("both", app("LE.le", 4, code), app("LT.lt", code, 2**32+4))
            ok = execution(1, app("Nat.sub", code, 4))
            returns = mk("if", mk("both", mk("eq", ty, 7), fits), ok, stuck)
            run = app(mk("lambda", app(["hole"]), returns), "receiver")
            branch = mk("if", mk("eq", expected, actual), run, stuck)
            return mk("all", args, mk("eq", branch, execution(1, length)))
        if kind == "immediate":
            ty, code, aux = pos
            args = app(app("mem", mk("implies", "Nat", "Nat")), app("trace", app("List", "Nat")))

            def outcome(status, value):
                state = app("Prod.mk", "mem", "trace")
                return app("Prod.mk", status, app("Prod.mk", status, app("Prod.mk", value, state)))

            boolean = mk("both", mk("eq", code, 3), app("LT.lt", aux, 2))
            fits = mk("both", app("LE.le", 4, code), app("LT.lt", code, 2**64+4))
            word = mk("both", mk("eq", ty, 15), mk("both", mk("eq", aux, 0), fits))
            value = mk("if", mk("eq", ty, 33), aux, app("Nat.sub", code, 4))
            ok, stuck = outcome(1, value), outcome(0, 0)
            run = mk("if", mk("eq", ty, 33), mk("if", boolean, ok, stuck), mk("if", word, ok, stuck))
            return mk("all", args, mk("eq", run, outcome(1, length)))
        if kind == "spill":
            slots = mk("implies", "Nat", "Nat")
            pred = mk("implies", "Nat", "Prop")
            args = app(app("slots", slots), app("safe", pred), app("value", "Nat"))
            read = mk("if", mk("eq", length, pos), "value", app("slots", length))
            good = mk("implies", app("safe", "value"), app("safe", read))
            return mk("all", args, mk("both", mk("eq", read, "value"), good))
        if kind == "scanZero":
            end, size = pos
            series = mk("implies", "Nat", "Nat")
            args = app(app("byte", series), app("cursor", series))
            item = app(app("i", "Nat"))
            at = app("cursor", "i")
            zero = mk("eq", app("byte", at), 0)
            advance = mk("if", zero, at, app("Nat.succ", at))
            step = mk("all", item, mk("eq", app("cursor", app("Nat.succ", "i")), advance))
            reached = mk("implies", mk("eq", "i", end), zero)
            safe = mk("all", item, mk("implies", app("LE.le", "i", end), mk("both", app("LT.lt", at, size), reached)))
            run = mk("implies", mk("eq", app("cursor", 0), 0), mk("implies", step, safe))
            scan = mk("all", args, mk("implies", mk("eq", app("byte", end), length), run))
            return mk("both", mk("eq", length, 0), mk("both", app("LT.lt", end, size), scan))
        if kind == "firstError":
            arrow = mk("implies", "Nat", "Nat")
            args = app(app("state", arrow), app("code", arrow))
            index = app(app("i", "Nat"))
            later = app("state", app("Nat.succ", "i"))

            def update(j):
                old = app("state", j)
                return mk("if", mk("eq", old, 0), app("Nat.succ", app("code", j)), old)

            step = mk("all", index, mk("eq", later, update("i")))
            held = mk("both", app("LT.lt", 0, later), mk("eq", later, update(0)))
            return mk("all", args, mk("implies", step, mk("all", index, held)))
        if kind == "fieldPair":
            lo, end, other, high = pos
            fits = mk("both", app("LT.lt", lo, end),
                      mk("both", app("LT.lt", other, high), app("LE.le", high, length)))
            left = mk("both", app("LE.le", lo, "i"), app("LT.lt", "i", end))
            right = mk("both", app("LE.le", other, "i"), app("LT.lt", "i", high))
            apart = mk("all", app(app("i", "Nat")), mk("implies", left, mk("implies", right, "False")))
            return mk("both", fits, apart)
        if kind == "resultFrame":
            arrow = mk("implies", "Nat", "Nat")
            relation = mk("implies", "Nat", mk("implies", "Nat", "Prop"))
            args = app(app("valid", relation), app("before", arrow), app("after", arrow), app("value", "Nat"))
            old, saved = app("before", "i"), app("after", "i")
            same = mk("eq", "i", pos)
            write = mk("if", same, "value", saved)

            def each(prop):
                return mk("all", app(app("i", "Nat")), mk("implies", app("LT.lt", "i", length), prop))

            start = each(app("valid", "i", old))
            kept = each(mk("eq", saved, old))
            failure = mk("both", app("valid", "i", saved), mk("eq", saved, old))
            update = mk("both", app("valid", "i", write), mk("eq", write, mk("if", same, "value", old)))
            success = mk("implies", app("valid", pos, "value"), update)
            effect = each(mk("both", failure, success))
            rule = mk("all", args, mk("implies", start, mk("implies", kept, effect)))
            return mk("both", app("LT.lt", pos, length), rule)
        if kind == "predecessors":
            def imply(a, b):
                return mk("implies", a, b)

            pred = imply("Nat", "Prop")
            rel = imply("Nat", pred)
            args = app(app("edge", rel), app("member", pred), app("holds", pred),
                       app("walk", imply("Nat", "Nat")), app("n", "Nat"))
            back = mk("all", app(app("a", "Nat"), app("b", "Nat")),
                      imply(app("edge", "a", "b"), imply(app("member", "b"), app("member", "a"))))
            check = mk("all", app(app("a", "Nat")), imply(app("member", "a"), app("holds", "a")))
            index = app(app("i", "Nat"))
            here = app("walk", "i")
            step = app("edge", here, app("walk", app("Nat.succ", "i")))
            follows = mk("all", index, imply(app("LT.lt", "i", "n"), step))
            end = app("member", app("walk", "n"))
            holds = mk("all", index, imply(app("LE.le", "i", "n"), app("holds", here)))
            return mk("all", args, imply(back, imply(check, imply(follows, imply(end, holds)))))
        if kind == "duplicate":
            source, read, payload, write, returned = pos
            stride, scale = length
            def add(x, y):
                return app("HAdd.hAdd", x, y)

            def post(address, size):
                inside = mk("both", app("LE.le", "out", address), app("LT.lt", address, add("out", size)))
                origin = add("input", app("HSub.hSub", address, "out"))
                return mk("if", inside, app("mem", origin), app("mem", address))

            params = app(app("mem", mk("implies", "Nat", "Nat")), app("input", "Nat"),
                         app("out", "Nat"), app("sourceLen", "Nat"), app("requestLen", "Nat"),
                         app("payloadLen", "Nat"))
            size = app("Nat.mul", "payloadLen", stride)
            source_end = add("input", app("Nat.mul", "sourceLen", stride))
            end = add("out", app("Nat.mul", "requestLen", scale))
            separate = app("Or", app("LE.le", source_end, "out"), app("LE.le", end, "input"))
            to, src = add("out", "i"), add("input", "i")
            same = mk("eq", post(to, size), app("mem", src))
            stable = mk("eq", post(src, size), app("mem", src))
            i = app(app("i", "Nat"))
            bounds = mk("both", app("LT.lt", src, source_end), app("LT.lt", to, end))
            effect = mk("both", bounds, mk("both", same, stable))
            inside = mk("all", i, mk("implies", app("LT.lt", "i", size), effect))
            other = app("Or", app("LT.lt", "i", "out"), app("LE.le", end, "i"))
            frame = mk("all", i, mk("implies", other, mk("eq", post("i", size), app("mem", "i"))))
            failure = mk("all", i, mk("eq", post("i", 0), app("mem", "i")))
            postcondition = mk("both", failure, mk("implies", separate, mk("both", inside, frame)))
            requested = mk("eq", "requestLen", "sourceLen")
            delivered = mk("eq", "payloadLen", "requestLen")
            outcome = mk("all", params, mk("implies", requested, mk("implies", delivered, postcondition)))
            identity = mk("both", mk("eq", source, read), mk("both", mk("eq", payload, write),
                          mk("both", mk("eq", payload, returned), mk("eq", stride, scale))))
            return mk("both", identity, outcome)
        if kind == "allocation":
            if pos is None:
                site = test = pay = error = "site"
                stride = scale = "width"
            else:
                site, test, pay, error = pos
                stride, scale = length
            args = app(app("ok", mk("implies", "Nat", "Bool")), app("count", "Nat"))
            end = app("Nat.mul", stride, app("Nat.succ", "i"))
            cap = app("Nat.mul", scale, "count")
            fits = mk("all", app(app("i", "Nat")), mk("implies", app("LT.lt", "i", "count"),
                                                        app("LE.le", end, cap)))

            def tag(pc, bit):
                return mk("eq", app("ok", pc), bit)

            success = mk("both", tag(pay, "true"), mk("both", tag(site, "true"), fits))
            failure = mk("both", tag(error, "false"), tag(site, "false"))
            arms = mk("both", mk("implies", tag(test, "true"), success),
                      mk("implies", tag(test, "false"), failure))
            goal = mk("both", mk("eq", stride, scale), mk("all", args, arms))
            return goal if pos is not None else mk("all", app(app("site", "Nat"), app("width", "Nat")), goal)
        if kind == "fill":
            limit, count, stride = pos
            i, j = app(app("i", "Nat")), app(app("j", "Nat"))
            nxt = app("Nat.succ", "i")
            before = app("LT.lt", "j", "i")
            live = app("ready", "i", "j")
            keep = mk("all", j, mk("implies", before, mk("implies", live, app("ready", nxt, "j"))))
            step = mk("all", i, mk("implies", app("LT.lt", "i", limit), mk("both", app("ready", nxt, "i"), keep)))
            inv = mk("all", i, mk("implies", app("LE.le", "i", count), mk("all", j, mk("implies", before, live))))
            rel = mk("implies", "Nat", mk("implies", "Nat", "Prop"))
            induction = mk("all", app(app("ready", rel)), mk("implies", step, inv))
            size = mk("eq", app("Nat.mul", count, stride), length)
            return mk("both", mk("eq", limit, count), mk("both", size, induction))
        if kind == "output":
            slot, actual = pos
            current = app("ready", "i")
            selected = mk("eq", "i", actual)
            changed = mk("if", selected, "true", current)
            same = mk("eq", slot, actual)
            effect = mk("eq", mk("if", same, "true", app("ready", slot)), "true")
            frame = mk("all", app(app("i", "Nat")), mk("implies", app("Not", selected), mk("eq", changed, current)))
            args = app(app("ready", mk("implies", "Nat", "Bool")))
            update = mk("all", args, mk("both", effect, frame))
            return mk("both", same, mk("both", mk("eq", *length), update))
        if kind == "upper":
            strict, end = pos
            premise = app("LT.lt" if strict else "LE.le", "i", end)
            return mk("all", app(app("i", "Nat")), mk("implies", premise, app("LE.le", "i", length)))
        if kind in {"quotient", "remainder"}:
            divisor, high = pos
            op = "Nat.mod" if kind == "remainder" else "Nat.div"
            bound = app("LE.le", app(op, "i", divisor), length)
            goal = mk("all", app(app("i", "Nat")), mk("implies", app("LE.le", "i", high), bound))
            return mk("both", app("LT.lt", 0, divisor), goal)
        if kind == "table":
            size, capacity, stride = pos
            fits = app("LE.le", app("Nat.mul", capacity, stride), length)
            end = app("Nat.mul", app("Nat.succ", "i"), stride)
            reads = mk("all", app(app("i", "Nat")),
                       mk("implies", app("LT.lt", "i", size), app("LE.le", end, length)))
            return mk("both", app("LE.le", size, capacity), mk("both", fits, reads))
        if kind == "loan":
            if pos is not None:
                enter, leave, token = pos
                args = "List.nil"
                for arg in reversed(length):
                    args = app("List.cons", arg, args)
                same = mk("lambda", app("actual"), app("Nat.beq", "actual", token))
                paired = mk("eq", app("List.all", args, same), "true")
                return mk("both", "LoanBalance", mk("both", mk("eq", enter, leave), paired))

            def arrow(*xs):
                term = xs[-1]
                for x in reversed(xs[:-1]):
                    term = mk("implies", x, term)
                return term

            series = arrow("Nat", "Nat")
            args = app(app("initial", "Nat"), app("pending", series), app("spent", series),
                       app("useAt", series), app("n", "Nat"))
            idx, nxt = app(app("i", "Nat")), app("Nat.succ", "i")
            left, used = app("pending", "i"), app("spent", "i")
            debit = mk("eq", left, app("HAdd.hAdd", app("pending", nxt), app("useAt", "i")))
            credit = mk("eq", app("spent", nxt), app("HAdd.hAdd", used, app("useAt", "i")))
            steps = mk("all", idx, arrow(app("LT.lt", "i", "n"), mk("both", debit, credit)))
            space = app("LT.lt", "initial", 2**64-1)
            fits = app("LE.le", app("Nat.succ", "initial"), 2**64-1)
            restored = mk("eq", app("HSub.hSub", app("Nat.succ", "initial"), used), "initial")
            done = arrow(mk("eq", left, 0), mk("both", mk("eq", used, 1), restored))
            goal = mk("both", mk("eq", app("HAdd.hAdd", left, used), 1), mk("both", fits, done))
            summary = mk("all", idx, arrow(app("LE.le", "i", "n"), goal))
            return mk("all", args, arrow(space, mk("eq", app("pending", 0), 1),
                                         mk("eq", app("spent", 0), 0), steps, summary))
        if kind == "scalar":
            checked = "true"
            for op, x, y, z, left, right in pos:
                for index, value in ((left, x), (right, y)):
                    if index:
                        checked = app("Bool.and", checked, app("Nat.beq", pos[index-1][3], value))
                if op == "mask":
                    fact = app("Nat.beq", app("Nat.land", x, y), z)
                elif op == "minus":
                    fact = app("Bool.and", app("Nat.ble", y, x), app("Nat.beq", app("Nat.sub", x, y), z))
                else:
                    if op == "choose":
                        fact = app("Nat.beq", x, 1)
                    elif op == "invert":
                        fact = app("Bool.not", app("Nat.beq", x, 1))
                    else:
                        fact = app({"less": "Nat.blt", "atMost": "Nat.ble", "equal": "Nat.beq"}[op], x, y)
                    if z == 0:
                        fact = app("Bool.not", fact)
                checked = app("Bool.and", checked, fact)
            return mk("eq", checked, "true")
        if kind == "floor":
            def end(n):
                return app("Nat.add", "base", app("Nat.mul", n, "width"))
            args = app(*(app(a, "Nat") for a in ("base", "width", "limit", "count")))
            fits = mk("implies", app("LE.le", end("count"), "limit"), app("LE.le", end(pos), "limit"))
            return mk("all", args, mk("implies", app("LE.le", length, "count"), fits))
        if kind == "arm":
            positive, taken = pos
            test = "present" if positive else app("Bool.not", "present")
            premise = mk("eq", test, "true" if taken else "false")
            conclusion = mk("eq", "present", "true" if length else "false")
            return mk("all", app(app("present", "Bool")), mk("implies", premise, conclusion))
        if kind == "choice":
            terms = "List.nil"
            for n in reversed(length):
                terms = app("List.cons", n, terms)
            args = app(app("value", mk("implies", "Nat", "Nat")), app("ready", mk("implies", "Nat", "Prop")))
            item = app(app("i", "Nat"))
            valid = app("ready", app("value", "i"))
            incoming = mk("all", item, mk("implies", app("Membership.mem", terms, "i"), valid))
            selected = mk("all", item, mk("implies", app("LT.lt", "i", pos), valid))
            return mk("all", args, mk("implies", incoming, selected))
        if kind == "copy":
            pred = mk("implies", "Nat", "Prop")
            transfer = mk("implies", app("valid", pos), app("valid", length))
            return mk("both", mk("eq", pos, length), mk("all", app(app("valid", pred)), transfer))
        if kind in {"leaves", "direct"}:
            def seq(items):
                out = "List.nil"
                for item in reversed(items):
                    out = app("List.cons", item, out)
                return out

            if kind == "direct":
                count, slots = pos
                fields = mk("eq", app("List.range", count), seq(slots))
                views = mk("eq", app("List.replicate", len(length), 0), seq(length))
                return mk("both", fields, views)

            def paths(items):
                return seq([seq((0, *p)) for p in items])

            prefix = app("List.isPrefixOf", "written", "leaf")
            covered = app("List.any", paths(length), mk("lambda", app("written"), prefix))
            initialized = app("List.all", paths(pos), mk("lambda", app("leaf"), covered))
            return mk("eq", initialized, "true")
        if kind == "field":
            offset, width = pos
            whole = app("HAdd.hAdd", "base", length)
            end = app("HAdd.hAdd", app("HAdd.hAdd", "base", offset), width)
            return mk("all", app(app("base", "Nat"), app("limit", "Nat")),
                      mk("implies", app("LE.le", whole, "limit"), app("LE.le", end, "limit")))
        if kind == "request":
            return request_statement(pos)
        if kind == "layout":
            return mk("both", mk("eq", pos, length), request_statement(length))
        params = ["base", "width", "limit"]
        if kind == "count":
            def span(slot):
                end = app("Nat.add", "base", app("Nat.mul", app("word", slot), "width"))
                return app("LE.le", end, "limit")
            args = app(app("word", mk("implies", "Nat", "Nat")), *(app(a, "Nat") for a in params))
            return mk("all", args, mk("implies", span(pos), span(length)))
        dynamic = kind == "guard"
        if dynamic:
            pos, length = "pos", "len"
            params.extend([pos, length])
        if kind == "bounded":
            pos = "pos"
            params.append(pos)

        def fits(n):
            return app("LE.le", app("Nat.add", "base", app("Nat.mul", n, "width")), "limit")
        body = mk("implies", fits(length), fits(app("Nat.succ", pos)))
        if dynamic:
            body = mk("implies", app("LT.lt", pos, length), body)
        if kind == "bounded":
            body = mk("implies", app("LE.le", pos, rows[1]), body)
        return mk("all", app(*(app(a, "Nat") for a in params)), body)

    def cap(mode, slot):
        r, w = app("allowed", slot, 0), app("allowed", slot, 1)
        return {"read": r, "store": w, "update": mk("both", r, w),
                "write": mk("both", w, app("allowed", slot, 2))}[mode]

    conclusion = None
    for i, (key, _, need) in enumerate(rows):
        want = cap(need, key)
        conclusion = want if not i else mk("both", conclusion, want)
        for earlier, _, other in rows[:i]:
            if need != "read" or other != "read":
                conclusion = mk("both", conclusion, mk("eq", app("Nat.beq", earlier, key), "false"))
    for key, have, _ in reversed(rows):
        conclusion = mk("implies", cap(have, key), conclusion)
    args = app(app("allowed", mk("implies", "Nat", mk("implies", "Nat", "Prop"))))
    return mk("all", args, conclusion)


def instantiate(groups):
    # Generate only numeric bindings and the four mode tags. All definitions
    # and proofs, including the variable-arity conjunction, live in Zag.
    if not groups:
        return "program()"
    expr = []
    rule = loan = allocation = None
    for i, (label, rows) in enumerate(groups.items(), start=len(CLAIMS)):
        if isinstance(rows, tuple):
            kind, x, n = rows
            if kind == "relay":
                expr.append(f'forwardFields("{label}",{i})')
                continue
            if kind == "search":
                require(all(type(v) is int and 0 <= v < 2**64 for v in (x, n)), "invalid search extent")
                expr.append(f'searchAt("{label}",{i},{x},{n})')
                continue
            if kind == "structArgument":
                require(access_argument.index(x[0]) and access_argument.index(n[0]) and x[1] and n[1] and
                        all(len(v) == 3 and v[2] in (1, 3) and all(map(access_argument.index, v)) for v in x[1]) and
                        all(len(v) >= 2 and all(map(access_callback.index, v)) for v in n[1]),
                        "invalid struct argument proof")
                decls = ",".join(".{" + ",".join(map(str, row)) + "}" for row in x[1])
                observed = ",".join("&.{" + ",".join(map(str, row)) + "}" for row in n[1])
                expr.append(f'structArgument("{label}",{i},{x[0]},&.{{{decls}}},{n[0]},&.{{{observed}}})')
                continue
            if kind == "typedContext":
                require(len(x) == len(n) == 2 and all(access_callback.index(v) for v in (*x, *n)),
                        "bad context types")
                expr.append(f'typedContext("{label}",{i},{x[0]},{x[1]},{n[0]},{n[1]})')
                continue
            if kind == "growthCleanup":
                require(len(x) == 2 and all(access_callback.index(v) for v in (*x, n)), "bad growth operand")
                expr.append(f'growthCleanup("{label}",{i},{x[0]},{x[1]},{n})')
                continue
            if kind in ("forwardProjection", "selectSlot", "appendOne", "capacityRequest", "growthJoin", "growthRead"):
                require(all(access_text.word(v) for v in (x, n)), "invalid projection parameter")
                expr.append(f'{kind}("{label}",{i},{x},{n})')
                continue
            if kind in ("embedding", "guardedParent", "nestedProjection"):
                def descriptor(fields):
                    require(len(fields) == 8 and all(access_text.word(v) for v in fields), "bad field descriptor")
                    return ".{" + ",".join(map(str, fields)) + "}"
                if kind == "nestedProjection":
                    expr.append(f'nestedProjection("{label}",{i},{descriptor(x)},{descriptor(n)})')
                elif kind == "guardedParent":
                    flag, link = map(descriptor, x)
                    expr.append(f'guardedParent("{label}",{i},{flag},{link},{descriptor(n)})')
                else:
                    expr.append(f'recoverObject("{label}",{i},{descriptor(x)},{descriptor(n)})')
                continue
            if kind == "installed":
                slot, writes = x
                require(writes and all(access_callback.index(v) for v in (slot, n)), "invalid callback slot")
                args = []
                for pc, key, target in writes:
                    require(access_callback.index(pc) and access_callback.index(key)
                            and (target is None or access_callback.index(target)), "invalid callback write")
                    value = "null" if target is None else str(target)
                    args.append(f".{{.pc={pc},.slot={key},.target={value}}}")
                steps = "&.{" + ",".join(args) + "}"
                expr.append(f'installedMethod("{label}",{i},{slot},{steps},{n})')
                continue
            if kind == "receiver":
                require(len(x) == 4 and all(type(v) is int and 0 <= v < 2**64 for v in (*x, n)),
                        "invalid receiver step")
                args = ",".join(map(str, (*x, n)))
                expr.append(f'receiverReturn("{label}",{i},{args})')
                continue
            if kind == "immediate":
                require(len(x) == 3 and all(type(v) is int and 0 <= v < 2**64 for v in (x[0], x[2], n))
                        and type(x[1]) is int and 0 <= x[1] < 2**128, "invalid immediate return")
                expr.append(f'immediateReturn("{label}",{i},{x[0]},{x[1]},{x[2]},{n})')
                continue
            if kind == "spill":
                require(all(type(z) is int and 0 <= z < 2**32 for z in (x, n)), "invalid spill")
                expr.append(f'spillAt("{label}",{i},{x},{n})')
                continue
            if kind == "scanZero":
                require(len(x) == 2 and all(type(z) is int and 0 <= z < 2**64 for z in (*x, n)),
                        "invalid zero scan")
                expr.append(f'scanZero("{label}",{i},{x[0]},{x[1]},{n})')
                continue
            if kind == "firstError":
                require(label == "FirstRecordedError" and x is None and n is None, "wrong error rule")
                expr.append(f'firstError("{label}",{i})')
                continue
            if kind in ("resultFrame", "fieldPair"):
                values = (x, n) if kind == "resultFrame" else (*x, n)
                require(len(values) == (2 if kind == "resultFrame" else 5) and
                        all(type(v) is int and 0 <= v < 2**64 for v in values), "invalid frame argument")
                terms = ",".join(map(str, values))
                expr.append(f'{kind}("{label}",{i},{terms})')
                continue
            if kind == "predecessors":
                require(x is None and n is None and label == "PredecessorClosure", "wrong predecessor rule")
                expr.append(f'predecessorRule("{label}",{i})')
                continue
            if kind == "duplicate":
                require(len(x) == 5 and len(n) == 2 and min(n) > 0 and
                        all(type(q) is int and 0 <= q < 2**64 for q in (*x, *n)), "invalid duplication")
                bindings = ",".join(str(v) for v in (*x, *n))
                expr.append(f'duplicateAt("{label}",{i},{bindings})')
                continue
            if kind == "allocation":
                if x is None:
                    require(allocation is None and n is None, "duplicate allocation rule")
                    allocation = i
                    expr.append(f'allocationRule("{label}",{i})')
                else:
                    require(allocation is not None and len(x) == 4 and len(n) == 2 and
                            all(type(v) is int and 0 <= v < 2**64 for v in (*x, *n)) and min(n) > 0,
                            "invalid allocation use")
                    bindings = ",".join(str(v) for v in (*x, *n))
                    expr.append(f'allocationAt("{label}",{i},{allocation},{bindings})')
                continue
            if kind == "fill":
                require(len(x) == 3 and all(type(v) is int and 0 < v < 2**64 for v in (*x, n)),
                        "invalid array fill")
                expr.append(f'fullArray("{label}",{i},{x[0]},{x[1]},{x[2]},{n})')
                continue
            if kind == "output":
                require(len(x) == len(n) == 2 and all(type(v) is int and 0 <= v < 2**64 for v in (*x, *n)),
                        "invalid private output")
                expr.append(f'wholeOutput("{label}",{i},{x[0]},{x[1]},{n[0]},{n[1]})')
                continue
            if kind == "upper":
                require(len(x) == 2 and type(x[0]) is bool and
                        all(type(z) is int and 0 <= z < 2**64 for z in (x[1], n)), "invalid upper guard")
                mode = "true" if x[0] else "false"
                expr.append(f'upperAt("{label}",{i},{mode},{x[1]},{n})')
                continue
            if kind in {"quotient", "remainder"}:
                require(len(x) == 2 and all(type(z) is int and 0 <= z < 2**64 for z in (*x, n)),
                        "invalid reduced index")
                mode = "true" if kind == "remainder" else "false"
                expr.append(f'reducedAt("{label}",{i},{mode},{x[0]},{x[1]},{n})')
                continue
            if kind == "table":
                require(len(x) == 3 and all(type(z) is int and 0 < z < 2**64 for z in (*x, n)),
                        "invalid static table")
                expr.append(f'tableAt("{label}",{i},{x[0]},{x[1]},{x[2]},{n})')
                continue
            if kind == "loan":
                if x is None:
                    require(label == "LoanBalance" and loan is None, "duplicate loan rule")
                    loan = i
                    expr.append(f'loanBalance("{label}",{i})')
                else:
                    require(loan is not None and len(x) == 3 and n and
                            all(type(z) is int and 0 <= z < 2**64 for z in (*x, *n)), "invalid loan binding")
                    expr.append(f'loanAt("{label}",{i},{loan},{x[0]},{x[1]},{x[2]},&.{{' + ",".join(map(str, n)) + "})")
                continue
            if kind == "scalar":
                steps = []
                require(0 < len(x) <= 48, "invalid scalar path length")
                for offset, (op, a, b, z, left, right) in enumerate(x):
                    require(all(type(v) is int and 0 <= v <= offset for v in (left, right)),
                            "invalid scalar dependency")
                    if op in {"invert", "choose"}:
                        require(left > 0 and right == 0 and a <= 1 and b == 0 and
                                x[left-1][0] in {"less", "atMost", "equal", "invert"}, "missing Boolean source")
                    require(op in {"less", "atMost", "equal", "mask", "minus", "invert", "choose"} and
                            all(type(v) is int and 0 <= v < 2**64 for v in (a, b, z)) and
                            (op in {"mask", "minus"} or z <= 1), "invalid scalar calculation")
                    steps.append(f".{{.op=.{op},.x={a},.y={b},.result={z},.left={left},.right={right}}}")
                expr.append(f'scalarPath("{label}",{i},&.{{' + ",".join(steps) + "})")
                continue
            if kind == "floor":
                require(all(type(z) is int and 0 < z < 2**64 for z in (x, n)), "invalid count guard")
                expr.append(f'guardMinimum("{label}",{i},{x},{n})')
                continue
            if kind == "arm":
                require(len(x) == 2 and all(type(z) is bool for z in (*x, n)), "invalid tag claim")
                args = ",".join("true" if z else "false" for z in (*x, n))
                expr.append(f'tagArm("{label}",{i},{args})')
                continue
            if kind == "choice":
                require(type(x) is int and 0 < x <= 64 and 0 < len(n) <= 64 and
                        all(type(z) is int and 0 <= z < 64 for z in n), "invalid choice claim")
                positions = "&.{" + ",".join(map(str, n)) + "}"
                expr.append(f'selectValue("{label}",{i},{x},{positions})')
                continue
            if kind == "copy":
                require(all(type(z) is int and 0 <= z < 2**64 for z in (x, n)), "invalid copy type")
                expr.append(f'copyResult("{label}",{i},{x},{n})')
                continue
            if kind == "direct":
                arity, positions = x
                require(type(arity) is int and 0 < arity <= 64 and len(positions) <= 64 and len(n) <= 64 and
                        all(type(z) is int and 0 <= z < 2**64 for z in (*positions, *n)), "invalid direct fields")
                slots = "&.{" + ",".join(map(str, positions)) + "}"
                views = "&.{" + ",".join(map(str, n)) + "}"
                expr.append(f'directResult("{label}",{i},{arity},{slots},{views})')
                continue
            if kind == "leaves":
                def encode_paths(items):
                    require(0 < len(items) <= 64 and all(len(p) <= 5 and all(
                        type(k) is int and 0 <= k < 64 for k in p) for p in items), "invalid field paths")
                    return "&.{" + ",".join("&.{" + ",".join(map(str, p)) + "}" for p in items) + "}"
                expr.append(f'initialize("{label}",{i},{encode_paths(x)},{encode_paths(n)})')
                continue
            if kind == "field":
                start, size = x
                require(all(type(z) is int and 0 <= z < 2**64 for z in (start, size, n)),
                        "invalid result layout")
                expr.append(f'fieldEnd("{label}",{i},{start},{size},{n})')
                continue
            if kind == "layout":
                require(rule is not None and all(type(z) is int and 0 < z < 2**64 for z in (x, n)),
                        "invalid slice layout")
                expr.append(f'layoutAt("{label}",{i},{rule},{x},{n})')
                continue
            if kind == "request":
                if x is None:
                    require(rule is None, "duplicate request rule")
                    rule = i
                    expr.append(f'requestRule("{label}",{i})')
                else:
                    require(rule is not None and type(x) is int and 0 <= x < 2**64, "invalid request width")
                    expr.append(f'requestAt("{label}",{i},{rule},{x})')
                continue
            require(kind in {"array", "guard", "bounded", "count"} and
                    all(type(v) is int and 0 <= v < 2**64 for v in (x, n)), "invalid element proof")
            if kind == "count":
                expr.append(f'countSubstitution("{label}",{i},{x},{n})')
            else:
                expr.append(f'element("{label}",{i},.{kind},{x},{n})')
            continue
        args = ",".join(f".{{.key={k},.have=.{h},.need=.{n}}}" for k, h, n in rows)
        expr.append(f'concrete("{label}",{i},&.{{{args}}})')
    # Keep tuple concatenations shallow and the serialization independent
    # of the number of call sites.
    while len(expr) > 1:
        expr = ["(" + " ++ ".join(expr[i:i+2]) + ")" for i in range(0, len(expr), 2)]
    return 'program()[0..program().len-1] ++ "," ++ theoryTree(' + expr[0] + ')[1..]'



def script(plan, groups=None):
    groups = groups or {}
    n = len(CLAIMS)
    require(isinstance(plan, list) and len(plan) == 2 * (n + len(groups)), "incomplete call closure theory")
    # JSON distinguishes a literal 0 from false.
    require(json.dumps(plan[:n]) == json.dumps(expected()), "changed call closure proposition")
    for i, declaration in enumerate(plan[n:2*n]):
        require(isinstance(declaration, list) and len(declaration) == 4 and
                declaration[:3] == ["theorem", f"Zag.checked{i}", CLAIMS[i]], "wrong call closure claim")
    for i, (key, args) in enumerate(groups.items(), start=n):
        prop, thm = plan[2*i:2*i+2]
        fixed = ["define", key, ["app", []], "Prop", statement(args)]
        require(json.dumps(fixed) == json.dumps(prop), "changed concrete permission statement")
        require(isinstance(thm, list) and len(thm) == 4 and
                thm[:3] == ["theorem", f"Zag.checked{i}", key], "changed concrete permission theorem")
    return "import Init\n" + "\n".join(map(Lower("program").declaration, plan)) + "\n"


def verify(work: Path, timeout: int, groups=None) -> dict:
    groups = groups or {}
    claims = [*CLAIMS, *groups]
    require(math.isfinite(timeout) and timeout > 0, "expected a positive timeout")
    with tempfile.TemporaryDirectory(dir=work, prefix="call-closure-") as tmp:
        folder = Path(tmp)

        def run(argv):
            p = subprocess.run(argv, cwd=folder, text=True, capture_output=True, timeout=timeout)
            require(p.returncode == 0, f"call closure {argv[0]} failed\n" + (p.stderr + p.stdout)[:2800])
            return p.stdout.strip()

        zig = (LIB.parent / ".zigversion").read_text().strip()
        lean = (LIB.parent / "lean-toolchain").read_text().strip()
        require(run(["zig", "version"]) == zig, "expected Zig " + zig)
        require(run(["lean", "--version"]).startswith("Lean (version " + lean.split(":v")[1] + ","),
                "expected " + lean)
        (folder / "Derive.zig").write_bytes((LIB / "Derive.zag").read_bytes())
        (folder / "Replay.lean").write_bytes((LIB / "Replay.lean").read_bytes())
        source = (LIB / "CallClosure.zag").read_text().replace('"zag/Derive"', '"Derive.zig"')
        (folder / "claims.zig").write_text(source + """
const plan = blk: { @setEvalBranchQuota(50000000); break :blk """ + instantiate(groups) + """; };
export const zag_plan: [plan.len]u8 linksection("__DATA,__zag") = plan[0..plan.len].*;
""")
        run(["zig", "build-obj", "claims.zig", "-OReleaseFast", "-fllvm", "-fstrip"])
        proof = script(plan_section((folder / "claims.o").read_bytes()), groups)
        (folder / "Proof.lean").write_text(proof)
        run(["lean", "-j2", "-DwarningAsError=true", "-o", "Proof.olean", "Proof.lean"])
        replay = run(["lean", "-j2", "--run", "Replay.lean", *claims])
        require(replay == f"kernel replay accepted {len(claims)}", "incomplete call closure replay")
        return dict(claims=claims, theory=hashlib.sha256(proof.encode()).hexdigest(), replay=replay)
