"""Conditional record updates across one fallible allocation.

No names or source locations select a proof. The ordinary graph remains
unchanged. In particular the call with the allocator dependency can never
supply a postcondition to the solver or authorize access to a pointee.
"""
import zlib

from . import access_capture, access_graph
from .access_body import CALL, READ, UPDATE, analyze, integer, kind, parameter_positions, single
from .access_evidence import postcondition
from .access_request import ANY, Different, Sequence, check, matches
from .access_result import FIELD, layouts
from .air import digest
from .capture import require


BOUNDARY = (
    "Each record update is conditional on its named open allocator path. Both outcomes require a defined "
    "ABI reply, no reentry or interference, and preservation of the private record, saved pointer value, "
    "entry representation and permissions. Allocator state and backing storage may change outside that "
    "footprint. Success requires the matched immutable copy, a fresh disjoint live destination, alignment, "
    "address fit and valid contents through return. Failure grants no storage. The handler may update the "
    "entry while preserving private slots. These are unresolved internal obligations. No field provides "
    "pointee authority and no conditional result enters the closed graph.")


def field(t, pc, parent, *, mutable):
    check(integer(pc) and t[pc])
    n = t[pc]
    check(n[0] in FIELD and n[1] == parent and single(kind(n[2])) and
          n[2][3] == (not mutable) and not n[2][4])
    i = n[3] if n[0] == "struct_field_ptr" else int(n[0][-1])
    check(integer(i))
    return i, n[2][2]


def whole(t, seq, result, slot):
    value = seq.take("load", slot, result)
    end = seq.take("ret", value)
    seq.done()
    return value, end


def local_trace(r, pc, callee, active, bodies):
    """Bind two exits, the saved receiver and the exact success assignment."""
    t, main, result = r["instructions"], r["body"], r["result"]
    params = tuple(map(kind, r["parameters"]))
    loc = parameter_positions(t, main, params)
    check(loc and result[1] == "struct" and not r["varargs"])
    # The final assignment uses the joined value of one exhaustive test.
    check(len(main) >= 4)
    block, store, _, _ = main[-4:]
    check(t[block][0] == "block")
    arm = t[block][1]
    check(len(arm) == 6)
    reload, member, read, send, test, split = arm
    check(send == pc and t[pc] == ["call", callee, [read, -1], -1])
    check(t[test] == ["is_non_err", pc] and t[split][:2] == ["cond_br", test])
    check(matches(t[reload], ["load", ANY, ANY]) and single(kind(t[reload][2])))
    saved = t[reload][1]
    check(matches(t[saved], ["ptr_cast", ANY, ANY]))
    spill = t[saved][1]
    check(integer(spill) and spill in main and t[spill][0] == "alloc")
    # A private copy of one formal supplies both the allocator field and
    # the error receiver. Equality of field ordinals alone is insufficient.
    init_spill = main[main.index(spill)+1]
    formal = t[init_spill][2]
    check(t[init_spill][:2] == ["store", spill] and formal in loc and
          kind(t[reload][2]) == params[loc[formal]] and not t[reload][2][3] and
          t[spill][1][2] == t[reload][2][0] and t[saved][2][2] == t[reload][2][0])
    owner_field, owner_ty = field(t, member, reload, mutable=True)
    check(t[read] == ["load", member, [owner_ty, "struct"]] and
          bodies[callee].params[0] == (owner_ty, "struct"))
    dest = t[store][1]
    check(t[store] == ["store", dest, block] and dest in main)
    slot = t[dest][1]
    check(integer(slot) and slot != spill and slot in main and t[slot][0] == "alloc"
          and t[slot][1][1:] == ["one", result[0], False, False, True])
    ordinal, opt_ty = field(t, dest, slot, mutable=True)
    cells = {}
    check(layouts(r["resultLayout"], 0, (), cells) and cells[()][0] == result[0])
    count = len(r["resultLayout"][2])
    check(ordinal < count and all((i,) in cells for i in range(count)) and cells[ordinal,][0] == opt_ty)
    fields = [cells[i,] for i in range(count)]
    # No field is taken as initialized just because its bytes fit.
    # Require the same explicit null in every return of the constructor.
    check(main.index(slot) + 2 < len(main))
    initial, write = main[main.index(slot)+1:main.index(slot)+3]
    check(t[initial][0] in CALL and t[write] == ["store", slot, initial])
    ctor = t[initial][1]
    check(ctor in active and bodies[ctor].post == "record" and bodies[ctor].direct_returns)
    check(all((v["type"], v["arity"]) == (result[0], count) and
              (ordinal, opt_ty) in v.get("nullFields", ()) for v in bodies[ctor].direct_returns))
    check(sum(bool(n and n[0] == "br" and n[1] == block) for n in t) == 1)
    yes, no = (Sequence(t, arm) for arm in t[split][2:])
    elem = bodies[callee].params[1][2]
    payload = yes.take("unwrap_errunion_payload", pc, [ANY, "slice", elem, False, False, True])
    widened = yes.take("ptr_cast", payload, [ANY, "slice", elem, True, False, True])
    wrapped = yes.take("wrap_optional", widened, [opt_ty, "slice", elem, True, True, True])
    jump = yes.take("br", block, wrapped)
    yes.done()
    success = whole(t, Sequence(t, main[-2:]), result, slot)
    errors = []
    while no.peek("unwrap_errunion_err"):
        errors.append(no.take("unwrap_errunion_err", pc, [ANY, "error_set"]))
    check(errors)
    receiver = formal
    if no.peek("load"):
        receiver = no.take("load", saved, t[reload][2])
    reason = errors[-1]
    if no.peek("error_cast"):
        reason = no.take("error_cast", reason, [ANY, "error_set"])
    record = no.take("call", ANY, [receiver, reason], -1)
    handler = t[record][1]
    check(handler in active and active[handler] == {0: UPDATE} and
          bodies[handler].params == (params[loc[formal]], kind(t[reason][2])))
    failure = whole(t, no, result, slot)
    # Restrict the prefix to the two private slots, the constructor
    # and no-demand calls. In particular the slot must never escape.
    for inst in main[:-4]:
        if inst in loc or inst in (spill, init_spill, saved, slot, initial, write, dest):
            continue
        n = t[inst]
        check(n[0] in CALL and n[1] in active and not active[n[1]] and
              all(x <= -3 or x in loc for x in n[2]))
    check(all(x <= -3 or x in loc for x in t[initial][2]) and not active[ctor])
    check({q for q, n in enumerate(t) if n and n[0] in ("ret", "ret_safe", "ret_load")}
          == {success[1], failure[1]})
    return dict(slot=slot, initial=initial, constructor=ctor, initAt=write, type=result[0],
                size=cells[()][2], fields=fields, field=ordinal, optionalType=opt_ty,
                receiver=loc[formal], saved=(spill, init_spill, saved, reload), allocator=(member, owner_field, read),
                at=pc, target=callee, test=test, branch=split, join=block,
                success=dict(payload=payload, widen=widened, wrap=wrapped, jump=jump, address=dest,
                             store=store, load=success[0], end=success[1]),
                failure=dict(errors=errors, receiver=receiver, reason=reason, call=record,
                             handler=handler, load=failure[0], end=failure[1]))


def conditional(k, pc, dest, hypothesis, bodies, active, summaries):
    """Check all instructions with just one site-specific result premise."""
    body = bodies[k]
    if not body.control or not body.result_layout:
        raise Different("no structured local result")
    check(k not in active and dest not in active)
    raw = zlib.decompress(body.control)
    require(digest(raw) == body.record, "wrong record caller AIR")
    r = access_capture.decode(raw)
    check(access_capture.version(r) >= 9 and not body.scalar_sites)
    if [(e.pc, e.target) for e in body.calls if e.target not in active] != [(pc, dest)]:
        raise Different("additional open call")
    item = local_trace(r, pc, dest, active, bodies)
    ok, fail = item["success"], item["failure"]
    # Only this one edge can read the immutable argument and produce a
    # tagged reply. No result or new capability escapes this analysis.
    checked = analyze(r, body.record, summaries, widen=(ok["widen"], ok["payload"]))
    if checked.barrier:
        raise Different(checked.barrier[1])
    check(not checked.minimum_sites and not checked.fresh and
          not checked.bounds and not checked.static_tables)
    check(checked.direct_stores == [(item["initAt"], item["initial"], -item["slot"]-1, item["type"])])
    check(checked.instantiations.get(pc) == "tagged" and checked.local == {item["receiver"]: READ})
    tests = [("arm", pos, pc, item["test"], "is_non_err", good, "error_union", good, pc)
             for pos, good in [(ok["payload"], True)] + [(q, False) for q in fail["errors"]]]
    entry = [(ok["jump"], ok["wrap"])]
    check(checked.choices == tests + [("join", item["join"], entry, entry)])
    closed = []
    needs = {item["receiver"]: UPDATE}
    for edge in checked.calls:
        if edge.pc == pc:
            check(edge.target == dest and len(edge.actual) == 2 and edge.actual[0] is None)
            perm, why = access_graph.transfer(checked, edge, bodies[dest], {1: READ})
            check(not why and perm == {})
            continue
        check(edge.target in active)
        extra, why = access_graph.transfer(checked, edge, bodies[edge.target], active[edge.target])
        check(not why and extra == (needs if edge.pc == fail["call"] else {}))
        closed.append(edge)
    access_graph.audit_obligations(bodies, active, checked, needs, checked.local, closed)
    immutable, table = checked.immutable[pc, 1]
    check(table[2] > 0 and table[4] == hypothesis["stride"])
    item.update(requires=needs, local=checked.events, selections=checked.choices,
                instantiations={i: postcondition(v) for i, v in checked.instantiations.items()},
                input=(immutable.root, table),
                openPremises=dict(
                    either=["defined ABI tag and payload", "no interference or reentry",
                            "allocator state and backing storage disjoint from the retained footprint",
                            "frame private record and saved pointer value", "frame entry validity and update permission"],
                    success=["aligned live disjoint storage through return", "address and length fit",
                             "preserved source and exact copy", "valid wrapped field representation"],
                    failure=["no returned allocation", "handler preserves private slots"]),
                checkedCalls=[(e.pc, e.target) for e in closed], dependency=hypothesis,
                transfers=[(e.pc, p, e.actual[p].root, mode) for e in closed
                           for p, mode in sorted(active[e.target].items())])
    return item


def recorder(body):
    """Recognize an optional field set only while absent. The spill,
    the reloads and the error operand must all denote the same inputs.
    """
    if not body.control or body.calls:
        return None
    raw = zlib.decompress(body.control)
    require(digest(raw) == body.record, "wrong handler AIR")
    r = access_capture.decode(raw)
    try:
        t, main = r["instructions"], r["body"]
        check(r["result"][1] == "void" and len(main) == 7 and body.local == {0: UPDATE})
        first, second = r["parameters"]
        check(single(kind(first)) and not first[3] and not first[4] and second[1] == "error_set")
        check(parameter_positions(t, main, body.params) == {main[0]: 0, main[1]: 1})
        seq = Sequence(t, main)
        original = seq.take("arg", first, ANY)
        reason = seq.take("arg", second, ANY)
        saved = seq.spill(original, first[0])
        join, block = seq.block()
        seq.take("ret", -3)
        seq.done()
        check(len(t[join][1]) == 5)
        receiver = block.take("load", saved, first)
        member = t[join][1][1]
        index, typ = field(t, member, receiver, mutable=True)
        block.take(*t[member])
        current = block.take("load", member, [typ, "optional"])
        test = block.take("is_null", current)
        empty, full = block.branch(test)
        reload = empty.take("load", saved, first)
        branch = t[join][1][-1]
        check(len(t[branch][2]) == 5)
        dst = t[branch][2][1]
        check(field(t, dst, reload, mutable=True) == (index, typ))
        empty.take(*t[dst])
        wrapped = empty.take("wrap_optional", reason, [typ, "optional"])
        update = empty.take("store", dst, wrapped)
        jump = empty.take("br", join, -3)
        empty.done()
        keep = full.take("br", join, -3)
        full.done()
        return dict(receiver=original, error=reason, spill=saved, field=index, type=typ,
                    readAt=current, test=test, branch=branch, reload=reload, wrap=wrapped,
                    store=update, absent=jump, present=keep, join=join)
    except (Different, IndexError, TypeError):
        return None


def derive(bodies, active, data):
    """Expose the exact unresolved internal call underneath each use."""
    sources = data.get("duplicateSources", [])
    if not any(bodies[k].result_layout for k, _, _ in sources):
        return {}
    dependencies = {}
    for link in data["allocationUses"]:
        if "duplicate" not in link:
            continue
        k = link["caller"]
        require(bodies[k].allocations.get(link["at"], {}).get("duplicate") == link["duplicate"],
                "unbound record copy")
        view = data["requestedSlices"][link["layout"]]
        request = data["byteRequests"][view["target"]]
        dispatch = request["caller"]["bytes"]
        site = request["dispatch"]["callbackAt"]
        require(view == bodies[link["layout"]].request and request["caller"] == bodies[view["target"]].request and
                request["dispatch"] == bodies[dispatch].request, "unbound allocation chain")
        require(any(e.pc == site and e.target is None for e in bodies[dispatch].calls),
                "missing unresolved dispatch")
        require(k not in dependencies and [(e.pc, e.target) for e in bodies[k].calls]
                == [(link["at"], link["target"])], "ambiguous copy dependency")
        dependencies[k] = dict(duplicate=k, allocate=link["at"], target=link["target"],
                               layout=link["layout"], stride=view["stride"], request=view["target"],
                               dispatch=dispatch, indirectAt=site)
    # Multiple edges to the same target in a caller are excluded by
    # the exact single-site check inside conditional().
    summaries = {k: (b.params, b.post) for k, b in bodies.items() if k in active and b.post is not None}
    summaries.update({k: (bodies[k].params, "tagged") for k in dependencies})
    proven, pending = {}, []
    for k, pc, dest in sources:
        try:
            proven[k] = conditional(k, pc, dest, dependencies[dest], bodies, active, summaries)
        except Different as exc:
            pending.append((k, pc, dest, str(exc) or "unsupported result update"))
        except (IndexError, TypeError, KeyError) as exc:
            pending.append((k, pc, dest, "unmatched operand shape " + type(exc).__name__))
    handlers = {item["failure"]["handler"] for item in proven.values()}
    first = {k: proof for k in sorted(handlers) if (proof := recorder(bodies[k]))}
    uses = sum(item["failure"]["handler"] in first for item in proven.values())
    return dict(recordFrames=proven, otherRecordCopies=pending, frameBoundary=BOUNDARY,
                firstErrorHandlers=first, firstErrorUses=uses)


def bindings(data, bodies):
    """Repeat the derivation using the original caller AIR. Shared theorem
    instances do not share a caller's permissions or an allocator premise.
    """
    graph = data["records"]
    keys = ("recordFrames", "otherRecordCopies", "frameBoundary", "firstErrorHandlers", "firstErrorUses")
    claimed = {key: data[key] for key in keys if key in data}
    if not claimed and not bodies:
        return {}
    require(bodies is not None, "missing original record callers")
    active = {k: graph[k]["requires"] for k in graph if "open" not in graph[k]}
    expected = derive(bodies, active, data)
    require(expected == claimed, "unmatched conditional record evidence")
    result = {}
    if expected.get("firstErrorHandlers"):
        result["FirstRecordedError"] = ("firstError", None, None)
    inputs = {(k, pc, dst): (key, table) for k, pc, dst, pos, key, _, _, table
              in data.get("immutableArguments", ()) if pos == 1}
    seen = set()
    for k, item in expected.get("recordFrames", {}).items():
        require(graph[k]["record"] == bodies[k].record and k not in active and
                "open" in graph[item["target"]], "record frame outside open bodies")
        dep = item["dependency"]
        involved = {k, dep["duplicate"], dep["dispatch"], dep["request"], dep["target"], dep["layout"]}
        involved.update(target for _, target in item["checkedCalls"])
        for i in involved - seen:
            require(graph[i]["record"] == bodies[i].record and
                    graph[i]["calls"] == [[e.pc, e.target] for e in bodies[i].calls], "wrong frame graph")
            seen.add(i)
        ctor = item["constructor"]
        require(graph[ctor]["directReturns"] == bodies[ctor].direct_returns and
                inputs.get((k, item["at"], item["target"])) == item["input"], "wrong record source")
        fields = item["fields"]
        idx, size = item["field"], item["size"]
        require(item["transfers"] == [(item["failure"]["call"], 0, item["receiver"], UPDATE)],
                "wrong error recorder permission")
        # The recorder needs initialized exclusive access to the entry.
        root = item["receiver"]
        result[f"FrameReceiver{root}"] = [(2*root, "update", "update")]
        result[f"FrameField{idx}Of{len(fields)}"] = ("resultFrame", idx, len(fields))
        for i, (_, start, width) in enumerate(fields):
            result[f"Field{start}Size{width}In{size}"] = ("field", (start, width), size)
            if i == idx:
                continue
            _, selected, span = fields[idx]
            (lo, a), (other, b) = sorted(((selected, span), (start, width)))
            label = f"Fields{lo}End{lo+a}And{other}End{other+b}In{size}"
            result[label] = ("fieldPair", (lo, lo+a, other, other+b), size)
        for mode, *args in item["selections"]:
            if mode == "join":
                result["Select1"] = ("choice", 1, [0])
            else:
                taken = args[4]
                result[f"Arm1Select{int(taken)}For{int(taken)}"] = ("arm", (True, taken), taken)
    return result
