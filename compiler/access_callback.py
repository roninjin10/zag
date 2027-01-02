"""Link compiler-resolved function addresses to bodies without guessing dispatch."""
from . import access_publish
from .access_body import FIELDS, integer, kind, single
from .access_text import audit_dependencies, capture
from .air_check import encoded
from .capture import require


BOUNDARY = (
    "Each listed instruction stores a resolved function constant if executed. "
    "The target type is checked in the same compilation. A stored address does not establish "
    "execution, persistence, membership in a public table or reachability. Other assignments and "
    "unresolved calls remain open. Returned table claims require a live, writable success object, "
    "defined disjoint field writes and the recorded field remaining unchanged until use. Allocation, "
    "lifetime and dispatch by the host remain open. A receiver proof starts after valid AIR entry. "
    "It does not rely on the receiver's contents or grant any permission to callers.")


def index(i):
    return integer(i) and i < 2**32


def signatures(r):
    fn, convention, items = r["functionType"], r["callingConvention"], r["functionStores"]
    require(index(fn) and type(convention) is str and convention and type(items) is list, "invalid function type")
    tab = r["instructions"]
    stores = []
    previous = -1
    for pc, constant, target, sig, source, slot in items:
        require(all(map(index, (pc, constant, target, sig))) and previous < pc < len(tab),
                "invalid function identity")
        node = tab[pc]
        require(node and len(node) == 3 and node[0] in ("store", "store_safe") and
                type(node[1]) is int and node[2] == -1 and type(node[2]) is int,
                "unmatched function store")
        src, dst = kind(source), kind(slot)
        require(src[1] == "one" and src[2] == sig and dst[1] in ("one", "many", "c") and dst[2] == src[0],
                "mismatched store signature")
        require(not index(node[1]) or (node[1] < len(tab) and tab[node[1]]), "invalid store address")
        stores.append((pc, constant, target, sig, src, dst))
        previous = pc
    return fn, convention, tuple(stores)


def alias_candidate(r):
    return (r.get("callingConvention") and not r["parameters"] and len(r["instructions"]) == 2 and
            r["instructions"][0] and r["instructions"][0][0] == "call" and
            len(r["result"]) == 6 and r["result"][4] is True)


def candidate(r):
    return alias_candidate(r) or (r.get("callingConvention") == "aarch64_aapcs_darwin" and
            r["body"] == [0, 1] and len(r["instructions"]) == 2 and len(r["parameters"]) == 1 and
            r["result"] == [7, "int"])


def receiver(r):
    if (not candidate(r) or r["varargs"] or r["functionStores"] or r["immutableArguments"] or
            r["resultLayout"] is not None or r["returnConstants"] or encoded(r["body"]) != encoded([0, 1])):
        return
    arg, ret = r["instructions"]
    param = kind(r["parameters"][0])
    if (not single(param) or param[4] or not index(param[0]) or not index(param[2]) or
            encoded(arg) != encoded(["arg", list(param), 0]) or not ret or len(ret) != 2 or ret[0] != "ret" or
            type(ret[1]) is not int or not index(-4-ret[1])):
        return
    return dict(argument=param, registerType=arg[1][0], operand=-ret[1], type=7, value=-4-ret[1], steps=2, effects=[])


def field(tab, pc, slot):
    if not index(pc):
        return
    n = tab[pc]
    if n[0] in FIELDS and n[0].startswith("struct_field_ptr"):
        require(kind(n[2]) == slot, "changed field address type")
        return dict(base=n[1], ordinal=n[3] if n[0] == "struct_field_ptr" else int(n[0][-1]))


def derive(bodies, active, bound, graph):
    functions, results, dispatch, tables = [], {}, [], {}
    seen = {}
    for k in sorted(bodies):
        b = bodies[k]
        if b.function_type is None:
            continue
        inspect = k in active and k in bound and b.post == "scalar" and len(b.params) == 1 and b.instructions == 2
        if not (b.function_stores or (inspect and b.returned)):
            continue
        r = capture(b)
        require(signatures(r) == (b.function_type, b.convention, b.function_stores), "changed function metadata")
        for pc, pointer, fn, sig, src, dst in b.function_stores:
            require(seen.setdefault(pointer, (fn, sig, src)) == (fn, sig, src), "conflicting function constant")
            addr = r["instructions"][pc][1]
            item = dict(caller=k, record=b.record, at=pc, address=addr, pointer=pointer, target=fn,
                        signature=sig, pointerType=src, slotType=dst, field=field(r["instructions"], addr, dst))
            if fn in bodies:
                target = bodies[fn]
                require(target.function_type == sig, "incompatible function body")
                item.update(targetRecord=target.record, convention=target.convention, sourceBound=fn in bound)
            functions.append(item)
        if b.function_stores and k in bound and (table := access_publish.receiver_table(r)):
            tables[k] = table
        row = graph[k]
        if b.function_stores:
            supplied = {pc for pc, dst in row["calls"]
                        if dst is not None and r["instructions"][pc][1] is None}
            require(supplied == b.dispatch.keys(), "missing indirect call evidence")
        for pc, edge in b.dispatch.items():
            require([pc, edge["target"]] in row["calls"], "wrong dispatch destination")
            checked = k in active or pc in dict(row.get("prefix", {}).get("calls", ()))
            dispatch.append(dict(caller=k, at=pc, checked=checked, **edge))
        if inspect and (proof := receiver(r)):
            require(not b.events and not b.calls and not active[k] and not b.barrier and
                    b.params == (proof["argument"],) and b.result_type == (7, "int"), "unexpected receiver effects")
            results[k] = dict(**proof, signature=b.function_type, convention=b.convention, record=b.record,
                              name=b.name, claim=f"Receiver{k}")
    if not functions and not results:
        return {}
    aliases = {}
    for k in sorted(bound):
        b = bodies[k]
        if b.function_type is None or not b.returned or b.params or b.instructions != 2 or len(b.calls) != 1:
            continue
        dst = b.calls[0].target
        if dst not in tables:
            continue
        r = capture(b)
        if (alias_candidate(r) and not r["varargs"] and encoded(r["body"]) == encoded([0, 1]) and
                encoded(r["instructions"]) == encoded([["call", dst, [], -1], ["ret", 0]]) and
                b.convention == bodies[dst].convention and kind(r["result"]) == bodies[dst].result_type):
            aliases[k] = dict(call=0, callee=dst, exit=1, record=b.record)
    return dict(functionStores=functions, receiverReturns=results, resolvedDispatch=dispatch,
                returnedTables=tables, tableAliases=aliases, callbackBoundary=BOUNDARY)


def bindings(data, bodies):
    keys = ("functionStores", "receiverReturns", "resolvedDispatch", "returnedTables", "tableAliases", "callbackBoundary")
    claimed = {key: data[key] for key in keys if key in data}
    require(bodies or not claimed, "missing original callback AIR")
    if not bodies:
        return {}
    graph = data["records"]
    active = {i: r["requires"] for i, r in graph.items() if "open" not in r}
    bound = {k for k, b in bodies.items() if b.source_bound}
    expected = derive(bodies, active, bound, graph)
    require(encoded(claimed) == encoded(expected), "changed callback inventory")
    if not expected:
        return {}
    results = expected["receiverReturns"]
    roots = set(results)
    claims = {}
    for k, alias in expected["tableAliases"].items():
        dst = alias["callee"]
        claims[f"ForwardTable{k}From{dst}"] = ("copy", bodies[k].result_type[0], bodies[dst].result_type[0])
    for k, table in expected["returnedTables"].items():
        for slot, info in sorted(table["slots"].items()):
            target = info["target"]
            claims[f"Install{k}Field{slot}To{target}"] = ("installed", (slot, table["steps"]), target)
    for work in expected["resolvedDispatch"]:
        k, pc, dst = work["caller"], work["at"], work["target"]
        b = bodies[k]
        if work["checked"]:
            require(dst in active, "missing dispatch dependency")
            roots.add(k if k in active else dst)
        r = capture(b)
        written, read = verify_dispatch(r, work, bodies.get(dst), graph[k])
        claims[f"Dispatch{k}At{pc}To{dst}"] = ("spill", written, read)
    audit_dependencies(graph, bodies, roots)
    for k, proof in results.items():
        claims[proof["claim"]] = ("receiver", (proof["argument"][0], proof["registerType"],
                                                proof["type"], proof["operand"]), proof["value"])
    for item in expected["functionStores"]:
        if item["target"] in bodies:
            source, dest = item["signature"], bodies[item["target"]].function_type
            claims[f"FunctionType{source}Is{dest}"] = ("copy", source, dest)
    return claims


def dispatch_site(r, store, load, call):
    """Trace a loaded field to a formal, independently of the permission walk."""
    from .access_body import parameter_positions

    t, seq = r["instructions"], r["body"]
    arg = parameter_positions(t, seq, tuple(map(kind, r["parameters"])))
    if arg is None or not all(op in seq for op in (store, load, call)):
        return
    start, middle, end = map(seq.index, (store, load, call))
    if not start < middle < end:
        return
    if (t[store][0] not in ("store", "store_safe") or t[load][0] != "load" or
            t[call][0] != "call" or t[call][1] is not None or t[call][3] != load):
        return
    for pc in seq[start+1:end]:
        if t[pc][0] not in FIELDS | {"load", "ptr_cast", "alloc"}:
            return
    roots, slots, saved, types = {}, {}, {}, {}
    for pc in seq[:end]:
        n = t[pc]
        if pc in arg:
            roots[pc] = arg[pc]
            types[pc] = kind(n[1])
        elif n[0] == "alloc":
            slots[pc] = pc
            types[pc] = kind(n[1])
        elif n[0] in ("store", "store_safe"):
            if n[1] in slots:
                slot = slots[n[1]]
                if slot in saved:
                    return
                saved[slot] = roots.get(n[2])
            elif pc != store:
                return
        elif n[0] == "ptr_cast":
            types[pc] = kind(n[2])
            before, after = types.get(n[1]), types[pc]
            if (not before or not single(before) or not single(after) or before[2] != after[2] or
                    before[4] or after[4] or (before[3] and not after[3])):
                return
            for origins in (slots, roots):
                if n[1] in origins:
                    origins[pc] = origins[n[1]]
        elif n[0] == "load" and n[1] in slots:
            root = saved.get(slots[n[1]])
            if root is not None:
                types[pc] = kind(n[2])
                if types[pc] != tuple(r["parameters"][root]) or types[pc][0] != types[n[1]][2]:
                    return
                roots[pc] = root
        elif n[0] not in FIELDS | {"load"}:
            return
    a, b = t[store][1], t[load][1]
    if not index(a) or not index(b) or t[a][0] not in FIELDS or t[b][0] not in FIELDS:
        return
    left, right = field(t, a, kind(t[a][2])), field(t, b, kind(t[b][2]))
    if not left or not right or left["base"] not in roots or right["base"] not in roots:
        return
    if (roots[left["base"]] != roots[right["base"]] or left["ordinal"] != right["ordinal"] or
            types[left["base"]] != types[right["base"]] or t[a][2] != t[b][2]):
        return
    return roots[left["base"]], left["ordinal"], right["ordinal"]


def verify_dispatch(r, work, target, row):
    pc, load, store = work["at"], work["load"], work["store"]
    t = r["instructions"]
    site = dispatch_site(r, store, load, pc)
    require(site == (work["root"], work["field"], work["field"]), "different callback slot")
    _, _, facts = signatures(r)
    require(len(facts) == 1 and facts[0][:4] == (store, work["pointer"], work["target"], work["signature"])
            and facts[0][4] == kind(t[load][2]) and facts[0][5] == kind(t[t[load][1]][2]) and
            (not target or (target.function_type == work["signature"] and len(t[pc][2]) == len(target.params)))
            and row["calls"] == [[pc, work["target"]]],
            "changed callback target")
    return site[1:]
