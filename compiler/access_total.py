"""Execute a closed, zero-argument return in the pre-legalization AIR model."""
from .access_text import audit_dependencies, capture, word
from .air_check import encoded
from .capture import require


BOUNDARY = (
    "The structural checker binds a complete one-instruction return and its type to captured AIR. "
    "The kernel evaluates that return. For any initial memory and trace the "
    "execution terminates in one step with the recorded value and unchanged memory and trace. There "
    "are no input, callee, allocator or scalar evaluation premises. This relies on accurate capture "
    "and source binding. It excludes ABI entry, lowering, linking and machine execution.")


def immediate(r):
    if (r["parameters"] != [] or r["varargs"] is not False or r["immutableArguments"] != [] or
            r["resultLayout"] is not None or encoded(r["body"]) != encoded([0]) or len(r["instructions"]) != 1):
        return None
    inst = r["instructions"][0]
    if not inst or len(inst) != 2 or inst[0] != "ret" or type(inst[1]) is not int:
        return None
    constants = r["returnConstants"]
    if r["result"] == [15, "int"] and not constants and word(-4-inst[1]):
        return "usize", 15, -inst[1], 0, -4-inst[1]
    if (r["result"] == [33, "bool"] and inst[1] == -3 and len(constants) == 1 and
            constants[0][:2] == [0, "bool"] and type(constants[0][2]) is bool):
        return "bool", 33, 3, int(constants[0][2]), constants[0][2]
    return None


def signature(name, spelling, body):
    if body.returned is None:
        return True
    result = immediate(capture(body))
    # Leave aliases and alternate calling conventions for a richer ABI model.
    return not result or spelling == f"exportfn{name}(){result[0]}"


def derive(bodies, active, bound):
    proofs = {}
    for k in sorted(active.keys() & bound):
        body = bodies[k]
        if body.returned is None or body.post != "scalar" or not body.immediate_abi:
            continue
        r = capture(body)
        result = immediate(r)
        if not result:
            continue
        require(not active[k] and not body.events and not body.params and not body.calls and
                body.instructions == 1 and not body.barrier, "unmodeled immediate effects")
        kind, ty, code, aux, value = result
        proofs[k] = dict(record=body.record, name=body.name, source=body.source, sourceSha256=body.sha,
                         body=r["body"], instructions=r["instructions"], returnConstants=r["returnConstants"],
                         result=kind, type=ty, operand=code, boolean=aux, value=value, steps=1,
                         effects=[], claim=f"Return{k}")
    return dict(immediateReturns=proofs, immediateBoundary=BOUNDARY) if proofs else {}


def bindings(data, bodies):
    claimed = {k: data[k] for k in ("immediateReturns", "immediateBoundary") if k in data}
    require(bodies or not claimed, "missing AIR for immediate returns")
    if not bodies:
        return {}
    graph = data["records"]
    active = {k: v["requires"] for k, v in graph.items() if "open" not in v}
    bound = {k for k, b in bodies.items() if b.source_bound}
    require(all(graph[k]["sourceBound"] is b.source_bound for k, b in bodies.items() if b.returned),
            "changed source binding")
    expected = derive(bodies, active, bound)
    require(encoded(claimed) == encoded(expected), "unmatched immediate return")
    if expected:
        audit_dependencies(graph, bodies, expected["immediateReturns"])
    groups = {}
    for k, p in expected.get("immediateReturns", {}).items():
        row = graph[k]
        require(all(row[field] == p[field] for field in ("record", "name", "source", "sourceSha256")) and
                row["calls"] == row["bounds"] == row["local"] == row["transfers"] == [] and
                row["instantiations"] == {} and row["instructions"] == 1 and row["result"] == "scalar",
                "changed immediate return")
        groups[p["claim"]] = ("immediate", (p["type"], p["operand"], p["boolean"]), int(p["value"]))
    return groups
