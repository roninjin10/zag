"""Transfer read-only byte-slice requirements to exact caller inputs.

The proof is spatial. The caller still owes storage and preservation.
An opaque load never provides an input identity, even if its type agrees.
"""
from types import SimpleNamespace

from .air_graph import _type
from .capture import require


READ = ("slice", True, "u8")
RAW = ("many", True, "u8")


def instruction(table, ref):
    if ref["kind"] == "instruction":
        k = ref["index"]
        require(type(k) is int and 0 <= k < len(table) and table[k] and table[k]["index"] == k,
                "invalid slice operand")
        return table[k]
    return None


def parameter(node, ty):
    if not node or node["tag"] != "arg" or "type" not in node or _type(node["type"]) != ty:
        return None
    i = node.get("zirParameterIndex")
    require(type(i) is int and i >= 0, "missing source parameter index")
    return i


def scalar(table, ref):
    if ref["kind"] == "constant" and _type(ref["type"]) == "u64":
        require(type(ref["value"]) is int and 0 <= ref["value"] < 2**64, "bad slice constant")
        return str(ref["value"])
    node = instruction(table, ref)
    if parameter(node, "u64") is not None:
        return f"p{node['index']}"
    return None


def origin(table, ref):
    """Only exact forwarding or a slice built from an input's own pointer."""
    view = instruction(table, ref)
    if not view:
        return
    if parameter(view, READ) is not None:
        return view, "0", f"n{view['index']}"
    if view["tag"] != "slice" or view.get("opaque") or _type(view["type"]) != READ:
        return
    size, delta = scalar(table, view["rhs"]), "0"
    ptr = instruction(table, view["lhs"])
    if ptr and ptr["tag"] == "ptr_add" and not ptr.get("opaque") and _type(ptr["type"]) == RAW:
        delta = scalar(table, ptr["rhs"])
        ptr = instruction(table, ptr["lhs"])
    if not ptr or ptr["tag"] != "slice_ptr" or ptr.get("opaque") or _type(ptr["type"]) != RAW:
        return
    src = instruction(table, ptr["operand"])
    if parameter(src, READ) is not None and size is not None and delta is not None:
        return src, delta, size


def transfers(proof, record, args, contract):
    """Lift each eligible formal region to a conditional caller obligation.

    At every byte index j in the actual callee slice, prove addressability
    and inclusion in the readable prefix. Record every synthesized premise
    explicitly. No equality between two different parameters is assumed.
    """
    results = []
    for i in contract.sizes:
        if (contract.params[i] != READ or i in contract.initial or
                contract.sizes[i] != f"n{i}" or i == contract.track):
            continue
        match = origin(record["instructions"], args[i])
        if not match:
            continue
        src, off, size = match
        k = src["index"]
        require(record["body"][k] == k, "slice origin is not a caller parameter")
        n, base, init = f"n{k}", f"base{k}", f"init{k}"
        required = [f"{base} + {n} < {2**64}", f"{n} <= {init}"]
        if off != "0" or size != n:
            required.append(f"{off} + {size} <= {n}")
        state = SimpleNamespace(facts=tuple(required))
        element = f"j < {size}"
        goals = [
            proof.need(state, "incoming slice end", f"{base} + {off} + {size} < {2**64}"),
            proof.need(state, "incoming slice bounds", f"{off} + j < {n}", element),
            proof.need(state, "incoming slice initialization", f"{off} + j < {init}", element),
        ]
        results.append(dict(argument=i, callerArgument=k, sourceParameter=src["zirParameterIndex"],
                            offset=off, length=size, requires=required, goals=goals))
    return results


# This is a conservative work list, never a proof of absence of side effects.
# Include even writes after a use and writes in alternative branches. Only
# direct stores into fresh stack cells are removed from the store list.
def frame_review(record):
    table = record["instructions"]
    pending = {}
    for node in table:
        if not node:
            continue
        tag = node["tag"]
        if tag == "store" and "destination" in node:
            k = node["destination"]
            require(type(k) is int and 0 <= k < len(table) and table[k], "invalid store destination")
            if table[k]["tag"] == "alloc":
                continue
        if (tag.startswith(("call", "store", "atomic", "cmpxchg", "mem")) or
                tag in ("assembly", "optional_payload_ptr_set", "set_union_tag")):
            pending.setdefault(tag, []).append(node["index"])
    return pending
