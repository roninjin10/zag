"""Transfer read-only byte-slice requirements to exact caller inputs.

The proof is spatial. The caller still owes storage and preservation.
A load needs an exact descriptor chain. Its type alone cannot bind a region.
"""
from types import SimpleNamespace

from .air_graph import _same, _type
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


def descriptor_input(record, value):
    """Recover one exact entry descriptor across a private stack spill.

    The scalar projection marks loads opaque. Only use the extra descriptor
    operands when present. Require a straight path from entry to the load
    with exactly one store. Never cross loop backedges or block joins.
    """
    table = record["instructions"]
    if (not value or value["tag"] != "load" or not value.get("operand")
            or _type(value["type"]) != READ):
        return None
    ptr = instruction(table, value["operand"])
    if ptr and ptr["tag"] == "ptr_cast" and "operand" in ptr and _type(ptr["type"]) == ("one", True, READ):
        ptr = instruction(table, ptr["operand"])
    if not ptr or ptr["tag"] != "alloc" or _type(ptr["type"]) != ("one", False, READ):
        return None

    def follow(body, stored):
        for idx in body:
            node = table[idx]
            tag = node["tag"]
            if idx == value["index"]:
                return stored
            if tag == "store" and stored is None and node.get("destination") == ptr["index"]:
                k = node.get("storedValue")
                if type(k) is not int or not 0 <= k < len(table) or parameter(table[k], READ) is None:
                    return None
                stored = table[k]
            elif tag == "block":
                # No continuation past a join. The load must be inside it.
                return follow(node["body"], stored)
            elif tag == "cond_br":
                return follow(node["thenBody"], stored) or follow(node["elseBody"], stored)
            elif tag not in ("arg", "alloc", "ptr_cast", "bit_cast", "int_cast",
                             "cmp_eq", "cmp_neq", "cmp_lt", "cmp_lte", "cmp_gt", "cmp_gte"):
                return None
        return None

    return follow(record["body"], None)


def scalar(table, ref):
    if ref["kind"] == "constant" and _type(ref["type"]) == "u64":
        require(type(ref["value"]) is int and 0 <= ref["value"] < 2**64, "bad slice constant")
        return str(ref["value"])
    node = instruction(table, ref)
    if node and node["tag"] == "sub" and not node.get("opaque") and _type(node["type"]) == "u64":
        zero = node["rhs"]
        if zero["kind"] == "constant" and _type(zero["type"]) == "u64" and _same(zero["value"], 0):
            node = instruction(table, node["lhs"])
    if parameter(node, "u64") is not None:
        return f"p{node['index']}"
    return None


def origin(record, ref):
    """Only exact forwarding or a slice built from an input's own pointer."""
    table = record["instructions"]
    view = instruction(table, ref)
    if not view:
        return
    if parameter(view, READ) is not None:
        return view, "0", f"n{view['index']}"
    if view["tag"] == "load":
        src = descriptor_input(record, view)
        if src:
            return src, "0", f"n{src['index']}"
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
    if src and src["tag"] == "load":
        src = descriptor_input(record, src)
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
        match = origin(record, args[i])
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


def check_empty(ref):
    """Zean supplies a constant object witness, never just a zero length."""
    ty = ref["type"]
    require(_type(ty) == READ, "wrong empty slice type")
    layout = dict(kind="abi", bytes=0, alignment=1)
    array = dict(kind="array", length=0, child=ty["child"], layout=layout, sentinel=None)
    ptr = dict(ty, flags=dict(ty["flags"], size="one"), child=array, pointeeLayout=layout,
               layout=dict(kind="abi", bytes=8, alignment=8))
    obj = dict(kind="unnamedConstant", byteOffset=0, objectType=array, pointerType=ptr)
    require(_same(ref, dict(kind="emptySlice", type=ty, length=0, origin=obj)), "bad empty slice origin")


def alternatives(proof, projection, args, contract):
    """Separate a proved static alternative from a dynamic producer.

    This does not prove the region for the call as a whole. The dynamic
    branch must supply a slice valid through its consumer's return.
    """
    results = []
    for i in contract.sizes:
        if (contract.params[i] != READ or i in contract.initial or
                contract.sizes[i] != f"n{i}" or i == contract.track):
            continue
        view = instruction(projection.table, args[i])
        if not view or view["tag"] != "block" or view.get("opaque") or _type(view["type"]) != READ:
            continue
        paths = projection.split(view)
        if not paths:
            continue
        split, exits = paths
        for j, value in enumerate(exits):
            if not value or value["kind"] != "emptySlice":
                continue
            check_empty(value)
            other = exits[1-j]
            producer = instruction(projection.table, other) if other else None
            if not producer or producer["tag"] not in ("call", "call_never_tail", "call_never_inline"):
                continue
            state = SimpleNamespace(facts=(f"start + count <= {value['length']}",))
            g = proof.need(state, "static slice permits no nonempty read", "count == 0")
            results.append(dict(argument=i, block=view["index"], branch=split["index"],
                                emptyArm="else" if j else "then", goals=[g],
                                openResult=producer["index"], returnedBy=producer.get("returnedBy")))
    return results
