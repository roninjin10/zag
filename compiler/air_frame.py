"""Check whether an incoming read-only borrow survives a structured AIR prefix.

The exporter and structural effect rules are trusted. The kernel checks the
byte-wise frame implications for every permitted return-area ordering. This
never supplies the caller's original allocation or proves the prefix defined.
"""
from dataclasses import dataclass, replace
from types import SimpleNamespace

from .air_graph import DEBUG_ONLY, DIRECT_CALLS

# Classify by inclusion. Every unrecognized instruction stops the proof,
# even if the general review index did not identify it as a possible write.
SCALAR = frozenset(DEBUG_ONLY | {
    "arg", "cmp_lt", "cmp_lte", "cmp_gt", "cmp_gte", "cmp_neq", "cmp_eq",
    "add", "sub", "mul", "div_trunc", "shr", "shl", "bit_and", "bit_or",
    "byte_swap", "not", "int_cast", "bit_cast", "trunc", "is_non_null", "is_null",
    "wrap_optional", "optional_payload", "br", "ret", "ret_safe",
})
CONTROL = {"cond_br", "switch_br", "block"}
LEAF = SCALAR | CONTROL
READ_ONLY = SCALAR | {
    "alloc", "load", "ret_ptr", "ptr_cast", "ptr_add", "slice_ptr", "slice_len",
    "ptr_slice_len_ptr", "slice_elem_ptr", "slice", "array_elem_val",
    "struct_field_ptr", "struct_field_ptr_index_0", "struct_field_ptr_index_1",
    "struct_field_ptr_index_2", "struct_field_ptr_index_3",
}


def scalar_leaf(record):
    """A closed selected body, with no calls, mutable operations or memory loads."""
    return (record["schema"] == "zag.air-focus.v2" and
            all(i["tag"] in LEAF for i in record["instructions"]
                if i["payloadVisited"]))


@dataclass(frozen=True)
class Prefix:
    blocker: int | None = None
    local: tuple = ()
    outputs: tuple = ()
    pure: tuple = ()

    def step(self, table, i, leaves):
        if self.blocker is not None:
            return self
        node = table[i]
        tag = node["tag"]
        if tag in READ_ONLY or (tag in CONTROL and not node.get("opaque")):
            return self
        if tag in DIRECT_CALLS and not node.get("opaque"):
            # project() binds all selected identities before using this summary.
            if node["callee"]["identity"]["name"] in leaves:
                return replace(self, pure=self.pure + (i,))
        if tag in ("store", "optional_payload_ptr_set"):
            k = node.get("destination")
            if type(k) is int and 0 <= k < len(table) and table[k]:
                if table[k]["tag"] == "alloc":
                    return replace(self, local=self.local + (i,))
                if table[k]["tag"] == "ret_ptr":
                    return replace(self, outputs=self.outputs + (i,))
        return replace(self, blocker=i)

    def join(self, other):
        if self.blocker is not None:
            return self
        if other.blocker is not None:
            return other

        def union(a, b):
            return tuple(dict.fromkeys(a + b))

        return Prefix(None, union(self.local, other.local),
                      union(self.outputs, other.outputs), union(self.pure, other.pure))


def prefixes(record, leaves):
    """Run after paths() has checked traversal and unique instruction indices.

    Branches start from the same prefix. For a continuation after a block,
    conservatively join all its branches, even paths that may have exited.
    A loop is a barrier on entry as well as exit, including any backedge.
    """
    results = {}
    table = record["instructions"]

    def walk(body, state):
        for i in body:
            node = table[i]
            tag = node["tag"]
            if tag in DIRECT_CALLS | {"call_always_tail"} and not node.get("opaque"):
                results[i] = state
            state = state.step(table, i, leaves)
            if node.get("opaque"):
                continue
            if tag in ("block", "loop"):
                state = walk(node["body"], state)
            elif tag in ("try", "try_cold"):
                state = state.join(walk(node["errorBody"], state))
            elif tag == "cond_br":
                state = walk(node["thenBody"], state).join(walk(node["elseBody"], state))
            elif tag == "switch_br":
                base = state
                state = walk(node["elseBody"], base)
                for case in node["cases"]:
                    state = state.join(walk(case["body"], base))
        return state

    walk(record["body"], Prefix())
    return results


def frame(proof, record, prefix, transfer):
    if prefix.blocker is not None:
        idx = prefix.blocker
        return dict(status="open", barrier=idx, tag=record["instructions"][idx]["tag"])
    row = dict(status="conditional", localWrites=list(prefix.local),
               scalarCalls=list(prefix.pure), resultWrites=list(prefix.outputs),
               requires=[], either=[], goals=[])
    if prefix.outputs:
        # ret_ptr can refer to the caller-provided return slot. A payload
        # initialization may clobber the entire slot, including padding.
        k = transfer["callerArgument"]
        base, n = f"base{k}", f"n{k}"
        address = f"{base} + {transfer['offset']} + j"
        row["requires"] = [f"out + out_bytes <= {2**64}"]
        row["either"] = [f"out + out_bytes <= {base}", f"{base} + {n} <= out"]
        facts = tuple(transfer["requires"] + row["requires"])
        state = SimpleNamespace(facts=facts)
        for ordering in row["either"]:
            row["goals"].append(proof.need(
                state, "incoming return storage separation", f"{address} != out + b",
                f"j < {transfer['length']}", "b < out_bytes", ordering))
    return row
