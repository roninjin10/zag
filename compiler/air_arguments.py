"""Scalar preconditions at incoming direct calls, assuming a defined caller.

A projection is never accepted as an AIR body. In particular no fact about
liveness, pointer provenance, initialization or caller safety follows here.
"""
from dataclasses import dataclass
from graphlib import CycleError, TopologicalSorter
import json
from types import SimpleNamespace

from .air import digest
from .air_frame import frame, prefixes, scalar_leaf
from .air_graph import _object, _same, _type, DIRECT_CALLS
from .air_regions import alternatives, frame_review, transfers
from .air_proof import CMP, NEG, Contract, bits, negate, subst
from .capture import Unsupported, require


STRAIGHT_LINE = set(CMP) | {
    "bit_cast", "int_cast", "call", "is_non_null", "optional_payload",
    "ret_ptr", "set_union_tag", "struct_field_ptr_index_0", "store", "load", "ptr_cast",
}


def unsigned(raw):
    if raw.get("kind") == "int" and raw["signedness"] == "unsigned":
        return _type(raw)
    return None


class Projection:
    """Use only SSA dependencies and lexical branch guards.

    Unknown integer producers are fresh unconstrained values of their AIR
    type. No inferred facts about the contents of different loads are shared.
    """
    def __init__(self, table, summaries=None):
        self.table = table
        self.facts = ()
        self.seen = set()
        self.summaries = summaries or {}
        self.used = set()

    def split(self, block):
        """Two flat paths ending in a break or return, with no hidden joins."""
        body = block["body"]
        split = self.table[body[-1]]
        if split["tag"] != "cond_br" or split.get("opaque"):
            return
        exits = []
        for arm in (split["thenBody"], split["elseBody"]):
            exit = self.table[arm[-1]]
            # Disallow earlier transfers, including any nested containers.
            if any(self.table[i]["tag"] not in STRAIGHT_LINE
                   for i in body[:-1] + arm[:-1]):
                return
            if exit["tag"] == "br" and exit["target"] == block["index"]:
                exits.append(exit["operand"])
            elif exit["tag"] in ("ret", "ret_load", "ret_safe"):
                exits.append(None)
            else:
                return
        return split, exits

    def condition(self, ref, choice, visited):
        if ref["kind"] != "instruction":
            return
        idx = ref["index"]
        require(idx not in visited, "cycle in projected condition")
        node = self.table[idx]
        if node.get("opaque"):
            return
        if node["tag"] in CMP:
            a, ta = self.operand(node["lhs"])
            b, tb = self.operand(node["rhs"])
            if ta and ta == tb:
                op = CMP[node["tag"]]
                self.facts += (f"{a} {op if choice else NEG[op]} {b}",)
        elif node["tag"] == "block" and _type(node["type"]) == "bool":
            # For a short-circuit expression one arm can be a constant
            # incompatible with the observed result. Only the other can flow.
            branch = self.split(node)
            if branch:
                split, exits = branch
                feasible = [(arm, value) for arm, value in zip((True, False), exits)
                            if value is not None and not (value["kind"] == "constant" and
                            _type(value["type"]) == "bool" and value["value"] == int(not choice))]
                if len(feasible) == 1:
                    arm, value = feasible[0]
                    self.condition(split["condition"], arm, visited | {idx})
                    self.condition(value, choice, visited | {idx})

    def operand(self, ref):
        if ref["kind"] == "constant":
            t = unsigned(ref["type"])
            if t:
                n = ref["value"]
                require(type(n) is int and 0 <= n < 2**bits(t), "bad unsigned literal")
                return str(n), t
            return None, None
        if ref["kind"] != "instruction":
            return None, None
        index = ref["index"]
        require(type(index) is int and 0 <= index < len(self.table), "bad scalar reference")
        ins = self.table[index]
        require(ins and ins["index"] == index, "missing projection definition")
        t = unsigned(ins.get("type", {}))
        if not t:
            return None, None
        x = f"v{index}"
        if index in self.seen:
            return x, t
        self.seen.add(index)
        self.facts += (f"{x} < {2**bits(t)}",)
        if ins.get("opaque"):
            return x, t
        tag = ins["tag"]
        if tag == "block":
            branch = self.split(ins)
            if branch and branch[1].count(None) == 1:
                value, = (v for v in branch[1] if v is not None)
                arg, ty = self.operand(value)
                if ty == t:
                    self.facts += (f"{x} == {arg}",)
        if tag == "optional_payload" and t == "u8" and ins["operand"]["kind"] == "instruction":
            producer = ins["operand"]["index"]
            if producer in self.summaries:
                # On a defined path the extracted result is present.
                self.used.add(producer)
                for predicate in self.summaries[producer]:
                    self.facts += (subst(predicate, {"result": x}),)
        if tag in ("int_cast", "bit_cast"):
            arg, ty = self.operand(ins["operand"])
            if ty and (tag == "int_cast" or ty == t):
                self.facts += (f"{x} == {arg}",)
        if tag in ("add", "sub", "bit_and"):
            a, ta = self.operand(ins["lhs"])
            b, tb = self.operand(ins["rhs"])
            if ta == tb == t:
                if tag == "add":
                    self.facts += (f"{x} == {a} + {b}",)
                elif tag == "sub":
                    self.facts += (f"{x} + {b} == {a}",)
                else:
                    self.facts += (f"{x} <= {a}", f"{x} <= {b}")
        return x, t

    def guard(self, node, choice):
        if node["tag"] == "add":
            # A completed, defined unsigned add has a representable result.
            # Only use adds preceding this site on its lexical path.
            self.operand({"kind": "instruction", "index": node["index"]})
        if node["tag"] == "cond_br":
            self.condition(node["condition"], choice, set())
        if node["tag"] == "switch_br":
            x, t = self.operand(node["operand"])
            pairs = choice["ranges"]
            if not t or not pairs:
                return
            if all(k["kind"] == "constant" and unsigned(k["type"]) == t for pair in pairs for k in pair):
                lo = min(pair[0]["value"] for pair in pairs)
                hi = max(pair[1]["value"] for pair in pairs)
                self.facts += (f"{x} >= {lo}", f"{x} <= {hi}")


def paths(record):
    table = record["instructions"]
    seen = set()
    def walk(body, guards):
        for i in body:
            require(type(i) is int and 0 <= i < len(table) and i not in seen, "invalid projected instruction")
            seen.add(i)
            ins = table[i]
            require(ins and ins["index"] == i, "missing projected instruction")
            if ins.get("opaque"):
                continue
            tag = ins["tag"]
            if tag == "add":
                guards = guards + ((ins, None),)
            elif tag in DIRECT_CALLS or tag == "call_always_tail":
                yield ins, guards
            elif tag in ("block", "loop"):
                yield from walk(ins["body"], guards)
            elif tag in ("try", "try_cold"):
                yield from walk(ins["errorBody"], guards)
            elif tag == "cond_br":
                for arm in (True, False):
                    yield from walk(ins["thenBody" if arm else "elseBody"], guards + ((ins, arm),))
            elif tag == "switch_br":
                for arm in ins["cases"]:
                    yield from walk(arm["body"], guards + ((ins, arm),))
                yield from walk(ins["elseBody"], guards)
    yield from walk(record["body"], ())
    require(all((ins is not None) == (i in seen) for i, ins in enumerate(table)),
            "incomplete caller projection walk")


@dataclass
class Forward:
    params: list
    requires: list
    facts: tuple
    identity: dict
    either = ()
    sizes = ()

    @classmethod
    def bind(cls, record, spec):
        require(spec.keys() == {"forward", "requires"} and isinstance(spec["requires"], list)
                and spec["requires"] and isinstance(spec["forward"], list), "bad forwarding contract")
        params = spec["forward"]
        table = record["instructions"]
        require(record["body"][:len(params)] == list(range(len(params))) and
                sum(bool(i and i["tag"] == "arg") for i in table) == len(params),
                "forwarding arity mismatch")
        env = {}
        for i, expected in enumerate(params):
            node = table[i]
            require(node["tag"] == "arg" and type(node.get("zirParameterIndex")) is int and
                    node["zirParameterIndex"] == i, "forwarding argument identity mismatch")
            if expected != "opaque":
                require(isinstance(expected, str) and unsigned(node["type"]) == expected,
                        "forwarding parameter type mismatch")
                env[f"p{i}"] = f"v{i}"
        facts = tuple(subst(f, env) for f in spec["requires"])
        return cls(params, spec["requires"], facts,
                   {k: record[k] for k in ("name", "sourceFile", "sourceSha256", "configuration")})


def forwarded(projections, wrappers):
    found, matched = {}, set()
    if wrappers:
        for path in projections:
            record = json.loads(path.read_bytes(), object_pairs_hook=_object)
            name = record["name"]
            key = record["sourceFile"], name.rpartition("#")[0].rsplit(".", 1)[-1]
            if key in wrappers:
                require(record["schema"] == "zag.air-caller.v2" and name not in found,
                        "forwarding requires distinct indexed projections")
                found[name] = Forward.bind(record, wrappers[key])
                matched.add(key)
        require(matched == wrappers.keys(), "missing forwarding projection")
    return found


def present_facts(c):
    # Only closed, unconditional-on-entry summaries. A nullable producer
    # with its own caller assumptions must not smuggle these into a consumer.
    if isinstance(c, Forward) or c.ret != "?u8" or c.sizes or c.requires or c.either:
        return ()
    return tuple(f for tests, conclusions in c.when if tests == ["result < 256"] for f in conclusions)


def project(proof, src, directory, contracts, records, *, wrappers=None):
    """Attach all observed direct scalar requirements to the same kernel run."""
    evidence, sites, inputs, frames = {}, [], {}, {}
    def bind_source(identity):
        file = identity["sourceFile"]
        if file not in inputs:
            p = src / file
            require(p.is_relative_to(src) and p.is_file() and p.resolve() == p, "invalid projected source")
            inputs[file] = digest(p.read_bytes())
        require(inputs[file] == identity["sourceSha256"], "caller source mismatch")

    projections = sorted(directory.glob("*.caller"))
    for path in projections:
        require(path.is_file() and not path.is_symlink() and path.stem.isdecimal(), "bad projection path")
    leaves = {n for n, r in records.items() if scalar_leaf(r)}
    via = forwarded(projections, wrappers)
    incoming = {name: [] for name in via}
    outgoing = {name: [] for name in via}
    for path in projections:
        raw = path.read_bytes()
        record = json.loads(raw, object_pairs_hook=_object)
        indexed = record["schema"] == "zag.air-caller.v2"
        require(record["schema"] in ("zag.air-caller.v1", "zag.air-caller.v2") and
                record["capturePoint"] == "after-sema-before-legalize", "bad caller projection")
        if indexed:
            require(record["name"].endswith("#" + path.stem), "projected function id mismatch")
        bind_source(record)
        evidence[path.stem] = digest(raw)
        calls, summaries = [], {}
        caller = record["name"]
        for ins, guards in paths(record):
            callee = ins["callee"]
            require(callee["kind"] == "function", "missing projected callee")
            ident = callee["identity"]
            target = ident["name"]
            require(target in records or target in via, "unselected caller target")
            r = via[target].identity if target in via else records[target]
            require(all(ident[k] == r[k] for k in ("sourceFile", "sourceSha256"))
                    and _same(r["configuration"], record["configuration"]), "caller target mismatch")
            require(indexed == (target in via or r["schema"] == "zag.air-focus.v2"),
                    "mixed caller identity schemes")
            display = target.rpartition("#")[0] if indexed else target
            c = via[target] if target in via else Contract(r, contracts[r["sourceFile"], display.rsplit(".", 1)[-1]])
            require(len(ins["arguments"]) == len(c.params) and
                    (target in via or _type(ins["type"]) == c.ret), "caller signature mismatch")
            if facts := present_facts(c):
                summaries[ins["index"]] = facts
            calls.append((ins, guards, target, c))
        frames_at = None
        for ins, guards, target, c in calls:
            args = ins["arguments"]
            if target in via:
                incoming[target].append(len(sites))
            if caller in via:
                outgoing[caller].append(len(sites))
            proof.rec, proof.name, proof.idx = record, record["name"], ins["index"]
            first = len(proof.sites)
            projection = Projection(record["instructions"], summaries)
            if caller in via:
                projection.facts += via[caller].facts
            env = {}
            for i, t in enumerate(c.params):
                if not isinstance(t, tuple) and t != "opaque":
                    value, ty = projection.operand(args[i])
                    require(ty == t, "projected scalar type mismatch")
                    env[f"p{i}"] = value
            if c.requires or c.either:
                for control, choice in guards:
                    projection.guard(control, choice)
                s = SimpleNamespace(facts=projection.facts)
                for f in c.requires:
                    proof.need(s, "incoming scalar requirement", subst(f, env))
                if c.either:
                    proof.need(s, "incoming scalar alternative", subst(c.either[-1], env),
                               *(negate(subst(f, env)) for f in c.either[:-1]))
            goals = [x["goals"][0] for x in proof.sites[first:]]
            regions = transfers(proof, record, args, c)
            if regions:
                if frames_at is None:
                    frames_at = prefixes(record, leaves)
                for transfer in regions:
                    transfer["frame"] = frame(proof, record, frames_at[proof.idx], transfer)
            branches = alternatives(proof, projection, args, c)
            for row in branches:
                producer = row["returnedBy"]
                if producer and producer["kind"] == "function":
                    # Verify the identity recorded for the outstanding input.
                    # This is a dependency, never a successful body proof.
                    bind_source(producer["identity"])
            if regions and path.stem not in frames:
                frames[path.stem] = frame_review(record)
            sites.append(dict(caller=record["name"], callerId=path.stem, instruction=proof.idx,
                              callee=target, scalarGoals=goals, regionTransfers=regions, regionAlternatives=branches,
                              unprovedRegions=sorted(c.sizes), resultSources=sorted(projection.used),
                              opaqueArguments=[i for i, t in enumerate(c.params) if t == "opaque"]))
    require(evidence and sites, "no incoming caller projections captured")
    require(all(incoming.values()) and all(outgoing.values()), "missing forwarding call path")
    # Each incoming implication must ultimately begin outside the forwarding
    # graph. A cycle needs an inductive proof, not an assumed entry condition.
    dependencies = {name: sorted({sites[i]["caller"] for i in incoming[name]
                                  if sites[i]["caller"] in via}) for name in via}
    try:
        order = list(TopologicalSorter(dependencies).static_order())
    except CycleError as e:
        raise Unsupported("cyclic forwarding is not an entry proof") from e
    links = {name: dict(incoming=incoming[name], outgoing=outgoing[name],
                        requires=via[name].requires) for name in via}
    return dict(projections=evidence, sources=inputs, sites=sites, forwarding=links,
                forwardingOrder=order, frameReview=frames)
