"""Scalar preconditions at incoming direct calls, assuming a defined caller.

A projection is never accepted as an AIR body. In particular no fact about
liveness, pointer provenance, initialization or caller safety follows here.
"""
import json
from types import SimpleNamespace

from .air import digest
from .air_graph import _object, _same, _type, DIRECT_CALLS
from .air_proof import CMP, NEG, Contract, bits, negate, subst
from .capture import require


def unsigned(raw):
    if raw.get("kind") == "int" and raw["signedness"] == "unsigned":
        return _type(raw)
    return None


class Projection:
    """Use only SSA dependencies and lexical branch guards.

    Unknown integer producers are fresh unconstrained values of their AIR
    type. No inferred facts about the contents of different loads are shared.
    """
    def __init__(self, table):
        self.table = table
        self.facts = ()
        self.seen = set()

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
            ref = node["condition"]
            if ref["kind"] != "instruction":
                return
            cmp = self.table[ref["index"]]
            if not cmp or cmp["tag"] not in CMP or cmp.get("opaque"):
                return
            a, ta = self.operand(cmp["lhs"])
            b, tb = self.operand(cmp["rhs"])
            if ta and ta == tb:
                op = CMP[cmp["tag"]]
                self.facts += (f"{a} {op if choice else NEG[op]} {b}",)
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


def project(proof, src, directory, contracts, records):
    """Attach all observed direct scalar requirements to the same kernel run."""
    evidence, sites, inputs = {}, [], {}
    for path in sorted(directory.glob("*.caller")):
        require(path.is_file() and not path.is_symlink() and path.stem.isdecimal(), "bad projection path")
        raw = path.read_bytes()
        record = json.loads(raw, object_pairs_hook=_object)
        indexed = record["schema"] == "zag.air-caller.v2"
        require(record["schema"] in ("zag.air-caller.v1", "zag.air-caller.v2") and
                record["capturePoint"] == "after-sema-before-legalize", "bad caller projection")
        if indexed:
            require(record["name"].endswith("#" + path.stem), "projected function id mismatch")
        file = record["sourceFile"]
        if file not in inputs:
            p = src / file
            require(p.is_relative_to(src) and p.is_file() and p.resolve() == p, "invalid projected source")
            inputs[file] = digest(p.read_bytes())
        require(inputs[file] == record["sourceSha256"], "caller source mismatch")
        evidence[path.stem] = digest(raw)
        for ins, guards in paths(record):
            callee = ins["callee"]
            require(callee["kind"] == "function", "missing projected callee")
            ident = callee["identity"]
            target = ident["name"]
            require(target in records, "unselected caller target")
            r = records[target]
            require(all(ident[k] == r[k] for k in ("sourceFile", "sourceSha256"))
                    and _same(r["configuration"], record["configuration"]), "caller target mismatch")
            require(indexed == (r["schema"] == "zag.air-focus.v2"), "mixed caller identity schemes")
            display = target.rpartition("#")[0] if indexed else target
            c = Contract(r, contracts[r["sourceFile"], display.rsplit(".", 1)[-1]])
            args = ins["arguments"]
            require(len(args) == len(c.params) and _type(ins["type"]) == c.ret, "caller signature mismatch")
            proof.rec, proof.name, proof.idx = record, record["name"], ins["index"]
            first = len(proof.sites)
            projection = Projection(record["instructions"])
            env = {}
            for i, t in enumerate(c.params):
                if not isinstance(t, tuple):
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
            sites.append(dict(caller=record["name"], callerId=path.stem, instruction=proof.idx,
                              callee=target, scalarGoals=[x["goals"][0] for x in proof.sites[first:]],
                              unprovedRegions=sorted(c.sizes)))
    require(evidence and sites, "no incoming caller projections captured")
    return dict(projections=evidence, sources=inputs, sites=sites)
