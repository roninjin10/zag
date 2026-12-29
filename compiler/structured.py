"""Lower a structured subset of Zean AIR to the same typed block language.

Use the instruction index as a register. A block branch jumps to the lexical
continuation. A loop repeat jumps to the loop header. Never follow unvisited
payloads or infer behavior from the shape of the source.
"""
from .capture import require


def ty(raw):
    kind = raw["kind"]
    if kind in ("void", "bool", "noreturn"):
        return kind
    if kind == "int":
        require(raw["signedness"] == "unsigned" and raw["bits"] in [8, 32, 64],
                "unsupported AIR integer")
        return f"i{raw['bits']}"
    require(kind == "pointer", f"unsupported AIR type {kind}")
    f = raw["flags"]
    require(f["size"] in ["one", "many"] and f["alignment"] is None and
            not (f["isVolatile"] or f["allowZero"] or f["vectorIndex"] is not None or
                 f["hostSizeBytes"] or f["bitOffset"]) and f["addressSpace"] == "generic"
            and raw["sentinel"] is None, "unsupported AIR pointer")
    return f["size"], f["isConst"], ty(raw["child"])


def lean_type(t):
    if isinstance(t, tuple):
        return "(.ptr true)" if t[1] else "(.ptr false)"
    require(t in ["i8", "i32", "i64"], "expected word or pointer")
    return f"(.int {t[1:]})"


def lower(d):
    params = list(map(ty, d["signature"]["parameters"]))
    require(all(t in ("i8", "i32", "i64") or
                (isinstance(t, tuple) and t[0] == "many" and t[2] == "i8")
                for t in params), "unsupported AIR argument")
    table, seen, blocks = d["instructions"], set(), []
    require(d["body"][:len(params)] == list(range(len(params))), "bad AIR argument order")

    def walk(body, label, ops, values, targets):
        require(body, "empty AIR body")
        for pos, idx in enumerate(body):
            require(type(idx) is int and 0 <= idx < len(table) and idx not in seen, "bad AIR body")
            seen.add(idx)
            inst = table[idx]
            require(inst["index"] == idx and inst["payloadVisited"] is True and
                    "unsupportedPayload" not in inst, "unavailable AIR payload")
            tag, t = inst["tag"], ty(inst["type"])
            reg = f"(.reg {idx})"
            rest = body[pos+1:]

            def ref(key):
                v = inst[key]
                if v["kind"] == "instruction":
                    require(v["index"] in values, "out-of-scope AIR reference")
                    return values[v["index"]]
                require(v["kind"] == "constant", "expected AIR integer")
                k = ty(v["type"])
                x = v["value"]
                require(k in ("i8", "i32", "i64") and type(x) is int and
                        0 <= x < 2 ** int(k[1:]), "bad AIR literal")
                return k, f"(.lit {x})"

            def finish(term):
                blocks.append(f"⟨{label}, [\n    " + ",\n    ".join(ops) + f"], {term}⟩")

            if idx < len(params):
                require(tag == "arg" and params[idx] == t and inst["zirParameterIndex"] == idx,
                        "unexpected AIR argument")
            elif tag == "block":
                require(t == "void" and rest, "AIR block requires a void continuation")
                walk(inst["body"], label, ops, values.copy(), {**targets, idx: ("br", rest[0])})
                return walk(rest, rest[0], [], values, targets)
            elif tag == "loop":
                require(t == "noreturn" and not rest, "unexpected loop continuation")
                header = inst["body"][0]
                finish(f".jump {header}")
                return walk(inst["body"], header, [], values, {**targets, idx: ("repeat", header)})
            elif tag in ("br", "repeat", "ret", "cond_br"):
                require(t == "noreturn" and not rest, "nonterminal AIR branch")
                if tag == "cond_br":
                    k, c = ref("condition")
                    yes, no = inst["thenBody"], inst["elseBody"]
                    require(k == "bool" and yes and no, "bad branch")
                    finish(f".branch {c} {yes[0]} {no[0]}")
                    walk(yes, yes[0], [], values.copy(), targets)
                    return walk(no, no[0], [], values.copy(), targets)
                require(tag == "repeat" or inst["operand"] == {"kind": "unit"}, "expected void")
                if tag == "ret":
                    return finish(".ret none")
                target = targets.get(inst["target"])
                require(target and target[0] == tag, "invalid AIR jump")
                return finish(f".jump {target[1]}")
            elif tag == "alloc":
                require(inst["allocationKind"] == "stack" and isinstance(t, tuple)
                        and t[:2] == ("one", False) and not targets, "unsupported alloca")
                ops.append(f".alloc {idx} {lean_type(t[2])}")
            elif tag in ("bit_cast", "ptr_cast"):
                old, reg = ref("operand")
                require(old == t or (tag == "ptr_cast" and isinstance(old, tuple)
                        and t == (old[0], True, old[2])), "nontrivial AIR cast")
            elif tag == "load":
                a, ptr = ref("operand")
                require(isinstance(a, tuple) and a[0] == "one" and a[2] == t, "bad AIR load")
                ops.append(f".load {idx} {lean_type(t)} {ptr}")
            elif tag == "store":
                a, ptr = ref("lhs")
                k, v = ref("rhs")
                require(a == ("one", False, k) and t == "void", "bad AIR store")
                ops.append(f".store {lean_type(k)} {v} {ptr}")
                continue
            elif tag == "ptr_elem_ptr":
                a, ptr = ref("lhs")
                k, i = ref("rhs")
                require(isinstance(a, tuple) and a[0] == "many" and a[2] == "i8" and
                        t == ("one", a[1], "i8") and k == "i64", "bad AIR byte index")
                ops.append(f".offset {idx} {ptr} {i}")
            else:
                names = {"add": "add", "add_wrap": "add", "sub": "sub", "sub_wrap": "sub",
                         "mul": "mul", "mul_wrap": "mul", "cmp_lt": "ult", "cmp_lte": "ule",
                         "cmp_eq": "eq", "cmp_neq": "ne"}
                require(tag in names, "unsupported structured AIR instruction " + tag)
                k, x = ref("lhs")
                j, y = ref("rhs")
                result = "bool" if tag.startswith("cmp_") else k
                require(j == k and k in ("i8", "i32", "i64") and t == result, "bad AIR operation")
                nuw = "true" if tag in ("add", "sub", "mul") else "false"
                ops.append(f".binary {idx} .{names[tag]} {k[1:]} {nuw} {x} {y}")
            values[idx] = t, reg
        raise ValueError("missing AIR terminator")

    walk(d["body"], 0, [], {}, {})
    for i, inst in enumerate(table):
        if i not in seen:
            require(inst["index"] == i and inst["payloadVisited"] is False and
                    inst["reason"] == "outside-decoded-body-closure", "unexpected AIR payload")
    return ("Zag.Fn := ⟨[" + ", ".join(map(lean_type, params)) + "], .void, [\n  " +
            ",\n  ".join(blocks) + "]⟩")
