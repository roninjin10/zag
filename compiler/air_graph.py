"""Admit a closed graph of structured AIR, in DFS postorder.

The exporter is trusted to describe the compiled bodies. Source hashes bind
records to inputs. Copy operations require anchored lengths. Other source
validity metadata is diagnostic. Admission alone makes no safety claim.
"""
import json
from pathlib import Path
import re

from .air import digest
from .capture import Unsupported, require


_VERSION = dict(major=15, minor=0, patch=0, pre=None, build=None)
_CONFIG = {
    "optimize": "ReleaseFast", "useLlvm": True, "isTest": False, "arch": "aarch64",
    "pointerBits": 64, "endianness": "little", "cpu": "apple_m1",
    "cpuFeatures": [15217998721715564, 3497197186952106128, 527765581767758,
                    9493940407973740928, 1905152, 0],
    "os": "macos", "osVersionRange": {"semver": {"min": _VERSION, "max": _VERSION}},
    "abi": "none", "objectFormat": "macho",
}
_C_ABI = {"aarch64_aapcs_darwin": {"incoming_stack_alignment": None}}
_COMPARE = {"cmp_eq", "cmp_neq", "cmp_lt", "cmp_lte", "cmp_gt", "cmp_gte"}
_BINARY = {"add", "sub", "mul", "add_wrap", "sub_wrap", "mul_wrap", "div_trunc",
           "bit_and", "bit_or", "xor", "shl", "shr", "min"}
DIRECT_CALLS = {"call", "call_never_tail", "call_never_inline"}
DEBUG_ONLY = {"dbg_stmt", "dbg_var_val", "dbg_var_ptr", "dbg_arg_inline"}
_TERMINATORS = {"cond_br", "switch_br", "loop", "repeat", "br", "ret"}
_PAYLOAD = {
    "memcpy": "lhs rhs copyLengths", "memmove": "lhs rhs copyLengths",
    **dict.fromkeys(DEBUG_ONLY, "debugOnly"),
    "arg": "zirParameterIndex", "alloc": "allocationKind", **dict.fromkeys(DIRECT_CALLS, "callee arguments"),
    "block": "body", "loop": "body", "repeat": "target", "br": "target operand",
    "cond_br": "condition thenBody elseBody", "switch_br": "operand cases elseBody",
    **dict.fromkeys(("ret", "bit_cast", "int_cast", "ptr_cast", "not", "load", "slice_len",
                    "slice_ptr", "ptr_slice_len_ptr", "byte_swap", "wrap_optional", "optional_payload",
                    "is_non_null", "is_null"),
                    "operand"),
    **dict.fromkeys(_COMPARE | _BINARY | {"store", "ptr_elem_ptr", "ptr_add", "slice",
                                          "slice_elem_val", "slice_elem_ptr"}, "lhs rhs"),
}


def _fields(obj, fields):
    require(isinstance(obj, dict) and obj.keys() == set(fields.split()),
            f"expected AIR fields {fields}")


def _array(items):
    require(isinstance(items, list), "expected AIR array")
    return items


def _object(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate AIR field")
    return obj


def _same(a, b):
    # Python equality alone conflates JSON true with 1 and false with 0.
    return json.dumps(a, sort_keys=True) == json.dumps(b, sort_keys=True)


def _layout(size, alignment):
    return {"kind": "abi", "bytes": size, "alignment": alignment}


def _type(raw):
    """Return an unambiguous type key after checking layout and qualifiers."""
    kind = raw["kind"]
    if kind in ("void", "noreturn", "bool"):
        _fields(raw, "kind")
        return kind
    if kind == "int":
        _fields(raw, "kind bits signedness")
        bits = raw["bits"]
        require(type(bits) is int and 1 <= bits <= 256
                and raw["signedness"] in ("signed", "unsigned"), "unsupported AIR integer")
        return raw["signedness"][0] + str(bits)
    if kind == "optionalScalar":
        _fields(raw, "kind child layout")
        require(_type(raw["child"]) == "u8" and _same(raw["layout"], _layout(2, 1)),
                "expected optional byte")
        return "?u8"
    if kind == "array":
        _fields(raw, "kind length child layout sentinel")
        n = raw["length"]
        require(type(n) is int and 0 < n <= 4096 and _type(raw["child"]) == "u8" and
                raw["sentinel"] is None and _same(raw["layout"], _layout(n, 1)), "unsupported AIR array")
        return "array", n, "u8"
    require(kind == "pointer", "unsupported AIR type")
    _fields(raw, "kind child flags layout pointeeLayout sentinel")
    f = raw["flags"]
    size, const, child = f["size"], f["isConst"], _type(raw["child"])
    require(size in ("one", "many", "slice") and type(const) is bool
            and _same(f, dict(size=size, isConst=const, alignment=None, isVolatile=False,
                              allowZero=False, addressSpace="generic", vectorIndex=None,
                              hostSizeBytes=0, bitOffset=0)) and raw["sentinel"] is None,
            "unsupported AIR pointer flags")
    if isinstance(child, tuple):
        require(size == "one" and child[0] in ("many", "slice", "array"),
                "unsupported nested AIR pointer")
        n = {"many": 8, "slice": 16, "array": child[1]}[child[0]]
        alignment = 1 if child[0] == "array" else 8
    else:
        require(child in ("u8", "u16", "u32", "u64", "u128", "u256"), "unsupported pointee")
        n = int(child[1:]) // 8
        alignment = min(n, 16)
    require(_same(raw["layout"], _layout(16 if size == "slice" else 8, 8))
            and _same(raw["pointeeLayout"], _layout(n, alignment)), "wrong AIR pointer layout")
    return size, const, child


def _pointer(t, size):
    return isinstance(t, tuple) and t[0] == size


def _integer(t):
    return isinstance(t, str) and t.startswith(("s", "u"))


def _ref(v, scope):
    if v["kind"] == "instruction":
        _fields(v, "kind index")
        idx = v["index"]
        require(type(idx) is int and idx in scope, "non-dominating AIR operand")
        return scope[idx]
    if v["kind"] == "unit":
        _fields(v, "kind")
        return "void"
    if v["kind"] == "optionalValue":
        _fields(v, "kind type payload")
        val = v["payload"]
        require(_type(v["type"]) == "?u8" and (val is None or
                (val["kind"] == "constant" and _ref(val, {}) == "u8")), "invalid optional byte")
        return "?u8"
    if v["kind"] == "bytes":
        _fields(v, "kind type data")
        t, data = _type(v["type"]), _array(v["data"])
        require(_pointer(t, "array") and len(data) == t[1] and
                all(type(b) is int and 0 <= b <= 255 for b in data), "invalid AIR byte literal")
        return t
    _fields(v, "kind type value")
    t, n = _type(v["type"]), v["value"]
    require(v["kind"] == "constant" and type(n) is int and (t == "bool" or _integer(t)),
            "unsupported AIR constant")
    bits = 1 if t == "bool" else int(t[1:])
    lo = -(1 << (bits - 1)) if t.startswith("s") else 0
    require(lo <= n < lo + (1 << bits), "out-of-range AIR constant")
    return t


def _operation(tag, t, a, b=None):
    if tag == "wrap_optional":
        return a == "u8" and t == "?u8"
    if tag == "optional_payload":
        return a == "?u8" and t == "u8"
    if tag in ("is_non_null", "is_null"):
        return a == "?u8" and t == "bool"
    if tag == "load":
        return _pointer(a, "one") and a[2] == t
    if tag == "store":
        return a == ("one", False, b) and t == "void"
    if tag == "ptr_cast":
        if _pointer(a, "one") and _pointer(a[2], "array") and _pointer(t, "many"):
            return (not a[1] or t[1]) and t[2] == "u8"
        return isinstance(a, tuple) and a[0] != "array" and t == (a[0], True, a[2])
    if tag == "ptr_slice_len_ptr":
        return _pointer(a, "one") and _pointer(a[2], "slice") and t == ("one", True, "u64")
    if tag == "slice_ptr":
        return _pointer(a, "slice") and t == ("many", a[1], a[2])
    if tag == "bit_cast" and _pointer(a, "array"):
        return t == f"u{8*a[1]}"
    if tag == "byte_swap":
        return _integer(t) and t == a and int(t[1:]) % 8 == 0
    if tag in ("ptr_elem_ptr", "ptr_add", "slice"):
        size = {"ptr_elem_ptr": "one", "ptr_add": "many", "slice": "slice"}[tag]
        return _pointer(a, "many") and b == "u64" and t == (size, a[1], a[2])
    if tag == "slice_len":
        return _pointer(a, "slice") and t == "u64"
    if tag == "slice_elem_ptr":
        return _pointer(a, "slice") and b == "u64" and t == ("one", a[1], a[2])
    if tag == "slice_elem_val":
        return _pointer(a, "slice") and b == "u64" and a[2] == t
    if tag == "not":
        return a == t == "bool"
    if not _integer(a):
        return False
    if tag == "bit_cast":
        return _integer(t) and a[1:] == t[1:]
    if tag == "int_cast":
        return a.startswith("u") and _integer(t) and t.startswith("u")
    if tag in _COMPARE:
        return a == b and t == "bool"
    if tag in ("shr", "shl"):
        return a == t and a.startswith("u") and b == f"u{(int(a[1:]) - 1).bit_length()}"
    return tag in _BINARY and a == b == t and a.startswith("u")


def _signature(d):
    sig = d["signature"]
    _fields(sig, "callingConvention genericInstance varArgs noaliasBits parameters returnType")
    require(sig["callingConvention"] in ({"auto": {}}, _C_ABI)
            and sig["genericInstance"] is False and sig["varArgs"] is False
            and type(sig["noaliasBits"]) is int and sig["noaliasBits"] == 0,
            "unsupported AIR signature")
    params = [_type(p) for p in _array(sig["parameters"])]
    result = _type(sig["returnType"])
    require(all(not _pointer(t, "array") for t in [*params, result]), "array across AIR function boundary")
    require("noreturn" not in [*params, result] and "void" not in params
            and not _pointer(result, "one"), "unsupported AIR parameter or result")
    return params, result


def _check_body(d, visit):
    params, result = _signature(d)
    table, seen, jumps = _array(d["instructions"]), set(), set()
    require(_array(d["body"])[:len(params)] == list(range(len(params))), "bad AIR arguments")

    def walk(body, scope, targets):
        # Only prior definitions on this lexical path dominate. A block result
        # enters the outer scope *after* all its branches have been checked.
        require(_array(body), "empty AIR body")
        for pos, idx in enumerate(body):
            require(type(idx) is int and 0 <= idx < len(table) and idx not in seen,
                    "duplicate or invalid AIR instruction index")
            seen.add(idx)
            i = table[idx]
            tag = i["tag"]
            require(i["payloadVisited"] is True and tag in _PAYLOAD, f"unsupported AIR {tag}")
            _fields(i, "index tag type payloadVisited " + _PAYLOAD[tag])
            t = _type(i["type"])
            require((tag in _TERMINATORS) == (pos == len(body) - 1) == (t == "noreturn"),
                    "missing or misplaced AIR terminator")
            if idx < len(params) or tag == "arg":
                require(tag == "arg" and idx < len(params) and t == params[idx]
                        and type(i["zirParameterIndex"]) is int and i["zirParameterIndex"] == idx,
                        "bad AIR argument")
            elif tag in DEBUG_ONLY:
                require(i["debugOnly"] is True and t == "void", "expected a debug-only AIR instruction")
            elif tag in ("block", "loop"):
                walk(i["body"], scope.copy(), {**targets, idx: (tag, t)})
                require(tag != "block" or idx in jumps, "AIR block has no continuation")
            elif tag in ("br", "repeat"):
                target = i["target"]
                require(type(target) is int and target in targets, "bad AIR target")
                dest = ("block", _ref(i["operand"], scope)) if tag == "br" else ("loop", "noreturn")
                require(targets[target] == dest, "wrong AIR branch target or result")
                jumps.add(target)
            elif tag == "ret":
                require(_ref(i["operand"], scope) == result, "wrong AIR return type")
            elif tag == "cond_br":
                require(_ref(i["condition"], scope) == "bool", "bad AIR condition")
                walk(i["thenBody"], scope.copy(), targets)
                walk(i["elseBody"], scope.copy(), targets)
            elif tag == "switch_br":
                key = _ref(i["operand"], scope)
                require(_integer(key) and _array(i["cases"]), "bad AIR switch")
                ranges = []
                for case in i["cases"]:
                    _fields(case, "ranges body")
                    require(_array(case["ranges"]), "empty AIR switch case")
                    for pair in case["ranges"]:
                        lo, hi = _array(pair)
                        require(_ref(lo, {}) == _ref(hi, {}) == key and lo["value"] <= hi["value"],
                                "bad AIR switch range")
                        ranges.append((lo["value"], hi["value"]))
                    walk(case["body"], scope.copy(), targets)
                ranges.sort()
                require(all(a[1] < b[0] for a, b in zip(ranges, ranges[1:])),
                        "overlapping AIR switch ranges")
                walk(i["elseBody"], scope.copy(), targets)
            elif tag in DIRECT_CALLS:
                callee = i["callee"]
                _fields(callee, "kind identity")
                require(callee["kind"] == "function", "expected direct AIR call")
                identity = callee["identity"]
                _fields(identity, "name sourceFile sourceSha256")
                target = visit(identity["name"])
                require(all(identity[k] == target[k] for k in identity), "AIR call identity mismatch")
                args, ret = _signature(target)
                require([_ref(v, scope) for v in _array(i["arguments"])] == args and t == ret,
                        "AIR call signature mismatch")
            elif tag in ("memcpy", "memmove"):
                # Both source lengths must still be attached to the exact
                # slices consumed by this operation, even after AIR lowering.
                lengths = i["copyLengths"]
                _fields(lengths, "destination source")
                lhs, rhs = _ref(i["lhs"], scope), _ref(i["rhs"], scope)
                require(t == "void" and lhs == ("slice", False, "u8") and
                        _pointer(rhs, "many") and rhs[2] == "u8" and
                        d["sourceValidity"].get("copyLengthsAnchored") is True,
                        "unsupported AIR copy or missing length anchor")
                src = table[i["rhs"]["index"]]
                require(src["tag"] == "slice_ptr", "expected a slice-backed copy source")
                for side, original in (("destination", i["lhs"]), ("source", src["operand"])):
                    ref = lengths[side]
                    require(_ref(ref, scope) == "u64" and ref["kind"] == "instruction",
                            "expected AIR slice length")
                    length = table[ref["index"]]
                    require(length["tag"] == "slice_len" and _same(length["operand"], original),
                            "copy length does not belong to operand")
            elif tag == "alloc":
                require(i["allocationKind"] == "stack" and _pointer(t, "one") and not t[1],
                        "unsupported AIR allocation")
            elif tag == "store" and i["rhs"].get("kind") == "undefined":
                _fields(i["rhs"], "kind type")
                ptr = _ref(i["lhs"], scope)
                elem = _type(i["rhs"]["type"])
                require(_integer(elem) and _operation("store", t, ptr, elem)
                        and table[i["lhs"]["index"]]["tag"] == "alloc",
                        "undefined only supported for a private scalar stack cell")
            else:
                operands = [_ref(i[k], scope) for k in _PAYLOAD[tag].split()]
                require(_operation(tag, t, *operands), f"ill-typed AIR {tag}")
            if t not in ("void", "noreturn"):
                scope[idx] = t

    walk(d["body"], {}, {})
    for idx, i in enumerate(table):
        require(type(i["index"]) is int and i["index"] == idx, "wrong AIR table index")
        if idx not in seen:
            _fields(i, "index tag payloadVisited unsupportedPayload reason")
            require(isinstance(i["tag"], str) and i["payloadVisited"] is False
                    and i["unsupportedPayload"] is True and i["reason"] == "outside-decoded-body-closure",
                    "unexpected AIR outside body closure")


def load(directory: Path, files: dict[str, bytes], roots: list[str], *,
         allow_cycles=False, focus_config=None, indexed=False) -> dict[str, dict]:
    """Read only the named roots and their direct/transitive call targets."""
    graph, active, declarations = {}, {}, set()
    focused = focus_config is not None
    config = _CONFIG
    require(not indexed or focused, "function indices require a native capture")
    schema = "oksolc.fresh-air.v3"
    if focused:
        schema = "zag.air-focus.v2" if indexed else "zag.air-focus.v1"
        # No CPU-specific primitives are admitted. ABI, integer widths,
        # endianness and each memory layout remain checked independently.
        config = {**_CONFIG, **{k: focus_config[k] for k in ("cpu", "cpuFeatures", "osVersionRange")}}
        require(_same(focus_config, config), "unsupported focused AIR target")

    def visit(name):
        pattern = r".+\.[A-Za-z_]\w*" if focused else r"(?:[\w-]+\.)+[A-Za-z_]\w*"
        if indexed:
            pattern += r"#(?:0|[1-9][0-9]*)"
        require(isinstance(name, str) and name.isprintable() and re.fullmatch(pattern, name, re.ASCII),
                "invalid AIR function name")
        if name in graph:
            return graph[name]
        if name in active:
            require(allow_cycles, f"recursive AIR call to {name}")
            # Only the signature and identity are available on a backedge.
            # The outer invocation still validates the entire body.
            return active[name]
        path = directory / (digest(name.encode()) + ".json")
        require(path.is_file() and not path.is_symlink(), f"missing AIR definition for {name}")
        require(path.stat().st_size, f"empty AIR record for {name}. Capture with fresh Zig caches")
        d = json.loads(path.read_bytes(), object_pairs_hook=_object)
        _fields(d, "schema capturePoint name sourceFile sourceSha256 sourceDeclarationNode "
                "configuration signature sourceOperationTags sourceValidityConditionsPreserved "
                "sourceValidity body bodyTraversal instructions")
        require(d["schema"] == schema and d["name"] == name
                and d["capturePoint"] == "after-sema-before-legalize"
                and d["bodyTraversal"] == "supported-structured-containers-only",
                "wrong AIR schema, phase or identity")
        source, node = d["sourceFile"], d["sourceDeclarationNode"]
        require(source in files and name.startswith(source.removesuffix(".zig").replace("/", ".") + ".")
                and d["sourceSha256"] == digest(files[source]),
                f"AIR source mismatch for {name}")
        require(type(node) is int and node > 0 and (source, node) not in declarations,
                "invalid or duplicate AIR declaration")
        declarations.add((source, node))
        require(_same(d["configuration"], config), "unexpected AIR configuration")
        validity = d["sourceValidity"]
        if "copyLengthsAnchored" in validity:
            require(validity["copyLengthsAnchored"] is True, "unanchored copy lengths")
            _fields(validity, "schema coverage complete slices copyLengthsAnchored")
        else:
            _fields(validity, "schema coverage complete slices")
        require(validity["schema"] == "oksolc.source-validity.v1"
                and validity["coverage"] == "runtime-slice-results"
                and type(validity["complete"]) is bool and isinstance(validity["slices"], list)
                and type(d["sourceValidityConditionsPreserved"]) is bool
                and all(isinstance(tag, str) for tag in _array(d["sourceOperationTags"])),
                "unexpected AIR source metadata")
        active[name] = d
        _check_body(d, visit)
        del active[name]
        graph[name] = d
        return d

    try:
        require(_array(roots) and len(roots) == len(set(roots)), "expected distinct AIR roots")
        for root in roots:
            visit(root)
    except (OSError, ValueError, KeyError, TypeError, RecursionError) as exc:
        raise Unsupported(f"invalid AIR graph: {exc}") from exc
    return graph
