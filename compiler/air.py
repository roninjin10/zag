"""Admission of scalar and structured AIR from the pinned Zean patch."""

import hashlib
import json
from .capture import require
from .structured import lower


def digest(data):
    return hashlib.sha256(data).hexdigest()


def admit(directory, name, source):
    try:
        return decode(directory, name, source)
    except (KeyError, TypeError, AttributeError, IndexError, RecursionError) as exc:
        raise ValueError(f"invalid or unsupported AIR for {name}: {exc}") from exc


def decode(directory, name, source):
    fqn = "unit." + name
    record = (directory / (digest(fqn.encode()) + ".json")).read_bytes()
    d = json.loads(record)
    require(d["schema"] == "oksolc.fresh-air.v3" and
            d["capturePoint"] == "after-sema-before-legalize" and d["name"] == fqn,
            "wrong AIR schema, phase or specialization")
    require(d["sourceSha256"] == digest(source), "AIR source mismatch")
    cfg = d["configuration"]
    for k, v in {"optimize": "ReleaseFast", "isTest": False, "useLlvm": True,
                 "arch": "aarch64", "os": "macos", "pointerBits": 64,
                 "endianness": "little", "objectFormat": "macho"}.items():
        require(cfg[k] == v, "unexpected AIR target " + k)
    sig = d["signature"]
    require(sig["callingConvention"] == {"aarch64_aapcs_darwin": {"incoming_stack_alignment": None}}
            and not sig["varArgs"] and not sig["genericInstance"] and not sig["noaliasBits"],
            "unsupported AIR calling convention")
    if sig["returnType"] == {"kind": "void"}:
        return lower(d), digest(record)
    word = {"kind": "int", "bits": 32, "signedness": "unsigned"}
    nargs = len(sig["parameters"])
    require(sig["parameters"] == [word] * nargs and sig["returnType"] == word,
            "AIR expects a non-generic u32 function")
    insts, body = d["instructions"], d["body"]
    require(body == list(range(len(insts))) and len(body) > nargs, "unsupported AIR graph")
    steps = []
    for i, inst in enumerate(insts):
        require(inst["index"] == i and inst["payloadVisited"] is True and
                "unsupportedPayload" not in inst, "incomplete AIR payload")

        def ref(key):
            val = inst[key]
            require(val["kind"] == "instruction" and type(val["index"]) is int and
                    0 <= val["index"] < i, "expected a preceding AIR operand")
            return val["index"]

        if i < nargs:
            require(inst["tag"] == "arg" and inst["zirParameterIndex"] == i
                    and inst["type"] == word, "bad AIR argument")
        elif i == len(insts) - 1:
            require(inst["tag"] == "ret" and inst["type"] == {"kind": "noreturn"},
                    "expected AIR return")
            result = ref("operand")
        else:
            tags = {"add_wrap": "add", "sub_wrap": "sub", "mul_wrap": "mul"}
            require(inst["tag"] in tags and inst["type"] == word, "unsupported scalar AIR instruction")
            steps.append(f"⟨.{tags[inst['tag']]}, {ref('lhs')}, {ref('rhs')}⟩")
    return f"Zag.Air := ⟨{nargs}, [{', '.join(steps)}], {result}⟩", digest(record)
