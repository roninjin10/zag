"""Project the closed constructor syntax shared by both decoders into Zag data.

Consume the entire normalized definition. Unknown constructors are errors, even
in a block the user's proof library never visits.
"""
import re

from .capture import require


TYPES = {"(.int 8)": ".byte", "(.int 32)": ".u32word", "(.int 64)": ".u64word",
         "(.ptr true)": ".readonly", "(.ptr false)": ".ptr", ".void": ".unit"}


def record(**fields):
    return ".{" + ", ".join(f".{k} = {v}" for k, v in fields.items()) + "}"


def array(items):
    return "&.{" + ", ".join(items) + "}"


def operand(x):
    m = re.fullmatch(r"\(\.(reg|lit) (\d+)\)", x)
    require(m, "bad reflected operand")
    return record(**{m[1]: m[2]})


def instruction(s):
    parts = re.findall(r"\([^()]*\)|[^() ]+", s)
    require(" ".join(parts) == s, "bad reflected instruction")
    match parts:
        case [".alloc", d, t]:
            return record(tag=".alloc", result=d, ty=TYPES[t])
        case [".load", d, t, a]:
            return record(tag=".load", result=d, ty=TYPES[t], lhs=operand(a))
        case [".store", t, v, a]:
            return record(tag=".store", ty=TYPES[t], lhs=operand(v), rhs=operand(a))
        case [".offset", d, a, b]:
            return record(tag=".offset", result=d, lhs=operand(a), rhs=operand(b))
        case [".extend", d, bits, a]:
            return record(tag=".extend", result=d, bits=bits, lhs=operand(a))
        case [".binary", d, op, bits, nuw, a, b]:
            return record(tag=".binary", result=d, op=op, bits=bits, nuw=nuw,
                          lhs=operand(a), rhs=operand(b))
        case _:
            raise ValueError("unrecognized reflected instruction")


def block(s):
    m = re.fullmatch(r"⟨(\d+), \[(.*?)\], (.*?)⟩", s)
    require(m, "bad reflected block")
    label, body, end = m.groups()
    ins = array(instruction(x) for x in body.strip().split(", ") if x)
    if end == ".ret none":
        exit_op = record(ret="null")
    elif ret := re.fullmatch(r"\.ret \(some (.*)\)", end):
        exit_op = record(ret=operand(ret[1]))
    elif jump := re.fullmatch(r"\.jump (\d+)", end):
        exit_op = record(jump=jump[1])
    elif br := re.fullmatch(r"\.branch (.*) (\d+) (\d+)", end):
        exit_op = record(branch=record(condition=operand(br[1]), yes=br[2], no=br[3]))
    else:
        raise ValueError("unrecognized reflected terminator")
    return record(label=label, instructions=ins, exit=exit_op)


def describe(key, definition, words=None):
    def bind(ty, **data):
        return f'pub const {key}: z.{ty} = ' + record(name=f'"{key}"', **data) + ";"

    if words is not None:
        return bind("Text", words=array(map(hex, words)))
    s = " ".join(definition.split())
    if m := re.fullmatch(r"Zag.Air := ⟨(\d+), \[(.*)\], (\d+)⟩", s):
        body = []
        for step in re.split(r", (?=⟨)", m[2]) if m[2] else []:
            op = re.fullmatch(r"⟨(\.\w+), (\d+), (\d+)⟩", step)
            require(op, "bad reflected AIR")
            body.append(record(op=op[1], lhs=op[2], rhs=op[3]))
        return bind("Air", arity=m[1], body=array(body), result=m[3])
    m = re.fullmatch(r"Zag.Fn := ⟨\[(.*?)\], (.*?), \[ (.*)\]⟩", s)
    require(m, "bad reflected function")
    params = array(TYPES[t] for t in m[1].split(", ") if t)
    blocks = array(block(b) for b in re.split(r", (?=⟨)", m[3]))
    return bind("Code", params=params, result=TYPES[m[2]], blocks=blocks)
