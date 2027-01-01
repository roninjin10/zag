"""Generate path conditions directly from Guillotine's unmodified Zig frame.

A modular verification-condition generator. Every pointer-bearing procedure
gets its own body check. At calls we check the entry predicate before using
the callee's frame condition. Integer payloads read from memory can be
arbitrary on every read. No decoding, evaluation, or exploration of bytecode.
"""
from collections import Counter
from dataclasses import dataclass, field
from itertools import count
import re

from .capture import require
from .frame_syntax import Reader, module, SHARED, Node

CORE = ("verified_evm.zig", "verified_evm_mem.zig", "verified_evm_ops.zig", "verified_ops.zig")
REGS = ("pc", "sp", "gas", "mem_len", "mem_cap", "code_len", "calldata_len",
        "returndata_len", "out_offset", "out_size")
WIDTH = {"u8": 8, "u32": 32, "u64": 64, "usize": 64, "u256": 256}
LIMIT = 0xffffff
MAX = 2**64 - 1
BYTE = "[*]u8"
CONST = "[*]const u8"
REG = "[*]u64"
STACK = "[*]u256"
FRAME = (REG, STACK, BYTE, CONST, CONST, CONST, CONST)
# The memory steps never push. The data step may push exactly one word,
# unless already at the limit. 1024 - (1023 - sp) uses Nat subtraction
# and is min(sp+1, 1024) for every legal incoming height.
STEP_SPACE = {"stepMemory":"r1", "stepMcopy":"r1", "stepDataOps":"(1024 - (1023 - r1))"}
STEP = ("stepArithBasic", "stepArithExt", "stepCmpBitwise", "stepStack",
        "stepControlFlow", "stepMcopy", "stepMemory", "stepDataOps")
# Summaries are positional. A rename or reorder cannot change the reference
# to a formal parameter in a path predicate.
ABI = {
    "evmStep": ("regs stack mem code valid_jd calldata returndata", FRAME),
    "evmRun": ("regs stack mem code valid_jd calldata returndata", FRAME),
    "markJumpDests": ("code code_len valid_jd", (CONST, "u64", BYTE)),
    "stepStack": ("op regs stack code", ("u8", REG, STACK, CONST)),
    "stepControlFlow": ("op regs stack valid_jd", ("u8", REG, STACK, CONST)),
    "stepMemory": ("op regs stack mem", ("u8", REG, STACK, BYTE)),
    "stepMcopy": ("regs stack mem", (REG, STACK, BYTE)),
    "stepDataOps": ("op regs stack mem code calldata returndata", ("u8", REG, STACK, BYTE, CONST, CONST, CONST)),
    "haltError": ("regs status", (REG, "u8")),
    "chargeGas": ("regs cost", (REG, "u64")),
    "chargeGasAndGrowMem": ("regs mem base_cost offset size", (REG, BYTE, "u64", "u256", "u256")),
    "loadBeWord": ("buf buf_len start n", (CONST, "u64", "u64", "u64")),
    "storeBeWord": ("mem offset value", (BYTE, "u64", "u256")),
    "memmoveBytes": ("mem dst_off src_off size", (BYTE, "u64", "u64", "u64")),
    "copyFromBufZeroPadded": ("dst dst_off src src_len src_off size",
                              (BYTE, "u64", CONST, "u64", "u256", "u64")),
    **{name: ("op regs stack", ("u8", REG, STACK)) for name in STEP[:3]},
}
RESULTS = {"chargeGas": "bool", "loadBeWord": "u256",
           **{k: "void" for k in ("markJumpDests", "storeBeWord", "memmoveBytes", "copyFromBufZeroPadded")}}
NEG = {"<": ">=", "<=": ">", ">": "<=", ">=": "<", "==": "!=", "!=": "=="}


def load(files):
    funcs, modules = {}, {}
    for path in CORE:
        fs, modules[path] = module(files[path], path, path != CORE[-1])
        require(not funcs.keys() & fs.keys(), "ambiguous function in frame")
        funcs.update(fs)
    # Resolve the actual register layout, imported aliases and status codes.
    base, mem, ops, shared = (modules[p] for p in CORE)
    for scope, key, path in ((base, "mem_ops", CORE[1]), (base, "evm_ops", CORE[2]),
                             (mem, "verified_ops", CORE[3]), (mem, "evm_ops", CORE[2]),
                             (ops, "verified_ops", CORE[3])):
        require(scope[key] == f'@import("{path}")', f"unexpected import {key}")
    constants = {"true": "1", "false": "0", "stack_limit": "1024"}
    for i, key in enumerate(REGS + ("count",)):
        name = "reg_" + key
        require(mem[name] == str(i), f"frame register layout changed at {name}")
        constants[name] = str(i)
    require(mem["stack_limit"] == "1024", "stack limit differs from caller")
    for key in ["stack_limit", "Status", "haltError", "chargeGas", "loadBeWord",
                *("reg_" + r for r in REGS + ("count",))]:
        require(base[key] == "mem_ops." + key, f"unresolved alias {key}")
    status = mem["Status"]
    require(re.fullmatch(r"struct\{(?:pubconst\w+:u8=\d+;)+\}", status), "unsupported status layout")
    constants.update({"Status." + k: v for k, v in re.findall(r"pubconst(\w+):u8=(\d+);", status)})
    require(constants["Status.running"] == "0", "expected zero running status")
    for name, (keys, types) in ABI.items():
        f = funcs[name]
        require(f.params == tuple(zip(keys.split(), types, strict=True))
                and f.result == RESULTS.get(name, "u8"), f"changed call interface: {name}")
    require({k for k, f in funcs.items() if any("[*]" in t for _, t in f.params)} == set(ABI),
            "all pointer functions must have a verified frame rule")
    require(SHARED <= funcs.keys(), "incomplete shared support module")
    codes = [int(v) for k, v in constants.items() if k.startswith("Status.")]
    require(len(set(codes)) == len(codes) and max(codes) <= 255, "distinct u8 status codes required")
    return funcs, constants


def scalar_calls(f, name):
    """Establish the empty pointer footprint of transitive scalar leaves.

    The result of any such call is abstracted, never used as an address
    without a separate bound. Reject memory operations and indirect calls.
    """
    require(f.result in (*WIDTH, "bool") and all(t in WIDTH for _, t in f.params),
            f"{name}: expected scalar arguments")
    ts = [t for t, _ in f.body]
    require(not set(ts).intersection(("[", "]", ".*", "asm", "undefined", "unreachable",
                                      "defer", "try", "catch", "threadlocal")),
            f"{name}: expected an effect-free scalar body")
    calls = set()
    for i, t in enumerate(ts):
        if t.startswith("@"):
            require(t in ("@as", "@bitCast", "@intCast", "@min", "@max"), f"{name}: unsupported {t}")
        if t in ("&", "*"):
            require(i and (re.fullmatch(r"\w+", ts[i-1]) or ts[i-1] == ")")
                    and ts[i-1] not in ("return", "else"), f"{name}: expected a binary operator")
        if t == ".":
            require(ts[i-1] in ("verified_ops", "evm_ops", "std", "math") and ts[i+1] != "*",
                    f"{name}: unrecognized projection")
        if t == "(" and i and re.fullmatch(r'[a-zA-Z_]\w*', ts[i-1]):
            target = ts[i-1]
            if target not in ("if", "while", "switch", "return", "else", "maxInt"):
                calls.add(target)
    return calls


@dataclass(frozen=True)
class Region:
    name: str
    length: str
    ty: str


@dataclass
class State:
    env: dict
    regs: dict
    facts: tuple = ()
    widths: dict = field(default_factory=dict)

    # Under-approximations of initialized prefixes (measured in elements).
    initialized: dict = field(default_factory=dict)

    def fork(self, *facts):
        return State(self.env.copy(), self.regs.copy(), self.facts + tuple(facts), self.widths.copy(), self.initialized.copy())


def relation(a, op, b):
    return f"{a} {op} {b}"


class Checker:
    def __init__(self, files, emit):
        self.fs, self.const = load(files)
        self._sink = emit
        self._emitted = 0
        self.return_spans = []
        self.calls = {}
        self.symbols = count()
        self.locations = {}
        self.returns = {}
        self.traces = {}
        self.entries, self.contracts = {}, {}

    def emit(self, *claim):
        self._sink(*claim)
        self._emitted += 1

    def need(self, s, line, kind, goal, *extra):
        self.emit(self.fn, line, kind, list(s.facts + extra), goal)

    def fresh(self, s, bits):
        key = f"v{next(self.symbols)}"
        s.facts += (f"{key} <= {2**bits-1}",)
        return key

    def start(self, name):
        f = self.fs[name]
        regs = {r: f"r{i}" for i, r in enumerate(REGS)}
        s = State({}, regs)
        lengths = {"regs": "10", "stack": STEP_SPACE.get(name, "1024"), "mem": "r4", "code": "r5",
                   "valid_jd": "r5", "calldata": "r6", "returndata": "r7",
                   "buf": "buf_len", "src": "src_len", "dst": "dst_len"}
        if name == "markJumpDests":
            lengths.update(code="code_len", valid_jd="code_len")
        for key, ty in f.params:
            if ty.startswith("["):
                s.env[key] = Region(key, lengths[key], ty)
            else:
                s.env[key] = key
                s.widths[key] = WIDTH[ty]
                s.facts += (f"{key} <= {2**WIDTH[ty] - 1}",)
        s.initialized = {k: v.length for k, v in s.env.items() if isinstance(v, Region)}
        if "regs" in s.env:
            for region, size in (("stack", "r1"), ("mem", "r3")):
                if region in s.env:
                    s.initialized[region] = size
        if name == "markJumpDests":
            s.initialized["valid_jd"] = "0"
        # The same predicates are obligations at calls. r4..r7 are immutable.
        if "regs" in s.env:
            s.facts += ("r1 <= 1024", "r3 <= r4", f"r4 <= {LIMIT}", f"r5 <= {LIMIT}",
                        "r6 <= 4294967295", "r7 <= 4294967295", f"r2 <= {MAX}")
            if name in STEP_SPACE:
                # Direct calls do not fetch an opcode. Reserve one pc
                # increment within the invariant used by shared helpers.
                s.facts += ("r0 <= r5 + 32",)
            else:
                s.facts += (("r0 < r5",) if name in STEP else ("r0 <= r5 + 33",))
        if name == "memmoveBytes":
            s.initialized["mem"] = "(src_off + size)"
            s.facts += ("src_off + size <= r4", "dst_off + size <= r4", f"r4 <= {LIMIT}")
        if name == "storeBeWord":
            s.initialized["mem"] = "0"
            s.facts += ("offset + 32 <= r4", f"r4 <= {LIMIT}")
        if name == "copyFromBufZeroPadded":
            s.initialized["dst"] = "0"
            s.facts += ("dst_off + size <= dst_len", f"dst_len <= {LIMIT}")
        if name == "loadBeWord":
            s.facts += ("n <= 32",)
        if name == "stepStack":
            return [s.fork("op == 80"), s.fork("op >= 95", "op <= 159")]
        return [s]

    def frame(self, s, line, kind):
        r = s.regs
        for goal in (f"{r['sp']} <= 1024", f"{r['mem_len']} <= r4"):
            self.need(s, line, kind, goal)

    def finish(self, s, line, result):
        self.returns[self.fn] += 1
        first = self._emitted
        self.postconditions(s, line, result)
        self.return_spans.append((self.fn, line, first, self._emitted))

    def postconditions(self, s, line, result):
        if self.fn == "markJumpDests":
            self.need(s, line, "bitmap fully initialized", f"code_len <= {s.initialized['valid_jd']}")
        if "regs" not in s.env:
            return
        self.frame(s, line, "exit invariant")
        if self.fn in STEP_SPACE:
            self.need(s, line, "step pc advance", f"{s.regs['pc']} <= r0 + 1")
            self.need(s, line, "step stack footprint", f"{s.regs['sp']} <= {STEP_SPACE[self.fn]}")
        for k, slot in (("stack", "sp"), ("mem", "mem_len")):
            if k in s.env:
                self.need(s, line, "initialized " + k + " on return", f"{s.regs[slot]} <= {s.initialized[k]}")
        if self.fn == "chargeGasAndGrowMem":
            for tag in ("ret", "revert"):
                self.need(s, line, "growth never publishes output", f"{result} != {self.const['Status.' + tag]}")
            self.need(s, line, "growth postcondition", f"offset + size <= {s.regs['mem_len']}",
                      f"{result} == 0", "size != 0")
        if self.fn in (*STEP, "evmStep", "evmRun"):
            for tag in ("ret", "revert"):
                self.need(s, line, tag + " initialized range",
                          f"{s.regs['out_offset']} + {s.regs['out_size']} <= {s.regs['mem_len']}",
                          f"{result} == {self.const['Status.' + tag]}")
            self.need(s, line, "running pc invariant", f"{s.regs['pc']} <= r5 + 33", f"{result} == 0")

    def access(self, s, line, name, idx, writing=False):
        region = s.env[name]
        require(isinstance(region, Region), f"{self.fn}:{line}: expected a buffer")
        require(not writing or region.ty != CONST, f"{self.fn}:{line}: read-only region")
        self.need(s, line, ("write " if writing else "read ") + region.name, f"{idx} < {region.length}")
        # Instantiate the same universal address lemma at every use. The
        # element bound above discharges its first premise. Valid allocation
        # supplies the second. End is exclusive for the last byte at MAX.
        width = {BYTE: 1, CONST: 1, REG: 8, STACK: 32}[region.ty]
        self.emit(self.fn, line, f"byte address {region.name} stride {width}",
                  ["index < capacity", f"base + capacity * {width} <= {MAX + 1}"],
                  f"base + (index + 1) * {width} <= {MAX + 1}")
        if not writing:
            self.need(s, line, "initialized read " + region.name, f"{idx} < {s.initialized[region.name]}")
        elif region.name == "stack":
            # A push at the old top extends the initialized prefix by one.
            # In-place updates below the top never shrink it.
            if idx == s.initialized["stack"]:
                s.initialized["stack"] = f"({idx} + 1)"
        if region.ty == REG:
            require(idx.isdigit() and int(idx) < 10, "nonconstant register")
            key = REGS[int(idx)]
            if writing:
                allowed = {"gas"}
                if self.fn == "chargeGasAndGrowMem":
                    allowed.add("mem_len")
                if self.fn in STEP or self.fn == "evmStep":
                    allowed.update(("sp", "pc", "out_offset", "out_size"))
                require(key in allowed, f"{self.fn}:{line}: register effect outside contract")
            return s.regs[key]
        return None if writing else self.fresh(s, 256 if region.ty == STACK else 8)

    def instantiate(self, s, line, target, actuals):
        """Instantiate the body's entry states, before applying any postcondition.

        No fresh facts from a callee may justify its own invocation. Only the
        current path, widths, frame and actual buffer extents are in scope.
        """
        name = target.split(".")[-1]
        if name not in self.entries:
            self.entries[name] = self.start(name)
        templates = self.entries[name]
        values = {f"r{i}": s.regs[k] for i, k in enumerate(REGS) if k in s.regs}
        values.update((k, x) for k, x in actuals.items() if isinstance(x, str))
        if "regs" not in actuals and "mem" in actuals:
            values["r4"] = actuals["mem"].length
        if "dst" in actuals:
            values["dst_len"] = actuals["dst"].length

        def subst(term):
            def actual(m):
                key = m[0]
                require(key in values, f"{target}: unbound formal {key}")
                return f"({values[key]})"
            return re.sub(r"[a-z][a-z0-9_]*", actual, term)

        kinds = self.contracts.setdefault((self.fn, line, target), set())

        def check(kind, predicate, extra=()):
            label = f"requires {name} {kind}"
            kinds.add(label)
            self.need(s, line, label, predicate, *extra)

        # stepStack accepts POP or the contiguous PUSH0-through-SWAP16
        # range. Prove the complement of POP implies the second branch.
        entry = templates[0]
        facts = entry.facts
        if len(templates) > 1:
            require(name == "stepStack" and len(templates) == 2 and facts[-1] == "op == 80"
                    and templates[1].facts == facts[:-1] + ("op >= 95", "op <= 159"),
                    f"{name}: unsupported alternative contract")
            facts = facts[:-1]
            for goal in templates[1].facts[-2:]:
                check("opcode", subst(goal), (subst("op != 80"),))
        for goal in facts:
            check("input", subst(goal))
        for key, prefix in entry.initialized.items():
            arg = actuals[key]
            check("capacity " + key, f"{subst(entry.env[key].length)} <= {arg.length}")
            check("initialized " + key, f"{subst(prefix)} <= {s.initialized[arg.name]}")

    def contract_rows(self):
        return [dict(caller=caller, line=line, callee=target, checks=sorted(kinds),
                     same_line=True, requirement="All arithmetic entry predicates, region extents "
                     "and required initialized prefixes of the callee hold before the call.")
                for (caller, line, target), kinds in sorted(self.contracts.items())]


    def invoke(self, s, line, target, args):
        name = target.split(".")[-1]
        f = self.fs[name]
        require(target == name or target == ("mem_ops." if f.file == CORE[1] else
                "evm_ops." if f.file == CORE[2] else "verified_ops.") + name,
                f"{self.fn}:{line}: unresolved call")
        self.calls[self.fn].add(name)
        a = {}
        for (key, ty), v in zip(f.params, args, strict=True):
            if ty.startswith("["):
                require(isinstance(v, Region) and
                        (v.ty == ty or (v.ty == BYTE and ty == CONST)),
                        f"{self.fn}:{line}: pointer type mismatch")
                if key not in ("src", "dst", "buf"):
                    require(v.name == key, f"{self.fn}:{line}: wrong region for {key}")
            else:
                require(isinstance(v, str), "unexpected pointer argument")
            a[key] = v

        def need(goal, *facts):
            self.need(s, line, "call " + name, goal, *facts)

        for k, ty in f.params:
            if ty in WIDTH:
                self.need(s, line, f"argument {name}.{k} fits {ty}", f"{a[k]} < {2**WIDTH[ty]}")
        if name not in ABI:
            # The scalar idioms whose numeric results are used for addressing or
            # size calculations have exact definitions checked before use.
            if name == "opExpByteLen":
                # On defined scalar executions (263 - clz) >> 3 <= 32.
                return [(s, f"((263 - {self.fresh(s, 64)}) // 8)")]
            if name == "alignUp32":
                need(f"{args[0]} <= {2**32-32}")
                return [(s, f"((({args[0]} + 31) // 32) * 32)")]
            if name == "memoryWordCountFast":
                need(f"{args[0]} <= {2**32-1}")
                return [(s, f"(({args[0]} + 31) // 32)")]
            return [(s, self.fresh(s, WIDTH.get(f.result, 1)))]
        self.instantiate(s, line, target, a)
        if name in (*STEP, "evmStep"):
            require(self.fn in ("evmRun", "evmStep", "stepMemory"),
                    "unexpected call to a frame transition")
            status = self.fresh(s, 8)
            old_pc, old_sp = s.regs["pc"], s.regs["sp"]
            for key in ("pc", "gas", "sp", "out_offset", "out_size"):
                s.regs[key] = self.fresh(s, 64)
            # Only transitions receiving memory can call the growth helper.
            # Other transitions cannot write mem_len or grant read credit.
            if "mem" in a:
                s.regs["mem_len"] = self.fresh(s, 64)
                s.initialized["mem"] = s.regs["mem_len"]
            s.facts += (f"{s.regs['sp']} <= 1024", f"{s.regs['mem_len']} <= r4")
            if self.fn == "stepMemory":
                require(name == "stepMcopy", "unexpected nested step")
                s.facts += (f"{s.regs['pc']} <= {old_pc} + 1", f"{s.regs['sp']} <= {old_sp}")
            s.initialized["stack"] = s.regs["sp"]
            output = f"{s.regs['out_offset']} + {s.regs['out_size']} <= {s.regs['mem_len']}"
            ret, revert = self.const["Status.ret"], self.const["Status.revert"]
            return [(s.fork(f"{status} == 0", f"{s.regs['pc']} <= r5 + 33"), "0"),
                    (s.fork(f"{status} == {ret}", output), ret),
                    (s.fork(f"{status} == {revert}", output), revert),
                    (s.fork(f"{status} != 0", f"{status} != {ret}", f"{status} != {revert}"), status)]
        if name == "chargeGasAndGrowMem":
            require(self.fn in STEP, "unexpected growth call")
            s.regs["gas"] = self.fresh(s, 64)
            length = s.regs["mem_len"] = self.fresh(s, 64)
            s.facts += (f"{length} <= r4",)
            s.initialized["mem"] = length
            size, offset = a["size"], a["offset"]
            status = self.fresh(s, 8)
            return [(s.fork(f"{status} != 0", f"{status} != {self.const['Status.ret']}",
                            f"{status} != {self.const['Status.revert']}"), status),
                    (s.fork(f"{size} == 0"), "0"),
                    (s.fork(f"{size} != 0", f"{offset} + {size} <= {length}"), "0")]
        if name in ("chargeGas", "haltError"):
            s.regs["gas"] = self.fresh(s, 64)
            if name == "haltError":
                return [(s, a["status"])]
            return [(s, self.fresh(s, 1))]
        if name == "loadBeWord":
            return [(s, self.fresh(s, 256))]
        if name == "copyFromBufZeroPadded":
            require(a['src'].name != a['dst'].name, "padded copy requires disjoint regions")
        elif name not in ("storeBeWord", "memmoveBytes"):
            raise ValueError(f"no summary for {name}")
        return [(s, None)]

    def guard(self, s, e, positive):
        op, args = e.tag, e.args
        if op == "!":
            return self.guard(s, args[0], not positive)
        if op in ("and", "or"):
            lhs, rhs = args
            # Right operands (including actual loads) are evaluated only if
            # demanded by Zig short circuit semantics.
            take = op == "and"
            paths = [] if take == positive else self.guard(s.fork(), lhs, positive)
            for p in self.guard(s, lhs, take):
                paths.extend(self.guard(p, rhs, positive))
            return paths
        if op in NEG:
            op = op if positive else NEG[op]
            return [q.fork(relation(x, op, y)) for p, x in self.expr(s, args[0])
                    for q, y in self.expr(p, args[1])]
        return [p.fork(f"{x} == {int(positive)}") for p, x in self.expr(s, e)]

    def expr(self, s, e):
        tag, line, args = e.tag, e.line, e.args
        x = args[0]
        if tag == "name":
            return [(s, self.const[x] if x in self.const else s.env[x])]
        if tag == "number":
            return [(s, str(x))]
        if tag == "index":
            return [(p, self.access(p, line, x, i)) for p, i in self.expr(s, args[1])]
        if tag == "exit":
            for p, v in self.expr(s, x):
                self.finish(p, line, v)
            return []
        if tag == "choose":
            return [pair for test, branch in ((True, args[1]), (False, args[2]))
                    for p in self.guard(s.fork(), x, test) for pair in self.expr(p, branch)]
        if tag == "switch":
            require(args[1][-1][0] == 'else', "missing default")
            out = []
            for p, _ in self.expr(s, x):
                # Overapproximate scalar switch results by all possible arms.
                for label, arm in args[1]:
                    require(label == "else" or label.startswith("0x"), "unexpected switch case")
                    out.extend(self.expr(p.fork(), arm))
            return out
        if tag == "call":
            if x == "@intCast":
                require(len(args) == 2, "cast arity")
                return self.expr(s, args[1])
            if x == "@as":
                require(len(args) == 3 and args[1].tag == "name" and args[1].args[0] in WIDTH,
                        "non-numeric coercion")
                ty = args[1].args[0]
                vals = self.expr(s, args[2])
                for p, value in vals:
                    self.need(p, line, "coercion " + ty, f"{value} < {2**WIDTH[ty]}")
                return vals
            paths = [(s, ())]
            for arg in args[1:]:
                paths = [(q, vs + (v,)) for p, vs in paths for q, v in self.expr(p, arg)]
            return [pair for p, vs in paths for pair in self.invoke(p, line, x, vs)]
        require(tag in ("+", "-", "*", "<<", ">>", "&", "|"), f"{self.fn}:{line}: expression {tag}")
        out = []
        for p, a in self.expr(s, x):
            for q, b in self.expr(p, args[1]):
                if tag == "-":
                    self.need(q, line, "subtraction", f"{b} <= {a}")
                if tag in ("+", "-", "*"):
                    require(tag != "*" or a.isdigit() or b.isdigit(), "non-linear address")
                    value = f"({a} {tag} {b})"
                elif tag == "&" and b == "255":
                    value = self.fresh(q, 8)
                else:
                    value = self.fresh(q, 256)
                out.append((q, value))
        return out

    def store(self, s, line, lhs, op, rhs):
        key = lhs.args[0]
        out = []
        for p, v in self.expr(s, rhs):
            if lhs.tag == "name":
                old, bits = p.env[key], p.widths[key]
                require(isinstance(old, str), "cannot reassign a buffer")
            else:
                require(lhs.tag == "index", "expected indexed destination")
                ((p, idx),) = self.expr(p, lhs.args[1])
                old = self.access(p, line, key, idx, True)
                bits = {BYTE: 8, REG: 64, STACK: 256}[p.env[key].ty]
            if op != "=":
                require(op in ("+=", "-=") and old is not None, f"unsupported compound update {op}")
                if op == "-=":
                    self.need(p, line, "decrement", f"{v} <= {old}")
                v = f"({old} {op[0]} {v})"
            self.need(p, line, "assignment width", f"{v} < {2**bits}")
            if lhs.tag == "name":
                p.env[key] = v
            elif p.env[key].ty == REG:
                p.regs[REGS[int(idx)]] = v
            out.append(p)
        return out

    def fill(self, s, stmt):
        """Recognize a full-range store and prove the prefix loop rule.

        The guard and update must mention the same cursor as the destination.
        At the induction point initialized storage covers [0,i). The single
        unconditional store closes its next byte. The induction VC uses the
        update expression from the actual loop.
        """
        guard, body, step = stmt.args
        line = stmt.line
        require(guard.tag == "<" and guard.args[0].tag == "name" and
                guard.args[1].tag == "name" and len(body) == len(step) == 1
                and body[0].tag == step[0].tag == "store", "expected simple initialization loop")
        cursor, limit = (x.args[0] for x in guard.args)
        dest, assign, val = body[0].args
        upd, op, delta = step[0].args
        require(assign == "=" and val.tag == "number" and dest.tag == "index"
                and upd.tag == "name" and upd.args[0] == cursor and op == "+="
                and delta.tag == "number", "unrecognized initialization step")
        buf, at = dest.args
        if at.tag == "call" and at.args[0] == "@intCast":
            at = at.args[1]
        require(at.tag == "name" and at.args[0] == cursor and buf in ("mem", "valid_jd"),
                "store must initialize the current byte")
        require(val.args == (0,) and delta.args == (1,), "zero-fill trace expected")
        self.traces[self.fn] = {"theorem": "ZeroFill", "line": line,
                                "file": CORE[0] if buf == "valid_jd" else CORE[1], "region": buf}
        lo, hi = s.env[cursor], s.env[limit]
        self.need(s, line, "loop entry initialized", f"{lo} <= {s.initialized[buf]}")
        self.need(s, line, "loop entry ordered", f"{lo} <= {hi}")
        p = s.fork()
        i = p.env[cursor] = self.fresh(p, p.widths[cursor])
        p.facts += (f"{i} <= {hi}",)
        (end,) = self.block(self.guard(p.fork(), guard, True), body + step)
        self.need(end, line, "loop induction initialized", f"{end.env[cursor]} <= {i} + 1")
        self.need(end, line, "loop induction ordered", f"{end.env[cursor]} <= {hi}")
        self.need(end, line, "loop induction advances", f"{i} < {end.env[cursor]}")
        (closed,) = self.guard(p, guard, False)
        self.need(closed, line, "loop exit initialized", f"{hi} <= {i}")
        closed.initialized[buf] = hi
        return [closed]

    def loop(self, s, stmt):
        guard, body, step = stmt.args
        line = stmt.line
        if self.fn == "chargeGasAndGrowMem" or (self.fn == "markJumpDests" and step):
            return self.fill(s, stmt)
        if self.fn == "evmRun":
            require(guard == Node("name", guard.line, ("true",)), "expected unbounded dispatch")
            self.frame(s, line, "initial frame invariant")
            for p in self.block([s], body + step):
                self.frame(p, line, "dispatch invariant")
                for k, slot in (("stack", "sp"), ("mem", "mem_len")):
                    self.need(p, line, "reentry initialized " + k, f"{p.regs[slot]} <= {p.initialized[k]}")
                self.need(p, line, "dispatch pc invariant", f"{p.regs['pc']} <= r5 + 33")
            return []
        # Induction at a fresh iteration. The only carried locals are scalar
        # variables. Pointers/lengths from the frame contract stay fixed.
        written = set()

        def visit(block):
            for st in block:
                if st.tag == "store":
                    lhs = st.args[0]
                    if lhs.tag == "name":
                        written.add(lhs.args[0])
                    else:
                        require(s.env[lhs.args[0]].ty != REG, "loop mutates frame shape")
                if st.tag == "branch":
                    visit(st.args[1])
                    visit(st.args[2])
                require(st.tag != "loop", "nested local loop needs an invariant")
        visit(body + step)
        p = s.fork()
        for key in sorted(written & s.env.keys()):
            p.env[key] = self.fresh(p, p.widths[key])
        # Countdown copies need the upper bound on the cursor as well as the
        # positive guard. Derive it from the actual initializer.
        backwards = guard.tag == ">" and guard.args[0].tag == "name"
        if backwards:
            key = guard.args[0].args[0]
            bound = s.env[key]
            self.need(s, line, "loop base", f"{s.env[key]} <= {bound}")
            p.facts += (f"{p.env[key]} <= {bound}",)
        for end in self.block(self.guard(p.fork(), guard, True), body + step):
            require(end.regs == s.regs, "unmodeled register changes in loop")
            if backwards:
                self.need(end, line, "loop induction", f"{end.env[key]} <= {bound}")
        # Havoc the carried locals on exit, including break.
        return [p]

    def block(self, states, block):
        for stmt in block:
            tag, line, args = stmt.tag, stmt.line, stmt.args
            out = []
            for s in states:
                if tag == "branch":
                    for test, arm in ((True, args[1]), (False, args[2])):
                        out.extend(self.block(self.guard(s.fork(), args[0], test), arm))
                elif tag == "loop":
                    out.extend(self.loop(s, stmt))
                elif tag == "exit":
                    for p, v in (self.expr(s, args[0]) if args[0] else [(s, None)]):
                        self.finish(p, line, v)
                elif tag == "bind":
                    key, ty, e = args
                    require(key not in s.env and key not in self.const, f"{self.fn}:{line}: shadowed {key}")
                    for p, v in self.expr(s, e):
                        p.env[key] = v
                        if ty:
                            p.widths[key] = WIDTH[ty]
                            self.need(p, line, "binding width", f"{v} < {2**WIDTH[ty]}")
                        out.append(p)
                elif tag == "store":
                    out.extend(self.store(s, line, *args))
                elif tag == "eval":
                    out.extend(p for p, v in self.expr(s, args[0]))
                elif tag != "break":
                    raise ValueError(f"unsupported {tag}")
            states = out
        return states


    def check(self):
        for name, f in sorted(self.fs.items()):
            self.fn = name
            self.calls[name] = set()
            self.returns[name] = 0
            if name not in ABI:
                self.calls[name] = scalar_calls(f, name)
                continue
            self.locations[name] = f.file
            tree = Reader(f.body, f.file).program()
            end = self.block(self.start(name), tree)
            for state in end:
                require(f.result == "void", f"{name}: missing return")
                self.finish(state, f.body[-1][1], None)
        for key, spec in {
            "alignUp32": "{return(n+31)&~@as(u32,31);}",
            "memoryWordCountFast": "{return(@as(u64,byte_size)+31)>>5;}",
            "opExpByteLen": "{returnevm_ops.evmExpByteLen(exponent);}",
            "evmExpByteLen": "{constclz_val:u64=@intCast(evmClz(exponent));return(263-clz_val)>>3;}",
            "haltError": "{regs[reg_gas]=0;returnstatus;}",
        }.items():
            require("".join(t for t, _ in self.fs[key].body) == spec, f"{key}: formula changed")
        # The two single-store schedules in RegionTrace use the old heap
        # at *each* iteration. Require precisely the control, read, store
        # and update order of those schedules, in addition to the path VCs.
        move = self.fs["memmoveBytes"]
        operation = "mem [ @intCast ( dst_off + i ) ] = mem [ @intCast ( src_off + i ) ] ;"
        schedule = ("{ if ( size == 0 or dst_off == src_off ) return ; if ( dst_off < src_off ) { "
                    "var i : u64 = 0 ; while ( i < size ) : ( i += 1 ) { " + operation + " } } else { "
                    "var i : u64 = size ; while ( i > 0 ) { i -= 1 ; " + operation + " } } }")
        require([t for t, _ in move.body] == schedule.split(), "unrecognized memmove trace")
        require(set(self.traces) == {"markJumpDests", "chargeGasAndGrowMem"}, "missing initialization loop")
        for key, (_, line) in zip(("Forward", "Backward"), (t for t in move.body if t[0] == "while"), strict=True):
            self.traces["memmoveBytes." + key] = {"theorem": key, "line": line,
                                                  "file": move.file, "region": "mem"}
        active, done = set(), set()

        def visit(name):
            if name in done:
                return
            require(name in self.calls and name not in active, "unresolved or recursive call " + name)
            active.add(name)
            for child in self.calls[name]:
                visit(child)
            active.remove(name)
            done.add(name)
        roots = sorted(n for n, f in self.fs.items() if f.file == CORE[0] and f.public)
        require(roots == ["evmRun", "evmStep", "markJumpDests"], "public frame roots changed")
        for name in roots:
            visit(name)
        require(ABI.keys() <= done, "missing call edges for pointer helpers")
        # Run a separate count over the original function tokens. A set of
        # (caller, callee) pairs would miss an omitted repeated invocation.
        # Two calls to the same target on a line need finer attribution.
        observed = Counter((name, line, word) for name, fn in self.fs.items()
                           for (word, line), (after, _) in zip(fn.body, fn.body[1:])
                           if word in ABI and after == "(")
        checked = Counter((name, line, t.split(".")[-1]) for name, line, t in self.contracts)
        require(observed == checked, "missing or ambiguous frame call site")
        return {
            "caller_contracts": self.contract_rows(),
            "return_spans": self.return_spans,
            "exit_counts": {name:self.returns[name] for name in sorted(ABI)},
            "entries": roots, "methods": sorted(ABI), "loop_traces": self.traces,
            "scalar_dependencies": sorted(done - ABI.keys()),
            "sources": {n: self.fs[n].file for n in sorted(done)},
            "calls": {n: sorted(self.calls[n]) for n in sorted(done)},
            "external_preconditions": [
                "Live, disjoint, aligned regions for the duration of the call. No concurrent mutation.",
                "Initialized registers, input bytes, stack[0..sp] and memory[0..mem_len].",
                "For evmStep and evmRun supply the initialized jump bitmap produced by markJumpDests.",
                "10 u64 registers, sp <= 1024 and pc <= code_len + 33. Interpreter roots require 1024 u256 stack slots. "
                "Direct memory steps need the live stack, data steps up to one additional slot. "
                "stepMemory, stepMcopy and stepDataOps require pc <= code_len + 32. Other opcode steps require pc < code_len.",
                "mem_len <= mem_cap <= 0xffffff, code_len <= 0xffffff, calldata and returndata lengths <= 0xffffffff.",
                "Byte buffers cover the declared capacities and lengths, jump bitmap covers code_len.",
                "64-bit usize, 32-byte u256 stride. Each exclusive byte end is at most 2^64.",
                "For markJumpDests, readable code and writable bitmap covering code_len bytes.",
            ],
            "limits": ["Memory access conditions only. Scalar implementation correctness and defined behavior are assumed.",
                       "The proofs rely on source interpretation, modular summaries and VC generation."],
        }


def analyze(files, emit):
    try:
        return Checker(files, emit).check()
    except (KeyError, IndexError, TypeError, AttributeError) as exc:
        raise ValueError(f"unsupported Zig frame construct: {exc}") from exc
