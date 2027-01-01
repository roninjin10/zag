"""Conditional memory verification for existing Zig projects.

Capture is trusted. Each address, guard, call and induction step is a
universally quantified arithmetic implication. The proof compiler checks
that the Zag-generated statements match the complete list it requested.
"""
import ast
from collections import defaultdict
from dataclasses import dataclass
from functools import lru_cache
import hashlib
import json
import math
import operator
from pathlib import Path
import re
import subprocess
import tempfile

from . import (region_calls, evmc_regions, cache_regions, borrow_entry, code_store_regions, step_entry, flat_arrays, tier0_entry, pad_regions, copy_entry, tier0_regions, frame_entry, caller_contracts,
               accum_regions, entry_regions, operand_regions, foreign_regions, schedule_regions,
               baseline_regions, bounds_regions, bytecode_regions, depth_regions, frame_regions, guard_regions,
               handler_regions, pool_regions, reservation_regions, search_regions, stack_regions,
               fusion_regions, stackops_regions, view_regions, word_regions)
from .capture import require
from .frame_syntax import tokenize
from .comptime import plan_section
from .safe_policy import Lower

CORE = "src/core/"
MEMORY = "src/memory/memory.zig"
STACK = "src/stack/stack.zig"
POOL = "src/memory/frame_memory_pool.zig"
RESERVATION = "src/memory/reservation.zig"
HANDLER = "src/instructions/handlers_memory.zig"
EVM = "src/evm.zig"
BYTECODE = "src/bytecode/bytecode.zig"
BASELINE = "src/frame/baseline_interpreter.zig"
STACKOPS = "src/instructions/handlers_stack.zig"
VIEW_ABI = "src/preprocessor/handler_abi.zig"
FUSION = "src/instructions/handlers_memory_synthetic.zig"
FILES = (*(CORE + n for n in frame_regions.CORE), MEMORY, STACK, POOL, RESERVATION, HANDLER, EVM,
         BYTECODE, BASELINE, tier0_regions.PATH, pad_regions.PATH, STACKOPS, VIEW_ABI, FUSION,
         code_store_regions.DB, code_store_regions.SPEC, code_store_regions.MV,
         cache_regions.PATH, evmc_regions.API, evmc_regions.HOST, evmc_regions.ROOT,
         entry_regions.METADATA, entry_regions.HANDLERS, entry_regions.FRAME_FILE,
         operand_regions.OPCODE, operand_regions.INFO, operand_regions.HANDLERS, foreign_regions.API, schedule_regions.DISPATCH)
OPS = {ast.Add: "add", ast.Sub: "sub", ast.Mult: "mul", ast.FloorDiv: "div",
       ast.Eq: "eq", ast.NotEq: "ne", ast.Lt: "lt", ast.LtE: "le",
       ast.Gt: "gt", ast.GtE: "ge"}
SYMBOL = dict(zip(OPS.values(), ("HAdd.hAdd", "HSub.hSub", "HMul.hMul", "HDiv.hDiv", "Eq", "Ne",
                                 "LT.lt", "LE.le", "GT.gt", "GE.ge"), strict=True))
IDENT = re.compile(r"[a-z][a-z0-9_]*")


def term(node):
    if isinstance(node, ast.Name) and IDENT.fullmatch(node.id):
        return node.id
    if isinstance(node, ast.Constant) and type(node.value) is int and node.value >= 0:
        return node.value
    if isinstance(node, ast.BinOp) and type(node.op) in OPS:
        a, b = term(node.left), term(node.right)
        if isinstance(node.op, ast.FloorDiv):
            require(type(b) is int and b > 0, "expected positive literal divisor")
        if isinstance(node.op, ast.Mult):
            require(type(a) is int or type(b) is int, "expected linear arithmetic")
        return OPS[type(node.op)], a, b
    raise ValueError(f"unexpected region arithmetic: {ast.dump(node)}")


@lru_cache(maxsize=65536)
def comparison(text):
    e = ast.parse(text.strip(), mode="eval").body
    require(isinstance(e, ast.Compare) and len(e.ops) == 1 and type(e.ops[0]) in OPS,
            "expected one arithmetic comparison")
    return OPS[type(e.ops[0])], term(e.left), term(e.comparators[0])


def variables(node):
    if isinstance(node, str):
        return {node}
    if isinstance(node, int):
        return set()
    return variables(node[1]) | variables(node[2])


PREDICATES = {k: getattr(operator, k) for k in ("eq", "ne", "le", "lt", "ge", "gt")}


def closed(fact):
    op, a, b = fact
    if type(a) is int and type(b) is int:
        return PREDICATES[op](a, b)
    return None


def simplify(facts, goal):
    """Weakening only. Dropping hypotheses makes a goal harder to prove."""
    if closed(goal):
        return ()
    if goal in facts:
        return (goal,)
    # Mutually exclusive status and selector cases are kept together even
    # if the status variable does not occur in the address.
    opposite = {"lt":"ge","gt":"le","le":"gt","ge":"lt","eq":"ne","ne":"eq"}
    # For a known-width argument it usually suffices to retain a single
    # declared type bound. The kernel still proves the resulting sequent.
    rel, left, right = goal
    if rel in ("le", "lt") and type(right) is int:
        for f in facts:
            if f[0] in ("le", "lt", "eq") and f[1] == left and type(f[2]) is int:
                if f[2] - (f[0] == "lt") <= right - (rel == "lt"):
                    return (f,)
    seen = set()
    equal = {}
    for fact in facts:
        if closed(fact) is False:
            return (fact,)
        op, a, b = fact
        other = (opposite[op], a, b)
        if other in seen:
            return other, fact
        if op == "eq" and isinstance(b, int):
            if a in equal and b != equal[a][2]:
                return equal[a], fact
            equal[a] = fact
        seen.add(fact)
    live = variables(goal)
    selected = set()
    # Keep a connected component including the goal. Keep closed false
    # guards too: e.g. a constant status excluding a success postcondition.
    more = True
    while more:
        more = False
        for fact in facts:
            if fact in selected:
                continue
            used = variables(fact)
            if not used or live & used:
                selected.add(fact)
                more |= bool(used - live)
                live.update(used)
    return tuple(dict.fromkeys(f for f in facts if f in selected))


@dataclass(frozen=True)
class Obligation:
    variables: tuple
    assumptions: tuple
    conclusion: tuple

    @staticmethod
    def make(facts, goal, *, prune=True):
        goal = comparison(goal)
        facts = tuple(map(comparison, facts))
        if prune:
            facts = simplify(facts, goal)
        names = {}

        def rename(t):
            if isinstance(t, tuple):
                return t[0], rename(t[1]), rename(t[2])
            if isinstance(t, str):
                return names.setdefault(t, f"x{len(names)}")
            return t
        result = rename(goal)
        hyps = tuple(rename(f) for f in facts)
        return Obligation(tuple(names.values()), hyps, result)


def capture(files, *, explain=None, paths_by_site=None):
    obligations, sites, reports = {}, {}, {}
    frame_checks = None
    cache_returns = []
    core = {p: files[CORE + p] for p in frame_regions.CORE}
    shared = core["verified_ops.zig"]
    for profile, reader, raw, default, rest in (
        ("frame", frame_regions, core, None, ()),
        ("memory", word_regions, files[MEMORY], MEMORY, ()),
        ("stack", stack_regions, files[STACK], STACK, (shared,)),
        ("pool", pool_regions, files[POOL], POOL, ()),
        ("reservation", reservation_regions, files[RESERVATION], RESERVATION, ()),
        ("handlers", handler_regions, files[HANDLER], HANDLER, ()),
        ("local_copy", copy_entry, files[HANDLER], HANDLER, ()),
        ("view", view_regions, files[VIEW_ABI], VIEW_ABI, ()),
        ("fusion", fusion_regions, files[FUSION], FUSION, ()),
        ("stackops", stackops_regions, files[STACKOPS], STACKOPS, ()),
        ("baseline", baseline_regions, files[BASELINE], BASELINE, ()),
        ("pad", pad_regions, files[pad_regions.PATH], pad_regions.PATH, ()),
        ("code_store", code_store_regions, files[code_store_regions.DB], code_store_regions.DB,
         (files[code_store_regions.SPEC], files[code_store_regions.MV], files[pad_regions.PATH])),
        ("borrow_entry", borrow_entry, files[code_store_regions.DB], code_store_regions.DB,
         (files[pad_regions.PATH],)),
        ("cache", cache_regions, files[cache_regions.PATH], cache_regions.PATH, (files[pad_regions.PATH],)),
        ("evmc", evmc_regions, files[evmc_regions.API], evmc_regions.API,
         (files[evmc_regions.HOST], files[evmc_regions.ROOT], files[code_store_regions.DB],
          files[cache_regions.PATH], files[pad_regions.PATH])),
        ("tier0_entry", tier0_entry, files[BASELINE], BASELINE, (files[pad_regions.PATH],)),
        ("tier0", tier0_regions, files[tier0_regions.PATH], tier0_regions.PATH,
         (files[HANDLER], files[operand_regions.OPCODE], files[operand_regions.INFO])),
        ("depth", depth_regions, files[EVM], EVM, ()),
        ("bytecode", bytecode_regions, files[BYTECODE], BYTECODE, (shared,)),
        ("bounds", bounds_regions, shared, CORE + "verified_ops.zig", ()),
        ("guards", guard_regions, shared, CORE + "verified_ops.zig", ()),
        ("kernels", search_regions, shared, CORE + "verified_ops.zig", ()),
        ("accum", accum_regions, shared, CORE + "verified_ops.zig", (files[BYTECODE],)),
        ("entry", entry_regions, files[entry_regions.METADATA], entry_regions.METADATA,
         (files[entry_regions.HANDLERS], files[entry_regions.FRAME_FILE], shared)),
        ("operands", operand_regions, files[BYTECODE], BYTECODE,
         (files[operand_regions.OPCODE], files[operand_regions.INFO], files[operand_regions.HANDLERS])),
        ("schedule", schedule_regions, files[schedule_regions.DISPATCH], schedule_regions.DISPATCH, (shared,)),
        ("local_frame", frame_entry, core, frame_entry.PATH, ()),
        ("local_arrays", flat_arrays, core, flat_arrays.PATH, ()),
        ("local_steps", step_entry, core, step_entry.PATH, ()),
        ("foreign", foreign_regions, files[foreign_regions.API], foreign_regions.API, ()),
    ):
        pending = []

        def emit(name, line, kind, facts, goal):
            vc = Obligation.make(facts, goal)
            n = obligations.setdefault(vc, len(obligations))
            if profile == "cache" and kind.startswith("padded result "):
                require(kind == "padded result " + goal, "cache result conclusion changed")
                cache_returns.append((name, goal, n))
            # Explanations need original names before normalization.
            # Never filter the proof, even in explanation mode.
            witness = None
            if paths_by_site is not None or (explain is not None and line == explain["line"]):
                witness = dict(profile=profile, method=name, kind=kind, goal=n,
                               assumptions=list(dict.fromkeys(facts)), conclusion=goal)
            pending.append((name, line, kind, n, witness))

        report = reader.analyze(raw, emit, *rest)
        require(pending, f"{profile}: no region obligations")
        paths = {n: report.get("sources", {}).get(n, default)
                 for n in report["methods"] + report.get("scalar_dependencies", [])}
        if profile == "frame":
            frame_checks = pending
            paths = {k: CORE + v for k, v in paths.items()}
        bound = caller_contracts.bind(files, profile, paths, pending, report.get("caller_contracts", ()))
        reports[profile] = dict(report, sources=paths, caller_contracts=bound)
        for name, line, kind, n, witness in pending:
            file = paths.get(name)
            require(file in files and line > 0, f"{name}: missing source span {file}:{line}")
            if witness and explain and line == explain["line"] and file == explain["file"] and witness not in explain["paths"]:
                explain["paths"].append(witness)
            site = (file, name, line, kind)
            sites.setdefault(site, set()).add(n)
            if paths_by_site is not None:
                paths_by_site.setdefault(site, {}).setdefault(
                    (n, profile, tuple(witness["assumptions"]), witness["conclusion"]), None)
    caller_contracts.bind_returns(reports, frame_checks)
    evmc_regions.bind_returns(reports["evmc"], cache_returns)
    caller_contracts.check_direct_calls(files, reports, (HANDLER, FUSION, STACKOPS),
                                        (HANDLER, tier0_regions.PATH), tuple(CORE + n for n in frame_regions.CORE))
    return reports, list(obligations), [
        dict(file=file, method=name, line=line, kind=kind, goals=sorted(indices))
        for (file, name, line, kind), indices in sorted(sites.items())
    ]


def inventory(files, profiles, sites):
    """An inventory of ordinary named declarations, including named test helpers."""
    checked = defaultdict(set)
    pinned, partial = {}, set()
    for key, profile in profiles.items():
        for name in profile["methods"]:
            ref = profile["sources"][name], name
            checked[ref].add(key)
            if name in profile.get("declaration_lines", {}):
                line = profile["declaration_lines"][name]
                require(pinned.setdefault(ref, line) == line, f"conflicting source locations: {name}")
            if name in profile.get("partial_methods", ()):
                partial.add(ref)
    scalar = {(p["sources"][n], n) for p in profiles.values() for n in p.get("scalar_dependencies", [])}
    goals = defaultdict(set)
    for site in sites:
        goals[site["file"], site["method"]].update(site["goals"])
    coverage, found = {}, set()
    # Different comptime factories can return structs with identically named
    # methods. Disambiguate using only source locations from a complete reader.
    identifiers = defaultdict(list)
    for f, n in set(checked) | scalar:
        identifiers[f, n.split(".")[-1]].append((f, n))
    for path, raw in files.items():
        tokens = tokenize(raw)
        decls = []
        for i, (token, line) in enumerate(tokens[:-2]):
            name = tokens[i + 1][0]
            if token == "test" and (path, "test " + name) in checked:
                name = "test " + name
            elif token != "fn" or name == "(" or tokens[i + 2][0] != "(":
                continue
            candidates = [ref for ref in identifiers.get((path, name), ()) if pinned.get(ref, line) == line]
            require(len(candidates) <= 1, f"ambiguous region declaration: {path}:{line} {name}")
            key = candidates[0] if candidates else None
            if key in checked or key in scalar:
                require(key not in found, f"ambiguous declaration: {path}:{line} {name}")
                found.add(key)
                name = key[1]
            mode = ("partial" if key in partial else "obligations" if key in goals else "structural" if key in checked
                    else "scalar-footprint" if key in scalar else "uncovered")
            decls.append(dict(name=name, line=line, mode=mode, profiles=sorted(checked.get(key, ())),
                              goals=sorted(goals.get(key, ()))))
        coverage[path] = decls
    require(found == set(checked) | scalar, "missing source declaration in region inventory")
    return coverage


def zag_term(t):
    if isinstance(t, tuple):
        return ".{." + t[0] + "," + zag_term(t[1]) + "," + zag_term(t[2]) + "}"
    return json.dumps(t)


def zig_plan(vcs, *, trace=True):
    program = ['const r = @import("Regions.zig");', 'const d = @import("Derive.zig");']
    if trace:
        program += ['const t = @import("RegionTrace.zig");',
                    'const trace = blk: { @setEvalBranchQuota(2000000); break :blk t.program(); };']
    else:
        program += ['const trace = "[[],[]]";']
    names = []
    for i, vc in enumerate(vcs):
        vs = ".{" + ",".join(map(json.dumps, vc.variables)) + "}"
        hyps = ".{" + ",".join(map(zag_term, vc.assumptions)) + "}"
        program.append(f"const c{i} = blk: {{ @setEvalBranchQuota(500000); "
                       f"break :blk d.encode(r.prove({vs}, {hyps}, {zag_term(vc.conclusion)})); }};")
        names.append(f"c{i}")
    # A balanced concatenation avoids quadratic compiler allocations.
    while len(names) > 1:
        names = ['(' + ' ++ "," ++ '.join(names[i:i+2]) + ')' for i in range(0, len(names), 2)]
    program += ['const plan = "[" ++ trace ++ ",[" ++ ' + names[0] + ' ++ "]]";',
                'export const zag_plan: [plan.len]u8 linksection("__DATA,__zag") = plan[0..plan.len].*;']
    return "\n".join(program)


def expected(vc):
    def expr(t):
        if not isinstance(t, tuple):
            return t
        return ["app", [SYMBOL[t[0]], expr(t[1]), expr(t[2])]]
    result = expr(vc.conclusion)
    for h in reversed(vc.assumptions):
        result = ["implies", [expr(h), result]]
    for name in reversed(vc.variables):
        result = ["all", [["app", [["app", [name, "Nat"]]]], result]]
    return result


TRACE = ("Forward", "Backward", "ZeroFill", "CopyEnds", "StackPrefixes")


def required_trace_model():
    """Independently fix the effect and postcondition of each accepted schedule.

    The author supplies the theory and all tactics in Zag. Check the logical
    declarations separately from their proofs before submitting either.
    """
    def node(tag, *xs):
        return [tag, list(xs)]

    def app(*xs):
        return node("app", *xs)

    def forall(names, goal):
        return node("all", app(*(app(n, "Bytes" if n == "m" else "Nat") for n in names)), goal)

    def lam(names, body):
        return node("lambda", app(*names), body)

    heap = node("implies", "Nat", "Nat")
    args = app(app("m", "Bytes"), app("w", "Bytes"), app("v", node("implies", "Bytes", "Bytes")))
    write = node("if", node("eq", "p", app("w", "n")), app("v", "prev", "n"), app("prev", "p"))
    step = node("let", "prev", app("stores", "m", "w", "v", "n"), lam(["p"], write))
    clauses = app(app(app("Nat.zero"), "m"), app(app("Nat.succ", "n"), step))
    result = [["alias", "Bytes", heap], ["definition", "stores", args, node("implies", "Nat", "Bytes"), clauses]]
    for key in TRACE[:3]:
        reverse, fill = key == "Backward", key == "ZeroFill"
        base = "lo" if fill else "dst"
        k = app("HSub.hSub", "n", app("Nat.succ", "k")) if reverse else "k"
        dest = lam(["k"], app("HAdd.hAdd", base, k))
        source = app("HAdd.hAdd", "src", k)
        value = lam([["hole"], ["hole"]], 0) if fill else lam(["heap", "k"], app("heap", source))
        after = app("stores", "m", dest, value, "n")
        expected_value = 0 if fill else app("m", app(lam(["k"], source), "i"))
        inside = forall(["i"], node("implies", app("LT.lt", "i", "n"),
                                   node("eq", app(after, app(dest, "i")), expected_value)))
        other = app("Or", app("LT.lt", "p", base), app("LE.le", app("HAdd.hAdd", base, "n"), "p"))
        outside = forall(["p"], node("implies", other, node("eq", app(after, "p"), app("m", "p"))))
        goal = node("both", inside, outside)
        if not fill:
            order = app("GT.gt" if reverse else "LT.lt", "dst", "src")
            goal = node("implies", order, goal)
        args = ["m", "lo", "n"] if fill else ["m", "dst", "src", "n"]
        result.append(["define", key, app(), "Prop", forall(args, goal)])

    def window(p, start, previous):
        base = app("HAdd.hAdd", "dst", start)
        end = app("HAdd.hAdd", base, "width")
        inside = node("both", app("LE.le", base, p), app("LT.lt", p, end))
        pos = app("HAdd.hAdd", app("HAdd.hAdd", "src", start), app("HSub.hSub", p, base))
        return node("if", inside, app("m", pos), previous)

    def windows(p):
        return window(p, app("HSub.hSub", "n", "width"), window(p, 0, app("m", p)))

    inside = forall(["i"], node("implies", app("LT.lt", "i", "n"),
                               node("eq", windows(app("HAdd.hAdd", "dst", "i")),
                                    app("m", app("HAdd.hAdd", "src", "i")))))
    other = app("Or", app("LT.lt", "p", "dst"), app("LE.le", app("HAdd.hAdd", "dst", "n"), "p"))
    outside = forall(["p"], node("implies", other, node("eq", windows("p"), app("m", "p"))))
    covers = app("LE.le", "n", app("HAdd.hAdd", "width", "width"))
    goal = node("implies", app("LE.le", "width", "n"), node("implies", covers, node("both", inside, outside)))
    result.append(["define", "CopyEnds", app(), "Prop", forall(["m", "dst", "src", "n", "width"], goal)])
    # Independently require both summary recurrences, the final bounds and
    # every operand/next-height obligation, for an arbitrary block length.
    nat_fn = node("implies", "Nat", "Nat")
    streams = [app(x, "Bytes") for x in ("takes", "gives")]
    def recurrence(key, args, rhs):
        clauses = app(app(app("Nat.zero"), 0), app(app("Nat.succ", "n"), rhs))
        result.append(["definition", key, app(*args), nat_fn, clauses])

    def total(f, i):
        return app("volume", f, i)

    def height(i):
        return app("HSub.hSub", app("HAdd.hAdd", "h", total("gives", i)), total("takes", i))

    def fits(i):
        return app("LE.le", height(i), "cap")

    sn, si = app("Nat.succ", "n"), app("Nat.succ", "i")
    recurrence("volume", [app("f", "Bytes")], app("HAdd.hAdd", total("f", "n"), app("f", "n")))
    demand = app("demand", "takes", "gives", "n")
    growth = app("growth", "takes", "gives", "n")
    recurrence("demand", streams, app("max", demand, app("HSub.hSub", total("takes", sn), total("gives", "n"))))
    recurrence("growth", streams, app("max", growth, app("HSub.hSub", total("gives", sn), total("takes", sn))))
    low = app("LE.le", demand, "h")
    high = app("LE.le", app("HAdd.hAdd", "h", growth), "cap")
    valid = node("both", app("LE.le", total("takes", "n"), app("HAdd.hAdd", "h", total("gives", "n"))), fits("n"))
    balance = node("eq", app("HAdd.hAdd", height(si), app("takes", "i")),
                   app("HAdd.hAdd", height("i"), app("gives", "i")))
    step = node("both", app("LE.le", app("takes", "i"), height("i")),
                node("both", fits("i"), node("both", balance, fits(si))))
    every = forall(["i"], node("implies", app("LT.lt", "i", "n"), step))
    params = app(*streams, app("h", "Nat"), app("cap", "Nat"), app("n", "Nat"))
    statement = node("all", params, node("implies", low, node("implies", high, node("both", valid, every))))
    result.append(["define", "StackPrefixes", app(), "Prop", statement])
    return result


def validate_trace(model):
    require([x for x in model if x[0] != "theorem"] == required_trace_model(),
            "trace policy changed a required operation or postcondition")


def script(vcs, bundle, *, trace=True):
    (model, claims), plan = bundle
    require([c[0] for c in claims] == (list(TRACE) if trace else []), "missing region trace claim")
    require(len(plan) == len(vcs) > 0, "missing arithmetic claims")
    lower = Lower("program")
    lines, goals = ["import Init", "set_option maxHeartbeats 2000000"], []
    for i, (vc, (statement, proof)) in enumerate(zip(vcs, plan, strict=True)):
        require(statement == expected(vc), f"obligation {i}: region policy changed the required goal")
        goal = f"Zag.Region.obligation{i}"
        goals.append(goal)
        lines.append(f"def {goal} : Prop := {lower.term(statement)}")
        lines.append(f"theorem Zag.checked{i} : {goal} := by")
        lines.append(f"  unfold {goal}")
        lines.append("  " + lower.proof(proof).replace("\n", "\n  "))
    if not trace:
        require(model == [], "unexpected air proof declarations")
        return "\n".join(lines) + "\n", goals
    validate_trace(model)
    lines += [lower.declaration(decl) for decl in model]
    for key, proof in claims:
        lines.append(f"theorem Zag.checked{len(goals)} : {key} := by")
        lines.append("  " + lower.proof(proof).replace("\n", "\n  "))
        goals.append(key)
    return "\n".join(lines) + "\n", goals


def digest(data):
    return hashlib.sha256(data).hexdigest()


def snapshot(project):
    root = project.resolve(strict=True)
    files = {}
    for name in FILES:
        path = root / name
        require(path.resolve() == path and path.is_file(), f"expected a regular file: {path}")
        files[name] = path.read_bytes()
    return files


def verify(work, files, vcs, tools, libraries, timeout, zig_pin, lean_pin, sites, *, declarations=None, edges=(), trace=True):
    zig, lean = tools("zig"), tools("lean")

    def run(argv, label):
        p = subprocess.run(argv, cwd=work, capture_output=True, timeout=timeout, text=True)
        if p.returncode:
            msg = p.stderr + p.stdout
            match = re.search(r'Proof\.lean:(\d+):', msg)
            if match:
                i = int(match[1])
                matches = re.findall(r'theorem Zag.checked([0-9]+)', '\n'.join(proof.splitlines()[:i]))
                if "abbrev Bytes" in "\n".join(proof.splitlines()[:i]) and len(matches) <= len(vcs):
                    label += ": region trace theory"
                elif matches:
                    n = int(matches[-1])
                    if n >= len(vcs):
                        label += f": trace {TRACE[n - len(vcs)]}"
                    else:
                        where = next(s for s in sites if n in s["goals"])
                        label += f": {where['file']}:{where['line']} {where['method']} {where['kind']}"
            raise ValueError(label + "\n" + msg[:2800])
        return p.stdout.strip()

    require(run([zig, "version"], "missing Zig") == zig_pin, "expected Zig " + zig_pin)
    require(run([lean, "--version"], "missing Lean").startswith(
        "Lean (version " + lean_pin.split(":v")[1] + ","), "expected " + lean_pin)
    for name, data in files.items():
        path = work / name
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_bytes(data)
        run([zig, "ast-check", name], f"Zig parser rejected {name}")
    # The only empty input is the trace-theorem smoke test. For real
    # projects require Zig's parser to locate every attributed caller.
    syntax = region_calls.check(work, files, zig, run, declarations, edges) if files else []
    (work / "Derive.zig").write_bytes(libraries["Derive.zag"])
    for module in (("Regions", "RegionTrace") if trace else ("Regions",)):
        (work / (module + ".zig")).write_bytes(libraries[module + ".zag"].replace(b'"zag/Derive"', b'"Derive.zig"'))
    (work / "Replay.lean").write_bytes(libraries["Replay.lean"])
    (work / "claims.zig").write_text(zig_plan(vcs, trace=trace))
    proof = ""
    run([zig, "build-obj", "claims.zig", "-OReleaseFast", "-fllvm", "-fstrip"],
        "Zag region proof construction failed")
    plan = plan_section((work / "claims.o").read_bytes())
    proof, goals = script(vcs, plan, trace=trace)
    (work / "Proof.lean").write_text(proof)
    run([lean, "-j2", "-DwarningAsError=true", "-o", "Proof.olean", "Proof.lean"],
        "region proof not established")
    replay = run([lean, "-j2", "--run", "Replay.lean", *goals], "kernel replay failed")
    require(replay == f"kernel replay accepted {len(goals)}", "incomplete kernel replay")
    return digest(proof.encode()), replay, syntax


def location(files, spec):
    if spec is None:
        return None
    path, sep, index = spec.rpartition(":")
    require(sep and index.isascii() and index.isdecimal(), "expected a location like src/core/verified_evm_mem.zig:153")
    require(path in files, f"{path}: outside the selected inputs")
    lines = files[path].decode().split("\n")
    line = int(index)
    require(0 < line <= len(lines), f"{path}: line outside source file")
    return dict(file=path, line=line, source=lines[line - 1], paths=[])


def explain_paths(detail, profiles):
    print(f"\n{detail['file']}:{detail['line']}  {detail['source'].strip()}")
    for edge in detail.get("contracts", []):
        print(f"  {edge['caller']} → {edge['callee']} · {edge['profile']}")
        print("    " + edge["requirement"])
        print("    Entry goals " + ", ".join(map(str, edge["goals"])))
        for fact, ids in edge.get("return_evidence", {}).items():
            print("    Return · " + fact + " · " + ", ".join(map(str, ids)))
    if detail["paths"]:
        print("Paths before simplification. Goal numbers index the obligation table.")
    for path in detail["paths"]:
        print(f"  [{path['goal']}] {path['method']} · {path['kind']}")
        if path["assumptions"]:
            print("      given " + " and ".join(path["assumptions"]))
        print("      show  " + path["conclusion"])
    for key in dict.fromkeys(p["profile"] for p in detail["paths"]):
        if not profiles[key]["external_preconditions"]:
            continue
        print(f"  {key} · caller contracts")
        for fact in profiles[key]["external_preconditions"]:
            print("    - " + fact)


def source_index(root):
    return sorted(p.relative_to(root).as_posix() for p in (root / "src").rglob("*.zig") if p.is_file())


def receipt_preflight(expected, report, zig_pin, lean_pin):
    """Reject stale evidence cheaply. A match always requires a full replay."""
    require(type(expected) is dict and expected.get("format") == report["format"],
            "expected a Zag region receipt from --record")
    for category in ("zig_inputs", "libraries", "checker"):
        old, new = expected.get(category), report[category]
        require(isinstance(old, dict), f"stale region receipt: missing {category}")
        changed = [k for k in sorted(old.keys() | new.keys()) if old.get(k) != new.get(k)]
        require(not changed, f"stale region receipt: {category} changed: " + ", ".join(changed))
    require(expected.get("zig") == zig_pin and expected.get("lean") == lean_pin,
            "stale region receipt: toolchain pins changed")
    # JSON equality in Python otherwise considers true and 1 interchangeable.
    for k in report:
        require(k in expected and json.dumps(expected[k], sort_keys=True) == json.dumps(report[k], sort_keys=True),
                f"stale region receipt: {k} changed")


def run(opts, root, zig_pin, lean_pin, tools, publish):
    require(math.isfinite(opts.timeout) and opts.timeout > 0, "timeout must be finite and positive")
    require(not (opts.plan and (opts.record or opts.against)), "--plan cannot produce or validate receipts")
    outputs = [p for p in (opts.html, opts.record) if p is not None]
    require(len(set(p.resolve() for p in outputs)) == len(outputs), "choose separate paths for the report and receipt")
    for path in outputs:
        require(not path.exists() and not path.is_symlink(), f"output already exists: {path}")
        require(path.parent.is_dir(), f"missing output directory: {path.parent}")
    previous = opts.against.read_bytes() if opts.against else None
    files = snapshot(opts.checkout)
    libraries = {n: (root / "lib" / n).read_bytes() for n in ("Regions.zag", "RegionTrace.zag", "Derive.zag", "Replay.lean")}
    modules = (Path(__file__), region_calls.PARSER, *(Path(m.__file__) for m in
               (frame_regions, stack_regions, word_regions, search_regions, pool_regions, reservation_regions,
                handler_regions, depth_regions, bytecode_regions, guard_regions, bounds_regions,
                stackops_regions, baseline_regions, view_regions, fusion_regions,
                accum_regions, entry_regions, operand_regions, caller_contracts, frame_entry, foreign_regions, schedule_regions,
                tier0_regions, copy_entry, tier0_entry, pad_regions, step_entry, flat_arrays, code_store_regions,
                borrow_entry, cache_regions, evmc_regions, region_calls)),
               *(root / "compiler" / f for f in ("frame_syntax.py", "safe_policy.py", "comptime.py", "capture.py")),
               root / "zag")
    drivers = {str(p.relative_to(root)): digest(p.read_bytes()) for p in modules}
    detail = location(files, opts.explain)
    paths_by_site = {} if opts.html else None
    profiles, vcs, sites = capture(files, explain=detail, paths_by_site=paths_by_site)
    edges = caller_contracts.all_edges(profiles)
    if detail is not None:
        detail["contracts"] = [e for e in edges if e["file"] == detail["file"] and e["line"] == detail["line"]]
        require(detail["paths"] or detail["contracts"], f"{opts.explain}: no obligations attributed to this line")
    index = source_index(opts.checkout)
    report = {
        "format": "zag.regions.2", "profile": "guillotine",
        "zig_inputs": {k: digest(v) for k, v in files.items()},
        "libraries": {k: digest(v) for k, v in libraries.items()}, "checker": drivers,
        "trace_theorems": TRACE, "declarations": inventory(files, profiles, sites),
        "profiles": profiles, "sites": sites, "obligations": [vars(v) for v in vcs],
        "other_src_zig_files": [f for f in index if f not in files],
        "trusted": ["source readers, effect summaries and verification-condition generation",
                    "scope-specific caller contracts, initialized live storage, target ABI",
                    "defined scalar operations, Zig semantics, compiler, allocator and Lean kernel"],
    }
    scope = caller_contracts.scope(opts.checkout, index, files, report["declarations"], profiles)
    report.update(scope=scope, whole_project=not scope["blockers"])
    if opts.require_complete and scope["blockers"]:
        raise ValueError("whole-project proof unavailable: " + " · ".join(scope["blockers"]))
    if previous is not None:
        receipt_preflight(json.loads(previous), report, zig_pin, lean_pin)
    if not opts.plan:
        with tempfile.TemporaryDirectory(prefix="zag-regions-") as temp:
            proof, replay, syntax = verify(Path(temp), files, vcs, tools, libraries, opts.timeout, zig_pin, lean_pin,
                                           sites, declarations=report["declarations"], edges=edges)
        report["call_profile_order"] = list(profiles)
        report["call_syntax"] = syntax
        report.update(proof=proof, replay=replay, zig=zig_pin, lean=lean_pin)
        require(files == snapshot(opts.checkout) and index == source_index(opts.checkout)
                and scope == caller_contracts.scope(opts.checkout, index, files, report["declarations"], profiles),
                "source or inventory changed during region verification")
        require(all((root / "lib" / k).read_bytes() == v for k, v in libraries.items()),
                "proof library changed during verification")
        require(all(digest((root / k).read_bytes()) == v for k,v in drivers.items()),
                "checker changed during verification")
        if opts.against:
            require(previous == opts.against.read_bytes(), "receipt changed during verification")
            require(json.dumps(json.loads(previous), sort_keys=True) == json.dumps(report, sort_keys=True),
                    "stale region receipt: replay result changed")
    artifacts = []
    if opts.html:
        from . import region_report
        artifacts.append((opts.html, region_report.render(report, files, paths_by_site, detail), False))
    if opts.record:
        artifacts.append((opts.record, (json.dumps(report, indent=2) + "\n").encode(), False))
    if artifacts:
        publish(artifacts)
    if opts.json:
        output = {"status": "plan" if opts.plan else "proved-conditional", "report": report}
        if detail is not None:
            output["explanation"] = detail
        print(json.dumps(output))
        return
    print(f"Guillotine · {len(files)} Zig inputs · {len(index)} src Zig files present")
    for key, profile in profiles.items():
        print(f"  {key}: {len(profile['methods'])} declarations")
    ds = [d for group in report["declarations"].values() for d in group]
    print("Declarations by check · " + " · ".join(f"{sum(d['mode'] == k for d in ds)} {k}"
          for k in ("obligations", "partial", "structural", "scalar-footprint", "uncovered")))
    print("Analysis only · no proofs checked" if opts.plan else report["replay"])
    print(f"{len(vcs)} arithmetic obligations + {len(TRACE)} trace claims · conditional on caller frames and trusted source extraction")
    print(f"{len(edges)} caller implications · conditional on the enclosing profiles")
    if not opts.plan:
        print(f"{len(syntax)} distinct calls matched by the Zig parser · syntactic targets only")
    for reason in scope["blockers"]:
        print(f"  Open · {reason}")
    if opts.callers:
        for edge in edges:
            print(f"  {edge['file']}:{edge['line']} · {edge['caller']} → {edge['callee']}")
            print(f"    {edge['requirement']} · goals " + ", ".join(map(str, edge["goals"])))
    if opts.html:
        print(f"Offline report · {opts.html}")
    print("Use --html PATH or --json to inspect coverage, --require-complete to reject partial coverage")
    if detail is not None:
        explain_paths(detail, profiles)
