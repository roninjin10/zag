"""Replay the universal call-walk rules. The graph checker supplies the premises."""
import hashlib
import json
import math
from pathlib import Path
import subprocess
import tempfile

from .capture import require
from .comptime import plan_section
from .project import LIB
from .safe_policy import Lower


CLAIMS = ("CallClosure", "CapabilityTransfer")


def expected():
    """Pin both propositions independently of the Zag declarations and tactics."""
    def app(*terms):
        return ["app", list(terms)]

    def arrow(*terms):
        result = terms[-1]
        for premise in reversed(terms[:-1]):
            result = ["implies", [premise, result]]
        return result

    def both(left, right):
        return ["both", [left, right]]

    def forall(params, body):
        return ["all", [app(*(app(k, v) for k, v in params)), body]]

    def covers(body, caps):
        return forall([("k", "Nat")], arrow(app("needs", body, "k"), app(caps, "k")))

    pred = arrow("Nat", "Prop")
    relation = arrow("Nat", pred)
    pair = [("a", "Nat"), ("b", "Nat")]
    source, edge = app("member", "a"), app("edge", "a", "b")
    closed = forall(pair, arrow(source, edge, app("member", "b")))
    graph = [("edge", relation), ("member", pred)]
    path = [("walk", arrow("Nat", "Nat")), ("n", "Nat")]
    start = app("member", app("walk", 0))
    i = ("i", "Nat")
    nxt = app("Nat.succ", "i")
    here, there = app("walk", "i"), app("walk", nxt)
    call = app("edge", here, there)

    def prefixes(step, conclusion):
        follows = forall([i], arrow(app("LT.lt", "i", "n"), step))
        result = arrow(app("LE.le", "i", "n"), both(app("member", here), conclusion))
        return arrow(follows, forall([i], result))

    checked = forall([("a", "Nat")], arrow(source, app("holds", "a")))
    local = graph + [("holds", pred)] + path
    closure = forall(local, arrow(closed, checked, start, prefixes(call, app("holds", here))))
    step = arrow("Nat", "Nat", pred, pred, "Prop")
    transfer = forall(pair + [("before", pred), ("after", pred)],
                      arrow(source, edge, app("step", "a", "b", "before", "after"),
                            covers("a", "before"), covers("b", "after")))
    state = graph + [("needs", relation), ("step", step)] + path + [("caps", relation)]
    initial = covers(app("walk", 0), app("caps", 0))
    actual = app("step", here, there, app("caps", "i"), app("caps", nxt))
    result = prefixes(both(call, actual), covers(here, app("caps", "i")))
    capabilities = forall(state, arrow(closed, transfer, start, initial, result))
    return [["define", key, app(), "Prop", goal]
            for key, goal in zip(CLAIMS, (closure, capabilities), strict=True)]


MODES = {"read": "read", "preserving-store": "store", "write": "write", "update": "update"}


def bindings(data):
    """Independently reconstruct each renaming from the checked graph."""
    graph = data["records"]
    result = {}
    for k in sorted(graph):
        body = graph[k]
        if "open" in body:
            if "prefix" not in body:
                continue
            body = body["prefix"]
            origin = "Prefix"
        else:
            origin = "Transfer"
        transfers = {(pc, p): (root, mode) for pc, p, root, mode in body["transfers"]}
        require(len(transfers) == len(body["transfers"]), "duplicate permission")
        for pc, target in body["calls"]:
            rows = []
            for p, need in sorted(graph[target]["requires"].items()):
                root, m = transfers.pop((pc, p))
                require(m == need, "wrong callee permission")
                if root < 0:
                    have = "read"
                    key = -2*root - 1
                else:
                    have = body["requires"][root]
                    key = 2*root
                rows.append((key, MODES[have], MODES[need]))
            if rows:
                name = f"{origin}{k}At{pc}To{target}"
                require(name not in result, "duplicate call proof")
                result[name] = rows
        require(not transfers, "unmatched permission")
    counts = data["counts"]["all"]
    require(len(result) == counts["withPermissionTransfer"] + counts["prefixTransfers"], "transfer count mismatch")
    for k in sorted(graph):
        rec = graph[k]
        if "open" in rec:
            rec = rec.get("prefix", {})
        for pc, kind, pos, length in rec.get("bounds", ()):
            require(kind in ("array", "guard"), "unrecognised bound")
            name = f"Element{k}At{pc}"
            require(name not in result, "duplicate element proof")
            result[name] = (pos, length) if kind == "array" else (None, None)
    for entry in data["entries"].values():
        if entry["status"] == "conditional typed accesses" and entry["requires"]:
            result[f'Foreign{entry["id"]}'] = [
                (2*p, MODES[entry["supplied"][p]], MODES[need]) for p, need in sorted(entry["requires"].items())]
    return result


def statement(rows):
    def app(*args):
        return ["app", list(args)]

    def mk(op, *args):
        return [op, list(args)]

    if isinstance(rows, tuple):
        pos, length = rows
        params = ["base", "width", "limit"]
        dynamic = pos is None
        if dynamic:
            pos, length = "pos", "len"
            params.extend([pos, length])

        def fits(n):
            return app("LE.le", app("Nat.add", "base", app("Nat.mul", n, "width")), "limit")
        body = mk("implies", fits(length), fits(app("Nat.succ", pos)))
        if dynamic:
            body = mk("implies", app("LT.lt", pos, length), body)
        return mk("all", app(*(app(a, "Nat") for a in params)), body)

    def cap(mode, slot):
        r, w = app("allowed", slot, 0), app("allowed", slot, 1)
        return {"read": r, "store": w, "update": mk("both", r, w),
                "write": mk("both", w, app("allowed", slot, 2))}[mode]

    conclusion = None
    for i, (key, _, need) in enumerate(rows):
        want = cap(need, key)
        conclusion = want if not i else mk("both", conclusion, want)
        for earlier, _, other in rows[:i]:
            if need != "read" or other != "read":
                conclusion = mk("both", conclusion, mk("eq", app("Nat.beq", earlier, key), "false"))
    for key, have, _ in reversed(rows):
        conclusion = mk("implies", cap(have, key), conclusion)
    args = app(app("allowed", mk("implies", "Nat", mk("implies", "Nat", "Prop"))))
    return mk("all", args, conclusion)


def instantiate(groups):
    # Generate only numeric bindings and the four mode tags. All definitions
    # and proofs, including the variable-arity conjunction, live in Zag.
    if not groups:
        return "program()"
    expr = []
    for i, (label, rows) in enumerate(groups.items(), start=len(CLAIMS)):
        if isinstance(rows, tuple):
            x, n = rows
            require((x is None and n is None) or all(type(v) is int and 0 <= v < 2**64 for v in rows),
                    "invalid element proof")
            fixed = "false" if x is None else "true"
            expr.append(f'element("{label}",{i},{fixed},{x or 0},{n or 0})')
            continue
        args = ",".join(f".{{.key={k},.have=.{h},.need=.{n}}}" for k, h, n in rows)
        expr.append(f'concrete("{label}",{i},&.{{{args}}})')
    # Keep tuple concatenations shallow and the serialization independent
    # of the number of call sites.
    while len(expr) > 1:
        expr = ["(" + " ++ ".join(expr[i:i+2]) + ")" for i in range(0, len(expr), 2)]
    return 'program()[0..program().len-1] ++ "," ++ d.theory(' + expr[0] + ')[1..]'



def script(plan, groups=None):
    groups = groups or {}
    n = len(CLAIMS)
    require(isinstance(plan, list) and len(plan) == 2 * (n + len(groups)), "incomplete call closure theory")
    # JSON distinguishes a literal 0 from false.
    require(json.dumps(plan[:n]) == json.dumps(expected()), "changed call closure proposition")
    for i, declaration in enumerate(plan[n:2*n]):
        require(isinstance(declaration, list) and len(declaration) == 4 and
                declaration[:3] == ["theorem", f"Zag.checked{i}", CLAIMS[i]], "wrong call closure claim")
    for i, (key, args) in enumerate(groups.items(), start=n):
        prop, thm = plan[2*i:2*i+2]
        fixed = ["define", key, ["app", []], "Prop", statement(args)]
        require(json.dumps(fixed) == json.dumps(prop), "changed concrete permission statement")
        require(isinstance(thm, list) and len(thm) == 4 and
                thm[:3] == ["theorem", f"Zag.checked{i}", key], "changed concrete permission theorem")
    return "import Init\n" + "\n".join(map(Lower("program").declaration, plan)) + "\n"


def verify(work: Path, timeout: int, groups=None) -> dict:
    groups = groups or {}
    claims = [*CLAIMS, *groups]
    require(math.isfinite(timeout) and timeout > 0, "expected a positive timeout")
    with tempfile.TemporaryDirectory(dir=work, prefix="call-closure-") as tmp:
        folder = Path(tmp)

        def run(argv):
            p = subprocess.run(argv, cwd=folder, text=True, capture_output=True, timeout=timeout)
            require(p.returncode == 0, f"call closure {argv[0]} failed\n" + (p.stderr + p.stdout)[:2800])
            return p.stdout.strip()

        zig = (LIB.parent / ".zigversion").read_text().strip()
        lean = (LIB.parent / "lean-toolchain").read_text().strip()
        require(run(["zig", "version"]) == zig, "expected Zig " + zig)
        require(run(["lean", "--version"]).startswith("Lean (version " + lean.split(":v")[1] + ","),
                "expected " + lean)
        (folder / "Derive.zig").write_bytes((LIB / "Derive.zag").read_bytes())
        (folder / "Replay.lean").write_bytes((LIB / "Replay.lean").read_bytes())
        source = (LIB / "CallClosure.zag").read_text().replace('"zag/Derive"', '"Derive.zig"')
        (folder / "claims.zig").write_text(source + """
const plan = blk: { @setEvalBranchQuota(50000000); break :blk """ + instantiate(groups) + """; };
export const zag_plan: [plan.len]u8 linksection("__DATA,__zag") = plan[0..plan.len].*;
""")
        run(["zig", "build-obj", "claims.zig", "-OReleaseFast", "-fllvm", "-fstrip"])
        proof = script(plan_section((folder / "claims.o").read_bytes()), groups)
        (folder / "Proof.lean").write_text(proof)
        run(["lean", "-j2", "-DwarningAsError=true", "-o", "Proof.olean", "Proof.lean"])
        replay = run(["lean", "-j2", "--run", "Replay.lean", *claims])
        require(replay == f"kernel replay accepted {len(claims)}", "incomplete call closure replay")
        return dict(claims=claims, theory=hashlib.sha256(proof.encode()).hexdigest(), replay=replay)
