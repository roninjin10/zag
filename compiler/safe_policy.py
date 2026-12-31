"""Evaluate proof libraries in Zag comptime and lower structured derivations.

The compiler supplies subject identifiers, never the policy. Programs and
proofs cross the Zig boundary as data. The final theorem is fixed by --safe.
"""
from dataclasses import dataclass
from pathlib import Path
import re
import subprocess
import textwrap

from .capture import require
from .comptime import plan_section
from .project import LIB, references, local


def ident(s):
    require(isinstance(s, str) and re.fullmatch(r"[a-zA-Z][a-zA-Z_0-9]*", s),
            "expected a proof identifier")
    return s


def qualified(s):
    require(isinstance(s, str) and re.fullmatch(r"[a-zA-Z][a-zA-Z_0-9]*(?:\.(?:[a-zA-Z][a-zA-Z_0-9]*|[1-9][0-9]*))*", s),
            "expected a proof name or field projection")
    return s


def items(node):
    match node:
        case ["app", list(xs)]:
            return xs
    raise ValueError("expected a proof tuple")


def names(xs):
    return " ".join(map(ident, xs))


def indented(s):
    return textwrap.indent(s, "  ")


class Lower:
    def __init__(self, subject):
        self.subject = qualified(subject)

    def binders(self, args):
        bs = []
        for arg in items(args):
            if isinstance(arg, list) and arg and arg[0] == "implicit":
                key, ty = arg[1]
                bs.append(f"{{{ident(key)} : {self.term(ty)}}}")
            else:
                key, ty = items(arg)
                bs.append(f"({ident(key)} : {self.term(ty)})")
        return " ".join(bs)

    def pattern(self, node):
        match node:
            case ["hole"]:
                return "_"
            case ["patterns", patterns]:
                return ", ".join(self.pattern(p) for p in patterns)
            case str():
                return ident(node)
            case ["app", [tag, *args]]:
                return " ".join([qualified(tag), *map(self.pattern, args)])
        raise ValueError("invalid constructor pattern")

    def equations(self, clauses):
        for clause in items(clauses):
            pattern, rhs = items(clause)
            yield f"| {self.pattern(pattern)} => {self.term(rhs)}"

    def declaration(self, node):
        match node:
            case ["theorem", key, ["all", [args, result]], ["seq", [["intro", ns], *steps]]]:
                # Use theorem binders directly when the author introduces the
                # whole telescope. Premises may be needed only by the proof.
                require(ns == [arg[1][0] for arg in items(args)], "theorem binder mismatch")
                header = f"theorem {qualified(key)} {self.binders(args)} : {self.term(result)}"
                return header + " := by\n" + indented(self.proof(["seq", steps]))
            case ["theorem", key, statement, proof]:
                return f"theorem {qualified(key)} : {self.term(statement)} := by\n" + indented(self.proof(proof))
            case ["define", key, params, result, value]:
                return (f"def {qualified(key)} {self.binders(params)} : {self.term(result)} := "
                        + self.term(value))
            case ["definition", key, params, result, clauses]:
                body = [f"def {qualified(key)} {self.binders(params)} : {self.term(result)}"]
                return "\n".join(body + ["  " + line for line in self.equations(clauses)])
            case ["alias", key, ty]:
                return f"abbrev {ident(key)} := {self.term(ty)}"
            case ["record", key, fields]:
                body = [f"structure {ident(key)} where"]
                for field in items(fields):
                    label, ty = items(field)
                    body.append(f"  {ident(label)} : {self.term(ty)}")
                return "\n".join(body)
            case ["data", key, choices, bool() as equality]:
                body = [f"inductive {ident(key)}"]
                for choice in items(choices):
                    tag, *args = items(choice)
                    bs = self.binders(["app", args])
                    body.append(f"  | {ident(tag)}" + (" " + bs if bs else ""))
                if equality:
                    body.append("  deriving DecidableEq")
                return "\n".join(body)
        raise ValueError("invalid theory declaration")

    def term(self, node):
        t = self.term
        match node:
            case str():
                return qualified(node)
            case int() if type(node) is int and node >= 0:
                return str(node)
            case ["subject"]:
                return self.subject
            case ["hole"]:
                return "_"
            case ["app", [fn, *args]]:
                return "(" + " ".join(map(t, [fn, *args])) + ")"
            case ["tuple", [x, *xs]]:
                return "⟨" + ", ".join(map(t, [x, *xs])) + "⟩"
            case ["update", [x, field, value]]:
                return f"({{ {t(x)} with {ident(field)} := {t(value)} }})"
            case ["let", [key, value, body]]:
                return f"(let {ident(key)} := {t(value)}; {t(body)})"
            case ["if", [cond, yes, no]]:
                return f"(if {t(cond)} then {t(yes)} else {t(no)})"
            case ["given", [key, cond, yes, no]]:
                return f"(if {ident(key)} : {t(cond)} then {t(yes)} else {t(no)})"
            case ["match", [x, choices]]:
                return f"(match {t(x)} with " + " ".join(self.equations(choices)) + ")"
            case ["pair", [p, q]]:
                return f"⟨{t(p)}, {t(q)}⟩"
            case ["field", [a, key]]:
                return f"({t(a)}).{ident(key)}"
            case ["eq" | "both" | "implies" as tag, [a, b]]:
                op = {"eq": "=", "both": "∧", "implies": "→"}[tag]
                return f"({t(a)} {op} {t(b)})"
            case ["all", [args, body]]:
                return f"(∀ {self.binders(args)}, {t(body)})"
            case ["lambda", [args, body]]:
                params = " ".join("_" if p == ["hole"] else ident(p) for p in items(args))
                return f"(fun {params} => {t(body)})"
            case ["by", proof]:
                return "(by\n" + indented(self.proof(proof)) + ")"
        raise ValueError("invalid proof term")

    def proof(self, node):
        t, p = self.term, self.proof
        match node:
            case ["seq", [first, *rest]]:
                return "\n".join(map(p, [first, *rest]))
            case ["intro", [key, *rest]]:
                return "intro " + names([key, *rest])
            case ["exact" | "apply" as cmd, [x]]:
                return f"{cmd} {t(x)}"
            case ["obtain", [key, x]]:
                return f"have {ident(key)} := {t(x)}"
            case ["lemma", [key, statement, body]]:
                return f"have {ident(key)} : {t(statement)} := by\n" + indented(p(body))
            case ["cases" | "unfold" as cmd, [key]]:
                return f"{cmd} {qualified(key)}"
            case ["induction", [key, others]]:
                general = names(items(others))
                return "induction " + ident(key) + (" generalizing " + general if general else "")
            case ["case", [[tag, *args], body]]:
                return f"case {names([tag, *args])} =>\n" + indented(p(body))
            case ["byCases", [h, predicate, left, right]]:
                return f"by_cases {ident(h)} : {t(predicate)}\n" + "\n".join(
                    "· " + indented(p(x))[2:] for x in [left, right])
            case ["inspect", [h, x]]:
                return f"cases {ident(h)} : {t(x)}"
            case ["substitute", [key]]:
                return "subst " + ident(key)
            case ["simpAll", []]:
                return "simp_all"
            case ["using", [rules, x]]:
                return "simpa [" + ", ".join(map(t, items(rules))) + "] using " + t(x)
            case ["split", [left, right]]:
                return "split\n" + "\n".join("· " + indented(p(x))[2:] for x in [left, right])
            case ["each", [body]]:
                return "all_goals\n" + indented(p(body))
            case ["rewrite", [first, *rest]]:
                return "rw [" + ", ".join(map(t, [first, *rest])) + "]"
            case ["rename", [key]]:
                return "rename_i " + ident(key)
            case ["simp" | "simplify" as how, [rules, at]]:
                rs = ", ".join(map(t, items(rules)))
                return ("simp only" if how == "simp" else "simp") + (" [" + rs + "]" if rs else "") + (
                    "" if at == "target" else " at " + ident(at))
            case ["constructor", []]:
                return "constructor"
            case ["arithmetic", []]:
                return "omega"
            case ["assumption", []]:
                return "assumption"
        raise ValueError("invalid proof step")


def render(node):
    """Encode the same immutable command tree for comptime reflection."""
    def ref(r):
        slot, token = r
        return f".{{.slot={slot},.token={token}}}"

    def exp(x):
        match x:
            case ("val" | "reg" | "inputByte" as tag, n):
                return f"&.{{.{tag}={n}}}"
            case ("len", r):
                return "&.{.len=" + ref(r) + "}"
            case ("bin", op, left, right):
                return f"&.{{.bin=.{{.{op},{exp(left)},{exp(right)}}}}}"
        raise ValueError("unknown safe expression")

    def guard(g):
        op, a, b = g
        return f".{{.{op},{exp(a)},{exp(b)}}}"

    def record(tag, *args):
        return "&.{." + tag + "=.{" + ",".join(map(str, args)) + "}}"

    match node:
        case ("skip",):
            return "&@as(s.Cmd,.skip)"
        case ("seq", a, b):
            return record("seq", render(a), render(b))
        case ("branch", g, a, b):
            return record("branch", guard(g), render(a), render(b))
        case ("loop", g, b):
            return record("loop", guard(g), render(b))
        case ("localBuf", r, n, b):
            return record("localBuf", ref(r), exp(n), render(b))
        case ("loan", r, tok, rw, lo, hi, b):
            return record("loan", ref(r), tok, str(rw).lower(), exp(lo), exp(hi), render(b))
        case ("move", r, tok, b):
            return record("move", ref(r), tok, render(b))
        case ("atom", ("set", d, v)):
            return record("set", d, exp(v))
        case ("atom", ("load", d, r, i)):
            return record("load", d, ref(r), exp(i))
        case ("atom", ("store", r, i, v)):
            return record("store", ref(r), exp(i), exp(v))
        case ("atom", ("grow", r, n)):
            return record("grow", ref(r), exp(n))
    raise ValueError("unknown safe command")


@dataclass
class Derivations:
    shared: str
    bodies: list[str]
    auxiliary: str
    extra: list[tuple[str, str]]


def generate(zig, work, entries, timeout, policy=None):
    """Return the mandatory proof bodies and the exact library snapshot."""
    folder = work / "derivation"
    folder.mkdir()
    libraries, files = {}, {}
    bundled = {"zag/" + k: LIB / (k + ".zag") for k in ("Safety", "Derive", "Semantics", "Source")}

    def stage(path, root):
        if path in files:
            return files[path]
        files[path] = filename = f"lib{len(files)}.zig"
        libraries[path] = path.read_bytes()
        source = libraries[path].decode()
        chunks, offset = [], 0
        for ref in references(source, path.name):
            require(ref.kind == "import", f"{ref.where}: expected a Zag proof import")
            if ref.name == "std":
                continue
            if ref.name in bundled:
                dep = stage(bundled[ref.name], LIB)
            else:
                require(ref.name.endswith(".zag"), f"{ref.where}: expected a .zag library")
                dep = stage(local(root, path.parent, ref), root)
            chunks += [source[offset:ref.start], f'@import("{dep}")']
            offset = ref.end
        (folder / filename).write_text("".join(chunks) + source[offset:])
        return filename

    library = stage(bundled["zag/Safety"], LIB)
    api = stage(bundled["zag/Derive"], LIB)
    program = [f'const s = @import("{library}");', f'const d = @import("{api}");']
    if policy is not None:
        policy = Path(policy).resolve()
        require(policy.suffix == ".zag" and policy.is_file(), "expected a .zag proof policy")
        program.append(f'const extra = @import("{stage(policy, policy.parent)}");')
    program += ["const plan = blk: {", "    @setEvalBranchQuota(10000000);"]
    bodies, extra = [], []
    auxiliary = 'if (@hasDecl(extra, "theory")) extra.theory() else "[]"' if policy else '"[]"'
    for i, (name, cmd) in enumerate(entries.items()):
        ident(name)
        program.append(f'    const x{i} = s.Entry{{ .name="{name}", .body={render(cmd)} }};')
        bodies.append(f"s.prove(x{i}).ir")
        if policy is not None:
            extra.append(f"d.encode(extra.prove(x{i}))")
    require(bodies, "no safe entries")

    def join(parts):
        return ' ++ "," ++ '.join(parts) or '""'

    # Finish the mandatory model and every mandatory derivation before
    # serializing any extension. Their order is fixed even for a custom policy.
    program += ['    break :blk "[" ++ s.theory() ++ ",[" ++ ' + join(bodies)
                + ' ++ "]," ++ (' + auxiliary + ') ++ ",[" ++ ' + join(extra) + ' ++ "]]";', '};',
                'export const zag_plan: [plan.len]u8 linksection("__DATA,__zag") = plan[0..plan.len].*;']
    (folder / "proof.zig").write_text("\n".join(program))
    result = subprocess.run([zig, "build-obj", "proof.zig", "-OReleaseFast", "-fllvm", "-fstrip"],
                            cwd=folder, capture_output=True, text=True, timeout=timeout)
    if result.returncode:
        reason = result.stderr
        for path, file in files.items():
            reason = reason.replace(file + ":", path.name + ":")
        raise ValueError("Zag safety proof failed at comptime\n" + reason.rstrip())
    try:
        theory, plans, auxiliary, claims = plan_section((folder / "proof.o").read_bytes())
        require(isinstance(plans, list) and len(plans) == len(entries), "incomplete safety derivations")
        require(isinstance(claims, list) and len(claims) == (len(entries) if policy else 0),
                "incomplete policy derivations")
        shared = "\n\n".join(Lower("program").declaration(x) for x in theory)
        bodies = [Lower("Zag.Subject." + name).proof(p) for name, p in zip(entries, plans)]
        extra = [(Lower("program").term(prop), Lower("Zag.Subject." + name).proof(p))
                 for name, (prop, p) in zip(entries, claims)]
        extension = "\n\n".join(Lower("program").declaration(x) for x in auxiliary)
        return Derivations(shared, bodies, extension, extra), libraries
    except (KeyError, TypeError, IndexError, RecursionError, ValueError) as e:
        raise ValueError(f"invalid Zag safety derivation: {e}") from e
