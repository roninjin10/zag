"""Compile proof-only Zag code in a separate Zig compilation unit."""
import json
import re
import struct
import subprocess

from .capture import require, reflect, text_words
from .air import admit
from .logic import Lower, name
from .view import describe

HEADER = re.compile(r"proof comptime\s*\((.*)\)\s*\{")
IMPORT = re.compile(r'@import\("((?:[A-Za-z][A-Za-z0-9_]*/)*[A-Za-z][A-Za-z0-9_]*\.zag)"\)')


def plan_section(obj):
    magic, cpu, _, kind, commands, _, _, _ = struct.unpack_from("<8I", obj)
    require((magic, cpu, kind) == (0xfeedfacf, 0x100000c, 1), "bad proof object")
    pos, found = 32, []
    for _ in range(commands):
        cmd, size = struct.unpack_from("<II", obj, pos)
        if cmd == 0x19:
            n, = struct.unpack_from("<I", obj, pos+64)
            for i in range(n):
                sec, seg, _, length, off, _, _, rel = struct.unpack_from("<16s16sQQIIII", obj, pos+72+80*i)
                if (sec.rstrip(b"\0"), seg.rstrip(b"\0")) == (b"__zag", b"__DATA"):
                    require(not rel and off+length <= len(obj), "bad proof section")
                    found.append(obj[off:off+length])
        pos += size
    require(len(found) == 1, "missing or duplicate comptime proof data")
    return json.loads(found[0])


def translate(zig, work, source, lines, ir, obj, core, api, timeout):
    header = HEADER.fullmatch(lines[0].decode().strip())
    require(header, f"{source.name}: expected proof comptime (exportName) {{")
    subjects, libraries, air, desc = {}, {}, {}, []
    runtime = (work / "unit.zig").read_bytes()
    for raw in header[1].split(","):
        arg = raw.strip()
        target = re.fullmatch(r"@(text|air)\((\w+)\)", arg)
        symbol = name(target[2] if target else arg)
        key = target[1] + "_" + symbol if target else symbol
        require(key not in subjects, "duplicate subject " + key)
        words = None
        if target and target[1] == "air":
            definition, air[symbol] = admit(work / "air", symbol, runtime)
        elif target:
            words = text_words(obj, symbol)
            definition = "Zag.Text := ⟨[" + ", ".join(map(hex, words)) + "]⟩"
        else:
            definition = "Zag.Fn := " + reflect(ir, symbol)
        desc.append(describe(key, definition, words))
        subjects[key] = definition

    locations = {"check.zig": source.name, "proof.zig": "Zag proof library"}
    modules = {}

    def imports(text, parent):
        def copy(m):
            path = parent / m[1]
            require(path == path.resolve() and source.parent in path.parents,
                    "proof libraries must be local files without symlinks")
            lib = str(path.relative_to(source.parent))
            file = modules.setdefault(lib, f"module_{len(modules)}.zig")
            if lib not in libraries:
                libraries[lib] = path.read_bytes()
                locations[file] = lib
                (work / file).write_text(imports(libraries[lib].decode(), path.parent))
            return f'@import("{file}")'
        return IMPORT.sub(copy, text).replace('@import("zag")', '@import("proof.zig")')

    (work / "proof.zig").write_bytes(api)
    (work / "bindings.zig").write_text('const z = @import("proof.zig");\n' + "\n".join(desc))
    prologue = 'const z = @import("proof.zig"); const code = @import("bindings.zig"); fn goals() []const z.Claim {\n'
    suffix = """
const plan = blk: { @setEvalBranchQuota(5000000); break :blk z.encode(goals()); };
export const zag_plan: [plan.len]u8 linksection("__DATA,__zag") = plan[0..plan.len].*;
"""
    (work / "check.zig").write_text("\n"*runtime.count(b"\n") + prologue +
                                     imports(b"".join(lines[1:]).decode(), source.parent) + suffix)
    proc = subprocess.run([zig,"build-obj","check.zig","-OReleaseFast","-fllvm","-fstrip"],
                          cwd=work, capture_output=True, text=True, timeout=timeout)
    if proc.returncode:
        msg = proc.stderr
        for file, original in locations.items():
            msg = msg.replace(file + ":", original + ":")
        raise ValueError("comptime evaluation failed\n" + msg.rstrip())
    try:
        entries = plan_section((work / "check.o").read_bytes())
        script, goals, spans = Lower(subjects).compile(entries, core, locations)
    except (TypeError, KeyError, IndexError, ValueError, RecursionError) as e:
        raise ValueError(f"{source.name}: invalid comptime proof: {e}") from e
    return libraries, goals, air, script, spans


STAGES = {
    "trip": "loop step could not reach the next header. Check read.allow, write.allow, the invariant, stride and register bindings.",
    "advance": "advance did not restore the invariant for index + 1. Check the state after both transitions.",
    "entry": "entry did not establish the loop register bindings. Check entry fuel, arguments and initial cells.",
    "base": "base did not establish the invariant at index 0. Compare initial() with observe(state, 0).",
    "finish": "finish did not establish the final observation. Check the exit path and final invariant.",
}


def diagnose(output, spans, script):
    """Map proof failures to the author-facing claim and induction phase."""
    errors = {}
    lines = script.decode().splitlines()
    for match in re.finditer(r"Proof.lean:(\d+):\d+: error[^:\n]*: ([^\n]*)", output):
        n, reason = int(match[1]), match[2]
        loc = next(((i, s) for i, s in reversed(spans) if i <= n), None)
        if not loc or loc[1] in errors:
            continue
        start, where = loc
        region = lines[start-1:n]
        stage = next((s.strip()[7:] for s in reversed(region) if s.strip().startswith("-- zag.")), None)
        if stage in STAGES:
            hint = STAGES[stage]
        elif "rfl" in reason:
            hint = "z.refl could not equate both sides. Check the captured operation and expected result, or rewrite with a lemma."
        elif "omega" in reason:
            hint = "z.linear needs more arithmetic facts. Check the bounds and hypotheses introduced by z.intro."
        elif "unsolved goals" in reason:
            hint = "the proof left an obligation open. Supply another step after simplification or handle both branches."
        elif "change" in reason:
            hint = "z.change supplied a different proposition. Both forms must reduce to the same goal."
        elif "unknown identifier" in reason.lower():
            hint = "unbound name. Check z.all, z.intro and local lemma names."
        else:
            hint = "check the statement, proof steps and order of introduced names."
        errors[where] = f"{where}: proof not established\n  {hint}"
    return "\n".join(errors.values()) or ("backend failed before a Zag goal was identified\n" + output[:600])
