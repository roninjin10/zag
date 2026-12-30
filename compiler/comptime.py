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
IMPORT = re.compile(r'@import\("([A-Za-z][A-Za-z0-9_]*\.zag)"\)')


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
    def imports(text):
        def copy(m):
            lib = m[1]
            path = (source.parent / lib).resolve()
            require(path.parent == source.parent, "proof libraries must be local")
            file = "module_" + lib[:-4] + ".zig"
            if lib not in libraries:
                libraries[lib] = path.read_bytes()
                locations[file] = lib
                (work / file).write_text(imports(libraries[lib].decode()))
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
                                     imports(b"".join(lines[1:]).decode()) + suffix)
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


def diagnose(output, spans):
    errors = []
    for n, reason in re.findall(r"Proof.lean:(\d+):\d+: error[^:]*: ([^\n]*)", output):
        where = next((place for start, place in reversed(spans) if start <= int(n)), None)
        if where:
            errors.append(f"{where}: proof not established ({reason[:145]})")
    return "\n".join(dict.fromkeys(errors)) or output[:800]
