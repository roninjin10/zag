"""Turn acyclic paths into typed inputs for user-written Zag flow policies."""
from dataclasses import replace
import json
import re

from .capture import require
from .view import array, record

TAGS = ("enter", "param", "local", "offset", "read", "write", "leave", "end", "resume")
FIELDS = ("frame", "dst", "src", "index", "readonly", "width")


def scopes(path):
    """Close formal bindings in reverse order at return. Keep a returned
    pointer live through its last use (including uses of derived pointers).
    A result passed on to a nested call stays live until that call returns.
    """
    last, calls, parents = {}, {}, {}
    # Each dynamic call has its own frame. Record dependencies conservatively:
    # a returned pointer may extend the life of any pointer passed in.
    args = {}
    for i, e in enumerate(path):
        if e.tag == "param" and e.src:
            args.setdefault(e.frame, []).append(e.src)
        if e.tag == "leave":
            calls[e.frame] = i
            if e.dst:
                parents[e.dst] = args.get(e.frame, [])
        elif e.tag == "offset":
            parents[e.dst] = [e.src]
    for i in reversed(range(len(path))):
        e = path[i]
        if e.src:
            last[e.src] = max(last.get(e.src, i), calls[e.frame] if e.tag == "param" else i)
        if e.dst:
            for src in parents.get(e.dst, []):
                last[src] = max(last.get(src, i), last.get(e.dst, i))

    pending, formals = {}, {}
    for i, e in enumerate(path):
        yield e
        if e.tag == "param":
            formals.setdefault(e.frame, []).append(e)
        if e.tag == "leave":
            # A returned reborrow used by this return sits above this
            # frame's formals, but below loans made to nested callees.
            closing = pending.get(i, [])
            for owner, end in reversed(closing):
                if owner == e.frame:
                    yield end
            pending[i] = [item for item in closing if item[0] != e.frame]
            for a in reversed(formals.pop(e.frame, [])):
                yield replace(a, tag="end", src=a.dst, dst=0)
            if e.dst:
                yield replace(e, tag="resume")
                pending.setdefault(last.get(e.dst, i), []).append(
                    (e.index, replace(e, tag="end", src=e.dst, dst=0)))
        for _, end in reversed(pending.pop(i, [])):
            yield end
    require(not pending and not formals, "unclosed call frame")


def describe_flow(key, raw):
    require(raw and all(raw), "empty call graph")
    names = sorted({e.fn for p in raw for e in p})
    require(all(re.fullmatch(r"[A-Za-z0-9_.$-]+", n) for n in names), "unsupported function identifier")
    paths, data, events = [], [], []
    for p in raw:
        rows, view = [], []
        for e in scopes(p):
            events.append(e)
            fields = {k: int(getattr(e, k)) for k in FIELDS}
            f = names.index(e.fn)
            row = [TAGS.index(e.tag), f, *fields.values(), len(events)]
            require(all(0 <= n < 2**63 for n in row), "invalid flow event")
            rows.append("⟨" + ", ".join(map(str, row)) + "⟩")
            view.append(record(tag='.@"resume"' if e.tag == "resume" else "." + e.tag, function=f, **fields, serial=len(events)))
        paths.append("[" + ", ".join(rows) + "]")
        data.append(array(view))
    definition = "Zag.Flow := ⟨" + json.dumps(names) + ", [" + ", ".join(paths) + "]⟩"
    binding = record(name=f'"{key}"', functions=array(f'"{n}"' for n in names), paths=array(data))
    # Location metadata only. The theorem refers to the typed paths above.
    for i, e in enumerate(events, 1):
        definition += f"\n-- event {key} {i} {e.fn} frame {e.frame} {e.tag} handle {e.src or e.dst} index {e.index} width {e.width}"
    return definition, f"pub const {key}: z.Flow = {binding};"


def select_source(runtime, name):
    """Make Zig emit a function even if no application entry calls it.

    Append a data reference in the scratch copy. No generated call, ABI
    conversion or source-level reconstruction of the chosen function.
    """
    require(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name), "--function expects a top-level name")
    return runtime + f'''
comptime {{
    if (@typeInfo(@TypeOf(@field(@This(), "{name}"))) != .@"fn")
        @compileError("--function requires a function declaration");
}}
export const zag_selected: *const anyopaque = @ptrCast(&@field(@This(), "{name}"));
'''.encode()


def selected_symbol(ir):
    """Follow the unique emitted reference, including through Zig re-exports."""
    alias = re.findall(r"^@zag_selected = (.+)$", ir, re.M)
    values = re.findall(r"^@unit\.zag_selected = (.+)$", ir, re.M)
    require(alias == ["alias ptr, ptr @unit.zag_selected"] and len(values) == 1,
            "cannot resolve the selected function reference")
    m = re.fullmatch(r"private unnamed_addr constant ptr getelementptr inbounds "
                     r"\(i8, ptr @([A-Za-z0-9_.$-]+), i64 0\), align 8", values[0])
    require(m, "unsupported selected function reference")
    return m[1]


def exports(ir):
    """Find every exported entry in this compilation.

    Restrict the entire public surface to ordinary Zig export aliases. Unknown
    linkage must stop the gate instead of silently excluding an entry point.
    """
    roots = []
    for line in ir.splitlines():
        if line.startswith("define "):
            require(line.startswith("define private "), "policy: unsupported public definition")
        elif line.startswith("@"):
            if re.match(r'^@[^ ]+ = private ', line):
                continue
            m = re.fullmatch(r"@([A-Za-z][A-Za-z0-9_]*) = alias [^,()]+ \(.*\), ptr @[A-Za-z0-9_.$-]+", line)
            require(m, f"policy: unsupported export or global: {line[:100]}")
            roots.append(m[1])
    require(roots, "policy: no exported functions. Use --function NAME for a pub fn.")
    require(len(set(roots)) == len(roots), "policy: duplicate export")
    return roots


def driver(roots, policy):
    """Generate one policy application per selected root."""
    require(re.fullmatch(r"zag/Ownership|[A-Za-z][A-Za-z0-9_]*\.zag", policy),
            "policy: use a simple filename such as Rules.zag")
    subjects = ", ".join(f"@flow({k})" for k in roots)
    claims = ",\n".join(f"    rules.entry(code.flow_{k})" for k in roots)
    text = (f'proof comptime ({subjects}) {{\n'
            f'const rules = @import("{policy}");\n'
            'return &.{\n' + claims + ',\n};\n}\n')
    return text.encode().splitlines(keepends=True)
