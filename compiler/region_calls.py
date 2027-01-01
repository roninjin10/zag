"""Cross-check selected calls with Zig's parser, independently of the readers.

Only syntactic evidence is produced here. A name in a field expression is
not a resolution of a function pointer, method or generic instantiation.
"""
from bisect import bisect_left
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path

from .capture import require

PARSER = Path(__file__).with_suffix(".zig")


@dataclass(frozen=True)
class Span:
    start: int
    end: int
    token: int
    name: str
    line: int
    kind: str


def parse(files, output):
    """Decode the offset-only stream. All names and lines come from our snapshot."""
    names = iter(files)
    current, count, complete = None, 0, False
    for record in output.splitlines():
        parts = record.split()
        require(parts and not complete, "unexpected record from Zig call parser")
        tag = parts[0]
        if tag == "F":
            current = next(names, None)
            require(current is not None and parts[1:] == [str(count), str(len(files[current]))],
                    "unexpected file from Zig call parser")
            count += 1
            raw = files[current]
            breaks = [i for i, byte in enumerate(raw) if byte == 10]
        elif tag == "Z":
            require(parts[1:] == [str(len(files))] and count == len(files), "incomplete Zig call file list")
            complete = True
        else:
            require(current is not None and (tag, len(parts)) in (("D", 5), ("T", 5), ("C", 6)),
                    "invalid Zig call parser record")
            start, end, token, stop = map(int, parts[1:5])
            require(0 <= start < end <= len(raw) and
                    (start <= token < stop <= end or (tag == "C" and token == stop == 0)),
                    f"{current}: invalid Zig call span")
            name = raw[token:stop].decode()
            if tag == "T" and token != start:
                name = "test " + name
            line = 1 + bisect_left(breaks, start if tag != "C" or not name else token)
            yield current, Span(start, end, token, name, line, "decl" if tag != "C" else parts[5])
    require(complete, "missing end of Zig call stream")


def bind(files, declarations, edges, output):
    """One AST call per distinct referenced location, possibly many implications."""
    expected, callers = defaultdict(list), defaultdict(list)
    for index, edge in enumerate(edges):
        path, line = edge["file"], edge["line"]
        expected[path, line, edge["callee"].split(".")[-1]].append(index)
    require(expected, "missing caller contracts for Zig syntax check")
    observed = defaultdict(list)
    for path, node in parse(files, output):
        if node.kind == "decl":
            callers[path].append(node)
        elif (path, node.line, node.name) in expected:
            observed[path, node.line, node.name].append(node)
    sites = []
    for key, indices in sorted(expected.items()):
        path, line, target = key
        context = f"{path}:{line}: {target}"
        require(len(observed[key]) == 1, f"{context}: expected a unique Zig call, found {len(observed[key])}")
        call, = observed[key]
        # A call in a nested function belongs to that declaration, even
        # if the surrounding comptime factory has the same name.
        owners = [d for d in callers[path] if d.start <= call.start and call.end <= d.end]
        require(owners, f"{context}: missing enclosing Zig declaration")
        owner = min(owners, key=lambda d: d.end - d.start)
        require(sum((d.name, d.line) == (owner.name, owner.line) for d in callers[path]) == 1,
                f"{context}: ambiguous Zig declaration")
        for i in indices:
            edge = edges[i]
            name = edge["caller"]
            short = name if name.startswith("test ") else name.split(".")[-1]
            decl = [d for d in declarations[path] if d["name"] == name and edge["profile"] in d["profiles"]]
            require(len(decl) == 1 and decl[0]["line"] == owner.line and owner.name == short,
                    f"{context}: enclosing Zig declaration differs from {name}")
        sites.append(dict(file=path, line=line, target=target, form=call.kind, start=call.start, end=call.end,
                          token=call.token, declaration=owner.line, implications=indices))
    return sites


def check(work, files, zig, run, declarations, edges):
    (work / "region_calls.zig").write_bytes(PARSER.read_bytes())
    (work / "inputs").write_bytes(b"\0".join(path.encode() for path in files))
    syntax = run([zig, "run", "region_calls.zig", "-OReleaseSafe", "--", "inputs"],
                 "Zig call parser failed")
    return bind(files, declarations, edges, syntax)
