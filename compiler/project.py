"""Local Zig source closure shared by compilation, invalidation and watch."""
from dataclasses import dataclass
from pathlib import Path
import os
import re

from .capture import require


LIB = Path(__file__).resolve().parents[1] / "lib"
BUNDLED = {"zag/" + name: LIB / (name + ".zag") for name in ("ByteLoop", "Ownership")}
STANDARD = {"std", "builtin", "root"}

# Skip comments, ordinary and multiline strings, quoted identifiers and
# characters before looking for file builtins. The first alternative also
# skips comments in a string-free sequence of tokens between builtin tokens.
TOKEN = re.compile(
    r'//[^\n]*|\\\\[^\n]*|"(?:[^"\\\n]|\\.)*"|'
    r"'(?:[^'\\\n]|\\.)*'|@(import|embedFile|cImport)\b")
SPACE = r"(?:\s|//[^\n]*\n)*"
ARG = re.compile(SPACE + r"\(" + SPACE + r'"([^"\\\n]+)"' + SPACE + r",?" + SPACE + r"\)")


@dataclass(frozen=True)
class Reference:
    kind: str
    name: str
    start: int
    end: int
    where: str


def references(text, file, *, tolerant=False, offset=0):
    """Recognize literal paths, never infer compiler-selected dynamic inputs."""
    for m in TOKEN.finditer(text):
        if not m[1]:
            continue
        line = offset + text.count("\n", 0, m.start()) + 1
        where = f"{file}:{line}"
        arg = ARG.match(text, m.end())
        if tolerant and (not arg or m[1] == "cImport"):
            continue
        require(m[1] != "cImport", f"{where}: @cImport needs a C build graph outside this profile")
        require(arg, f'{where}: expected @{m[1]}("literal/path") without escapes')
        yield Reference(m[1], arg[1], m.start(), arg.end(), where)


def local(root, parent, ref):
    require(not Path(ref.name).is_absolute(), f"{ref.where}: use a project-relative path")
    path = Path(os.path.normpath(parent / ref.name))
    require(root in path.parents and path.resolve() == path,
            f"{ref.where}: {ref.name} must stay under {root} without symlinks")
    return path


def source_root(source, override=None):
    root = Path(override).expanduser().resolve() if override is not None else source.parent
    require(root.is_dir(), f"missing Zig module root: {root}")
    return root


def read(path, ref):
    require(path.is_file(), f"{ref.where}: cannot find {ref.name} (looked in {path.parent})")
    return path.read_bytes()


def runtime_sources(source, runtime, root):
    """Freeze even statically referenced but lazy files. Resolve from the
    importer's directory, and deduplicate aliases and cyclic imports."""
    files, scanned = {}, set()
    pending = [(source.name, root, runtime)]
    while pending:
        label, parent, data = pending.pop()
        for ref in references(data.decode(), label):
            if ref.kind == "import" and ref.name in STANDARD:
                continue
            if ref.kind == "import":
                require(ref.name.endswith((".zig", ".zon")),
                        f"{ref.where}: unsupported package '{ref.name}'. Use a local .zig import.")
            path = local(root, parent, ref)
            key = path.relative_to(root).as_posix()
            require(key != "unit.zig", f"{ref.where}: unit.zig is the reserved driver name")
            if key not in files:
                files[key] = read(path, ref)
            if ref.kind == "import" and key.endswith(".zig") and key not in scanned:
                scanned.add(key)
                pending.append((key, path.parent, files[key]))
    return files


def stage(work, runtime, files):
    # Runtime imports and embedded assets cannot collide with proof work files.
    root = work / "runtime"
    root.mkdir()
    (root / "unit.zig").write_bytes(runtime)
    for key, data in files.items():
        path = root / key
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_bytes(data)


def validate(work, source, original, root, files, libraries, library_root=None):
    require(source.read_bytes() == original, f"stale: input changed during verification: {source.name}")
    for key, data in files.items():
        path = root / key
        require(path.resolve() == path and path.is_file() and path.read_bytes() == data and
                (work / "runtime" / key).read_bytes() == data,
                f"stale: input changed during verification: {key}")
    for key, data in libraries.items():
        path = BUNDLED.get(key, (library_root or source.parent) / key)
        require(path.resolve() == path and path.is_file() and path.read_bytes() == data,
                f"stale: input changed during verification: {key}")


def import_paths(text: str):
    """Literal project-relative imports and embeds in one module (no I/O)."""
    for ref in references(text, "<module>", tolerant=True):
        if ref.kind == "import" and (ref.name in STANDARD or ref.name == "zag" or ref.name in BUNDLED):
            continue
        yield ref.name


def watch_inputs(source: Path, zig_root=None):
    """Yield absolute dependencies, including missing imports during edits.

    The driver itself is included. The observer can hash names, file contents
    and read errors together to detect repair, recreation or edits.
    """
    source = source.resolve()
    yield source
    try:
        text = source.read_text()
    except (OSError, UnicodeError):
        return
    split = re.search(r"^proof ", text, re.M)
    pos = split.start() if split else len(text)
    zig_root = zig_root or os.environ.get("ZAG_WATCH_ZIG_ROOT")
    root = Path(zig_root).expanduser().resolve() if zig_root else source.parent
    queue = [(root, root, text[:pos], False), (source.parent, source.parent, text[pos:], True)]
    visited = set()
    while queue:
        base, parent, body, proof = queue.pop()
        for ref in references(body, source.name, tolerant=True):
            if ref.kind == "import" and (ref.name in STANDARD or (proof and ref.name == "zag")):
                continue
            try:
                path = BUNDLED[ref.name] if proof and ref.name in BUNDLED else local(base, parent, ref)
            except (ValueError, OSError):
                continue
            yield path
            if ref.kind == "import" and path not in visited and path.suffix in (".zag", ".zig"):
                visited.add(path)
                try:
                    queue.append((base, path.parent, path.read_text(), proof))
                except (OSError, UnicodeError):
                    pass


def generation(source, root):
    """Fingerprint paths as well as bytes for a multi-driver check."""
    import hashlib
    paths = set(watch_inputs(source, root))
    try:
        text = source.read_text()
        for name in re.findall(r'^proof use "([A-Za-z0-9_./-]+\.lean)";', text, re.M):
            path = (source.parent / name).resolve()
            if source.parent in path.parents:
                paths.add(path)
    except (OSError, UnicodeError):
        pass
    result = {}
    for path in paths:
        try:
            result[path] = hashlib.sha256(path.read_bytes()).digest()
        except OSError as exc:
            result[path] = exc.errno
    return result
