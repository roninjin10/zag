"""Bind external host assumptions to the pinned Guillotine Zig declarations.

This checks a manifest. It proves no caller, implementation or callback safe.
"""
import math
from pathlib import Path
import re
import subprocess
import tempfile

from .air import digest
from .air_check import encoded
from .capture import require
from .comptime import plan_section

ROOT = Path(__file__).resolve().parents[1]
REVISION = "2cf86f4ffcdb82a450870753c1ccde5cf079e673"
EXPORTS = ("evm_c_api.zig", "evm_c_api_chains.zig", "evmc_c_api.zig")

# Include the extern structures, callback tables and the module that aliases
# those tables. The declaration reader below does not compute nested layouts.
SOURCES = {
    "evm_c_api.zig": "4fc1ffd40d0d27212d9e804995b9e1d06a07b7ab30fb9436e17c7e95bf3b0320",
    "evm_c_api_chains.zig": "be6621d8d24e20d03173f7ef70bb1a012f37364675b375e4cd9b7fe7a9586a8c",
    "evmc_c_api.zig": "24c10f29386ebd749a27e2b455259cfb5adf2c32201e0b82a93e05472ca177b1",
    "evmc_types.zig": "aba12447af8aab03ae64c8d1e4808fd9262eda0c6fb2467b6aacc3d3f0ddac06",
    "callback_host_db.zig": "4ca3a7f92f67dea1b21c5c44a484bc98f6472f6f5a3078282975ae28535e94d0",
    "root.zig": "9cb6ebbcbeb8249b2233805111f664c45e73ee3de92ca60a1b2ed2c77395eba0",
    "evm_c_api_block.zig": "f6222976c0fa37b168db461ef21fe7e0682eb778315d71873b729fef780edef4",
    "evm_c_api_chain_execution.zig": "dead723fbfed556146d791737a55c8e6ec133f700dc115ef8dabbf10c45bdeb5",
    "bytecode/bytecode_c.zig": "8a004e98402438a9ab517d67eee0029059d606eb7b06687e3dc67dfa96c66bd5",
}


def _sources(project):
    files = {}
    for name, expected in SOURCES.items():
        path = project / "src" / name
        require(path.is_file() and path.resolve() == path, f"expected ordinary host source {name}")
        raw = path.read_bytes()
        require(digest(raw) == expected, f"host source mismatch: {name}")
        files[name] = raw
    return files


def _signatures(files):
    """Read only the export syntax of the three byte-pinned entry modules."""
    signatures = {}
    for name in EXPORTS:
        text = files[name].decode()
        pattern = r"^((?:pub )?export fn (\w+)\(([^()]*)\)(?: callconv\(\.c\))? [^\n{]+) \{"
        exports = re.findall(pattern, text, re.M)
        require(exports and len(exports) == len(re.findall(r"^(?:pub )?export\b", text, re.M)),
                f"unrecognized host declaration in {name}")
        for decl, symbol, arguments in exports:
            require(symbol not in signatures, f"duplicate host declaration {symbol}")
            params = []
            args = arguments.strip().removesuffix(",")
            for arg in args.split(",") if args else ():
                match = re.fullmatch(r"(\w+): (.+)", arg.strip())
                require(match, f"unrecognized host parameter in {symbol}")
                params.append(match.groups())
            signature = "".join(decl.split()).replace(",)", ")")
            signatures[symbol] = ("src/" + name, signature, params)
    return signatures


def _records(files):
    """Collect field names and type prefixes from multiline extern records.

    At this pin, each field starts with four spaces. Continuations of a
    callback type have deeper indentation. Inline structs contain only bytes.
    """
    records = {}
    for raw in files.values():
        for record, body in re.findall(r"^pub const (\w+) = extern struct \{\n(.*?)^\};", raw.decode(), re.M | re.S):
            fields = re.findall(r"^    (\w+): ([^,\n]+)", body, re.M)
            require(record not in records and fields and len(dict(fields)) == len(fields),
                    f"ambiguous host record {record}")
            records[record] = dict(fields)
    records["ChainTxMeta"] = records["Meta"]
    return records


# These are external ownership conventions, not inferred callee effects.
RETIRE = {
    "guillotine_evm_destroy", "guillotine_evm_destroy_tracing", "evm_bytecode_destroy",
    "guillotine_free_code", "guillotine_free_output", "guillotine_free_result",
    "guillotine_free_block_result", "guillotine_free_state_dump",
}
BORROW = {"EvmHandle", "BytecodeHandle", "EvmcVm", "EvmcHostContext", "anyopaque"}
POINTER = re.compile(r"\??(\*|\[\*\]|\[\*:0\])(const )?(?:api\.)?(.+)")


def _pointers(symbol, params, records):
    paths = {}

    def nested(record, prefix, mode):
        fields = records.get(record, {})
        for name, ty in fields.items():
            path = prefix + "." + name
            ptr = POINTER.fullmatch(ty)
            if not ptr:
                if ty.removeprefix("api.") in records:
                    nested(ty.removeprefix("api."), path, mode)
                continue
            kind, _, child = ptr.groups()
            if child.startswith("fn "):
                paths[path] = ["callback", "1"]
                continue
            extent = "NUL" if kind == "[*:0]" else "1"
            if kind == "[*]":
                # Two parallel arrays in AccountStateFFI share one count.
                candidates = [name + suffix for suffix in ("_len", "_size", "_count")]
                if record == "AccountStateFFI" and name in ("storage_keys", "storage_values"):
                    candidates = ["storage_count"]
                elif record == "EvmcMessage" and name == "input_data":
                    candidates = ["input_size"]
                counts = [n for n in candidates if fields.get(n) in ("usize", "u32")]
                require(len(counts) == 1, f"expected unique element count for {path}")
                extent = prefix + "." + counts[0]
            paths[path] = [mode, extent]
            nested(child, path + ("[]" if kind == "[*]" else ""), mode)

    for i, (name, ty) in enumerate(params):
        ptr = POINTER.fullmatch(ty)
        if not ptr:
            continue
        kind, const, child = ptr.groups()
        extent = "1"
        if kind == "[*]":
            require(i + 1 < len(params) and params[i+1][1] == "usize",
                    f"expected element count after {symbol}.{name}")
            extent = params[i+1][0]
        if symbol in RETIRE:
            mode = "release"
        elif child in BORROW:
            mode = "borrow"
        else:
            mode = "read" if const else "write"
        paths[name] = [mode, extent]
        if mode in ("read", "release"):
            nested(child, name + ("[]" if kind == "[*]" else ""), mode)
        elif symbol == "evm_bytecode_free_analysis":
            # The caller owns the record, but surrenders its arrays.
            nested(child, name, "release")
    return paths or []


def _compile(policy, library, zig, timeout):
    with tempfile.TemporaryDirectory(prefix="zag-host-") as tmp:
        work = Path(tmp)
        (work / "policy.zig").write_bytes(policy)
        (work / "plan.zig").write_bytes(library)
        version = subprocess.run(["zig", "version"], cwd=work, timeout=timeout, capture_output=True, text=True)
        require(not version.returncode and version.stdout.strip() == zig, "expected Zig " + zig)
        proc = subprocess.run(["zig", "build-obj", "plan.zig", "-OReleaseFast", "-fstrip", "-fllvm"],
                              cwd=work, timeout=timeout, capture_output=True, text=True)
        require(not proc.returncode, "host manifest compilation failed\n" + proc.stderr[:2400])
        return plan_section((work / "plan.o").read_bytes())


# SHA-256 of encoded(units), after review of the host protocol at REVISION.
# Free-form requirements cannot be inferred from Zig types. Keep their exact
# association with each entry pinned, independent of the supplied policy file.
MANIFEST = "ada1b0c10170a2997cf38e78934cb4e24e66194c2c312ebc4a58ffe0ab695f9e"


def _requirements(items, where):
    require(isinstance(items, list) and items and all(isinstance(s, str) and s.strip() for s in items)
            and len(set(items)) == len(items), f"invalid or duplicate host requirements for {where}")


def _validate(units, files):
    require(isinstance(units, dict) and units.keys() == {"revision", "requires", "entries"}
            and units["revision"] == REVISION and isinstance(units["entries"], list),
            "expected host revision, requirements and entries")
    _requirements(units["requires"], "all entries")
    signatures, records = _signatures(files), _records(files)
    for entry in units["entries"]:
        require(isinstance(entry, dict) and entry.keys() == {"file", "name", "signature", "pointers", "requires"},
                "unexpected host entry fields")
        symbol = entry["name"]
        require(isinstance(symbol, str) and symbol in signatures, f"unknown or duplicate host entry {symbol}")
        path, signature, params = signatures.pop(symbol)
        require(entry["file"] == path and entry["signature"] == signature, f"host signature mismatch for {symbol}")
        require(entry["pointers"] == _pointers(symbol, params, records),
                f"host pointer permissions or extents mismatch for {symbol}")
        _requirements(entry["requires"], symbol)
    require(not signatures, "missing host entries: " + ", ".join(signatures))
    require(digest(encoded(units)) == MANIFEST, "host requirements differ from the pinned manifest")


def verify(project: Path, policy: bytes, timeout: int) -> dict:
    require(math.isfinite(timeout) and timeout > 0, "expected a positive timeout")
    project = project.resolve(strict=True)
    git = subprocess.run(["git", "rev-parse", "--show-toplevel", "HEAD"], cwd=project,
                         timeout=timeout, capture_output=True, text=True)
    require(not git.returncode and git.stdout.splitlines() == [str(project), REVISION],
            f"expected Guillotine checkout at {REVISION}")
    files = _sources(project)
    library = (ROOT / "lib/Air.zag").read_bytes()
    zig = (ROOT / ".zigversion").read_text().strip()
    units = _compile(policy, library, zig, timeout)
    _validate(units, files)
    return dict(format="zag/air-host/1", status="explicit assumptions only", complete=False, proof=False,
                policy=digest(policy), manifest=MANIFEST, zig=zig, libraries={"Air.zag": digest(library)},
                sources={name: digest(raw) for name, raw in files.items()}, **units, boundary=[
                    "Only the listed external entry declarations and host assumptions are bound to this revision.",
                    "The checker compares source spellings and selected extern fields. ABI layout and callback "
                    "behavior remain assumptions.",
                    "No host compliance, implementation safety or internal call precondition is proved.",
                ])
