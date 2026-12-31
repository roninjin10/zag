"""Build one closed, admitted Zig module graph and replay every entry."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

from .capture import require
from .safe_source import admit


def ref(r):
    return f"⟨{r[0]}, {r[1]}⟩"


def expr(x):
    if x[0] == "len":
        return f"(.len {ref(x[1])})"
    if x[0] in ("reg", "val", "inputByte"):
        return f"(.{x[0]} {x[1]})"
    tag, op, a, b = x
    require(tag == "bin", "unknown safe expression")
    return f"(.bin .{op} {expr(a)} {expr(b)})"


def guard(g):
    return f"⟨.{g[0]}, {expr(g[1])}, {expr(g[2])}⟩"


def command(c):
    match c:
        case ("skip",):
            return ".skip"
        case ("atom", ("set", d, v)):
            return f"(.atom (.set {d} {expr(v)}))"
        case ("atom", ("load", d, r, i)):
            return f"(.atom (.load {d} {ref(r)} {expr(i)}))"
        case ("atom", ("store", r, i, v)):
            return f"(.atom (.store {ref(r)} {expr(i)} {expr(v)}))"
        case ("atom", ("grow", r, n)):
            return f"(.atom (.grow {ref(r)} {expr(n)}))"
        case ("seq", x, y):
            return f"(.seq {command(x)} {command(y)})"
        case ("loop", g, x):
            return f"(.loop {guard(g)} {command(x)})"
        case ("branch", g, x, y):
            return f"(.branch {guard(g)} {command(x)} {command(y)})"
        case ("localBuf", r, n, x):
            return f"(.localBuf {ref(r)} {expr(n)} {command(x)})"
        case ("loan", r, t, rw, lo, hi, x):
            return f"(.loan {ref(r)} {t} {str(rw).lower()} {expr(lo)} {expr(hi)} {command(x)})"
        case ("move", r, t, x):
            return f"(.move {ref(r)} {t} {command(x)})"
        case _:
            raise ValueError("unknown safe command")


# A fixed ABI. Raw user declaration names are never exported. The native entry
# point receives scalar words, and cannot return a pointer or receive one.
ABI = """const app = @import("app.zig");
const Result = extern struct { status: u64, value: u64 };
"""
LAUNCHER = """
extern "c" fn printf(fmt: [*:0]const u8, ...) c_int;
extern "c" fn puts(line: [*:0]const u8) c_int;

fn decimal(text: [*:0]const u8) ?u64 {
    if (text[0] == 0) return null;
    var n: u64 = 0;
    var i: usize = 0;
    while (text[i] != 0) : (i += 1) {
        if (text[i] < '0' or text[i] > '9') return null;
        const d: u64 = text[i] - '0';
        if (n > (0xffff_ffff_ffff_ffff - d) / 10) return null;
        n = n * 10 + d;
    }
    return n;
}
"""


def wrapper(funcs, launch=None, failure=None):
    out = [ABI]
    if failure is not None:
        out.append(f"""var remaining: u64 = {failure};
pub fn zagFailRequest() bool {{
    if (remaining == 0) return false;
    remaining -= 1;
    return remaining == 0;
}}""")
    if launch and funcs[launch].text_entry:
        # The process receives one OS argument. The input stream is borrowed
        # only by this trusted adapter, then copied into a fresh allocation.
        call = f"app.{launch}(bytes)"
        if funcs[launch].fallible:
            call = "try " + call
        out.append(f"""const safe = @import("safe.zig");
extern "c" fn strlen(text: [*:0]const u8) usize;
extern "c" fn printf(fmt: [*:0]const u8, ...) c_int;
extern "c" fn puts(text: [*:0]const u8) c_int;
fn textEntry(text: [*:0]const u8) safe.Error!u64 {{
    const n = strlen(text);
    const bytes = try safe.alloc(n);
    defer safe.free(bytes);
    var i: u64 = 0;
    while (i < n) {{
        try safe.write(bytes, i, text[i]);
        i +%= 1;
    }}
    return {call};
}}
export fn main(argc: c_int, argv: [*][*:0]const u8) c_int {{
    if (argc != 2) return 64;
    const value = textEntry(argv[1]) catch |err| switch (err) {{
        error.OutOfMemory => {{ _ = puts("OutOfMemory"); return 1; }},
        error.Bounds => {{ _ = puts("Bounds"); return 2; }},
    }};
    _ = printf("%llu\\n", value);
    return 0;
}}""")
        return ("\n".join(out) + "\n").encode()
    for name, f in funcs.items():
        params = ", ".join(f"a{i}: u64" for i in range(len(f.args)))
        args = ", ".join(f"a{i}" for i in range(len(f.args)))
        call = f"app.{name}({args})"
        if f.fallible:
            call += """ catch |err| return .{
        .status = switch (err) { error.OutOfMemory => 1, error.Bounds => 2 }, .value = 0,
    }"""
        out.append(f"""export fn zag_{name}({params}) Result {{
    const value = {call};
    return .{{ .status = 0, .value = value }};
}}""")
    if launch:
        count = len(funcs[launch].args)
        args = ", ".join(f"decimal(argv[{i+1}]) orelse return 64" for i in range(count))
        out.append(LAUNCHER)
        out.append(f"""export fn main(argc: c_int, {'argv' if count else '_'}: [*][*:0]const u8) c_int {{
    if (argc != {count + 1}) return 64;
    const result = zag_{launch}({args});
    if (result.status == 1) {{ _ = puts("OutOfMemory"); return 1; }}
    if (result.status == 2) {{ _ = puts("Bounds"); return 2; }}
    _ = printf("%llu\\n", result.value);
    return 0;
}}""")
    return ("\n".join(out) + "\n").encode()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def make_proof(entries, resolved, derivations):
    from textwrap import indent
    from .safe_correspondence import quote
    from .safe_policy import Lower
    bodies = derivations.bodies
    require(len(bodies) == len(entries) > 0, "missing safety derivations")
    require(resolved.keys() == entries.keys(), "missing resolved source operations")
    parts = ["import Init", "set_option maxHeartbeats 5000000",
             "set_option maxRecDepth 4096", "namespace Zag.Safe",
             derivations.shared, "end Zag.Safe", "open Zag.Safe"]
    goals = []
    for i, ((name, c), body) in enumerate(zip(entries.items(), bodies)):
        source = Lower("program").term(quote(resolved[name]))
        parts.append(f"def Zag.Input.{name} : Source := {source}")
        parts.append(f"def Zag.Subject.{name} : Cmd := {command(c)}")
        goal = f"Zag.Safe.Safe Zag.Subject.{name}"
        goals.append(goal)
        parts.append(f"theorem Zag.checked{i} : {goal} := by\n" + indent(body, "  "))
    # Optional definitions are elaborated only after every safety theorem.
    # They cannot alter name resolution in the mandatory proof.
    if derivations.auxiliary:
        parts += ["namespace Zag.Extra", derivations.auxiliary, "end Zag.Extra", "open Zag.Extra"]
    for name, (prop, proof) in zip(entries, derivations.extra):
        predicate = f"Zag.Policy.{name}"
        parts.append(f"def {predicate} (program : Cmd) : Prop := {prop}")
        goal = f"{predicate} Zag.Subject.{name}"
        parts.append(f"theorem Zag.checked{len(goals)} : {goal} := by\n"
                     f"  unfold {predicate}\n" + indent(proof, "  "))
        goals.append(goal)
    return ("\n".join(parts) + "\n").encode(), goals


def run(opts, root, flags, zig_pin, lean_pin, tool, publish):
    """No dependency on the ordinary user-selected claims or object cache."""
    from .safe_policy import generate
    from .safe_correspondence import validate_native
    started = time.monotonic()
    if opts.command == "check":
        require(len(opts.file) == 1, "--safe checks one module graph at a time")
        opts.file = opts.file[0]
    source = opts.file.resolve()
    require(source.suffix in (".zig", ".zag"), "--safe expects a Zig source file")
    require(not opts.zig_root and not opts.function and not getattr(opts,"session",False),
            "--safe checks all public roots and uses imports relative to the source")
    require(getattr(opts,"timeout",90) > 0, "timeout must be positive")
    timeout = getattr(opts, "timeout", 90)
    emit = opts.command == "run" or (opts.command == "build" and not opts.c)
    output = getattr(opts, "o", None) or getattr(opts, "emit_object", None)
    record = getattr(opts,"record",None)
    against = getattr(opts,"against",None)
    machine = getattr(opts,"json",False)
    for path in (output,record):
        if path:
            require(not os.path.lexists(path), f"{path} already exists. Use a fresh output path.")
            require(path.parent.is_dir(), f"missing output directory: {path.parent}")
    require(not (record and output and record.resolve() == output.resolve()), "outputs must be distinct")
    require(emit or not getattr(opts,"entry",None), "--entry selects an executable launcher")
    failure = getattr(opts,"fail_at",None)
    require(failure is None or 0 < failure < 2**64, "--fail-at expects a positive request number")
    lib = root / "lib"
    trusted = [root / "zag", root / "compiler/safe_correspondence.py", *(root / "compiler" / file for file in
               ("safe.py","safe_source.py","safe_policy.py","comptime.py","project.py","capture.py")),
               lib/"safe.zig",lib/"Replay.lean",root/".zigversion",root/"lean-toolchain"]
    base = {path:path.read_bytes() for path in trusted}
    runtime = base[lib/"safe.zig"]
    original = source.read_bytes()
    entries, funcs, files = admit(source,runtime,original)
    source_modules = files.copy()
    text_input = any(f.text_entry for f in funcs.values())
    if text_input:
        require(emit or output is None, "byte-slice inputs require an executable, no raw pointer ABI")
        local = source.parent / "safe.zig"
        require(not local.exists() or local.read_bytes() == runtime, "safe.zig must match the installed runtime")
        files["safe.zig"] = runtime
    launcher = None
    if emit or text_input:
        launcher = getattr(opts, "entry", None)
        if launcher is None:
            require(len(entries) == 1, "choose --entry " + "|".join(entries))
            launcher = next(iter(entries))
        require(launcher in entries, "unknown entry, choose " + "|".join(entries))
    if opts.command == "run" and text_input:
        require(opts.text is not None and not opts.arg, "byte-slice input requires --text STRING")
    elif opts.command == "run":
        require(opts.text is None, "use --arg NUMBER for scalar entries")
        require(len(opts.arg) == len(funcs[launcher].args),
                f"{launcher} expects {len(funcs[launcher].args)} arguments. Repeat --arg NUMBER.")
        require(all(0 <= n < 2**64 for n in opts.arg), "expected unsigned 64-bit arguments")
    native = {"app.zig":original, **files, "entry.zig":wrapper(funcs,launcher,failure)}
    zig = tool("zig")
    with tempfile.TemporaryDirectory(prefix="zag-safe-") as tmp:
        work = Path(tmp)
        env = {k:v for k,v in os.environ.items() if k not in ("LEAN_PATH","LEAN_SRC_PATH")}

        def execute(args, label):
            proc = subprocess.run(args, cwd=work, text=True, timeout=timeout, env=env, capture_output=True)
            if proc.returncode:
                msg = (proc.stdout + proc.stderr).replace("app.zig:",source.name+":")
                raise ValueError(label + "\n" + msg.strip()[:2500])
            return proc.stdout.strip()

        version = execute([zig,"version"],"Zig version check failed")
        require(version == zig_pin, f"need Zig {zig_pin}, got {version}")
        resolved = validate_native(zig,work,timeout,original,source_modules,runtime,entries,funcs)
        for name, raw in native.items():
            p = work / name
            p.parent.mkdir(exist_ok=True, parents=True)
            p.write_bytes(raw)
        compiler_flags = [*flags, "-lc"]
        execute([zig, "build-obj", "entry.zig", "-femit-bin=unit.o", *compiler_flags],
                "Safe Zig compilation failed")
        obj = (work/"unit.o").read_bytes()
        derivations, libraries = generate(zig,work,entries,timeout,opts.policy)
        script, goals = make_proof(entries,resolved,derivations)
        inputs = {**native, "unit.o":obj, "Proof.lean":script,
                  "Replay.lean":base[lib/"Replay.lean"], "lean-toolchain":base[root/"lean-toolchain"]}
        for key in ("Proof.lean","Replay.lean","lean-toolchain"):
            (work/key).write_bytes(inputs[key])

        def validate():
            for path, data in {**base, **libraries, source:original}.items():
                require(path.read_bytes() == data, f"stale: input changed during verification: {path.name}")
            for key, data in files.items():
                path = source.parent / key
                if path.name == "safe.zig" and not path.exists():
                    continue
                require(path.resolve() == path and path.read_bytes() == data, f"stale: input changed: {key}")
            for key, data in inputs.items():
                require((work/key).read_bytes() == data, f"stale: staged file changed: {key}")

        if opts.command == "reflect":
            validate()
            print(script.decode().rstrip() if opts.backend else json.dumps(entries,indent=2))
            return 0
        lean = tool("lean")
        version = execute([lean,"--version"],"Lean version check failed")
        require(f"version {lean_pin.split(':v')[1]}," in version, f"need {lean_pin}, got {version}")
        with open(zig, "rb") as f:
            compiler_id = hashlib.file_digest(f, "sha256").hexdigest()
        policy = Path(opts.policy).resolve() if opts.policy else None
        def library_name(path):
            if path.parent == lib:
                return "zag/" + path.name
            return "external/" + str(path.relative_to(policy.parent))
        receipt = {
            "format":"zag/safe/1", "scope":"all public entries in the sequential Safe Zig profile",
            "zig":zig_pin, "lean":version, "compiler":compiler_id, "flags":compiler_flags,
            "source":digest(original), "zig_inputs":{k:digest(v) for k,v in files.items()},
            "wrapper":digest(native["entry.zig"]), "launcher":launcher, "object":digest(obj),
            "proof":digest(script), "goals":goals,
            "entries":{k:digest(command(v).encode()) for k,v in entries.items()},
            "resolved":{k:digest(json.dumps(v,separators=(",",":")).encode()) for k,v in resolved.items()},
            "trusted":{str(k.relative_to(root)):digest(v) for k,v in base.items()},
            "libraries":{library_name(k):digest(v) for k,v in libraries.items()},
        }
        if against:
            require(json.loads(against.read_text()) == receipt,"stale receipt: safe inputs or claims differ")
        captured = time.monotonic()
        if not machine:
            print("Safe Zag · all entries · " + ", ".join(entries), flush=True)
        execute([lean, "-j2", "-DwarningAsError=true", "-o", "Proof.olean", "Proof.lean"],
                "safety proof not established for " + ", ".join(entries))
        replay = execute([lean,"-j2","--run","Replay.lean",*goals],"kernel replay failed")
        require(replay == f"kernel replay accepted {len(goals)}", "missing safety proof replay")
        artifact = obj
        if emit:
            execute([tool("cc"),"unit.o","-o","program"],"link failed")
            artifact = (work/"program").read_bytes()
        outputs = []
        if output:
            outputs.append((output,artifact,emit))
        if record:
            outputs.append((record,(json.dumps(receipt,indent=2)+"\n").encode(),False))
        validate()
        publish(outputs)
        total = time.monotonic()-started
        if machine:
            print(json.dumps(dict(status="accepted",claims=goals,receipt=receipt,
                                  artifact=str(output) if output else None,
                                  artifact_sha256=digest(artifact) if output else None,
                                  seconds=dict(capture=captured-started,total=total))))
        else:
            print(f"{replay} · all inputs and allocation outcomes · {total:.3f}s",flush=True)
            if output:
                print(f"Emitted {output} · sha256 {digest(artifact)}")
        if opts.command == "run":
            args = [opts.text] if text_input else list(map(str,opts.arg))
            return subprocess.run([work/"program", *args]).returncode
        return 0
