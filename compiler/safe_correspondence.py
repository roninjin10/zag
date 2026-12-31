"""Independent translation validation for the Safe Zag source subset.

This reader works on the exact bytes sent to Zig. It groups balanced delimiters
first and interprets blocks as a stack of open cleanup regions. It deliberately
shares no tokenizer, parsed nodes, name resolution, ID allocation, sequencing
or lowering code with safe_source. Disagreement is a build error, even when the
other program happens to have a perfectly good memory-safety certificate.
"""
from dataclasses import dataclass
from itertools import count
from pathlib import PurePosixPath
import re

from .capture import require, Unsupported


def check(ok, reason):
    require(ok, "safe source correspondence: " + reason)


@dataclass(frozen=True)
class Group:
    left: str
    items: tuple


def groups(data):
    # Tokenize the closed grammar with maximal munch. Whitespace or a comment
    # between two operator characters must never join them into one token.
    frames = [("", [])]
    for m in re.finditer(rb'//[^\n]*|"[^"\n]*"|[A-Za-z_0-9]+|[-+*]%=?|[!<>=]=|\S', data):
        if m[0].startswith(b"//"):
            continue
        token = m[0].decode("ascii")
        if token in ("(", "{"):
            frames.append((token, []))
            continue
        if token in (")", "}"):
            left, items = frames.pop()
            check(frames and (left, token) in (("(", ")"), ("{", "}")), "mismatched delimiter")
            token = Group(left, tuple(items))
        frames[-1][1].append(token)
    check(len(frames) == 1, "unfinished source")
    return tuple(frames[0][1])


def arguments(g):
    check(g.left == "(", "expected parameters")
    start = 0
    for i, token in enumerate(g.items):
        if token == ",":
            yield g.items[start:i]
            start = i + 1
    if start < len(g.items):
        yield g.items[start:]


def statements(block):
    check(block.left == "{", "expected block")
    code = block.items
    start = 0
    for i, token in enumerate(code):
        if token == ";":
            yield code[start:i]
        elif isinstance(token, Group) and token.left == "{":
            if code[i+1:i+2] == ("else",):
                continue
            yield code[start:i+1]
        else:
            continue
        start = i+1
    check(start == len(code), "incomplete statement")


TYPES = {"u64":"u64", "[]u8":"mut", "[]constu8":"shared", "void":"void"}


@dataclass
class Definition:
    module: str
    public: bool
    params: dict
    errors: bool
    result: str
    body: Group


def declarations(sources, runtime):
    functions, imports, seen = {}, {}, set()
    pending = ["app.zig"]
    while pending:
        key = pending.pop()
        if key in seen:
            continue
        seen.add(key)
        aliases = imports[key] = {}
        for decl in statements(Group("{", groups(sources[key]))):
            match decl:
                case ("const", alias, "=", "@", "import", Group("(", (path,))):
                    check(re.fullmatch(r'"(?:[\w-]+/)*[\w-]+\.zig"', path), "non-local import")
                    target = str(PurePosixPath(key).parent / path[1:-1])
                    check(alias not in aliases, "duplicate import")
                    aliases[alias] = target
                    if alias == "safe":
                        check(path == '"safe.zig"' and sources[target] == runtime, "runtime does not agree")
                        seen.add(target)
                    else:
                        pending.append(target)
                case ("fn", *_) | ("pub", "fn", *_):
                    public = decl[0] == "pub"
                    name, args, *ret, body = decl[2 if public else 1:]
                    params = {}
                    for x, colon, *ty in arguments(args):
                        check(colon == ":" and x not in params, "parameter list")
                        params[x] = TYPES["".join(ty)]
                    error = ret[:4] == ["safe", ".", "Error", "!"]
                    check((key,name) not in functions, "duplicate declaration")
                    functions[key,name] = Definition(key, public, params, error,
                                                     TYPES["".join(ret[4 if error else 0:])], body)
                case _:
                    check(False, "unexpected top-level declaration")
    check(seen == set(sources), "inconsistent module graph")
    return functions, imports


def join(commands):
    """Canonical balanced sequencing, including the exact depth for fuel."""
    xs = [c for c in commands if c != ("skip",)]
    def build(start, n):
        if n == 1:
            return xs[start]
        left = 1 << ((n - 1).bit_length() - 1)
        return ("seq", build(start, left), build(start + left, n - left))
    return build(0,len(xs)) if xs else ("skip",)


@dataclass(frozen=True)
class Slice:
    slot: int
    token: int

    @property
    def ref(self):
        return self.slot, self.token


ARITH = {"*%":"mul", "-%":"sub", "+%":"add", "^":"xor", "&":"band", "|":"bor"}
COMPARE = {"==":"eq", "!=":"ne", "<":"lt", ">":"gt", "<=":"le", ">=":"ge"}
ZERO, ONE = ("val",0), ("val",1)


def value(expr, env):
    # Split at the final outer operator. Parentheses are already a single
    # token. The profile requires parentheses between different operators.
    for i in reversed(range(len(expr))):
        if expr[i] in ARITH:
            return "bin", ARITH[expr[i]], value(expr[:i],env), value(expr[i+1:],env)
    match expr:
        case (Group("(", inner),):
            return value(inner,env)
        case (x, ".", "len"):
            return "len", env[x].ref
        case ("@", "as", Group("(", ("u64", ",", x))):
            return env[x]
        case (x,):
            return ("val", int(x)) if x.isdecimal() else env[x]
    check(False, "unsupported expression")


def test(group, env):
    for i, op in enumerate(group.items):
        if op in COMPARE:
            return COMPARE[op], value(group.items[:i],env), value(group.items[i+1:],env)
    check(False, "missing comparison")


def store(dest, expr):
    return "atom", ("set", dest, expr)


def counted(index, length, commands):
    i = ("reg",index)
    step = store(index, ("bin","add",i,ONE))
    return store(index,ZERO), ("loop", ("lt",i,length), join([*commands,step]))


class Translation:
    """Read each reachable function anew with the arguments at its call site."""
    def __init__(self, functions, imports, *, preserve=False):
        self.functions, self.imports = functions, imports
        # Keep the resolved source operations for the separate Zag
        # expansion proof. The other pass still checks every command here.
        self.preserve = preserve
        self.used = set()
        self.active = set()
        self.remaining = 16000

    def number(self):
        return next(self.ids)

    def entry(self, name, fn):
        self.ids = count(1)
        args = list(fn.params.items())
        if len(args) == 1 and args[0][1] in ("shared","mut"):
            # A scalar length followed by an immutable byte stream. The
            # program only receives a view of the private initialized copy.
            length = ("reg",self.number())
            slot, token, i = self.number(), self.number(), self.number()
            owner = (slot,slot)
            copy = ("atom", ("store",owner,("reg",i),("inputByte",i)))
            formal, kind = args[0]
            body = self.call(("app.zig",name),{formal:Slice(slot,token)},0)
            if self.preserve:
                return "byteEntry",owner,token,kind == "mut",i,length,body
            loan = ("loan",owner,token,kind == "mut",ZERO,length,body)
            return "localBuf",owner,length,join([*counted(i,length,[copy]),loan])
        check(all(ty == "u64" for x,ty in args), "entry signature")
        env = {x:("reg",self.number()) for x,_ in args}
        return self.call(("app.zig",name),env,0)

    def call(self, target, env, dest):
        check(target not in self.active, "recursive call")
        self.active.add(target)
        self.used.add(target)
        f = self.functions[target]
        check((dest is None) == (f.result == "void"), "call result")
        body = self.block(f, f.body, env, dest)
        self.active.remove(target)
        return body

    def resolve(self, f, rhs):
        tried = rhs[0] == "try"
        parts = rhs[1:] if tried else rhs
        match parts:
            case (name, Group("(", _) as group):
                target = (f.module,name)
            case (alias, ".", name, Group("(", _) as group):
                module = self.imports[f.module][alias]
                if alias == "safe":
                    check(tried == (name not in ("take","free")), "runtime error propagation")
                    return name, list(arguments(group))
                target = (module,name)
                check(self.functions[target].public, "private cross-module call")
            case _:
                return None, []
        check(tried == self.functions[target].errors, "helper error propagation")
        return target, list(arguments(group))

    def invoke(self, target, actual, dest):
        fn = self.functions[target]
        env, start, wrap = {}, [], []
        for (x,ty), arg in zip(fn.params.items(),actual,strict=True):
            if ty == "u64":
                r = self.number()
                start.append(store(r,arg))
                env[x] = ("reg",r)
            else:
                env[x] = Slice(arg.slot,self.number())
                wrap.append(("loan",arg.ref,env[x].token,ty == "mut",ZERO,("len",arg.ref)))
        run = self.call(target,env,dest)
        for prefix in reversed(wrap):
            run = (*prefix,run)
        return join([*start,run])

    def projection(self, target, actual):
        # Re-evaluate the projected bounds in the callee's lexical environment.
        # No textual substitution from the production lowerer is reused.
        self.used.add(target)
        fn = self.functions[target]
        env = dict(zip(fn.params,actual,strict=True))
        [stmt] = statements(fn.body)
        check(stmt[0] == "return", "returned view")
        op, args = self.resolve(fn,stmt[1:])
        check(op == ("window" if fn.result == "mut" else "view"), "projection kind")
        return op, [value(x,env) for x in args]

    def block(self, f, block, bindings, ret):
        env = dict(bindings)
        code = iter(statements(block))
        open_regions, work = [], []
        for stmt in code:
            self.remaining -= 1
            check(self.remaining >= 0, "expansion too large")
            match stmt:
                case (Group("{", _) as inner,):
                    work.append(self.block(f,inner,env,ret))
                    continue
                case ("if" | "while" as op, guard, then, *rest):
                    cond = test(guard,env)
                    body = self.block(f,then,env,ret)
                    if op == "if":
                        other = self.block(f,rest[1],env,ret) if rest else ("skip",)
                        work.append(("branch",cond,body,other))
                    else:
                        check(not rest, "loop continuation")
                        work.append(("loop",cond,body))
                    continue
                case ("for", Group("(", (x,)), "|", item, "|", inner):
                    owner = env[x]
                    view = Slice(owner.slot,self.number())
                    i, byte = self.number(), self.number()
                    scope = dict(env)
                    del scope[x]
                    scope[item] = ("reg",byte)
                    load = ("atom", ("load",byte,view.ref,("reg",i)))
                    body = self.block(f,inner,scope,ret)
                    if self.preserve:
                        work.append(("forBytes",owner.ref,view.token,i,byte,body))
                        continue
                    run = join(counted(i,("len",view.ref),[load,body]))
                    work.append(("loan",owner.ref,view.token,False,ZERO,("len",owner.ref),run))
                    continue
            name, dest, update = None, None, None
            if stmt[0] in ("const","var"):
                name = stmt[1]
                rhs = stmt[stmt.index("=")+1:]
            elif stmt[0] == "return":
                dest, rhs = ret, stmt[1:]
            elif len(stmt) > 1 and stmt[1] in ("=","+%=","-%=","*%="):
                update, rhs = env[stmt[0]], stmt[2:]
                if isinstance(update,tuple):
                    dest = update[1]
                if stmt[1] != "=":
                    work.append(store(dest,("bin",ARITH[stmt[1][:-1]],update,value(rhs,env))))
                    continue
            else:
                rhs = stmt

            op, args = self.resolve(f,rhs)
            if op in ("alloc","take"):
                cleanup = next(code)
                check(cleanup == ("defer","safe",".","free",Group("(",(name,))),
                      "missing cleanup for " + name)
                key = self.number()
                if op == "alloc":
                    b = Slice(key,key)
                    prefix = ("localBuf", b.ref, value(args[0],env))
                else:
                    [(address,x)] = args
                    check(address == "&", "transfer by address")
                    old = env.pop(x)
                    b = Slice(old.slot,key)
                    prefix = ("move",old.ref,key)
                env[name] = b
            else:
                actual = [value(a,env) for a in args]
                if isinstance(op,tuple) and self.functions[op].result in ("shared","mut"):
                    op,actual = self.projection(op,actual)
                if op in ("view","window"):
                    parent,lo,hi = actual
                    child = Slice(parent.slot,self.number())
                    env = {x:v for x,v in env.items() if v != parent}
                    env[name] = child
                    prefix = ("loan",parent.ref,child.token,op == "window",lo,hi)
                else:
                    if name is not None:
                        dest = self.number()
                    if op is None:
                        cmd = store(dest,value(rhs,env))
                    elif op == "resize":
                        b,n = actual
                        check(update == b, "resize changes owner")
                        cmd = ("atom",("grow",b.ref,n))
                    elif op == "write":
                        b,i,x = actual
                        cmd = ("atom",("store",b.ref,i,x))
                    elif op == "read":
                        b,i = actual
                        cmd = ("atom",("load",dest,b.ref,i))
                    else:
                        cmd = self.invoke(op,actual,dest)
                    work.append(cmd)
                    if name is not None:
                        env[name] = ("reg",dest)
                    continue

            # A scoped resource encloses *all* remaining statements, including
            # return evaluation. Close regions in reverse declaration order.
            open_regions.append((work,prefix))
            work = []
        for before, prefix in reversed(open_regions):
            work = before + [(*prefix,join(work))]
        return join(work)


def validate(original, files, runtime, entries, signatures):
    """Fail closed before either native publication or proof generation."""
    try:
        check("app.zig" not in files, "module replaces root")
        sources = {"app.zig":original, **files}
        paths = [k.casefold() for k in [*sources,"entry.zig"]]
        check(len(paths) == len(set(paths)), "case-insensitive staging collision")
        functions, aliases = declarations(sources,runtime)
        roots = {name:f for (module,name),f in functions.items() if module == "app.zig" and f.public}
        check(roots.keys() == entries.keys() == signatures.keys(), "public entry set")
        translation = Translation(functions,aliases)
        for name, f in roots.items():
            sig = signatures[name]
            check(list(f.params.items()) == sig.args and f.errors == sig.fallible and
                  f.result == sig.result == "u64", f"ABI of {name}")
            expected = translation.entry(name,f)
            check(expected == entries[name], f"proof commands differ from Zig entry {name}")
        check(translation.used == set(functions), "call graph")
        source = Translation(functions,aliases,preserve=True)
        return {name:source.entry(name,f) for name,f in roots.items()}
    except Unsupported:
        raise
    except (KeyError, IndexError, StopIteration, TypeError, AttributeError, ValueError) as exc:
        raise Unsupported("safe source correspondence: could not validate this module graph") from exc


def validate_native(zig, work, timeout, original, files, runtime, entries, signatures):
    """Ask the pinned Zig parser to render each user module without editing it."""
    import subprocess
    resolved = validate(original,files,runtime,entries,signatures)

    def render(path, source):
        if PurePosixPath(path).name == "safe.zig" and source == runtime:
            return source
        check(not re.search(rb'//[ \t]*zig fmt: off', source), f"{path} disables Zig AST rendering")
        parsed = subprocess.run([zig,"fmt","--stdin"], cwd=work, timeout=timeout,
                                input=source,capture_output=True)
        check(parsed.returncode == 0 and parsed.stdout,
              f"{path} rejected by Zig parser\n" + parsed.stderr.decode(errors="replace")[:1000])
        return parsed.stdout

    rendered = render("app.zig",original)
    modules = {name:render(name,data) for name,data in files.items()}
    if rendered != original or modules != files:
        parsed = validate(rendered,modules,runtime,entries,signatures)
        check(parsed == resolved, "Zig renderer changed the resolved source operations")
    return resolved


def quote(source):
    """Reify resolved operations as constructors of the Zag Source type.

    Keep this independent of the command printer, including the operands.
    All names are fixed by the grammar. No source text enters the proof.
    """
    def app(name, *args):
        return ["app", [name, *args]]

    def ref(r):
        return app("Ref.mk", *r)

    def expr(x):
        match x:
            case ("reg" | "val" as tag, n):
                return app("Expr." + tag, n)
            case ("len", r):
                return app("Expr.len", ref(r))
            case ("bin", op, a, b):
                return app("Expr.bin", "Bin." + op, expr(a), expr(b))
        raise Unsupported("expected a resolved expression")

    def guard(g):
        rel, a, b = g
        return app("Guard.mk", "Rel." + rel, expr(a), expr(b))

    match source:
        case ("skip",):
            return "Source.skip"
        case ("atom", ("set", dst, v)):
            return app("Source.assign", dst, expr(v))
        case ("atom", ("load", dst, r, i)):
            return app("Source.read", dst, ref(r), expr(i))
        case ("atom", ("store", r, i, x)):
            return app("Source.write", ref(r), expr(i), expr(x))
        case ("atom", ("grow", r, n)):
            return app("Source.resize", ref(r), expr(n))
        case ("seq", x, y):
            return app("Source.seq", quote(x), quote(y))
        case ("branch", g, x, y):
            return app("Source.conditional", guard(g), quote(x), quote(y))
        case ("loop", g, x):
            return app("Source.repeatWhile", guard(g), quote(x))
        case ("localBuf", r, n, body):
            return app("Source.allocDefer", ref(r), expr(n), quote(body))
        case ("move", r, token, body):
            return app("Source.takeDefer", ref(r), token, quote(body))
        case ("loan", r, token, rw, lo, hi, body):
            return app("Source.window" if rw else "Source.view", ref(r), token, expr(lo), expr(hi), quote(body))
        case ("forBytes", r, token, i, byte, body):
            return app("Source.forBytes", ref(r), token, i, byte, quote(body))
        case ("byteEntry", r, token, rw, i, n, body):
            return app("Source.byteEntry", ref(r), token, str(rw).lower(), i, expr(n), quote(body))
    raise Unsupported("expected a resolved operation")
