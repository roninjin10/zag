"""Strict source admission for the sequential Safe Zag profile.

The frozen Zig sources are compiled unchanged. This reader consumes every
token and elaborates the same sources to a first-order, structured kernel
term. It never infers ownership from optimized code or host observations.
"""
from dataclasses import dataclass
from pathlib import Path
import re

from .capture import require

TOKEN = re.compile(r'//[^\r\n]*|[ \t\r\n]+|[A-Za-z_][A-Za-z_0-9]*|[0-9]+|'
                   r'"[a-zA-Z0-9_./-]*"|[+*-]%=?|==|!=|<=|>=|[{}()\[\];,.<>:=!&^|@]')
OPS = {"+%": "add", "-%": "sub", "*%": "mul", "&": "band", "|": "bor", "^": "xor"}
REL = {"==": "eq", "!=": "ne", "<": "lt", "<=": "le", ">": "gt", ">=": "ge"}
MAX_WORD = 2**64 - 1
SKIP = ("skip",)


@dataclass
class Function:
    module: str
    name: str
    public: bool
    args: list
    fallible: bool
    result: str
    body: list
    where: str

    @property
    def text_entry(self):
        return len(self.args) == 1 and self.args[0][1] in ("shared","mut")


class Reader:
    def __init__(self, name, raw):
        self.name = name
        self.ts, self.pos = [], 0
        text = raw.decode()
        require("\r" not in text.replace("\r\n", ""), f"{name}: expected LF or CRLF")
        i, line = 0, 1
        while i < len(text):
            m = TOKEN.match(text, i)
            require(m, f"{name}:{line}: unsupported Safe Zig token {text[i:i+16]!r}")
            word = m[0]
            if not word.isspace() and not word.startswith("//"):
                self.ts.append((word, f"{name}:{line}"))
            line += word.count("\n")
            i = m.end()
        self.ts.append(("", f"{name}:{line}"))
        self.imports, self.funcs = {}, {}

    @property
    def tok(self):
        return self.ts[self.pos][0]

    @property
    def at(self):
        return self.ts[self.pos][1]

    def pop(self):
        require(self.tok, f"{self.at}: unexpected end of file")
        self.pos += 1
        return self.ts[self.pos-1][0]

    def eat(self, t):
        if self.tok == t:
            self.pop()
            return True
        return False

    def want(self, t):
        require(self.eat(t), f"{self.at}: expected {t!r}, got {self.tok!r}")

    def ident(self):
        require(re.fullmatch("[A-Za-z][A-Za-z0-9_]*", self.tok),
                f"{self.at}: expected a simple identifier, got {self.tok!r}")
        return self.pop()

    def ty(self):
        if self.eat("["):
            self.want("]")
            kind = "shared" if self.eat("const") else "mut"
            self.want("u8")
            return kind
        require(self.tok in ("void", "u64"), f"{self.at}: expected u64, void or a byte slice")
        return self.pop()

    def parse(self):
        while self.tok:
            where = self.at
            if self.eat("const"):
                name = self.ident()
                self.want("=")
                self.want("@")
                self.want("import")
                self.want("(")
                path = self.pop()
                require(re.fullmatch(r'"(?:[A-Za-z0-9_-]+/)*[A-Za-z0-9_-]+\.zig"', path),
                        f"{where}: only local Zig file imports are admitted")
                path = path[1:-1]
                require((name == "safe") == (path == "safe.zig"),
                        f"{where}: import safe.zig as safe")
                self.want(")")
                self.want(";")
                require(name not in self.imports, f"{where}: duplicate module")
                self.imports[name] = path
                continue
            public = self.eat("pub")
            self.want("fn")
            name = self.ident()
            self.want("(")
            args = []
            while self.tok != ")":
                arg = self.ident()
                self.want(":")
                args.append((arg, self.ty()))
                if not self.eat(","):
                    break
            self.want(")")
            fallible = self.eat("safe")
            if fallible:
                for t in (".", "Error", "!"):
                    self.want(t)
            result = self.ty()
            body = self.block()
            require(name not in self.funcs, f"{where}: duplicate function")
            self.funcs[name] = Function(self.name, name, public, args, fallible, result, body, where)
        return self

    def simple(self):
        if self.eat("@"):
            for t in ("as", "(", "u64", ","):
                self.want(t)
            name = self.ident()
            self.want(")")
            return ("widen", name)
        if self.eat("("):
            x = self.expr()
            self.want(")")
            return x
        if self.tok.isdigit():
            require(len(self.tok) <= 20 and int(self.tok) <= MAX_WORD,
                    f"{self.at}: literal exceeds u64")
            return ("val", int(self.pop()))
        name = self.ident()
        if self.eat("."):
            self.want("len")
            return ("len", name)
        return ("var", name)

    def expr(self):
        x = self.simple()
        op = None
        while self.tok in OPS:
            require(op is None or op == self.tok, f"{self.at}: parenthesize mixed operators")
            op = self.pop()
            x = ("bin", OPS[op], x, self.simple())
        return x

    def rhs(self):
        tried = self.eat("try")
        i = self.pos
        if self.tok and self.tok[0].isalpha():
            name = self.ident()
            if self.eat("."):
                name += "." + self.ident()
            if self.eat("("):
                args = []
                while self.tok != ")":
                    args.append(("address", self.ident()) if self.eat("&") else self.expr())
                    if not self.eat(","):
                        break
                self.want(")")
                return ("call", tried, name, args)
        self.pos = i
        require(not tried, f"{self.at}: try requires an admitted function call")
        return self.expr()

    def block(self):
        self.want("{")
        stmts = []
        while not self.eat("}"):
            where, t = self.at, self.tok
            require(t, f"{where}: missing closing brace")
            if self.eat("for"):
                self.want("(")
                source = self.ident()
                self.want(")")
                self.want("|")
                item = self.ident()
                self.want("|")
                stmt = ("for", source, item, self.block())
            elif t in ("if", "while"):
                self.pop()
                self.want("(")
                a = self.expr()
                require(self.tok in REL, f"{self.at}: expected comparison")
                g = (REL[self.pop()], a, self.expr())
                self.want(")")
                body = self.block()
                alt = self.block() if t == "if" and self.eat("else") else []
                stmt = (t, g, body, alt)
            elif t == "{":
                stmt = ("scope", self.block())
            else:
                if t in ("const", "var"):
                    self.pop()
                    name = self.ident()
                    ty = self.ty() if self.eat(":") else None
                    self.want("=")
                    stmt = ("let", name, t == "var", ty, self.rhs())
                elif self.eat("return"):
                    stmt = ("return", self.rhs())
                elif self.eat("defer"):
                    stmt = ("defer", self.rhs())
                elif self.tok != "try" and self.ts[self.pos+1][0] in ("=", "+%=", "-%=", "*%="):
                    name, op = self.ident(), self.pop()
                    rhs = self.rhs()
                    if op != "=":
                        rhs = ("bin", OPS[op[:-1]], ("var", name), rhs)
                    stmt = ("assign", name, rhs)
                else:
                    stmt = ("effect", self.rhs())
                self.want(";")
            stmts.append((where, stmt))
        return stmts


def sequence(parts):
    parts = [x for x in parts if x != SKIP]
    if not parts:
        return SKIP
    # Balanced trees keep the depth independent of straight-line length.
    while len(parts) > 1:
        parts = [("seq", a, b) for a, b in zip(parts[::2], parts[1::2])] + (
            parts[-1:] if len(parts) % 2 else [])
    return parts[0]


@dataclass(frozen=True)
class Binding:
    kind: str
    key: int
    token: int = 0
    mutable: bool = False

    @property
    def ref(self):
        return (self.key, self.token)


class Elaborator:
    def __init__(self, modules):
        self.modules, self.used, self.stack = modules, set(), []
        self.next_id = 0
        self.budget = 16000
        self.at = "entry"

    def need(self, pred, message):
        require(pred, f"{self.at}: {message}")

    def fresh(self):
        self.next_id += 1
        return self.next_id

    def get(self, env, name):
        self.need(name in env, f"unknown, moved or suspended binding {name}")
        return env[name]

    def buffer(self, env, expr, required="shared"):
        self.need(expr[0] == "var", "expected a named live slice")
        b = self.get(env, expr[1])
        self.need(b.kind in ("owned","mut","shared"), f"{expr[1]} is not a buffer")
        self.need(required == "shared" or b.kind != "shared", "write through shared borrow")
        self.need(required != "owned" or b.kind == "owned", "requires an owning buffer")
        return b

    def scalar(self, env, x):
        match x:
            case ("val", _):
                return x
            case ("var", name):
                b = self.get(env, name)
                self.need(b.kind != "byte", f"widen a loop byte with @as(u64, {name})")
                self.need(b.kind == "u64", "slice cannot escape as a scalar")
                return ("reg", b.key)
            case ("widen", name):
                b = self.get(env, name)
                self.need(b.kind in ("byte","u64"), "only integer values may be widened")
                return ("reg", b.key)
            case ("len", name):
                return ("len", self.buffer(env, ("var", name)).ref)
            case ("bin", op, a, b):
                return ("bin", op, self.scalar(env, a), self.scalar(env, b))
            case _:
                self.need(False, "expected a u64 expression, use a separate binding for a call")

    def call(self, f, x):
        self.need(x[0] == "call", "only admitted calls are allowed here")
        _, tried, name, args = x
        if name.startswith("safe."):
            op = name[5:]
            arity = {"alloc": 1, "read": 2, "write": 3, "resize": 2,
                     "window": 3, "view": 3, "take": 1}
            self.need(op in arity, f"unsupported operation {name}")
            self.need(len(args) == arity[op], f"wrong argument count for {name}")
            fallible = op != "take"
            target = op
        else:
            module = self.modules[f.module]
            if "." in name:
                prefix, name = name.split(".")
                self.need(prefix in module.imports, f"unknown module {prefix}")
                module = self.modules[module.imports[prefix]]
            self.need(name in module.funcs, f"unknown function {name}")
            target = module.funcs[name]
            self.need(target.module == f.module or target.public, f"private helper {name}")
            self.need(len(args) == len(target.args), f"wrong argument count for {name}")
            fallible = target.fallible
        self.need(tried == fallible and (not tried or f.fallible),
                  f"{name} requires explicit try and safe.Error! propagation if fallible")
        return target, args

    def invoke(self, f, args, env, dest):
        self.need(f not in self.stack, f"recursive call to {f.name}")
        self.need((dest is None and f.result == "void") or (dest is not None and f.result == "u64"),
                  f"{f.name} has an incompatible result")
        inner, pre, loans, slots = {}, [], [], set()
        for (name, kind), arg in zip(f.args, args):
            if kind == "u64":
                reg = self.fresh()
                pre.append(("atom", ("set", reg, self.scalar(env, arg))))
                inner[name] = Binding("u64", reg)
            else:
                self.need(kind in ("mut", "shared"), "invalid slice parameter")
                b = self.buffer(env, arg, kind)
                self.need(b.key not in slots, "callee parameters must borrow distinct buffers")
                slots.add(b.key)
                token = self.fresh()
                inner[name] = Binding(kind, b.key, token)
                loans.append((b.ref, token, kind == "mut", ("val", 0), ("len", b.ref)))
        body = self.function(f, inner, dest)
        for loan in reversed(loans):
            body = ("loan", *loan, body)
        return sequence(pre + [body])

    def function(self, f, env, dest):
        self.stack.append(f)
        self.used.add((f.module,f.name))
        self.at = f.where
        self.need(f.result == "void" or (f.body and f.body[-1][1][0] == "return"),
                  f"{f.name} needs a final return")
        result = self.block(f, f.body, env, dest, True, set())
        self.stack.pop()
        return result

    def assign(self, f, x, env, dest):
        if x[0] != "call":
            self.need(dest is not None, "expected a call")
            return ("atom", ("set", dest, self.scalar(env,x)))
        target, args = self.call(f,x)
        if isinstance(target, Function):
            return self.invoke(target,args,env,dest)
        if target == "read" and dest is not None:
            return ("atom", ("load", dest, self.buffer(env,args[0]).ref, self.scalar(env,args[1])))
        if target == "write" and dest is None:
            return ("atom", ("store", self.buffer(env,args[0],"mut").ref,
                             self.scalar(env,args[1]), self.scalar(env,args[2])))
        self.need(False, f"invalid place for safe.{target}")

    def loan(self, f, env, x):
        if x[0] != "call":
            return None
        target, args = self.call(f,x)
        if isinstance(target, Function):
            if target.result not in ("mut","shared"):
                return None
            # A returned slice must be an explicit projection of one input.
            self.need(len(target.body) == 1 and target.body[0][1][0] == "return",
                      "a returned borrow must be a single slice projection")
            self.used.add((target.module, target.name))
            actuals = {}
            for (name, ty), arg in zip(target.args,args):
                if ty == "u64":
                    self.scalar(env, arg)
                else:
                    self.buffer(env, arg, ty)
                actuals[name] = arg
            self.need(sum(t != "u64" for _,t in target.args) == 1, "expected one source for a returned borrow")
            op, operands = self.call(target, target.body[0][1][1])
            self.need(op == ("window" if target.result == "mut" else "view"),
                      "a returned borrow must project the declared slice kind")
            def subst(v):
                if v[0] == "val":
                    return v
                if v[0] == "bin":
                    return ("bin", v[1], subst(v[2]), subst(v[3]))
                self.need(v[0] in ("var","len") and v[1] in actuals, "invalid projection")
                a = actuals[v[1]]
                if v[0] == "var":
                    return a
                self.need(a[0] == "var", "expected a slice")
                return ("len", a[1])
            args = list(map(subst,operands))
            target = op
        if target not in ("window","view"):
            return None
        kind = "mut" if target == "window" else "shared"
        parent = self.buffer(env,args[0],kind)
        child = Binding(kind, parent.key, self.fresh())
        return (args[0][1], child, ("loan", parent.ref, child.token, kind == "mut",
                                    self.scalar(env,args[1]), self.scalar(env,args[2])))

    def block(self, f, body, env, dest, outer, owners):
        parts = []
        env = dict(env)
        for i, (where, stmt) in enumerate(body):
            self.at = where
            self.budget -= 1
            self.need(self.budget >= 0, "expanded program too large")
            tag, *fields = stmt
            if tag == "scope":
                parts.append(self.block(f, fields[0], env, dest, False, set()))
            elif tag == "for":
                # Take one shared loan for the entire iteration. The length
                # is fixed, and i advances only from a value strictly below it.
                source, item, code = fields
                owner = self.buffer(env, ("var", source))
                self.need(item not in env, "loop item shadows an existing name")
                token, index, byte = self.fresh(), self.fresh(), self.fresh()
                ref = owner.key, token
                inner = dict(env)
                del inner[source]
                inner[item] = Binding("byte", byte)
                repeat = self.block(f, code, inner, dest, False, set())
                i = ("reg", index)
                loop = ("loop", ("lt", i, ("len", ref)), sequence([
                    ("atom", ("load", byte, ref, i)), repeat,
                    ("atom", ("set", index, ("bin", "add", i, ("val", 1)))),
                ]))
                parts.append(("loan", owner.ref, token, False, ("val", 0), ("len", owner.ref),
                              sequence([("atom", ("set", index, ("val", 0))), loop])))
            elif tag in ("if","while"):
                (rel, a, b), yes, no = fields
                guard = (rel, self.scalar(env,a), self.scalar(env,b))
                branch = self.block(f,yes,env,dest,False,set())
                if tag == "if":
                    parts.append(("branch", guard, branch, self.block(f,no,env,dest,False,set())))
                else:
                    parts.append(("loop",guard,branch))
            elif tag == "return":
                self.need(outer and i == len(body)-1 and dest is not None, "only a final scalar return is admitted")
                parts.append(self.assign(f,fields[0],env,dest))
            elif tag == "effect":
                parts.append(self.assign(f,fields[0],env,None))
            elif tag == "assign":
                name, x = fields
                b = self.get(env,name)
                self.need(b.mutable, f"{name} is immutable")
                if b.kind == "u64":
                    parts.append(self.assign(f,x,env,b.key))
                else:
                    op,args = self.call(f,x)
                    self.need(op == "resize" and args[0] == ("var",name) and b.kind == "owned",
                              "only resize of the same live owner may replace a slice")
                    parts.append(("atom",("grow",b.ref,self.scalar(env,args[1]))))
            elif tag == "let":
                name, mutable, ty, x = fields
                self.need(name not in env, f"duplicate binding {name}")
                loan = self.loan(f,env,x)
                if loan:
                    parent, child, prefix = loan
                    self.need(not mutable and ty in (None,child.kind), "borrow requires const and matching slice type")
                    del env[parent]
                    env[name] = child
                    tail = self.block(f,body[i+1:],env,dest,outer,owners)
                    return sequence(parts + [(*prefix,tail)])
                if x[0] == "call" and x[2] in ("safe.alloc","safe.take"):
                    op,args = self.call(f,x)
                    self.need(ty in (None,"mut"), "allocation requires []u8")
                    self.need(i+1 < len(body) and body[i+1][1] ==
                              ("defer", ("call",False,"safe.free",[("var",name)])),
                              f"immediately follow {name} with defer safe.free({name});")
                    key = self.fresh()
                    if op == "alloc":
                        b = Binding("owned",key,key,mutable)
                        prefix = ("localBuf",b.ref,self.scalar(env,args[0]))
                    else:
                        self.need(args[0][0] == "address" and args[0][1] in owners,
                                  "move requires &owner from this block")
                        origin = args[0][1]
                        old = self.buffer(env,("var",origin),"owned")
                        self.need(old.mutable, "move requires a mutable binding")
                        b = Binding("owned",old.key,key,mutable)
                        prefix = ("move",old.ref,key)
                        del env[origin]
                    env[name] = b
                    tail = self.block(f,body[i+2:],env,dest,outer,owners | {name})
                    return sequence(parts + [(*prefix,tail)])
                self.need(ty in (None,"u64"), "use window or view for a slice")
                reg = self.fresh()
                parts.append(self.assign(f,x,env,reg))
                env[name] = Binding("u64", reg, mutable=mutable)
            else:
                self.need(False,"defer is only valid immediately after allocation or move")
        return sequence(parts)

    def entries(self, root):
        programs, funcs = {}, {}
        for name, f in self.modules[root].funcs.items():
            if not f.public:
                continue
            self.at = f.where
            self.need(f.result == "u64" and (all(t == "u64" for _,t in f.args) or f.text_entry),
                      "entry points require scalar u64 inputs or one byte slice, and a u64 result")
            self.need(len(f.args) <= 8, "at most eight scalar entry arguments")
            self.next_id = 0
            if f.text_entry:
                self.need(sum(fn.public for fn in self.modules[root].funcs.values()) == 1,
                          "a text launcher requires exactly one public root")
                programs[name] = self.text_program(f)
            else:
                env = {x: Binding("u64", self.fresh()) for x,_ in f.args}
                programs[name] = self.function(f,env,0)
            funcs[name] = f
        require(programs, "safe: need at least one pub fn with a scalar result")
        for key, module in self.modules.items():
            for name,f in module.funcs.items():
                require((key,name) in self.used, f"{f.where}: {name} unreachable from safe entries")
        return programs, funcs

    def text_program(self, f):
        # The launcher supplies the length in register one and a stream of
        # scalar bytes. It never gives an application a pointer into argv.
        size = ("reg", self.fresh())
        slot = self.fresh()
        token, i = self.fresh(), self.fresh()
        r = slot, slot
        offset = ("reg", i)
        arg, kind = f.args[0]
        body = self.function(f, {arg: Binding(kind, slot, token)}, 0)
        return ("localBuf", r, size, sequence([
            ("atom", ("set", i, ("val", 0))),
            ("loop", ("lt", offset, size), sequence([
                ("atom", ("store", r, offset, ("inputByte", i))),
                ("atom", ("set", i, ("bin", "add", offset, ("val", 1)))),
            ])),
            ("loan", r, token, kind == "mut", ("val", 0), size, body),
        ]))


def admit(source, runtime, original=None):
    root = source.parent
    files, modules = {}, {}
    todo = [("app.zig", original if original is not None else source.read_bytes())]
    while todo:
        key, data = todo.pop()
        if key in modules:
            continue
        require(len(modules) < 128, "safe: too many modules")
        module = Reader(source.name if key == "app.zig" else key, data).parse()
        module.name = key
        for f in module.funcs.values():
            f.module = key
        modules[key] = module
        for name, path in module.imports.items():
            rel = str(Path(key).parent / path)
            require(rel not in ("entry.zig","app.zig") and root / rel != source,
                    f"{key}: reserved or self import {rel}")
            local = root / rel
            require(local.resolve() == local, f"{key}: symlinked input {rel}")
            if name == "safe":
                require(not local.exists() or local.read_bytes() == runtime,
                        f"{key}: safe.zig must match the installed runtime exactly")
                files[rel] = runtime
            else:
                require(local.is_file(), f"{key}: missing local module {rel}")
                raw = files.setdefault(rel,local.read_bytes())
                module.imports[name] = rel
                todo.append((rel,raw))
    entries, funcs = Elaborator(modules).entries("app.zig")
    return entries, funcs, files
