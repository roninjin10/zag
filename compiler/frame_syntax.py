"""Strict expression/statement reader for Zig flat-buffer verification.

This is the part of the front end that determines effects. There is no
"unknown expression has no effects" rule. Zig also parses the frozen files.
"""
import re
from dataclasses import dataclass

from .capture import require

TOKEN = re.compile(r'//[^\n]*|"(?:\\.|[^"\\])*"|@[A-Za-z_]\w*|[A-Za-z_]\w*|0x[\da-fA-F_]+|[\d_]+|'
                   r'\.\.\.|<<=|>>=|<<|>>|[!<>=+\-]=|[+*\-]%|=>|\S', re.ASCII)
PRIO = {op: i for i, group in enumerate((
    "or", "and", "== != < > <= >=", "| ^ &", "<< >>", "+ - +% -%", "* / *%"
), 1) for op in group.split()}


@dataclass(frozen=True)
class Node:
    tag: str
    line: int
    args: tuple


@dataclass(frozen=True)
class Function:
    file: str
    line: int
    params: tuple
    result: str
    body: tuple
    public: bool


def tokenize(raw):
    return [(m[0], line) for line, text in enumerate(raw.decode().split('\n'), 1)
            for m in TOKEN.finditer(text) if not m[0].startswith('//')]


class Reader:
    def __init__(self, tokens, path):
        self.ts, self.path, self.p = [*tokens, ("<end>", -1)], path, 0

    @property
    def tok(self):
        return self.ts[self.p][0]

    @property
    def line(self):
        return self.ts[self.p][1]

    def take(self, expected=None):
        t = self.tok
        require(t != '<end>' and (not expected or expected == t),
                f"{self.path}:{self.line}: expected {expected or 'expression'}, got {t}")
        self.p += 1
        return t

    def eat(self, token):
        if self.tok == token:
            self.take()
            return True
        return False

    def name(self):
        t = self.take()
        require(re.fullmatch(r'[A-Za-z_]\w*', t, re.ASCII), f"expected an identifier, got {t}")
        return t

    def paren(self):
        self.take('(')
        arg = self.expr()
        self.take(')')
        return arg

    def expr(self, prec=1):
        line = self.line
        if self.eat("if"):
            guard, yes = self.paren(), self.expr()
            self.take("else")
            e = Node("choose", line, (guard, yes, self.expr()))
        elif self.eat("return"):
            e = Node("exit", line, (self.expr(),))
        elif self.eat("switch"):
            cond, cases = self.paren(), []
            self.take("{")
            while not self.eat("}"):
                # Single numeric cases and the mandatory final default.
                label = self.take()
                self.take("=>")
                cases.append((label, self.expr()))
                self.take(",")
            e = Node("switch", line, (cond, tuple(cases)))
        elif self.tok in ("!", "~"):
            e = Node(self.take(), line, (self.expr(8),))
        elif self.tok == "(":
            e = self.paren()
        else:
            t = self.take()
            if t[0].isdigit():
                e = Node("number", line, (int(t, 0),))
            else:
                require(re.fullmatch(r'@?[A-Za-z_]\w*', t), f"{self.path}:{line}: unexpected {t}")
                while self.eat("."):
                    t += "." + self.name()
                if self.eat("("):
                    args = []
                    while not self.eat(")"):
                        args.append(self.expr())
                        if self.eat(")"):
                            break
                        self.take(",")
                    e = Node("call", line, (t, *args))
                elif self.eat("["):
                    e = Node("index", line, (t, self.expr()))
                    self.take("]")
                else:
                    e = Node("name", line, (t,))
        while PRIO.get(self.tok, 0) >= prec:
            op = self.take()
            e = Node(op, line, (e, self.expr(PRIO[op] + 1)))
        return e

    def assignment(self):
        line = self.line
        lhs = self.expr()
        if self.tok in ("+=", "-=", "=", "<<=", ">>="):
            return Node("store", line, (lhs, self.take(), self.expr()))
        return Node("eval", line, (lhs,))

    def block(self):
        if not self.eat("{"):
            return [self.statement()]
        out = []
        while not self.eat("}"):
            out.append(self.statement())
        return out

    def statement(self):
        line = self.line
        if self.eat("if"):
            test, yes = self.paren(), self.block()
            return Node("branch", line, (test, yes, self.block() if self.eat("else") else []))
        if self.eat("while"):
            test, after = self.paren(), []
            if self.eat(":"):
                self.take("(")
                after.append(self.assignment())
                self.take(")")
            return Node("loop", line, (test, self.block(), after))
        if self.eat("break"):
            stmt = Node("break", line, ())
        elif self.eat("return"):
            stmt = Node("exit", line, (None if self.tok == ";" else self.expr(),))
        elif self.eat("const") or self.eat("var"):
            key = self.name()
            ty = self.name() if self.eat(":") else None
            self.take("=")
            stmt = Node("bind", line, (key, ty, self.expr()))
        else:
            stmt = self.assignment()
        self.take(";")
        return stmt

    def program(self):
        result = self.block()
        self.take_eof()
        return result

    def take_eof(self):
        require(self.tok == '<end>', f"{self.path}:{self.line}: extra token {self.tok}")

    def group(self):
        start = self.p
        self.take("{")
        depth = 1
        while depth:
            t = self.take()
            depth += (t == "{") - (t == "}")
        return tuple(self.ts[start:self.p])

    def function(self, public):
        line = self.line
        self.take("fn")
        name = self.name()
        self.take("(")
        params = []
        while not self.eat(")"):
            n = self.name()
            self.take(":")
            ptr = ""
            if self.eat("["):
                self.take("*")
                self.take("]")
                ptr = "[*]" + ("const " if self.eat("const") else "")
            params.append((n, ptr + self.name()))
            if self.eat(")"):
                break
            self.take(",")
        result = self.name()
        return name, Function(self.path, line, tuple(params), result, self.group(), public)


def module(raw, name, strict):
    """Read all top-level declarations, never nested test or struct functions."""
    r = Reader(tokenize(raw), name)
    funcs, values = {}, {}
    while r.tok != '<end>':
        pub = r.eat("pub")
        r.eat("inline") or r.eat("noinline")
        if r.tok == "fn":
            if strict:
                key, fn = r.function(pub)
            else:
                # Shared scalar support file has unrelated generic signatures.
                # Only keep reachable scalar definitions, parsed again on demand.
                start = r.p
                r.take()
                key = r.name()
                while r.tok != "{":
                    r.take()
                r.group()
                if r.tok == "{":  # anonymous struct result in shared scalar module
                    r.group()
                if key not in SHARED:
                    continue
                sig = Reader(r.ts[start:r.p], name)
                key, fn = sig.function(pub)
                sig.take_eof()
            require(key not in funcs, f"{name}: duplicate function {key}")
            funcs[key] = fn
        elif r.eat("test"):
            if r.tok != "{":
                r.take()
            r.group()
        else:
            r.take("const")
            key = r.name()
            if r.eat(":"):
                r.name()
            r.take("=")
            start = r.p
            while r.tok != ";":
                if r.tok == "{":
                    r.group()
                else:
                    r.take()
            values[key] = "".join(t for t, _ in r.ts[start:r.p])
            r.take()
    return funcs, values


SHARED = {"alignUp32", "memoryWordCountFast", "memoryGasCost", "byteRef",
          "absTwoComp", "sdivFromUnsignedQuotient", "smodFromUnsignedRem"}
