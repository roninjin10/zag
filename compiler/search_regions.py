"""Derive arithmetic obligations from three leaf loops in verified_ops.zig.

Consume the whole body of each selected top-level declaration. Loop schemas
supply invariants, while expressions, guards, subscripts and updates come from
the input. Unrecognized control flow or a new call requires a reader extension.
"""
import re

from .capture import require

SCAN = "isValidJumpdestBytes"
SEARCH = "bsearchJumpTableU32"
COPY = "copyEvmBytes"
METHODS = (SCAN, SEARCH, COPY)
MAX = (1 << 64) - 1
INVERSE = {"<": ">=", "<=": ">", ">": "<=", ">=": "<", "==": "!=", "!=": "=="}
LEX = re.compile(r'//[^\n]*|[ \r\n\t]+|"(?:[^"\\\n]|\\[^\n])*"|[A-Za-z_0-9]+|'
                 r'@[A-Za-z_][A-Za-z_0-9]*|[+<>!=]=|>>|[^"\'\\]')


def declarations(raw):
    """Select unique top-level definitions, ignoring comments and quoted text."""
    text = raw.decode("utf-8")
    require("\r" not in text.replace("\r\n", ""), "verified_ops.zig: expected LF or CRLF")
    tokens = []
    i, line = 0, 1
    while i < len(text):
        match = LEX.match(text, i)
        require(match, f"verified_ops.zig:{line}: unsupported literal")
        word = match[0]
        if not word.startswith("//") and not word.isspace():
            tokens.append((word, line))
        line += word.count("\n")
        i = match.end()

    found, stack = {}, []
    pairs = {"(": ")", "[": "]", "{": "}"}
    pending = None
    for i, (word, line) in enumerate(tokens):
        if not stack and word == "fn" and i+1 < len(tokens):
            name = tokens[i+1][0]
            if name in METHODS:
                require(i >= 2 and name not in found and pending is None,
                        f"verified_ops.zig:{line}: expected one definition of {name}")
                pending = name, i-2
        if word in pairs:
            stack.append(pairs[word])
        elif word in pairs.values():
            require(stack and stack.pop() == word, f"verified_ops.zig:{line}: mismatched delimiter")
            if not stack and word == "}" and pending:
                name, start = pending
                found[name] = tokens[start:i+1]
                pending = None
    require(not stack and not pending, "verified_ops.zig: unfinished declaration")
    for name in METHODS:
        require(name in found, f"verified_ops.zig: missing {name}")
    return found


class Loop:
    def __init__(self, name, tokens, emit):
        self.method, self.tokens, self.emit = name, tokens, emit
        self.pos = 0
        self.bits = {"len": 64}
        self.facts = [f"len <= {MAX}"]
        self.want(f"pub inline fn {name} (")

    @property
    def token(self):
        return self.tokens[self.pos][0] if self.pos < len(self.tokens) else ""

    @property
    def line(self):
        return self.tokens[min(self.pos, len(self.tokens)-1)][1]

    def want(self, sequence):
        for word in sequence.split():
            require(self.token == word,
                    f"verified_ops.zig:{self.line}: {self.method}: expected {word}, got {self.token!r}")
            self.pos += 1

    def goal(self, line, kind, goal):
        self.emit(self.method, line, kind, self.facts.copy(), goal)

    def literal(self, bits):
        word = self.token
        require(re.fullmatch(r"0x[0-9A-Fa-f]+|0|[1-9][0-9]*", word) and len(word) <= 20,
                f"verified_ops.zig:{self.line}: expected integer literal")
        value = int(word, 0)
        require(value < 1 << bits, f"verified_ops.zig:{self.line}: literal out of range")
        self.want(word)
        return value

    def atom(self, bits):
        if self.token == "(":
            self.want("(")
            value = self.expr(bits)
            self.want(")")
            return value
        if self.token == "@as" and bits == 64:
            self.want("@as ( usize ,")
            value = self.expr(8)
            self.want(")")
            return value
        if self.token in self.bits:
            word = self.token
            require(self.bits[word] == bits, f"verified_ops.zig:{self.line}: unexpected type for {word}")
            self.want(word)
            return word
        return str(self.literal(bits))

    def add(self, left, right, bits, line):
        value = f"({left} + {right})"
        self.goal(line, "addition", f"{value} <= {(1 << bits) - 1}")
        return value

    def expr(self, bits=64):
        # A single operation per level makes the Zig grouping explicit.
        left = self.atom(bits)
        op, line = self.token, self.line
        if op not in ("+", "-", ">>"):
            return left
        self.want(op)
        if op == ">>":
            shift = self.literal(8)
            require(shift < bits, f"verified_ops.zig:{line}: oversized shift")
            self.goal(line, "shift", f"{shift} < {bits}")
            return f"({left} // {1 << shift})"
        right = self.atom(bits)
        if op == "-":
            self.goal(line, "subtraction", f"{right} <= {left}")
            return f"({left} - {right})"
        return self.add(left, right, bits, line)

    def comparison(self, negate=False):
        left = self.token
        require(left in self.bits, f"verified_ops.zig:{self.line}: expected scalar")
        self.want(left)
        relation = self.token
        require(relation in INVERSE, f"verified_ops.zig:{self.line}: expected comparison")
        self.want(relation)
        right = self.expr(self.bits[left])
        return f"{left} {INVERSE[relation] if negate else relation} {right}"

    def early_return(self, result):
        self.want("if (")
        fact = self.comparison(negate=True)
        self.want(f") return {result} ;")
        self.facts.append(fact)

    def bind(self, name, mutable=False, inferred=False):
        self.want(("var " if mutable else "const ") + name)
        if not inferred:
            self.want(": usize")
        self.want("=")
        value = self.expr()
        self.want(";")
        self.bits[name] = 64
        self.facts.append(f"{name} == {value}")

    def access(self, pointer, width, write=False):
        line = self.line
        self.want(f"{pointer} [")
        index = self.expr()
        self.want("]")
        kind = ("write " if write else "read ") + pointer
        self.goal(line, kind, f"{index} < len")
        self.goal(line, kind + " byte range",
                  f"{pointer}_base + {index} * {width} + {width} <= {1 << 64}")

    def load(self, name, pointer, width):
        self.want(f"const {name} =")
        self.access(pointer, width)
        self.want(";")
        self.bits[name] = 8 * width
        self.facts.append(f"{name} <= {(1 << (8 * width)) - 1}")

    def update(self, name):
        line = self.line
        self.want(name)
        increment = self.token == "+="
        self.want("+=" if increment else "=")
        value = self.expr()
        return self.add(name, value, 64, line) if increment else value

    def invariant(self, line, phase, low, high):
        self.goal(line, phase + " invariant", f"{low} <= {high}")
        if self.high != "len":
            self.goal(line, phase + " invariant", f"{high} <= len")

    def start(self, low, high="len"):
        self.low, self.high = low, high
        # Initializers hold only on the first trip. At an arbitrary loop head
        # the mutable cursors are fresh naturals constrained by the invariant.
        entry = self.facts.copy()
        self.bind(low, mutable=True)
        if high != "len":
            self.bind(high, mutable=True)
        self.invariant(self.line, "initial", low, high)
        self.facts = entry + [f"{low} <= {high}"]
        if high != "len":
            self.facts.append(f"{high} <= len")
        self.want("while (")
        guard = self.comparison()
        self.want(")")
        self.facts.append(guard)

    def advance(self, name):
        line = self.line
        value = self.update(name)
        low = value if name == self.low else self.low
        high = value if name == self.high else self.high
        self.invariant(line, "preserve", low, high)
        self.goal(line, "progress", f"{high} - {low} < {self.high} - {self.low}")

    def branches(self, yes, no):
        self.want("if (")
        before, scope = self.facts.copy(), self.bits.copy()
        self.facts.append(self.comparison())
        if self.token == "and":
            self.want("and")
            self.facts.append(self.comparison())
        self.want(") {")
        yes()
        self.want("; } else {")
        # Conservatively cover every false branch, without assuming a
        # negated conjunction or using facts established in the true branch.
        self.facts, self.bits = before, scope
        no()
        self.want("; }")

    def scan(self):
        self.want("code : [ * ] const u8 , len : usize , target : usize ) bool {")
        self.bits["target"] = 64
        self.facts.extend([f"target <= {MAX}", f"code_base + len <= {1 << 64}"])
        self.early_return("false")
        self.start("pc")
        self.want("{")
        self.load("op", "code", 1)
        self.early_return("op == 0x5b")

        def push():
            self.bind("push_len")
            self.bind("step")
            self.early_return("false")
            self.advance("pc")

        self.branches(push, lambda: self.advance("pc"))
        self.want("} return false ; }")

    def search(self):
        self.want("pcs : [ * ] const u32 , len : usize , target : u32 ) bool {")
        self.bits["target"] = 32
        self.facts.extend([f"target <= {(1 << 32) - 1}", f"len * 4 <= {MAX}",
                           f"pcs_base + len * 4 <= {1 << 64}"])
        self.start("lo", "hi")
        self.want("{")
        self.bind("mid", inferred=True)
        self.load("entry", "pcs", 4)
        self.early_return("true")
        self.branches(lambda: self.advance("lo"), lambda: self.advance("hi"))
        self.want("} return false ; }")

    def copy(self):
        self.want("dst : [ * ] u8 , src : [ * ] const u8 , len : usize ) void {")
        self.facts.extend([f"{p}_base + len <= {1 << 64}" for p in ("src", "dst")])
        self.start("i")
        self.want(": (")
        # The continuation runs after the body. Its proof uses the same i
        # because the entire loop body must be a single byte assignment.
        self.advance("i")
        self.want(") {")
        self.access("dst", 1, write=True)
        self.want("=")
        self.access("src", 1)
        self.want("; } }")


def analyze(raw: bytes, emit) -> dict:
    functions = declarations(raw)
    for method, read in ((SCAN, Loop.scan), (SEARCH, Loop.search), (COPY, Loop.copy)):
        loop = Loop(method, functions[method], emit)
        read(loop)
        require(not loop.token, f"verified_ops.zig:{loop.line}: unexpected trailing statements")
    return {
        "methods": list(METHODS),
        "external_preconditions": [
            "64-bit usize. Each live, aligned region of len elements fits in usize bytes "
            "and its base plus its byte length is at most 2^64.",
            "isValidJumpdestBytes reads len initialized bytes at code.",
            "bsearchJumpTableU32 reads len initialized u32s at pcs.",
            "copyEvmBytes reads len initialized bytes at src and writes len disjoint bytes at dst.",
        ],
        "limits": [
            "The three direct loops in verified_ops.zig only. No ordinary callees are admitted.",
            "Bounds, address arithmetic and loop progress only. No search or copy result theorem.",
        ],
    }
