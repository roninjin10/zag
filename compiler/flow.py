"""Enumerate interprocedural pointer events in Zig 0.17.1's unoptimized LLVM IR.

This profile is independent of capture.reflect(). It follows direct calls into
their bodies and keeps every call boundary, including single-call forwarders.
Each reachable function is decoded in full before any path is walked, so an
unsupported instruction is rejected even in a block that no path enters.

Scalars are typed but never evaluated. A conditional branch contributes both
successors, so the result includes paths whose conditions contradict each other.

Every integer access through a pointer is an event with a width in bytes.
Pointer slots are private to a frame. They admit only pointer loads and
stores, and their address cannot escape. A pointer read back from a slot,
or merged by a phi, is the same value and keeps its handle.

Reading a local without a matching write is rejected here. The bounds and
lifetime of a local are left to the consumer, which can derive both from the
"local", "offset" and "leave" events.
"""

from dataclasses import dataclass, field, replace
from graphlib import CycleError, TopologicalSorter
from itertools import takewhile
import re
from typing import NamedTuple, Optional

from .capture import Unsupported, require

MAX_PATHS = 1024
MAX_STEPS = 1 << 18  # Instructions executed over all paths.

INT = r"i(?:1|8|16|32|64)"
KIND = rf"(?:ptr|{INT})"
STORED = r"(?:ptr|i8|i16|i32|i64)"
REG = r"%([0-9]+)"
VALUE = r"(%[0-9]+|-?[0-9]+|true|false)"
EDGE = rf"\[ {VALUE}, {REG} \]"
NAME = r'@([A-Za-z0-9_.$-]+|"[^"\\\n]+")'
FORMAL = r"(?:(?:i1|i8|i16)(?: (?:zero|sign)ext)?|i32|i64|ptr(?: align [1248])?(?: readonly)? nonnull)"
SIGNATURE = rf"((?:fastcc )?(?:(?:zero|sign)ext )?(void|{KIND}))"
ALIGN = {"ptr": "8", "i64": "8", "i32": "4", "i16": "2", "i8": "1"}


@dataclass(frozen=True)
class Event:
    """One step of a path. Zero means that a handle or frame is absent."""
    tag: str
    fn: str
    frame: int
    dst: int = 0
    src: int = 0
    index: int = 0
    readonly: bool = False
    width: int = 0  # Natural integer width, or an explicit alignment on a parameter.


class Call(NamedTuple):
    name: str
    signature: str
    formals: tuple


class Op(NamedTuple):
    """A decoded instruction. Operands are register numbers, or None for literals."""
    tag: str
    result: Optional[str] = None
    operands: tuple = ()
    detail: object = ()


class Block(NamedTuple):
    phis: list
    body: list
    exit: Op


class Function(NamedTuple):
    name: str
    signature: str
    result: str
    formals: tuple
    blocks: dict

    def calls(self):
        return [op.detail for block in self.blocks.values()
                for op in block.body if op.tag == "call"]


def unquote(name):
    return name.strip('"')


def split(items):
    return items.split(", ") if items else []


def private(kind):
    return f"private {kind} slot"


def acyclic(graph, message):
    try:
        TopologicalSorter(graph).prepare()
    except CycleError as error:
        raise Unsupported(f"{message}: " + " -> ".join(reversed(error.args[1]))) from None


class Decoder:
    """Decode the lines of one function.

    Zig may print a block before the one that dominates it. Uses are therefore
    collected while reading and checked against their definitions afterwards.
    """

    def __init__(self, name, result):
        self.name, self.result = name, result
        self.kinds, self.uses = {}, []

    def check(self, test, message, line):
        require(test, f"{self.name}: {message}: {line}")

    def define(self, reg, kind):
        require(reg not in self.kinds, f"{self.name}: duplicate register %{reg}")
        self.kinds[reg] = kind
        return reg

    def use(self, text, kind, line):
        if text.startswith("%"):
            self.uses.append((text[1:], kind, line))
            return text[1:]
        self.check(kind != "ptr", "literal pointer", line)
        if text in ("true", "false"):
            self.check(kind == "i1", f"expected {kind} at {text}", line)
        else:
            limit = 1 << int(kind[1:])
            self.check(-(limit // 2) <= int(text) < limit, "constant out of range", line)
        return None

    def check_uses(self):
        for reg, kind, line in self.uses:
            found = self.kinds.get(reg, "no definition")
            self.check(found == kind, f"expected {kind} at %{reg}, found {found}", line)

    def stays_private(self, address, kind, line):
        """A pointer spill can only be read or written as a pointer."""
        if self.kinds.get(address) == private(kind):
            return True
        self.check(kind != "ptr", "pointer access requires a matching private slot", line)
        self.use("%" + address, "ptr", line)
        return False

    def phi(self, line):
        m = re.fullmatch(rf"{REG} = phi ({KIND}) ({EDGE}(?:, {EDGE})*)", line)
        self.check(m, "unsupported phi", line)
        values, labels = zip(*re.findall(EDGE, m[3]))
        return Op("phi", self.define(m[1], m[2]),
                  tuple(self.use(v, m[2], line) for v in values), labels)

    def instruction(self, line, in_entry):
        if m := re.fullmatch(
                rf"{REG} = alloca (?:({STORED})|\[([0-9]+) x i8\]), align ([0-9]+)", line):
            reg, kind, count, align = m.groups()
            kind, size = kind or "i8", int(count or 1)
            self.check(size > 0, "empty local", line)
            self.check(align == ALIGN[kind], "unsupported alignment", line)
            self.check(in_entry, "alloca outside the entry block", line)
            if kind != "ptr":
                return Op("local", self.define(reg, "ptr"), detail=(size * int(align), int(align)))
            return Op("slot", self.define(reg, private(kind)))

        if m := re.fullmatch(rf"{REG} = load ({STORED}), ptr {REG}, align ([0-9]+)", line):
            reg, kind, address, align = m.groups()
            self.check(align == ALIGN[kind], "unsupported alignment", line)
            self.define(reg, kind)
            if self.stays_private(address, kind, line):
                return Op("load", reg, detail=address)
            return Op("read", reg, (address,), int(align))

        if m := re.fullmatch(rf"store ({STORED}) {VALUE}, ptr {REG}, align ([0-9]+)", line):
            kind, text, address, align = m.groups()
            self.check(align == ALIGN[kind], "unsupported alignment", line)
            value = self.use(text, kind, line)
            if self.stays_private(address, kind, line):
                return Op("store", None, (value,), address)
            return Op("write", None, (address, value), int(align))

        if m := re.fullmatch(
                rf"{REG} = getelementptr inbounds (?:i8|\[([0-9]+) x i8\]), ptr (%[0-9]+), i64 {VALUE}",
                line):
            reg, scale, base, index = m.groups()
            self.check(index.isdigit(), "offset is not a nonnegative constant", line)
            offset = int(index) * int(scale or 1)
            self.check(offset < 1 << 63, "offset out of range", line)
            return Op("offset", self.define(reg, "ptr"), (self.use(base, "ptr", line),), offset)

        if m := re.fullmatch(rf"(?:{REG} = )?call {SIGNATURE} {NAME}\((.*)\)", line):
            reg, signature, result, name, args = m.groups()
            name = unquote(name)
            self.check(not name.startswith("llvm."), "unsupported intrinsic", line)
            self.check((reg is None) == (result == "void"), "call result does not match its type", line)
            formals, operands = [], []
            for arg in split(args):
                m = re.fullmatch(rf"({FORMAL}) {VALUE}", arg)
                self.check(m, f"unsupported argument {arg}", line)
                formals.append(m[1])
                operands.append(self.use(m[2], m[1].split()[0], line))
            if reg is not None:
                self.define(reg, result)
            return Op("call", reg, tuple(operands), Call(name, signature, tuple(formals)))

        if m := re.fullmatch(
                rf"{REG} = (?:(?:add|sub|mul|shl)(?: nuw)?(?: nsw)?|and|or|xor|lshr|ashr) "
                rf"({INT}) {VALUE}, {VALUE}", line):
            reg, kind, x, y = m.groups()
            operands = self.use(x, kind, line), self.use(y, kind, line)
            return Op("scalar", self.define(reg, kind), operands)

        if m := re.fullmatch(
                rf"{REG} = icmp (?:eq|ne|[us][gl][te]) ({INT}) {VALUE}, {VALUE}", line):
            reg, kind, x, y = m.groups()
            operands = self.use(x, kind, line), self.use(y, kind, line)
            return Op("scalar", self.define(reg, "i1"), operands)

        if m := re.fullmatch(rf"{REG} = (zext|sext|trunc) ({INT}) {VALUE} to ({INT})", line):
            reg, cast, old, x, new = m.groups()
            narrow, wide = (new, old) if cast == "trunc" else (old, new)
            self.check(int(narrow[1:]) < int(wide[1:]), "bad cast width", line)
            return Op("scalar", self.define(reg, new), (self.use(x, old, line),))

        what = "indirect or unsupported call" if "call " in line else "unsupported instruction"
        raise Unsupported(f"{self.name}: {what}: {line}")

    def terminator(self, line):
        """Decode a block exit. Its detail lists the successor labels."""
        if m := re.fullmatch(rf"br label {REG}", line):
            return Op("branch", detail=(m[1],))
        if m := re.fullmatch(rf"br i1 {VALUE}, label {REG}, label {REG}", line):
            self.check(m[2] != m[3], "conditional branch with a single target", line)
            return Op("branch", None, (self.use(m[1], "i1", line),), (m[2], m[3]))
        if self.result == "void":
            if line == "ret void":
                return Op("return")
        elif m := re.fullmatch(rf"ret {self.result} {VALUE}", line):
            return Op("return", None, (self.use(m[1], self.result, line),))
        raise Unsupported(f"{self.name}: unsupported terminator: {line}")


def decode(name, header, body):
    m = re.fullmatch(rf"private {SIGNATURE} {NAME}\((.*)\) unnamed_addr #[0-9]+ \{{", header)
    require(m and unquote(m[3]) == name, f"{name}: unsupported definition: {header}")
    signature, result, _, params = m.groups()
    decoder, formals = Decoder(name, result), []
    for index, param in enumerate(split(params)):
        m = re.fullmatch(rf"({FORMAL}) %{index}", param)
        require(m, f"{name}: unsupported parameter: {param}")
        formals.append(m[1])
        decoder.define(str(index), m[1].split()[0])

    source, label = {}, None
    for line in filter(None, map(str.strip, body.splitlines())):
        if m := re.fullmatch(r"([0-9]+):", line):
            label = m[1]
            require(label not in source, f"{name}: duplicate label {label}")
            source[label] = []
        else:
            require(label is not None, f"{name}: missing entry label")
            source[label].append(line)
    require(source, f"{name}: empty body")

    entry, blocks = next(iter(source)), {}
    for label, lines in source.items():
        require(lines, f"{name}: empty block {label}")
        *front, last = lines
        phis = list(takewhile(lambda line: " = phi " in line, front))
        blocks[label] = Block(
            [decoder.phi(line) for line in phis],
            [decoder.instruction(line, label == entry) for line in front[len(phis):]],
            decoder.terminator(last))
    decoder.check_uses()

    predecessors = {label: [] for label in blocks}
    for label, block in blocks.items():
        for target in block.exit.detail:
            require(target in blocks, f"{name}: unresolved successor {target}")
            predecessors[target].append(label)
    for label, block in blocks.items():
        for phi in block.phis:
            require(sorted(phi.detail) == sorted(predecessors[label]),
                    f"{name}: phi %{phi.result} does not cover the predecessors of block {label}")
    acyclic({label: block.exit.detail for label, block in blocks.items()},
            f"{name}: unsupported loop")
    return Function(name, signature, result, tuple(formals), blocks)


def definitions(ir):
    """Index bodies by symbol. Headers are validated only when reached."""
    found = {}
    for header, body in re.findall(r"^define ([^\n]*)\n(.*?)^\}$", ir, re.M | re.S):
        if m := re.search(NAME + r"\(", header):
            name = unquote(m[1])
            require(name not in found, f"{name}: duplicate definition")
            found[name] = header, body
    return found


def link(ir, symbol):
    """Decode an export or a definition together with everything it can call."""
    require('target triple = "aarch64-apple-macosx15.0.0-unknown"' in ir, "unexpected target")
    sources = definitions(ir)
    aliases = {unquote(name): (kind, unquote(target)) for name, kind, target in
               re.findall(rf"^{NAME} = alias (.+), ptr {NAME}$", ir, re.M)}
    exported, root = aliases.get(symbol, (None, symbol))
    require(root in sources, f"{symbol}: no matching export or definition")

    program, waiting = {}, [root]
    while waiting:
        name = waiting.pop()
        if name in program:
            continue
        program[name] = decode(name, *sources[name])
        for call in program[name].calls():
            require(call.name in sources, f"{name}: no definition for callee {call.name}")
            waiting.append(call.name)
    for name, function in program.items():
        for call in function.calls():
            callee = program[call.name]
            require((call.signature, call.formals) == (callee.signature, callee.formals),
                    f"{name}: call does not match the signature of {call.name}")
    acyclic({name: [call.name for call in function.calls()] for name, function in program.items()},
            f"{symbol}: unsupported recursive call")

    function = program[root]
    abi = ", ".join(formal.split()[0] for formal in function.formals)
    require(exported in (None, f"{function.result} ({abi})"), f"{symbol}: incompatible alias")
    return program, function


class Pointer(NamedTuple):
    """A handle, plus the local byte it addresses when it came from an alloca."""
    handle: int = 0
    local: int = 0
    offset: int = 0


@dataclass
class Frame:
    function: Function
    number: int
    result: Optional[str]  # The caller's register for the returned value.
    label: str
    position: int = 0
    registers: dict = field(default_factory=dict)  # Pointers, or None for scalars.
    slots: dict = field(default_factory=dict)


@dataclass
class Path:
    program: dict
    stack: list = field(default_factory=list)
    events: list = field(default_factory=list)
    written: set = field(default_factory=set)
    handles: int = 0
    frames: int = 0

    def copy(self):
        stack = [replace(frame, registers=dict(frame.registers), slots=dict(frame.slots))
                 for frame in self.stack]
        return replace(self, stack=stack, events=list(self.events), written=set(self.written))

    def emit(self, tag, **fields):
        frame = self.stack[-1]
        self.events.append(Event(tag, frame.function.name, frame.number, **fields))

    def fresh(self, source=Pointer(), offset=0):
        self.handles += 1
        return source._replace(handle=self.handles, offset=source.offset + offset)

    def value(self, reg):
        """Look up a pointer. Scalars and literals yield None."""
        frame = self.stack[-1]
        require(reg is None or reg in frame.registers,
                f"{frame.function.name}: %{reg} is undefined on a path through block {frame.label}")
        return frame.registers.get(reg)

    def enter(self, function, actuals, result=None):
        self.frames += 1
        frame = Frame(function, self.frames, result, next(iter(function.blocks)))
        self.stack.append(frame)
        self.emit("enter")
        for index, (formal, actual) in enumerate(zip(function.formals, actuals)):
            value = None
            if formal.startswith("ptr"):
                value = self.fresh(actual)
                alignment = re.search(r" align ([1248]) ", formal)
                self.emit("param", dst=value.handle, src=actual.handle, index=index,
                          readonly="readonly" in formal, width=int(alignment[1]) if alignment else 0)
            frame.registers[str(index)] = value

    def leave(self, value):
        caller = self.stack[-2] if len(self.stack) > 1 else None
        returned = self.fresh(value) if caller and value else None
        self.emit("leave", src=value.handle if value else 0,
                  dst=returned.handle if returned else 0,
                  index=caller.number if caller else 0)
        frame = self.stack.pop()
        if caller and frame.result is not None:
            caller.registers[frame.result] = returned

    def jump(self, label):
        """Enter a block, reading all of its phis before writing any of them."""
        frame = self.stack[-1]
        phis = frame.function.blocks[label].phis
        values = [self.value(phi.operands[phi.detail.index(frame.label)]) for phi in phis]
        frame.registers.update(zip((phi.result for phi in phis), values))
        frame.label, frame.position = label, 0

    def step(self):
        """Execute one instruction. A branch returns its successors for the caller to choose."""
        frame = self.stack[-1]
        block = frame.function.blocks[frame.label]
        if frame.position == len(block.body):
            values = [self.value(reg) for reg in block.exit.operands]
            if block.exit.tag == "return":
                self.leave(values[0] if values else None)
            return block.exit.detail

        op = block.body[frame.position]
        frame.position += 1
        values, result = [self.value(reg) for reg in op.operands], None
        if op.tag == "call":
            self.enter(self.program[op.detail.name], values, op.result)
            return ()
        if op.tag == "local":
            result = self.fresh()
            result = result._replace(local=result.handle)
            size, width = op.detail
            self.emit("local", dst=result.handle, index=size, width=width)
        elif op.tag == "offset":
            result = self.fresh(values[0], op.detail)
            self.emit("offset", dst=result.handle, src=values[0].handle, index=op.detail)
        elif op.tag == "read":
            require(not values[0].local or (*values[0][1:], op.detail) in self.written,
                    f"{frame.function.name}: %{op.result} reads an uninitialized local byte")
            self.emit("read", src=values[0].handle, width=op.detail)
        elif op.tag == "write":
            if values[0].local:
                self.written.add((*values[0][1:], op.detail))
            self.emit("write", src=values[0].handle, width=op.detail)
        elif op.tag == "load":
            require(op.detail in frame.slots,
                    f"{frame.function.name}: %{op.result} reads uninitialized slot %{op.detail}")
            result = frame.slots[op.detail]
        elif op.tag == "store":
            frame.slots[op.detail] = values[0]
        if op.result is not None:
            frame.registers[op.result] = result
        return ()


def paths(ir: str, symbol: str) -> list[list[Event]]:
    """Return the events of every syntactic path from an export or definition.

    Paths are in depth-first order, taking the true edge of a branch first.
    Raise Unsupported for any construct outside the profile or budget.
    """
    program, root = link(ir, symbol)
    start = Path(program)
    start.enter(root, [Pointer()] * len(root.formals))
    pending, complete, steps = [start], [], 0
    while pending:
        path = pending.pop()
        while path.stack:
            steps += 1
            require(steps <= MAX_STEPS, f"{symbol}: more than {MAX_STEPS} steps")
            successors = path.step()
            for label in reversed(successors[1:]):
                other = path.copy()
                other.jump(label)
                pending.append(other)
                # Every pending path completes, so the budget can fail early.
                require(len(complete) + len(pending) < MAX_PATHS,
                        f"{symbol}: more than {MAX_PATHS} paths")
            if successors:
                path.jump(successors[0])
        complete.append(path.events)
    return complete
