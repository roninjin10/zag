"""Small closed decoder for the unoptimized IR dialect emitted by Zig 0.17.1."""

import re
import struct


class Unsupported(ValueError):
    pass


def require(test, message):
    if not test:
        raise Unsupported(message)


def ty(name):
    return {"void": ".void", "ptr": "(.ptr false)", "readonly": "(.ptr true)",
            "i8": "(.int 8)", "i32": "(.int 32)", "i64": "(.int 64)"}[name]


INT = r"i(?:8|32|64)"
TYPE = rf"(?:ptr|{INT})"
ARG = r"(?:%[0-9]+|-?[0-9]+)"
REG = r"%([0-9]+)"


def forwarded(ir, name, result, params, body, trace):
    """Erase only an identity forwarding call in the admitted model.

    Both the call-site signature and the private definition must have the same
    ordered formal operands as the export. No other instruction, indirect call,
    cleanup, pointer cast or alternate exit can be hidden by this reduction.
    """
    seen = set()
    while True:
        lines = [line.strip() for line in body.splitlines() if line.strip()]
        if len(lines) != 3 or "call " not in lines[1]:
            return body
        prefix = "" if result == "void" else r"%(\d+) = "
        m = re.fullmatch(prefix + rf"call fastcc {result} @([A-Za-z0-9_.$-]+)\({re.escape(params)}\)", lines[1])
        require(m and re.fullmatch(r"\d+:", lines[0]),
                f"{name}: only direct forwarding calls with unchanged argument order and types are supported")
        callee = m.groups()[-1]
        expected = "ret void" if result == "void" else f"ret {result} %{m[1]}"
        require(lines[2] == expected and callee not in seen,
                f"{name}: expected a non-recursive call with unchanged return")
        seen.add(callee)
        matches = re.findall(
            rf"^define private fastcc {result} @{re.escape(callee)}\({re.escape(params)}\) unnamed_addr #\d+ \{{\n"
            r"([\s\S]*?)^\}$", ir, re.M)
        require(len(matches) == 1, f"{name}: no unique matching body for {callee}")
        body = matches[0]
        if trace is not None:
            trace.setdefault(name, []).append(callee)


def reflect(ir, name, trace=None):
    """Resolve the *export*, keeping all blocks, including unreachable ones."""
    require('target triple = "aarch64-apple-macosx15.0.0-unknown"' in ir,
            "unexpected target")
    symbol = re.escape(name)
    aliases = re.findall(rf"^@{symbol} = alias (.+), ptr @unit\.{symbol}$", ir, re.M)
    require(len(aliases) == 1, f"{name}: expected one ordinary Zig export")
    defs = re.findall(
        rf"^define private (void|{INT}) @unit\.{symbol}\(([^\n]*)\) unnamed_addr #\d+ \{{\n"
        r"([\s\S]*?)^\}$", ir, re.M)
    require(len(defs) == 1, f"{name}: unsupported definition or ABI")
    result, params, body = defs[0]
    body = forwarded(ir, name, result, params, body, trace)
    types, slots, blocks, targets = {}, {}, {}, set()
    signature = []

    def define(reg, kind):
        require(reg not in types, f"duplicate register %{reg}")
        types[reg] = kind
        return reg

    for i, arg in enumerate(params.split(", ") if params else []):
        m = re.fullmatch(rf"({INT}|ptr (?:readonly )?nonnull) %{i}", arg)
        require(m, f"{name}: unsupported parameter {arg}")
        kind = m[1].split()[0]
        signature.append("readonly" if "readonly" in arg else kind)
        define(str(i), kind)
    abi = ", ".join("ptr" if s == "readonly" else s for s in signature)
    require(aliases[0] == f"{result} ({abi})", f"{name}: incompatible alias")

    def value(v, kind):
        if v.startswith("%"):
            require(types.get(v[1:]) == kind, f"{name}: expected {kind} at {v}")
            return f"(.reg {v[1:]})"
        require(kind.startswith("i"), f"{name}: literal pointer")
        limit = 1 << int(kind[1:])
        require(-(limit // 2) <= int(v) < limit, "constant out of range")
        return f"(.lit {int(v) % limit})"

    def memory(addr, kind, align):
        require(align == {"ptr": "8", "i64": "8", "i32": "4", "i8": "1"}[kind],
                f"{name}: unsupported alignment")
        if addr in slots:
            require(slots[addr] == kind, f"{name}: stack reinterpretation")
            return f"(.reg {addr})"
        require(kind == "i8", f"{name}: only byte traffic may leave the frame")
        return value("%" + addr, "ptr")

    def decode(line):
        if m := re.fullmatch(rf"{REG} = alloca ({TYPE}), align (\d+)", line):
            d, k, a = m.groups()
            require(label == next(iter(blocks)), "non-entry alloca")
            define(d, "slot")
            slots[d] = k
            memory(d, k, a)
            return f".alloc {d} {ty(k)}"
        if m := re.fullmatch(rf"{REG} = load ({TYPE}), ptr {REG}, align (\d+)", line):
            d, k, p, a = m.groups()
            src = memory(p, k, a)
            return f".load {define(d, k)} {ty(k)} {src}"
        if m := re.fullmatch(rf"store ({TYPE}) ({ARG}), ptr {REG}, align (\d+)", line):
            k, v, p, a = m.groups()
            return f".store {ty(k)} {value(v,k)} {memory(p,k,a)}"
        if m := re.fullmatch(
                rf"{REG} = getelementptr inbounds \[1 x i8\], ptr (%\d+), i64 ({ARG})", line):
            d, p, i = m.groups()
            args = value(p, "ptr") + " " + value(i, "i64")
            return f".offset {define(d, 'ptr')} {args}"
        if m := re.fullmatch(rf"{REG} = zext i(6|8|32) ({ARG}) to i64", line):
            d, bits, arg = m.groups()
            operand = value(arg, "i" + bits)
            return f".extend {define(d, 'i64')} {bits} {operand}"
        if m := re.fullmatch(
                rf"{REG} = (add|sub|mul|lshr|icmp (?:ult|ule|eq|ne))( nuw)? ({INT}) ({ARG}), ({ARG})", line):
            d, op, nuw, k, x, y = m.groups()
            cmp = op.startswith("icmp ")
            require(not ((cmp or op == "lshr") and nuw), "bad operation flags")
            args = value(x, k) + " " + value(y, k)
            define(d, "i1" if cmp else k)
            return f".binary {d} .{op.split()[-1]} {k[1:]} {str(bool(nuw)).lower()} {args}"
        raise Unsupported(f"{name}: unsupported instruction: {line}")

    def exit_op(line):
        if m := re.fullmatch(rf"br label {REG}", line):
            targets.add(m[1])
            return f".jump {m[1]}"
        if m := re.fullmatch(rf"br i1 (%\d+), label {REG}, label {REG}", line):
            targets.update([m[2], m[3]])
            return f".branch {value(m[1], 'i1')} {m[2]} {m[3]}"
        if line == "ret void" and result == "void":
            return ".ret none"
        if m := re.fullmatch(rf"ret {result} ({ARG})", line):
            return f".ret (some {value(m[1], result)})"
        raise Unsupported(f"{name}: unsupported terminator: {line}")

    label = None
    for line in map(str.strip, body.splitlines()):
        if not line:
            continue
        if re.fullmatch(r"\d+:", line):
            label = line[:-1]
            require(label not in blocks, f"{name}: duplicate label")
            blocks[label] = []
        else:
            require(label is not None, f"{name}: missing label")
            blocks[label].append(line)
    require(blocks, f"{name}: empty body")
    out = []
    for label, lines in blocks.items():
        require(lines, f"{name}: empty block")
        instructions = ",\n    ".join(map(decode, lines[:-1]))
        out.append(f"⟨{label}, [\n    {instructions}], {exit_op(lines[-1])}⟩")
    require(targets <= blocks.keys(), f"{name}: unresolved successor")
    return ("⟨[" + ", ".join(map(ty, signature)) + "], " + ty(result) + ", [\n  " +
            ",\n  ".join(out) + "]⟩")


def text_words(obj, name):
    """Read a little-endian arm64 Mach-O object, never disassembly text."""
    magic, cpu, _, kind, commands, _, _, _ = struct.unpack_from("<8I", obj)
    require((magic, cpu, kind) == (0xfeedfacf, 0x100000c, 1), "expected Mach-O arm64 object")
    pos, count, section, table = 32, 0, None, None
    for _ in range(commands):
        cmd, size = struct.unpack_from("<II", obj, pos)
        if cmd == 0x19:  # LC_SEGMENT_64
            nsects, = struct.unpack_from("<I", obj, pos + 64)
            for i in range(nsects):
                count += 1
                sec, seg, addr, length, offset, _, reloc, nr = struct.unpack_from(
                    "<16s16sQQIIII", obj, pos + 72 + 80*i)
                if (seg.rstrip(b"\0"), sec.rstrip(b"\0")) == (b"__TEXT", b"__text"):
                    require(section is None, "ambiguous text")
                    section = count, addr, length, offset, reloc, nr
        if cmd == 2:  # LC_SYMTAB
            table = struct.unpack_from("<IIII", obj, pos + 8)
        pos += size
    require(section and table, "missing text or symbol table")
    idx, addr, length, offset, reloc, nr = section
    symoff, nsym, stroff, strlen = table
    starts, matches = [], []
    for i in range(nsym):
        key, flags, sect, _, pc = struct.unpack_from("<IBBHQ", obj, symoff + 16*i)
        if sect == idx and flags & 0xee == 0x0e:
            starts.append(pc - addr)
            symbol = obj[stroff+key:stroff+strlen].split(b"\0", 1)[0]
            if symbol == ("_" + name).encode() and flags & 1:
                matches.append(pc - addr)
    require(len(matches) == 1, f"{name}: no unique external text symbol")
    start = matches[0]
    end = min([p for p in starts if p > start] + [length])
    require(0 <= start < end <= length and start % 4 == end % 4 == 0, "bad text range")
    for i in range(nr):
        at, = struct.unpack_from("<I", obj, reloc + 8*i)
        require(not start <= at < end, f"{name}: relocation in text")
    return list(struct.unpack_from(f"<{(end-start)//4}I", obj, offset + start))
