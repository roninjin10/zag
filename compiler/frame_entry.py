"""Instantiate the flat frame's entry predicates from its actual upstream Zig test.

This is a closed local-array caller. It is reported separately from production
functions. No bytecode result, test assertion or initialized payload is assumed.
"""
from .capture import require
from .frame_syntax import Reader, tokenize
from .frame_regions import ABI, BYTE, CONST, REG, STACK, REGS, CORE, Checker, Region, State

TITLE = '"verified_evm executes arithmetic, memory, and RETURN"'
CALLER = "test " + TITLE
PATH = "src/core/" + CORE[0]


def analyze(files, emit):
    ts = tokenize(files[CORE[0]])
    starts = [i for i in range(len(ts)-1) if ts[i][0] == "test" and ts[i+1][0] == TITLE]
    require(len(starts) == 1, "expected one flat frame array caller")
    pos, = starts
    r = Reader(ts[pos:], PATH)
    engine = Checker(files, emit)
    engine.fn = CALLER

    def take(text):
        for word, _ in tokenize(text.encode()):
            r.take(word)

    def literal(bits):
        token = r.take()
        require(token[0].isdigit(), f"{PATH}:{r.line}: expected unsigned literal")
        value = int(token, 0)
        require(0 <= value < 1 << bits, "array element outside declared width")
        return str(value)

    def length():
        if r.tok == "prog":
            take("prog.len")
            return str(program_size)
        return literal(64)

    def entry(state, callee, line, *args):
        formals, types = ABI[callee]
        for arg, expected in zip(args, types, strict=True):
            if expected.startswith("["):
                require(isinstance(arg, Region) and (arg.ty == expected or (expected == CONST and arg.ty == BYTE)),
                        f"{PATH}:{line}: caller region type mismatch")
        engine.instantiate(state, line, callee, dict(zip(formals.split(), args, strict=True)))

    take("test " + TITLE + " { const prog = [_]u8{")
    program_size = 0
    while r.tok != "}":
        literal(8)
        program_size += 1
        if not r.eat(","):
            break
    take("}; var regs = [_]u64{")
    initial = []
    while r.tok != "}":
        initial.append(length())
        if not r.eat(","):
            break
    require(len(initial) == len(REGS), "expected one initializer for each register")
    take("}; var stack: [")
    stack_size = length()
    take("]u256 = undefined; var mem: [")
    memory_size = length()
    take("]u8 = undefined; var jd: [")
    bitmap_size = length()
    take("]u8 = undefined; var empty: [1]u8 = .{")
    literal(8)
    take("};")

    # Distinct local array declarations witness lifetime, alignment and
    # separation by Zig's storage rules. The two views of 'empty' must both
    # have zero extent. Even a byte of undefined storage has no read credit.
    prog = Region("prog", str(program_size), CONST)
    regs = Region("regs", str(len(REGS)), REG)
    stack = Region("stack", stack_size, STACK)
    mem = Region("mem", memory_size, BYTE)
    jd = Region("jd", bitmap_size, BYTE)
    empty = Region("empty", "1", BYTE)
    state = State({}, dict(zip(REGS, initial, strict=True)), initialized={
        "regs": regs.length, "prog": prog.length, "jd": "0", "stack": "0", "mem": "0", "empty": "1",
    })
    line = r.line
    take("markJumpDests(&prog, prog.len, &jd);")
    entry(state, "markJumpDests", line, prog, prog.length, jd)
    # The markJumpDests body has a separate full initialization obligation
    # and a checked ZeroFill trace, over exactly this code length.
    state.initialized["jd"] = prog.length
    take("const status =")
    line = r.line
    take("evmRun(&regs, &stack, &mem, &prog, &jd, &empty, &empty);")
    entry(state, "evmRun", line, regs, stack, mem, prog, jd, empty, empty)
    for key, size in (("calldata_len", "0"), ("returndata_len", "0"), ("code_len", prog.length)):
        kind = "caller " + key
        engine.need(state, line, kind, f"{state.regs[key]} == {size}")
        engine.contracts[CALLER, line, "evmRun"].add(kind)
    take("try std.testing.expectEqual(Status.ret, status);")
    for key in ("out_offset", "out_size"):
        take("try std.testing.expectEqual(@as(u64,")
        literal(64)
        take("), regs[reg_" + key + "]);")
    take("try std.testing.expectEqual(@as(u256,")
    literal(256)
    take("),")
    line = r.line
    take("loadBeWord(&mem, regs[reg_mem_len],")
    start = literal(64)
    take(",")
    n = literal(64)
    take(")); }")
    r.take_eof()
    # The fresh length follows from evmRun's checked return invariant.
    # An expected value in a test assertion never supplies an assumption.
    state.facts = (f"used <= {state.regs['mem_cap']}",)
    state.initialized["mem"] = "used"
    entry(state, "loadBeWord", line, mem, "used", start, n)
    return {
        "methods": [CALLER], "sources": {CALLER: PATH}, "declaration_lines": {CALLER: ts[pos][1]},
        "caller_contracts": engine.contract_rows(),
        "external_preconditions": [],
        "limits": [
            "One upstream test, separate from production. This discharges its three local buffer calls only.",
            "Relies on ordinary Zig local storage and the checked flat-frame summaries. No bytecode result proof.",
        ],
    }
