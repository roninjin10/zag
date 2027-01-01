"""Instantiate flat memory and data steps on the upstream 16-word test stack."""
from .capture import require
from .frame_regions import ABI, BYTE, CONST, CORE, REG, REGS, STACK, STEP_SPACE, Checker, Region, State
from .frame_syntax import Reader, tokenize

PATH = "src/core/" + CORE[1]
TITLE = '"verified_evm_mem: stepMemory (MSTORE/MLOAD/MSTORE8/MCOPY/RETURN/REVERT) and stepDataOps"'
CALLER = "test " + TITLE


def analyze(files, emit):
    tokens = tokenize(files[CORE[1]])
    starts = [i for i, (a, b) in enumerate(zip(tokens, tokens[1:])) if a[0] == "test" and b[0] == TITLE]
    require(len(starts) == 1, "missing or repeated direct step caller")
    start, = starts
    r = Reader(tokens[start:], PATH)
    c = Checker(files, emit)
    c.fn = CALLER
    s = State({}, dict.fromkeys(REGS, "0"))

    def take(text):
        for t, _ in tokenize(text.encode()):
            r.take(t)

    def literal(bits):
        token = r.take()
        require(token[0].isdigit(), f"{PATH}:{r.line}: expected integer")
        value = int(token, 0)
        require(0 <= value < 2**bits, f"{PATH}:{r.line}: integer does not fit u{bits}")
        return str(value)

    def array(name, size, ty):
        s.env[name] = Region(name, size, ty)
        s.initialized[name] = size

    take("test " + TITLE + " { var regs: [reg_count]u64 = @splat(0);")
    array("regs", str(len(REGS)), REG)
    for name, bits, ty in (("stack", 256, STACK), ("mem", 8, BYTE)):
        take(f"var {name}: [")
        size = literal(64)
        take(f"]u{bits} = @splat(")
        literal(bits)
        take(");")
        array(name, size, ty)
    inputs = ("code", "calldata", "returndata")
    for name in inputs:
        take("const " + name + " = [_]u8{")
        size = 0
        while r.tok != "}":
            literal(8)
            size += 1
            if not r.eat(","):
                break
        take("};")
        array(name, str(size), CONST)

    def stack_access():
        line = r.line
        take("stack[")
        idx = literal(64)
        take("]")
        c.need(s, line, "local stack slot", f"{idx} < {s.env['stack'].length}")

    def register():
        take("regs[")
        key = r.take()
        require(key.startswith("reg_") and key[4:] in REGS, "unexpected register")
        take("]")
        return key[4:]

    def step():
        line, name = r.line, r.take()
        require(name in ("stepMemory", "stepDataOps"), "unknown direct step")
        take("(")
        actual = {"op":literal(8)}
        for key in ABI[name][0].split()[1:]:
            take(", &" + key)
            actual[key] = s.env[key]
        take(")")
        c.instantiate(s, line, name, actual)
        # Join every returned status. Numeric test expectations are never
        # facts. The body checks the two step bounds on every return path.
        old_sp, old_pc = s.regs["sp"], s.regs["pc"]
        for key in ("sp", "pc", "gas", "mem_len", "out_offset", "out_size"):
            s.regs[key] = c.fresh(s, 64)
        footprint = STEP_SPACE[name].replace("r1", "(" + old_sp + ")")
        s.facts += (f"{s.regs['pc']} <= {old_pc} + 1", f"{s.regs['sp']} <= {footprint}",
                    f"{s.regs['sp']} <= 1024", f"{s.regs['mem_len']} <= {s.regs['mem_cap']}")
        # All physical cells began initialized. The admitted step bodies
        # only write defined scalars and never resize these local arrays.

    while r.tok != "}":
        line = r.line
        if r.tok == "stack":
            stack_access()
            take("=")
            literal(256)
            take(";")
            continue
        if r.tok == "regs":
            key = register()
            take("=")
            if key in ("gas", "sp"):
                s.regs[key] = literal(64)
            else:
                names = {"mem_cap":"mem", **{x + "_len":x for x in inputs}}
                require(key in names, "unsupported caller register store")
                name = names[key]
                take(name + ".len")
                s.regs[key] = s.env[name].length
            take(";")
            continue
        take("try testing.")
        if r.eat("expectEqualSlices"):
            take("(u8, &returndata, mem[")
            lo = literal(64)
            take("..")
            hi = literal(64)
            take("]);")
            c.need(s, line, "test slice order", f"{lo} <= {hi}")
            c.need(s, line, "test slice extent", f"{hi} <= {s.initialized['mem']}")
            continue
        take("expectEqual(")
        if r.eat("Status"):
            take(".")
            require("Status." + r.name() in c.const, "unknown expected status")
            take(",")
            step()
        else:
            take("@as(")
            ty = r.take()
            require(ty in ("u64", "u256"), "unexpected assertion type")
            take(",")
            if r.tok == "calldata":
                take("calldata.len")
            else:
                literal(int(ty[1:]))
            take(")")
            if r.eat("<<"):
                take("(28 * 8)")
            take(",")
            if r.tok == "regs":
                register()
            elif r.tok == "stack":
                stack_access()
            else:
                at = r.line
                take("loadBeWord(&mem, regs[reg_mem_len],")
                offset = literal(64)
                take(",")
                width = literal(64)
                take(")")
                c.instantiate(s, at, "loadBeWord", dict(buf=s.env["mem"], buf_len=s.regs["mem_len"],
                                                       start=offset, n=width))
        r.eat(",")
        take(");")
    take("}")
    r.take_eof()
    return dict(methods=[CALLER], sources={CALLER:PATH}, declaration_lines={CALLER:tokens[start][1]},
                caller_contracts=c.contract_rows(), external_preconditions=[],
                limits=["This test checks direct calls and array accesses. All physical cells are initialized by "
                        "local literals and splats. It relies on the checked step summaries and standard test functions."])
