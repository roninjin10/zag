"""Closed local-array callers of the flat register and byte helpers.

Parse each selected Zig test in full. Assertions consume values but supply
no path facts, including when the asserted value is the status of a call.
"""
from collections import Counter

from .capture import require
from .frame_regions import ABI, BYTE, CONST, CORE, REG, REGS, WIDTH, Checker, Region, State
from .frame_syntax import Reader, module, tokenize

PATH = "src/core/" + CORE[1]
GROW = 'test "verified_evm_mem: haltError, chargeGas, and chargeGasAndGrowMem bounds & zero-fill"'
BYTES = 'test "verified_evm_mem: loadBeWord, storeBeWord, copyFromBufZeroPadded, and memmoveBytes overlap"'


class Arrays(Reader):
    def __init__(self, body, engine):
        super().__init__(body, PATH)
        self.engine = engine
        self.s = State({}, {})
        self.value = None

    def match(self, text):
        for word, _ in tokenize(text.encode()):
            self.take(word)

    def literal(self, ty):
        token = self.take()
        require(token[0].isdigit(), f"{PATH}:{self.line}: expected unsigned literal")
        n = int(token, 0)
        require(0 <= n < 1 << WIDTH[ty], f"literal outside {ty}")
        return str(n)

    def splat(self, name, ty):
        self.match(f"var {name}: [")
        size = self.engine.const["reg_count"] if self.eat("reg_count") else self.literal("usize")
        self.match(f"]{ty} = @splat(")
        initial = self.literal(ty)
        self.match(");")
        self.s.env[name] = Region(name, size, REG if ty == "u64" else BYTE)
        self.s.initialized[name] = size
        if name == "regs":
            self.s.regs = dict.fromkeys(REGS, initial)

    def bytes(self):
        self.match("[_]u8{")
        size = 0
        while self.tok != "}":
            self.literal("u8")
            size += 1
            if not self.eat(","):
                break
        self.take("}")
        return str(size)

    def status(self):
        self.match("Status.")
        key = "Status." + self.name()
        require(key in self.engine.const, f"unknown {key}")
        return self.engine.const[key]

    def argument(self, ty):
        if ty.startswith("["):
            self.take("&")
            region = self.s.env.get(self.name())
            require(isinstance(region, Region) and
                    (region.ty == ty or (region.ty == BYTE and ty == CONST)),
                    f"{PATH}:{self.line}: caller region type mismatch for {ty}")
            return region
        if ty == "u8" and self.tok == "Status":
            return self.status()
        if ty == "u256" and self.tok == "std":
            self.match("std.math.maxInt(u256)")
            return str(2**256 - 1)
        if ty == "u256" and self.eat("val"):
            require(self.value is not None, "undeclared val")
            return self.value
        if ty == "u64" and self.tok in self.s.env:
            length = self.s.env[self.take()].length
            self.match(".len")
            return length
        return self.literal(ty)

    def call(self, name):
        line = self.line
        self.take(name)
        self.take("(")
        args = {}
        for key, ty in self.engine.fs[name].params:
            if args:
                self.take(",")
            args[key] = self.argument(ty)
        self.take(")")
        if name == "copyFromBufZeroPadded":
            require(args["src"] != args["dst"], "padded copy requires disjoint arrays")
        self.engine.instantiate(self.s, line, name, args)
        # The helpers' checked write sets preserve every initialized local
        # array and mem_cap. Gas and the grown length need fresh values even
        # if testing.expectEqual compares them to their old values.
        if "regs" in args:
            self.s.regs["gas"] = self.engine.fresh(self.s, 64)
        if name == "chargeGasAndGrowMem":
            length = self.s.regs["mem_len"] = self.engine.fresh(self.s, 64)
            self.s.facts += (f"{length} <= {self.s.regs['mem_cap']}",)

    def register(self, key, write=False):
        line = self.line
        self.match(f"regs[reg_{key}]")
        idx = self.engine.const["reg_" + key]
        if write:
            self.engine.need(self.s, line, "write regs", f"{idx} < {self.s.env['regs'].length}")
            self.take("=")
            self.s.regs[key] = self.argument("u64")
        else:
            self.engine.access(self.s, line, "regs", idx)

    def set_reg(self, key):
        self.register(key, write=True)
        self.take(";")

    def expect_reg(self, key):
        self.match("try testing.expectEqual(@as(u64,")
        self.literal("u64")
        while self.eat("-"):
            self.literal("u64")
        self.match("),")
        self.register(key)
        self.match(");")

    def expect_status(self, name):
        self.match("try testing.expectEqual(")
        self.status()
        self.take(",")
        self.call(name)
        self.match(");")

    def read_slice(self, name, whole=False):
        line = self.line
        region = self.s.env[name]
        if whole:
            self.match("&" + name)
            lo, hi = "0", region.length
        else:
            self.match(name + "[")
            lo = self.literal("usize")
            self.match("..")
            hi = self.literal("usize")
            self.take("]")
        self.engine.need(self.s, line, "slice order " + name, f"{lo} <= {hi}")
        self.engine.need(self.s, line, "slice capacity " + name, f"{hi} <= {region.length}")
        self.engine.need(self.s, line, "initialized slice " + name, f"{hi} <= {self.s.initialized[name]}")

    def growth(self):
        self.splat("regs", "u64")
        self.set_reg("gas")
        self.set_reg("mem_cap")
        self.splat("mem", "u8")
        for negation in ("", "!"):
            self.match("try testing.expect(" + negation)
            self.call("chargeGas")
            self.match(");")
            self.expect_reg("gas")
        self.set_reg("gas")
        self.expect_status("haltError")
        self.expect_reg("gas")
        self.set_reg("gas")
        for _ in range(2):
            self.expect_status("chargeGasAndGrowMem")
            self.expect_reg("mem_len")
            self.expect_reg("gas")
        self.match("for (")
        self.read_slice("mem")
        self.match(") |b| try testing.expectEqual(@as(u8,")
        self.literal("u8")
        self.match("), b); try testing.expectEqual(@as(u8,")
        self.literal("u8")
        self.match("),")
        line = self.line
        self.match("mem[")
        self.engine.access(self.s, line, "mem", self.literal("usize"))
        self.match("]); const gas_before =")
        self.register("gas")
        self.take(";")
        self.expect_status("chargeGasAndGrowMem")
        self.match("try testing.expectEqual(gas_before,")
        self.register("gas")
        self.match(");")
        self.expect_reg("mem_len")
        self.set_reg("gas")
        self.expect_status("chargeGasAndGrowMem")
        self.expect_reg("gas")
        self.expect_reg("mem_len")

    def copies(self):
        self.splat("mem", "u8")
        self.match("const val: u256 =")
        self.value = self.literal("u256")
        self.take(";")
        self.call("storeBeWord")
        self.take(";")
        for _ in range(3):
            self.match("try testing.expectEqual(")
            if not self.eat("val"):
                self.match("@as(u256,")
                self.literal("u256")
                self.take(")")
            self.take(",")
            self.call("loadBeWord")
            self.match(");")
        for name, declaration, ty, target in (
            ("src", "const", CONST, "copyFromBufZeroPadded"), ("buf", "var", BYTE, "memmoveBytes")
        ):
            self.match(f"{declaration} {name} =")
            size = self.bytes()
            self.take(";")
            self.s.env[name] = Region(name, size, ty)
            self.s.initialized[name] = size
            if name == "src":
                self.splat("dst", "u8")
            for _ in range(2):
                self.call(target)
                self.match("; try testing.expectEqualSlices(u8, &")
                self.bytes()
                self.take(",")
                self.read_slice("buf" if name == "buf" else "dst", whole=name == "buf")
                self.match(");")


def analyze(files, emit):
    engine = Checker(files, emit)
    raw = files[CORE[1]]
    _, scope = module(raw, CORE[1], True)
    require(scope.get("std") == '@import("std")' and scope.get("testing") == "std.testing",
            "unresolved standard testing library")
    source = Reader(tokenize(raw), PATH)
    methods = {GROW: Arrays.growth, BYTES: Arrays.copies}
    lines, observed = {}, Counter()
    while source.tok != "<end>":
        line = source.line
        if source.tok == "{":
            source.group()
        elif source.eat("test"):
            if source.tok == "{":
                source.group()
                continue
            caller = "test " + source.take()
            body = source.group()
            if caller not in methods:
                continue
            require(caller not in lines, "duplicate flat memory test")
            lines[caller] = line
            engine.fn = caller
            r = Arrays(body, engine)
            r.take("{")
            methods[caller](r)
            r.take("}")
            r.take_eof()
            observed.update((caller, at, word) for (word, at), (after, _) in zip(body, body[1:])
                            if word in ABI and after == "(")
        else:
            source.take()
    require(lines.keys() == methods.keys(), "missing flat memory tests")
    require(observed == Counter(engine.contracts.keys()), "missing or ambiguous local array call")
    return dict(methods=list(methods), sources=dict.fromkeys(methods, PATH), declaration_lines=lines,
                caller_contracts=engine.contract_rows(), external_preconditions=[],
                limits=["Two upstream tests using initialized local arrays and checked flat helper summaries. "
                        "Assumes Zig local storage and the standard testing library. No assertion is a premise."])
