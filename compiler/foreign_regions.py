"""Conditional byte spans at Guillotine's C ABI input boundary."""
from .capture import Unsupported, require
from .reservation_regions import tokens
from .stack_regions import MAX, NEGATE, Source

API = "src/evm_c_api.zig"


class Foreign(Source):
    def __init__(self, raw):
        self.path = API
        # Includes Zig character literals and escaped strings elsewhere in this file.
        try:
            self.ts = list(tokens(raw.decode()))
        except Unsupported as e:
            raise Unsupported(str(e).replace("reservation.zig", API)) from e
        self.pos = self.line = 0
        self.decls, self.lines, self.claims, self.contracts = {}, {}, [], []
        for i, t in self.balanced():
            if t in ("fn", "const") and i+1 < len(self.ts):
                self.decls.setdefault((t, self.ts[i+1][0]), []).append(i)

    def seek(self, kind, name, prefix=""):
        hits = self.decls.get((kind, name), [])
        require(len(hits) == 1, f"{API}: expected one top-level {kind} {name}")
        self.pos = hits[0]
        if prefix:
            require(self.pos > 0, f"{API}: missing {prefix}")
            self.pos -= 1
            self.take(prefix)
        self.take(kind + " " + name)

    def begin(self, name, signature, prefix="export"):
        self.seek("fn", name, prefix)
        self.lines[name] = self.line
        self.name = name
        self.take(signature + " {")

    def check(self, kind, facts, goal):
        self.claims.append((self.name, self.line, kind, facts, goal))

    def layout(self, name, fields):
        """Compute field spans from the accepted extern members under LP64."""
        self.seek("const", name, "pub")
        self.take("= extern struct {")
        widths = {"u8": 1, "bool": 1, "u32": 4, "u64": 8, "usize": 8,
                  "?[*]const u8": 8, "[20]u8": 20, "[32]u8": 32}
        spans, end = {}, 0
        for field, ty in fields:
            self.take(f"{field}: {ty},")
            width = widths[ty]
            align = 1 if ty.startswith("[") else width
            start = (end + align - 1) // align * align
            end = start + width
            spans[field] = (start, end)
        self.take("};")
        return spans, (end + 7) // 8 * 8

    def member(self, layout, name):
        fields, size = layout
        start, end = fields[name]
        path = ["params != 0", f"{size} <= params_bytes", f"params + params_bytes <= {MAX+1}"]
        self.check(name + " field extent", path, f"{end} <= params_bytes")
        byte = path + [f"i < {end - start}"]
        self.check(name + " field address", byte, f"params + {start} + i <= {MAX}")

    def helper(self):
        self.begin("inputSlice", "(ptr: ?[*]const u8, len: usize, comptime what: []const u8) ?[]const u8", "pub")
        self.guard, self.threshold = self.take("if (len $cmp $num) return &.{};")
        empty_line = self.line
        self.take("""const p = ptr orelse {
                     setError(what ++ " is NULL but its length is {d}", .{len}); return null; };""")
        null_line = self.line
        self.start, = self.take("return p[$num..len]; }")
        self.slice_checks("ptr", "len", empty_line, null_line, self.line)

    def slice_checks(self, ptr, length, empty_line, null_line, live_line):
        """Specialize the same three return paths at each direct call."""
        domain = [f"{length} <= {MAX}"]
        self.line = empty_line
        self.check("empty slice", domain + [f"{length} {self.guard} {self.threshold}"], f"{length} == 0")
        remaining = domain + [f"{length} {NEGATE[self.guard]} {self.threshold}"]
        self.line = null_line
        self.check("null rejection", remaining + [f"{ptr} == 0"], f"{length} > 0")
        self.line = live_line
        present = remaining + [f"{ptr} != 0"]
        self.check("nonempty slice", present, f"{length} > 0")
        # Only this arm needs host storage. Readability and provenance cannot
        # be inferred from the numerical value of a non-null pointer.
        live = present + [f"{length} <= readable", f"{ptr} + readable <= {MAX+1}"]
        self.check("ordered slice", live, f"{self.start} <= {length}")
        self.check("unchanged base", live, f"{ptr} + {self.start} == {ptr}")
        self.check("unchanged length", live, f"{length} - {self.start} == {length}")
        byte = live + [f"i < {length} - {self.start}"]
        self.check("readable byte", byte, f"{self.start} + i < readable")
        self.check("byte address", byte, f"{ptr} + {self.start} + i <= {MAX}")

    def call(self, ptr, length, label, local="input", failure="null", layout=None):
        self.take(f"const {local} =")
        self.take(f'inputSlice({ptr}, {length}, "{label}") orelse return {failure};')
        before = len(self.claims)
        if layout:
            self.member(layout, "input")
            self.member(layout, "input_len")
        self.slice_checks(ptr.replace(".", "_"), length.replace(".", "_"), self.line, self.line, self.line)
        self.contracts.append(dict(
            caller=self.name, callee="inputSlice", line=self.line, same_line=True,
            requirement=f"{ptr} and {length} are forwarded together. The helper accepts zero length "
                        f"as empty. A nonempty null input makes {self.name} return {failure}. "
                        f"A nonempty non-null input needs "
                        f"{length} live readable bytes from the host and yields exactly that span.",
            checks=[row[2] for row in self.claims[before:]]))

    def params(self, tx):
        name = "TxParamsFFI" if tx else "CallParams"
        prefix = ([("tx_type", "u8"), ("from", "[20]u8"), ("to", "[20]u8"), ("has_to", "bool"),
                   ("nonce", "u64"), ("has_nonce", "bool"), ("gas_limit", "u64"), ("value", "[32]u8"),
                   ("gas_price", "[32]u8"), ("max_fee_per_gas", "[32]u8"), ("has_max_fee", "bool"),
                   ("max_priority_fee_per_gas", "[32]u8")] if tx else
                  [("caller", "[20]u8"), ("to", "[20]u8"), ("value", "[32]u8")])
        suffix = ([("disable_balance_check", "bool")] if tx else
                  [("gas", "u64"), ("call_type", "u8"), ("salt", "[32]u8")])
        layout = self.layout(name, prefix + [("input", "?[*]const u8"), ("input_len", "usize")] + suffix)
        self.begin("runTx" if tx else "run",
                   f"(handle: ?*EvmHandle, params: ?*const {name}, mode: ExecMode) ?*EvmResult", "")
        self.take("""const box = acquireHandle(handle) orelse return null;
                     defer releaseHandle(box);
                     const p = params orelse { setError("params is NULL", .{}); return null; };""")
        if tx:
            self.take("""if (p.tx_type > 4) {
                         setError("Invalid transaction type: {d}", .{p.tx_type}); return null; }""")
            self.member(layout, "tx_type")
        self.call("p.input", "p.input_len", "params.input", layout=layout)
        if tx:
            self.take("""return switch (box.variant) {
                         .call_tracer => |instance| executeTxOnInstance(instance, p, input, mode, box.call_tracer, false, &box.ext),
                         .mainnet_with_tracer => |instance| executeTxOnInstance(instance, p, input, mode, null, true, &box.ext),
                         inline else => |instance, tag| if (comptime std.mem.startsWith(u8, @tagName(tag), "chain_"))
                             chains_api.run(box, p, null, mode == .simulate)
                         else executeTxOnInstance(instance, p, input, mode, null, false, &box.ext),
                         }; }""")
        else:
            self.take("""if (mode == .simulate and p.call_type != 0) {
                         setError("Simulate only supports CALL type", .{}); return null; }""")
            self.member(layout, "call_type")
            self.take("""chains_api.prepareCall(box, p);
                         if (box.chain_id) |chain| {
                             if (chain == .arbitrum_one or chain == .arbitrum_nova)
                                 return chains_api.callArbitrum(box, p, input, mode);
                         }
                         return switch (box.variant) {
                         .mainnet_with_tracer => |instance| execute(instance, p, input, mode, true, null, &box.ext),
                         .call_tracer => |instance| execute(instance, p, input, mode, false, box.call_tracer, &box.ext),
                         inline else => |instance| execute(instance, p, input, mode, false, null, &box.ext),
                         }; }""")

    def options(self):
        _, size = self.layout("ExecutionOptionsFFI", [
            ("struct_size", "u32"), ("enable_cold_tier0", "bool"), ("enable_jit", "bool"),
            ("enable_fusion", "bool"), ("jit_hot_threshold", "u32"), ("cold_tier0_osr_gas", "u64")])
        self.seek("const", "default_options")
        self.take(""": ExecutionOptionsFFI = .{
                     .struct_size = @sizeOf(ExecutionOptionsFFI),
                     .enable_cold_tier0 = default_config.enable_cold_tier0,
                     .enable_jit = default_config.enable_jit,
                     .enable_fusion = default_config.enable_fusion,
                     .jit_hot_threshold = default_config.tier_policy.call_threshold,
                     .cold_tier0_osr_gas = cold_tier0_osr_gas_default, };""")
        self.begin("guillotine_execution_options_default", "(options: ?*ExecutionOptionsFFI) void")
        self.take("const out = options orelse return;")
        self.take("out.* = default_options; }")
        path = ["options != 0", f"{size} <= writable", f"options + writable <= {MAX+1}", f"i < {size}"]
        self.check("options store extent", path, "i < writable")
        self.check("options store address", path, f"options + i <= {MAX}")


def analyze(raw: bytes, emit) -> dict:
    s = Foreign(raw)
    s.helper()
    s.begin("guillotine_set_code", """(handle: ?*EvmHandle, address: ?*const [20]u8,
                                       code: ?[*]const u8, code_len: usize) bool""")
    s.call("code", "code_len", "code", "slice", "false")
    s.take("return applyEdit(handle, address, .{ .code = slice }); }")
    s.params(False)
    s.params(True)
    s.begin("evm_bytecode_create", "(data: ?[*]const u8, data_len: usize) ?*BytecodeHandle")
    s.call("data", "data_len", "data", "slice")
    s.take("const inner = bytecode_c.createHandle(ffi_allocator, slice) catch |err| {")
    s.options()
    require(sum(t == "inputSlice" for t, _ in s.ts) == 1 + len(s.contracts),
            f"{API}: unmodeled inputSlice reference")
    for row in s.claims:
        emit(*row)
    return {
        "methods": list(s.lines),
        "sources": dict.fromkeys(s.lines, API),
        "declaration_lines": s.lines,
        "partial_methods": [edge["caller"] for edge in s.contracts],
        "caller_contracts": s.contracts,
        "external_preconditions": [
            "LP64 C layout with eight-byte pointers, usize and u64, natural scalar alignment and one-byte bool. "
            "Each record's storage must fit the 64-bit address space.",
            "Non-null params in run and runTx must be aligned, live, initialized CallParams (136 bytes) "
            "and TxParamsFFI (232 bytes), respectively.",
            "For nonzero length and non-null ptr, code, data or p.input, the host supplies a stable, "
            "initialized readable allocation covering the declared byte count through the last use. "
            "Its address interval must fit the 64-bit address space.",
            "Non-null options in guillotine_execution_options_default must denote an aligned, live, "
            "exclusively writable ExecutionOptionsFFI (24 bytes).",
            "External calls including setError and handle management respect their contracts and preserve "
            "the borrowed buffers and parameter records.",
        ],
        "limits": [
            "Local optional handling, field reads, slice construction and forwarding only. "
            "No host allocation, lifetime, callee execution, handle or bytecode registry proof.",
            "runTx forwards the original parameters to chains_api.run on chain variants. "
            "Use of input by that branch is outside this proof.",
        ],
    }
