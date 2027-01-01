"""Track the stateless EVMC code loan from entry to deferred database reset.

The syntax reader checks which slices, lengths and flags flow between the
calls. The arithmetic backend checks the consequences for each branch.
A cache entry must stay live until reset. This reader does not establish
that the VM, callbacks or other threads respect that requirement.
"""
from collections import Counter

from . import cache_regions, pad_regions
from .capture import require
from .tier0_regions import Tier
from .word_regions import U32, USIZE

API = "src/evmc_c_api.zig"
HOST = "src/evmc_host_db.zig"
ROOT = "src/root.zig"
REVISIONS = ("frontier homestead tangerine_whistle spurious_dragon byzantium constantinople "
             "petersburg istanbul berlin london paris shanghai cancun prague osaka").split()
CONTEXT = "host: ?*const EvmcHostInterface, ctx: ?*EvmcHostContext,"
ENTRY = CONTEXT + " rev: EvmcRevision, msg: *const EvmcMessage, code: ?[*]const u8, code_size: usize,"
INSTANCE = "inst: *GuillotineEvmcInstance,"
DIGEST = "supplied_hash: ?[32]u8,"
PRESENT = ["size <= available", f"ptr + available <= {USIZE}"]


def alias(r, declaration):
    r.seek(declaration.split("=")[0])
    r.take(declaration)


def scope(r, header):
    r.seek(header)
    r.take(header)
    start = r.pos
    r.group("{")
    r.source, r.pos = r.source[start+1:r.pos-1], 0


def bindings(api, host, database, root):
    for r in (api, host):
        alias(r, 'const evm = @import("evm");')
    alias(api, 'const code_digest = @import("evmc_code_digest.zig");')
    alias(api, 'pub const CodeDigestCache = code_digest.CodeDigestCache;')
    alias(api, 'const host_db = @import("evmc_host_db.zig");')
    alias(api, 'pub const EvmcHostDb = host_db.EvmcHostDb;')
    alias(root, 'pub const Database = @import("storage/database.zig").Database;')
    alias(database, 'const code_pad = @import("code_pad.zig");')
    scope(database, "pub const Database = struct")
    alias(database, "pub const code_pad_len: usize = code_pad.len;")
    scope(host, "pub const EvmcHostDb = struct")
    host.seek("inner:")
    host.take("inner: evm.Database,")
    for field in ("inner_dirty", "has_dirty"):
        host.seek(field + ":")
        host.take(field + ": bool = false,")


def forward(r, line, callee):
    # The optional pointer is forwarded unchanged. No storage is required
    # for an absent pointer until validateMessage decides whether to reject.
    start = len(r.claims)
    r.goal(line, "present code end", PRESENT, f"ptr + size <= {USIZE}")
    r.goal(line, "present last byte", PRESENT + ["index < size"], "index < available")
    r.contract(start, line, callee, "Forward the host's original optional pointer and count. "
               "For a present pointer, every requested byte fits the host's live extent.")


def dispatch(r):
    r.declaration("evmcExecute", "(vm_ptr: *EvmcVm," + ENTRY + ") callconv(.c) EvmcResult")
    r.take('const inst: *GuillotineEvmcInstance = @fieldParentPtr("vm", vm_ptr); return')
    line = r.take("executeWithOptionalHash(inst, host, ctx, rev, msg, code, code_size, null); }")
    forward(r, line, "executeWithOptionalHash")
    r.declaration("guillotine_evmc_execute_with_code_hash", "(vm_ptr: ?*EvmcVm," + CONTEXT + """
        rev: EvmcRevision, msg: ?*const EvmcMessage, code: ?[*]const u8, code_size: usize,
        code_hash: ?*const EvmcBytes32,) callconv(.c) EvmcResult""", "pub export fn")
    r.take("""const vm = vm_ptr orelse return failedResult(.rejected);
        const message = msg orelse return failedResult(.rejected);
        if (vm.execute != evmcExecute) return failedResult(.rejected);
        const inst: *GuillotineEvmcInstance = @fieldParentPtr("vm", vm);
        const supplied: ?[32]u8 = if (code_hash) |h| h.bytes else null; return""")
    line = r.take("executeWithOptionalHash(inst, host, ctx, rev, message, code, code_size, supplied); }")
    forward(r, line, "executeWithOptionalHash")
    r.declaration("executeWithOptionalHash", "(" + INSTANCE + ENTRY + DIGEST + ") EvmcResult")
    r.take("if (@atomicLoad(bool, &inst.enable_fusion, .monotonic)) { return")
    for mode in ("true", "false"):
        if mode == "false":
            r.take("} return")
        line = r.take(f"dispatchRevision({mode}, inst, host, ctx, rev, msg, code, code_size, supplied_hash);")
        forward(r, line, "dispatchRevision")
    r.take("}")
    r.declaration("dispatchRevision", "(comptime enable_fusion: bool," + INSTANCE + ENTRY + DIGEST + ") EvmcResult")
    r.take("return switch (rev) {")
    for fork in REVISIONS:
        target = "MERGE" if fork == "paris" else fork.upper()
        r.take(f".{fork} =>")
        line = r.take(f"executeForFork(.{target}, enable_fusion, inst, host, ctx, msg, code, code_size, supplied_hash),")
        forward(r, line, "executeForFork")
    r.take("_ => failedResult(.rejected), }; }")


def validation(r):
    r.declaration("validateMessage", "(msg: *const EvmcMessage, code_ptr: ?[*]const u8, code_size: usize) ?EvmcResult")
    r.take("""if (msg.gas < 0) return failedResult(.out_of_gas);
        if (msg.depth < 0) return failedResult(.rejected);
        if (msg.depth > 1024) return failedResult(.call_depth_exceeded);""")
    guards = {}
    for field, ptr, count in (("code", "code_ptr", "code_size"), ("input", "msg.input_data", "msg.input_size")):
        line, (limit,) = r.parse("if (" + ptr + " == null and " + count + " > NUMBER) return failedResult(.rejected);")
        guards[field] = [f"size <= {limit}"]
        r.goal(line, "accepted absent " + field, guards[field], "size == 0")
    r.take("""switch (msg.kind) { .call, .delegatecall, .callcode, .create, .create2 => {},
        else => return failedResult(.rejected), }
        const is_create = msg.kind == .create or msg.kind == .create2;
        if (is_create and (msg.flags & EVMC_STATIC) != 0) return failedResult(.static_mode_violation);
        return null; }""")
    return guards


def padded(r, line, facts, pad):
    # Spatial part of Database.set_code_borrowed_hashed's entry. A mere
    # sentinel would give just length + 1, insufficient for this obligation.
    r.goal(line, "borrow preserves logical length", facts, "length == size")
    r.goal(line, "borrowed storage covers PUSH32 and STOP", facts, "length + 32 < extent")
    r.goal(line, "borrowed storage end", facts, f"base + length + {pad} <= {USIZE}")
    r.goal(line, "borrowed code fits database", facts, f"length <= {U32}")
    byte = facts + ["offset < 33"]
    r.goal(line, "borrowed suffix initialized", byte, "length + offset < extent")
    r.goal(line, "borrowed suffix zero", byte, "fill == 0")


def store(r, facts, pad):
    # Keep both dirty assignments as data. A false assignment changes
    # the cleanup proof even if the address and length remain correct.
    flags = {}
    for borrowed in (True, False):
        target = "set_code_borrowed_hashed" if borrowed else "set_code_hashed"
        code = "[:0]" if borrowed else "[]"
        result = "void" if borrowed else "[]const u8"
        r.declaration(target, f"(self: *EvmcHostDb, hash: [32]u8, code: {code}const u8) Error!{result}", "pub fn")
        inner, outer = r.read("self.inner_dirty = FLAG; self.has_dirty = FLAG;")
        flags[borrowed] = [f"inner == {inner}", f"outer == {outer}"]
        method = target if borrowed else "set_code_hashed_slice"
        r.take("return")
        at = r.take(f"self.inner.{method}(hash, code); }}")
        first = len(r.claims)
        if borrowed:
            padded(r, at, facts, pad)
            requirement = "The cached slice reaches the inner database unchanged with room for all 33 bytes."
        else:
            r.goal(at, "owned copy request", [f"size <= {U32}"], pad_regions.request("size", pad))
            requirement = "For a u32-sized input the owned padded request fits usize."
        r.contract(first, at, "Database." + method, requirement)
    return flags


def reset(r, flags):
    r.declaration("reset", "(self: *EvmcHostDb, host: ?*const EvmcHostInterface, ctx: ?*EvmcHostContext) void",
                  "pub inline fn")
    r.take("""self.host = host; self.ctx = ctx; self.host_refund = 0; self.failure = null;
        if (self.host_storage_undo.items.len != 0) self.host_storage_undo.items.len = 0;
        if (self.host_transient_undo.items.len != 0) self.host_transient_undo.items.len = 0;
        if (self.has_dirty) { @branchHint(.cold);""")
    at = r.take("self.resetSlow();")
    first = len(r.claims)
    for borrowed, path in flags.items():
        r.goal(at, "inner dirty on " + ("loan" if borrowed else "copy"), path + ["outer == 1"], "inner == 1")
    r.contract(first, at, "resetSlow", "The two code setters both select an inner database teardown.")
    r.take("""} else {
        evm.invariant.assert(!self.hasDirtyMaps(), "EvmcHostDb.reset: state mutated without has_dirty"); } }""")
    r.declaration("resetSlow", "(self: *EvmcHostDb) void", "noinline fn")
    for field in ("dirty_storage", "dirty_transient", "loaded_accounts", "loaded_storage", "loaded_transient",
                  "snap_marks", "loaded_account_log", "loaded_storage_log", "loaded_transient_log",
                  "dirty_storage_log", "dirty_transient_log"):
        count = "items.len" if field.endswith("_log") or field == "snap_marks" else "count()"
        r.take(f"if (self.{field}.{count} != 0) self.{field}.clearRetainingCapacity();")
    r.take("if (self.inner_dirty) { const alloc = self.inner.allocator;")
    line = r.take("self.inner.deinit();")
    # Teardown is structural. The old database ends before replacement.
    r.take("""self.inner = evm.Database.init(alloc); self.inner_dirty = false; } else {
        evm.invariant.assert(!self.innerNeedsReset(), "EvmcHostDb.reset: inner mutated without inner_dirty"); }
        self.has_dirty = false; }""")
    for borrowed, path in flags.items():
        r.goal(line, "teardown on " + ("loan" if borrowed else "copy"), path, "outer + inner == 2")


def resolve(r, facts, pad):
    alias(r, """const DigestResolution = union(enum) {
        ok: struct { hash: [32]u8, padded: ?[:0]const u8 = null, }, mismatch, };""")
    r.declaration("resolveCodeHash", "(code_slice: []const u8," + DIGEST +
                  "verify_supplied: bool, digests: ?*CodeDigestCache,) DigestResolution")
    r.take("""if (supplied_hash) |hash| {
        if (!isSentinelHash(hash)) {
            if (verify_supplied) {
                const actual = fullDigest(code_slice);
                if (!std.mem.eql(u8, &actual, &hash)) return .mismatch;
            }
            return .{ .ok = .{ .hash = hash } };
        } }
        if (digests) |cache| { const resolved =""")
    at = r.take("cache.resolve(code_slice, fullDigest);")
    first = len(r.claims)
    r.goal(at, "cache input end", PRESENT, f"ptr + size <= {USIZE}")
    r.contract(first, at, "CodeDigestCache.resolve", "The full byte slice remains within the host input.")
    line = r.take("return .{ .ok = .{ .hash = resolved.digest, .padded = resolved.padded } }; }")
    padded(r, line, facts, pad)
    r.take("return .{ .ok = .{ .hash = fullDigest(code_slice) } }; }")


def prepare(r, facts, pad):
    r.declaration("prepareStatelessCode", """(db: *EvmcHostDb, msg: *const EvmcMessage,
        code_slice: []const u8, hash: [32]u8, padded: ?[:0]const u8,)
        EvmcHostDb.Error!struct { bytes: []const u8, has_sentinel: bool }""")
    r.take("const exec_bytes: []const u8 = if (padded) |cached_padded| blk: { try")
    at = r.take("db.set_code_borrowed_hashed(hash, cached_padded);")
    first = len(r.claims)
    padded(r, at, facts, pad)
    r.contract(first, at, "EvmcHostDb.set_code_borrowed_hashed",
               "Only the cache's non-null padded slice enters the borrowing branch.")
    r.take("break :blk cached_padded; } else try")
    at = r.take("db.set_code_hashed(hash, code_slice);")
    first = len(r.claims)
    r.goal(at, "owned input end", PRESENT, f"ptr + size <= {USIZE}")
    r.goal(at, "copy when no cached loan", [f"size <= {U32}"], pad_regions.request("size", pad))
    r.contract(first, at, "EvmcHostDb.set_code_hashed",
               "The fallback passes the original input. Its u32 size bound is a caller premise.")
    r.take("""const target_addr = if (msg.kind == .delegatecall or msg.kind == .callcode)
        msg.code_address else msg.recipient;
        const existing = try db.get_account(target_addr.bytes);
        var acc = existing orelse evm.Account.zero(); acc.code_hash = hash;
        try db.set_account(target_addr.bytes, acc);""")
    line = r.take("return .{ .bytes = exec_bytes, .has_sentinel = true }; }")
    r.goal(line, "cached branch sentinel address", facts, f"base + length + 1 <= {USIZE}")


def execute(r, guards, flags, facts, pad):
    r.declaration("executeForFork", "(comptime hardfork: evm.Hardfork, comptime enable_fusion: bool," +
                  INSTANCE + CONTEXT + "msg: *const EvmcMessage, code_ptr: ?[*]const u8, code_size: usize," +
                  DIGEST + ") EvmcResult", "noinline fn")
    at = r.take("if (validateMessage(msg, code_ptr, code_size)) |rejected| return rejected;")
    forward(r, at, "validateMessage")
    r.take("const EvmType = MessageVm(hardfork, enable_fusion); const Saved = SavedState(EvmType);")
    for field, ptr, count in (("code", "code_ptr", "code_size"), ("input", "msg.input_data", "msg.input_size")):
        line, (lo,) = r.parse("const " + field + "_slice: []const u8 = if (" + ptr +
                              ") |p| p[NUMBER.." + count + "] else &.{};")
        r.goal(line, field + " absent slice length", guards[field], "size == 0")
        r.goal(line, field + " lower bound", PRESENT, f"{lo} <= size")
        r.goal(line, field + " present slice length", PRESENT, f"size - {lo} == size")
        r.goal(line, field + " present slice end", PRESENT, f"ptr + size <= {USIZE}")
    r.take("""const is_create = msg.kind == .create or msg.kind == .create2;
        const is_static = (msg.flags & EVMC_STATIC) != 0;
        const locked = inst.lock.tryLock(); defer if (locked) inst.lock.unlock();
        const prior_owner = active_owner; if (locked) active_owner = inst;
        defer if (locked) { active_owner = prior_owner; };
        const saved_opt: ?*Saved = if (locked)
            (inst.acquire(EvmType, hardfork, enable_fusion) catch return failedResult(.out_of_memory))
        else if (active_owner == inst) inst.cachedState(EvmType, hardfork, enable_fusion)
        else null;
        const scratch = if (saved_opt) |saved|
            (saved.takeScratch() catch return failedResult(.out_of_memory))
        else (Saved.createScratch() catch return failedResult(.out_of_memory));
        defer {""")
    cleanup = r.take("scratch.db.reset(null, null);")
    r.take("""scratch.vm.borrowed_dispatch = null; scratch.vm.borrowed_jit = null;
        scratch.vm.context.blob_versioned_hashes = &.{}; scratch.vm.context.is_blob_transaction = false;
        scratch.vm.resetForEvmcReuse();
        if (saved_opt) |saved| saved.returnScratch(scratch) else Saved.destroyScratch(scratch); }
        scratch.db.attachHost(host, ctx);
        var code_hash: ?[32]u8 = null; var exec_bytes: []const u8 = code_slice; var has_sentinel = false;
        if (code_slice.len > 0 and !is_create) {
            const verify_hash = @atomicLoad(bool, &inst.verify_code_hash, .monotonic);
            const digests = if (saved_opt) |saved| &saved.digests else null;
            const resolved = switch (""")
    line = r.take("resolveCodeHash(code_slice, supplied_hash, verify_hash, digests)) {")
    first = len(r.claims)
    active = PRESENT + ["size > 0"]
    r.goal(line, "last resolved byte", active, "size - 1 < available")
    r.goal(line, "address after resolved input", active, f"ptr + size <= {USIZE}")
    r.contract(first, line, "resolveCodeHash", "Only a nonempty validated code slice is resolved.")
    r.take(""".ok => |ok| ok, .mismatch => return failedResult(.rejected), };
        code_hash = resolved.hash; if (host == null) { const prepared =""")
    line = r.take("prepareStatelessCode(&scratch.db, msg, code_slice, resolved.hash, resolved.padded) catch {")
    first = len(r.claims)
    padded(r, line, facts, pad)
    r.goal(line, "stateless code on fallback", active, f"ptr + size <= {USIZE}")
    r.contract(first, line, "prepareStatelessCode", "The stateless path passes the original bytes and "
               "the resolution's optional padded result together.")
    r.take("""return failedResult(.out_of_memory); };
        exec_bytes = prepared.bytes; has_sentinel = prepared.has_sentinel; } }
        const vm = &scratch.vm; const msg_gas: u64 = @intCast(msg.gas);
        vm.configureForEvmcMessage(msg_gas, .{ .bytes = msg.sender.bytes }, host != null);
        if (saved_opt) |saved| {
            vm.borrowed_dispatch = &saved.dispatch;
            vm.borrowed_jit = selectJitBridge(EvmType.JitBridge,
                @atomicLoad(bool, &inst.enable_jit, .monotonic), jit_supported, &saved.jit_bridge, );
        }
        const call_res =""")
    line = r.take("""vm.executePreFundedCode(
        .{ .bytes = exec_bytes, .hash = code_hash, .has_sentinel = has_sentinel },
        if (is_create) &.{} else input_slice, msg_gas,
        primitives.Address{ .bytes = msg.recipient.bytes }, primitives.Address{ .bytes = msg.sender.bytes },
        bytes32ToU256(msg.value), is_static, @intCast(msg.depth), );""")
    first = len(r.claims)
    padded(r, line, facts, pad)
    r.contract(first, line, "executePreFundedCode", "On a successful stateless cache loan the VM receives "
               "the cached bytes with the full padding extent. This implication covers that branch only.")
    r.take("return finishExecution(hardfork, &scratch.db, vm.host_failure, vm.gas_refund_counter, is_create, call_res); }")
    # Both returns after a setter run the defer. Earlier failures have not
    # called a setter. The flags are assigned before the fallible operation.
    first = len(r.claims)
    for borrowed, path in flags.items():
        mode = "loan" if borrowed else "copy"
        r.goal(cleanup, mode + " selects slow reset", path, "outer == 1")
        r.goal(cleanup, mode + " selects inner reset", path, "inner == 1")
    r.contract(first, cleanup, "EvmcHostDb.reset", "After either setter, preserved dirty flags select "
               "teardown before scratch reuse on normal and error returns.")


def analyze(raw, emit, host_raw, root_raw, database, cache, pad_raw):
    api, host = Tier(raw), Tier(host_raw)
    original = host.source
    bindings(api, host, Tier(database), Tier(root_raw))
    pad = pad_regions.padding(pad_raw)
    facts = cache_regions.result(cache, pad_raw)
    flags = store(host, facts, pad)
    reset(host, flags)
    dispatch(api)
    guards = validation(api)
    resolve(api, facts, pad)
    prepare(api, facts, pad)
    execute(api, guards, flags, facts, pad)
    sources, lines, edges = {}, {}, []
    names = {"executeForFork", "executeWithOptionalHash", "dispatchRevision", "prepareStatelessCode",
             "validateMessage", "resolveCodeHash", "set_code_borrowed_hashed", "set_code_hashed", "resetSlow"}
    for reader, path, ts in ((api, API, api.source), (host, HOST, original)):
        calls = Counter((line, name) for i, (name, line) in enumerate(ts[:-1])
                        if name in names and ts[i+1][0] == "(" and (not i or ts[i-1][0] != "fn"))
        checked = Counter((c["line"], c["callee"].split(".")[-1]) for c in reader.contracts
                          if c["callee"].split(".")[-1] in names)
        require(calls == checked, f"{path}: EVMC code call inventory mismatch")
        for method in reader.methods:
            require(method not in sources, f"ambiguous EVMC method: {method}")
            sources[method], lines[method] = path, reader.lines[method]
        edges.extend(reader.contracts)
        for claim in reader.claims:
            emit(*claim)
    return dict(methods=list(sources), sources=sources, declaration_lines=lines, caller_contracts=edges,
                partial_methods=list(sources), cache_result=facts,
                external_preconditions=[
                    "64-bit usize. The EVMC host supplies valid instances, messages and optional objects. "
                    "Present input and code pointers cover the declared initialized live bytes with representable ends.",
                    "The uncached database copy path receives at most u32 bytes. The existing code store and "
                    "slot invariants hold. The evm module resolves to src/root.zig.",
                    "Keep each cached allocation live and immutable through the deferred database reset. "
                    "No cache mutation, conflicting callback or escape during this loan. The VM retires every use.",
                    "The scratch database starts clean. Intervening operations preserve the set dirty flags. "
                    "Map teardown, locking, allocator, other helpers and deferred cleanup meet their contracts."],
                limits=["Checks argument forwarding, validation, padding extents and selection of deferred teardown. "
                        "No proof of global cache lifetime, reentrancy, digest values, VM effects, JIT, "
                        "other foreign calls or object provenance."])


def bind_returns(report, returns):
    """Attach evidence from both origins of a non-null padded result.

    Hit and fresh allocation are separate paths even if the normalized
    arithmetic goals have the same index. Check each actual conclusion.
    """
    facts = report.pop("cache_result")
    expected = [(method, fact) for method in ("resolveInSet", "insert") for fact in facts]
    require(facts and Counter((m, g) for m, g, _ in returns) == Counter(expected),
            "incomplete cache result evidence")
    edges = [e for e in report["caller_contracts"] if e["callee"] == "CodeDigestCache.resolve"]
    require(len(edges) == 1, "missing or ambiguous EVMC cache resolution")
    edges[0]["return_evidence"] = {method + " · " + fact: [i] for method, fact, i in returns}
