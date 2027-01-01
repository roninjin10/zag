"""Padded bytecode ownership transfers in the database and block stores.

Map entries are abstract resources. This reader checks local moves, allocator
selection and extents. It assumes the map and rollback protocols documented
in the profile. In particular removal of a borrowed base entry is not modeled.
"""
from collections import Counter
from . import pad_regions
from .capture import require
from .handler_regions import Handlers
from .tier0_regions import Tier
from .word_regions import U32, USIZE

DB = "src/storage/database.zig"
SPEC = "src/block/speculative_db.zig"
MV = "src/block/mv_memory.zig"
SIZE = [f"size <= {U32}"]
LAYERS = {"base":0, "overlay":1}


class Store(Tier):
    def __init__(self, raw, module, pad, copies):
        super().__init__(raw)
        self.pad, self.copies = pad, copies
        self.file_tokens = self.source
        self.seek("const code_pad =")
        relative = "" if module == "Database" else "../storage/"
        self.take(f'const code_pad = @import("{relative}code_pad.zig");')
        header = ("pub " if module != "Shard" else "") + f"const {module} = struct"
        self.seek(header)
        self.take(header)
        start = self.pos
        self.group("{")
        self.source, self.pos = self.source[start+1:self.pos-1], 0

    def allocator(self):
        # The two concrete sources have distinct abstract identities. The
        # matching rule compares the selected source, never a numeric pointer.
        self.take("self.")
        if self.peek() == "code_pool":
            self.take("code_pool.allocator()")
            return LAYERS["base"]
        self.take("allocator")
        return LAYERS["overlay"]

    def allocate(self, line, name):
        first = len(self.claims)
        self.goal(line, "padded request", SIZE, pad_regions.request("size", self.pad))
        self.contract(first, line, "code_pad." + name, "The padded byte count fits usize before allocation.")
        after = SIZE + self.copies[name].result("size")
        self.goal(line, "logical length on success", after, "length == size")
        self.goal(line, "readable through PUSH32 and STOP", after, "length + 32 < extent")
        self.goal(line, "live padded end", after, f"base + length + {self.pad} <= {USIZE}")
        return after

    def release(self, line, first, facts, requirement):
        self.goal(line, "release length", facts, pad_regions.request("length", self.pad))
        self.goal(line, "release exact extent", facts, f"length + {self.pad} == extent")
        self.goal(line, "release address", facts, f"base + length + {self.pad} <= {USIZE}")
        self.contract(first, line, "code_pad.free", requirement)

    def destination(self, line, layer, allocator, facts):
        self.goal(line, "allocator matches " + layer, facts, f"{allocator} == {LAYERS[layer]}")
        self.goal(line, "stored original extent", facts, f"length + {self.pad} == extent")
        self.goal(line, "stored representable end", facts, f"base + extent <= {USIZE}")


def insertion(r):
    r.seek("inline fn recording")
    r.take("""inline fn recording(self: *const Database) bool {
        return self.snapshots.items.len != 0;
    }""")
    r.seek("inline fn reserveUndo")
    r.take("""inline fn reserveUndo(self: *Database, comptime kind: undo.Kind) Error!void {
        if (self.recording()) try self.undo_log.reserve(self.allocator, kind);
    }""")
    r.seek("inline fn recordCodeUndo")
    r.take("""inline fn recordCodeUndo(self: *Database, layer: Layer, hash: [32]u8) void {
        if (self.recording()) self.undo_log.pushCode(layer, hash);
    }""")
    r.declaration("set_code_borrowed_hashed",
                  "(self: *Database, hash: [32]u8, code: [:0]const u8) Error!void", "pub fn")
    r.take("""if (self.overlay_active or self.recording()) return Error.WriteProtection;
        errdefer self.noteAllocationFailure();
        if (delegationTarget(code)) |target| try self.delegation_targets.put(hash, target);
        if (self.code_storage.contains(hash)) return;""")
    at = r.take("try self.code_storage.put(hash, code); }")
    # A [:0] slice by itself grants only one extra byte. Neither the
    # additional bytes nor the borrowed lifetime follow from its type.
    r.goal(at, "borrowed pad address", [f"base + size + {r.pad} <= {USIZE}"],
           f"base + size + 33 <= {USIZE}")

    r.declaration("set_code_hashed_slice",
                  "(self: *Database, hash: [32]u8, code: []const u8) Error![]const u8", "pub fn")
    r.take("""errdefer self.noteAllocationFailure();
        if (!self.overlay_active) {
            if (delegationTarget(code)) |target| try self.delegation_targets.put(hash, target);
        }
        if (self.overlay_active) {
            if (self.overlay_code.get(hash)) |existing| return existing;
        }
        if (self.code_storage.get(hash)) |existing| return existing;
        try self.reserveUndo(.code);
        const code_alloc = if (self.overlay_active)""")
    overlay = r.allocator()
    r.take("else")
    pool = r.allocator()
    r.take(";")
    line = r.take("const code_copy = code_pad.alloc(code_alloc, code) catch return Error.OutOfMemory;")
    success = r.allocate(line, "alloc")
    # No cleanup before allocation succeeds. Both map insertions can fail.
    at = r.take("errdefer code_pad.free(code_alloc, code_copy);")
    r.release(at, len(r.claims), success, "A failed insertion frees the fresh result with the allocating handle.")
    for layer, field, handle in (("overlay", "overlay_code", overlay), ("base", "code_storage", pool)):
        if layer == "overlay":
            r.take("if (self.overlay_active) { self.overlay_dirty.code = true;")
        else:
            r.take("} else {")
        at = r.take(f"try self.{field}.put(hash, code_copy);")
        r.destination(at, layer, handle, success)
        # No fallible statement can intervene between storage and return.
        r.take(f"self.recordCodeUndo(.{layer}, hash);")
    r.take("} return code_copy; }")


def removal(r):
    r.declaration("applyUndo", "(self: *Database, record: undo.Record) void")
    r.take("switch (record) { .account => |e| switch (e.layer)")
    r.group("{")
    for tag in ("storage", "transient"):
        r.take(f", .{tag} => |e|")
        r.group("{")
    r.take(""", .code => |e| {
        if (e.layer == .base) self.hot_code = @splat(.{ null, null });
        switch (e.layer) {""")
    for layer, field in (("base", "code_storage"), ("overlay", "overlay_code")):
        r.take(f".{layer} => if (self.{field}.fetchRemove(e.hash)) |removed|")
        at = r.take("code_pad.free(")
        allocator = r.allocator()
        r.take(", removed.value),")
        first = len(r.claims)
        # Successful removal transfers the map entry's unique release duty.
        facts = r.copies["alloc"].result("size")
        r.goal(at, "undo allocator", [], f"{allocator} == {LAYERS[layer]}")
        r.release(at, first, facts, f"A removed owned {layer} entry uses the matching allocator and padded extent.")
    r.take("} }, } }")


def teardown(r):
    r.declaration("freeAllCodeInMap", "(self: *Database, code_map: *CodeMap) void")
    r.take("var it = code_map.iterator(); while (it.next()) |entry| {")
    at = r.take("code_pad.free(")
    allocator = r.allocator()
    r.take(", entry.value_ptr.*); } }")
    first = len(r.claims)
    r.goal(at, "overlay release allocator", [], f"{allocator} == {LAYERS['overlay']}")
    r.release(at, first, r.copies["alloc"].result("size"),
              "Each owned overlay entry has the original padded extent and uses the overlay allocator.")

    def drain():
        at = r.take("self.freeAllCodeInMap(&self.overlay_code);")
        first = len(r.claims)
        facts = r.copies["alloc"].result("size")
        r.goal(at, "iteration covers original allocation", facts, f"length + {r.pad} == extent")
        r.goal(at, "iteration padded end representable", facts, f"base + length + {r.pad} <= {USIZE}")
        r.contract(first, at, "freeAllCodeInMap", "Pass only the overlay map, whose entries own their padded ranges.")

    r.declaration("clearOverlaySlow", "(self: *Database) void", "noinline fn")
    r.take("""self.bumpStorageEpoch(); const dirty = self.overlay_dirty;
        if (dirty.any() and self.undo_log.len() != 0) self.undo_log.discardLayer(.overlay);
        self.overlay_single_active = false;
        if (self.overlay_single_spilled or self.overlay_accounts.count() != 0)
            self.overlay_accounts.clearRetainingCapacity();
        self.overlay_single_spilled = false;
        if (dirty.storage or self.overlay_storage.count() != 0) self.overlay_storage.clearRetainingCapacity();
        if (dirty.transient or self.overlay_transient_inline_len != 0 or self.overlay_transient_spilled or
            self.overlay_transient.count() != 0)""")
    r.take("""{
        if (self.overlay_transient_spilled or self.overlay_transient.count() != 0) {
            self.overlay_transient.clearRetainingCapacity();
        }
        self.overlay_transient_inline_len = 0;
        self.overlay_transient_spilled = false;
        self.bumpTransientEpoch();
    }""")
    r.take("if (dirty.code or self.overlay_code.count() != 0) {")
    drain()
    r.take("self.overlay_code.clearRetainingCapacity(); } self.overlay_dirty = .{}; }")
    r.declaration("deinit", "(self: *Database) void", "pub fn")
    r.take("""self.accounts.deinit(); self.storage.deinit(); self.transient_storage.deinit();
        self.delegation_targets.deinit(); self.code_storage.deinit(); self.code_pool.deinit();
        self.snapshots.deinit(self.allocator); self.undo_log.deinit(self.allocator);""")
    drain()
    r.take("""self.overlay_code.deinit(); self.overlay_accounts.deinit(); self.overlay_storage.deinit();
        self.overlay_transient.deinit(); for (self.nested_views.items) |*view| {
            if (view.saved_transient) |*saved| saved.deinit();
        } self.nested_views.deinit(self.allocator); }""")


def arenas(spec, shard):
    spec.declaration("set_code", "(self: *Self, code: []const u8) Error!Hash", "pub fn")
    spec.take("""var hash: Hash = undefined; std.crypto.hash.sha3.Keccak256.hash(code, &hash, .{});
        if (code.len == 23 and std.mem.startsWith(u8, code, &.{ 0xef, 0x01, 0x00 })) {
            errdefer self.note(error.OutOfMemory);""")
    at, (lo, hi) = spec.parse("try self.designators.put(self.allocator, hash, code[NUMBER..NUMBER].*); }")
    spec.goal(at, "designator width", [], f"{hi} == {lo} + 20")
    spec.goal(at, "designator slice", ["size == 23"], f"{hi} <= size")
    spec.take("if ((try self.lookupCode(hash)) == null) { errdefer self.note(error.OutOfMemory);")
    at = spec.take("const copy = try code_pad.dupe(self.arena.allocator(), code);")
    spec.allocate(at, "dupe")
    spec.take("try self.write(.{ .code = hash }, .{ .code = copy }); } return hash; }")
    shard.declaration("persist", "(self: *Shard, value: Value) !Value")
    shard.take("const allocator = self.arena.allocator(); return switch (value) { .code => |bytes| .{ .code = try")
    at = shard.take("code_pad.dupe(allocator, bytes) },")
    shard.allocate(at, "dupe")
    shard.take(".storage_keys => |keys| .{ .storage_keys = try allocator.dupe(u256, keys) }, else => value, }; }")


def analyze(raw, emit, speculative, mv, pad):
    helper = Handlers(pad)
    n = pad_regions.header(helper)
    copies = {name:pad_regions.constructor(helper, name, n) for name in ("dupe", "alloc")}
    readers = {path:Store(buf, module, n, copies) for path, buf, module in (
        (DB, raw, "Database"), (SPEC, speculative, "SpeculativeDb"), (MV, mv, "Shard"))}
    db = readers[DB]
    db.seek("const CodeMap =")
    db.take("const CodeMap = std.HashMap([32]u8, [:0]const u8, CodeHashContext, std.hash_map.default_max_load_percentage);")
    for field in ("code_storage", "overlay_code"):
        db.seek(field + ": CodeMap,")
    readers[SPEC].seek("const Self = @This();")
    insertion(db)
    removal(db)
    teardown(db)
    arenas(readers[SPEC], readers[MV])
    sources, lines, edges = {}, {}, []
    for path, r in readers.items():
        for name in r.methods:
            require(name not in sources, "ambiguous code store caller")
            sources[name], lines[name] = path, r.lines[name]
        # Count direct uses over the whole file, even outside the selected
        # struct. Calls to allocator.free and allocator.dupe are different.
        ts = r.file_tokens
        seen = Counter()
        for i, ((name, at), (after, _)) in enumerate(zip(ts, ts[1:])):
            if after != "(":
                continue
            if i >= 2 and ts[i-2][0] == "code_pad" and ts[i-1][0] == ".":
                seen[at, "code_pad." + name] += 1
            elif name == "freeAllCodeInMap" and ts[i-1][0] != "fn":
                seen[at, name] += 1
        bound = Counter((e["line"], e["callee"]) for e in r.contracts)
        require(seen == bound, f"{path}: unaccounted code_pad or map release call")
        edges.extend(r.contracts)
    for r in readers.values():
        for claim in r.claims:
            emit(*claim)
    return dict(methods=list(sources), sources=sources, declaration_lines=lines, caller_contracts=edges,
                partial_methods=[name for name in sources if name != "freeAllCodeInMap"],
                external_preconditions=[
                    "64-bit usize and initialized code lengths fitting u32. Borrowed code has the full live zero pad and outlives the database.",
                    "Allocator identities are stable and successful allocations fresh. Arenas outlive every reader, including concurrent readers.",
                    "Maps preserve entries and transfer ownership on successful insertion or removal only. Iteration visits each owned overlay entry once.",
                    "Undo refers only to still-owned entries of the recorded layer. No outside mutation, active borrow during release, or fallible publication after transfer.",
                    "Non-code arms, callbacks, allocator, map and undo-log operations meet their contracts and preserve unmentioned state."],
                limits=["Local padded ranges, allocator selection and cleanup order only. No proof of global map history, "
                        "valid borrowed input, allocator semantics, synchronization, hash values or other database logic."])
