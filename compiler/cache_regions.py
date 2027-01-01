"""Read the EVMC cache through the end of CodeDigestCache.

A live slot owns a padded allocation. Its contribution to total_bytes is the
logical length only. Model the other slots by their aggregate contribution,
so clearing one slot preserves the invariant without unrolling the table.
"""
import re

from . import pad_regions
from .capture import require
from .handler_regions import Handlers
from .word_regions import NEGATE, USIZE

PATH = "src/evmc_code_digest.zig"
SOURCE = [f"src + size <= {USIZE}"]
HASH = "comptime hashFn: fn ([]const u8) [32]u8,"


class Cache(Handlers):
    def __init__(self, raw, pad_raw):
        super().__init__(raw)
        self.pad = pad_regions.padding(pad_raw)
        self.take("""
            const std = @import("std");
            const evm = @import("evm");
            pub const pad_len: usize = evm.Database.code_pad_len;
            pub const ResolvedDigest = struct {
                digest: [32]u8, padded: ?[:0]const u8 = null,
            };
            pub const CodeDigestCache = struct {
                const Self = @This();
                pub const max_code_len: usize =""")
        literal, line = self.pop()
        require(re.fullmatch(r"[1-9](?:_?[0-9]){0,8}", literal), f"{PATH}:{line}: expected code ceiling")
        self.maximum = int(literal.replace("_", ""))
        self.take(";")
        sets, ways, a, b = self.read("""
            pub const num_sets: usize = NUMBER;
            pub const ways: usize = NUMBER;
            pub const max_bytes: usize = NUMBER * NUMBER;""")
        self.sets, self.ways, self.budget = int(sets), int(ways), int(a) * int(b)
        require(self.sets and self.ways, f"{PATH}: empty cache dimensions")
        self.slots = self.sets * self.ways
        self.take("""
            const Slot = struct {
                fingerprint: u64 = 0, digest: [32]u8 = @splat(0),
                bytes: ?[:0]const u8 = null, len: u16 = 0, referenced: bool = false,
            };
            const Set = struct { slots: [ways]Slot = @splat(.{}), hand: u2 = 0, };
            allocator: std.mem.Allocator, sets: ?*[num_sets]Set = null,
            total_bytes: usize = 0, evict_cursor: usize = 0,
            hits: u64 = 0, misses: u64 = 0, evictions: u64 = 0,""")

    def eligible(self):
        return ["size > 0", f"size <= {self.maximum}"]

    def success(self):
        # fill denotes the value throughout the initialized suffix. On a hit
        # this value is inherited from the immutable slot, on a miss it
        # comes from the actual memset operand below.
        return self.eligible() + ["length == size", f"extent == size + {self.pad}",
                                  f"base + extent <= {USIZE}", "fill == 0"]

    def live_slot(self):
        # insert stores the checked u16 and slice together. Until clearSlot
        # resets them, only the reference bit may change. Use the stored
        # length here, independently of the current resolution's input.
        return ["length == stored", f"extent == stored + {self.pad}", f"base + extent <= {USIZE}"]

    def publish(self, at, facts):
        # Both the hit and fresh-copy paths must establish the *same*
        # postcondition consumed at a non-null resolve().padded branch.
        for fact in self.success():
            self.goal(at, "padded result " + fact, facts, fact)

    def clear(self, facts):
        self.take("self.")
        at = self.take("clearSlot(slot);")
        start = len(self.claims)
        self.goal(at, "clear set", facts, f"row < {self.sets}")
        self.goal(at, "clear way", facts, f"col < {self.ways}")
        self.contract(start, at, "clearSlot", "The selected slot belongs to the live cache table.")

    def increment(self, field):
        at = self.take(f"self.{field} += 1;")
        self.goal(at, field + " counter", [f"count < {USIZE}"], f"count + 1 <= {USIZE}")


def lifetime(r):
    r.take("pub")
    at = r.method("init", "fn init(allocator: std.mem.Allocator) Self")
    r.take("return .{ .allocator = allocator }; }")
    r.goal(at, "initial cursor", [], f"0 < {r.slots}")
    r.goal(at, "empty budget", [], f"0 <= {r.budget}")
    r.take("pub")
    r.method("deinit", "fn deinit(self: *Self) void")
    r.take("if (self.sets) |sets| { for (sets) |*set| { for (&set.slots) |*slot|")
    r.clear([f"row < {r.sets}", f"col < {r.ways}"])
    r.take("}")
    at = r.take("self.allocator.destroy(sets); self.sets = null; }")
    r.goal(at, "all slots visited", [f"rows == {r.sets}"], f"rows * {r.ways} == {r.slots}")
    at = r.take('evm.invariant.assert(self.total_bytes == 0, "CodeDigestCache.deinit: leaked tracked bytes"); }')
    r.goal(at, "empty table accounting", ["total == remaining", "remaining == 0"], "total == 0")


def fingerprint(r):
    r.take("pub")
    r.method("fingerprint", "fn fingerprint(code: []const u8) u64")
    at, (limit,) = r.parse("if (code.len <= NUMBER) return std.hash.Wyhash.hash(@intCast(code.len), code);")
    r.goal(at, "length cast", SOURCE, f"size <= {USIZE}")
    at, (width,) = r.parse("const span = code.len - NUMBER;")
    large = SOURCE + [f"size > {limit}", f"size <= {USIZE // 2}"]
    r.goal(at, "span subtraction", large, f"{width} <= size")
    span = large + [f"span == size - {width}"]
    r.take("const q1 = span / 3;")
    at = r.take("const q2 = (span * 2) / 3;")
    r.goal(at, "window multiplication", span, f"span * 2 <= {USIZE}")
    r.take("var hasher = std.hash.Wyhash.init(@intCast(code.len));")
    for name, start in (("0", "0"), ("q1", "span // 3"), ("q2", "(span * 2) // 3"), ("span", "span")):
        if name == "span":
            at = r.take("hasher.update(code[span..code.len]);")
            end = "size"
        else:
            offset = "" if name == "0" else name + " + "
            at, (n,) = r.parse(f"hasher.update(code[{name} .. {offset}NUMBER]);")
            end = f"{start} + {n}"
        r.goal(at, "window ordered", span, f"{start} <= {end}")
        r.goal(at, "window extent", span, f"{end} <= size")
        r.goal(at, "window address", span, f"src + {end} <= {USIZE}")
    r.take("return hasher.final(); }")


def resolve(r):
    r.take("pub")
    r.method("resolve", f"fn resolve(self: *Self, code: []const u8, {HASH}) ResolvedDigest")
    r.take("if (code.len == 0 or code.len > max_code_len) return .{ .digest = hashFn(code) }; const fp =")
    at = r.take("fingerprint(code);")
    first = len(r.claims)
    r.goal(at, "fingerprint size", r.eligible(), f"size <= {USIZE // 2}")
    r.contract(first, at, "fingerprint", "The cacheable length bounds the doubled window offset.")
    at, (delta,) = r.parse("const set_idx: usize = @intCast(fp & (num_sets - NUMBER));")
    r.goal(at, "set mask subtraction", [], f"{delta} <= {r.sets}")
    r.take("return self.")
    at = r.take("resolveInSet(set_idx, fp, code, hashFn); }")
    first = len(r.claims)
    # Unsigned bitwise AND cannot exceed its mask, regardless of fp.
    r.goal(at, "masked set", [f"row <= {r.sets} - {delta}"], f"row < {r.sets}")
    r.contract(first, at, "resolveInSet", "The masked index identifies a cache set.")

    r.take("pub")
    r.method("resolveInSet", f"fn resolveInSet(self: *Self, set_idx: usize, fp: u64, code: []const u8, {HASH}) ResolvedDigest")
    row, length = r.read("""if (set_idx ORDER num_sets or code.len == 0 or code.len ORDER max_code_len) {
        return .{ .digest = hashFn(code) };
    }""")
    path = [f"row {NEGATE[row]} {r.sets}", "size != 0", f"size {NEGATE[length]} {r.maximum}"]
    r.take("if (self.sets) |sets| {")
    at = r.take("const set = &sets[set_idx];")
    r.goal(at, "lookup set", path, f"row < {r.sets}")
    r.take("""for (&set.slots) |*slot| {
        if (slot.len == code.len and slot.fingerprint == fp) {
            if (slot.bytes) |buf| {""")
    hit = path + ["stored == size", "stored_fill == 0", "fill == stored_fill"] + r.live_slot()
    at = r.take("if (std.mem.eql(u8, buf, code)) { slot.referenced = true;")
    r.goal(at, "compare equal lengths", hit, "length == size")
    r.goal(at, "compare stored end", hit, f"base + size <= {USIZE}")
    r.goal(at, "compare input end", SOURCE + ["index < size"], f"src + index + 1 <= {USIZE}")
    r.increment("hits")
    at = r.take("return .{ .digest = slot.digest, .padded = buf }; } } } } }")
    r.publish(at, hit)
    r.increment("misses")
    r.take("const digest = hashFn(code); const padded = self.")
    at = r.take("insert(set_idx, fp, code, digest);")
    first = len(r.claims)
    r.goal(at, "insert set", path, f"row < {r.sets}")
    for bound in r.eligible():
        r.goal(at, "insert " + bound, path, bound)
    r.contract(first, at, "insert", "Misses pass a valid set and a nonempty cacheable input.")
    r.take("return .{ .digest = digest, .padded = padded }; }")


def storage(r):
    r.method("clearSlot", "fn clearSlot(self: *Self, slot: *Slot) void")
    r.take("""if (slot.bytes) |buf| {
        evm.invariant.assert(self.total_bytes >= slot.len, "CodeDigestCache: total_bytes underflow");""")
    at = r.take("self.total_bytes -= slot.len;")
    live = ["total == others + stored", f"total <= {r.budget}"]
    r.goal(at, "tracked subtraction", live, "stored <= total")
    r.goal(at, "retain other contributions", live, "total - stored == others")
    r.goal(at, "remaining budget", live, f"total - stored <= {r.budget}")
    at, (begin,) = r.parse("self.allocator.free(buf.ptr[NUMBER .. buf.len + pad_len]);")
    owned = r.live_slot()
    r.goal(at, "free original base", [], f"{begin} == 0")
    r.goal(at, "free ordered", owned, f"{begin} <= length + {r.pad}")
    r.goal(at, "free addition", owned, pad_regions.request("length", r.pad))
    r.goal(at, "free exact allocation", owned, f"length + {r.pad} - {begin} == extent")
    r.goal(at, "free end", owned, f"base + length + {r.pad} <= {USIZE}")
    r.take("slot.* = .{}; } }")

    r.method("ensureSets", "fn ensureSets(self: *Self) ?*[num_sets]Set")
    r.take("if (self.sets) |sets| return sets;")
    at = r.take("""const allocated = self.allocator.create([num_sets]Set) catch |err| switch (err) {
        error.OutOfMemory => return null,
    };""")
    r.goal(at, "slot count", [], f"{r.sets} * {r.ways} <= {USIZE}")
    at = r.take("allocated.* = @splat(.{}); self.sets = allocated; return allocated; }")
    r.goal(at, "initial hand", [], f"0 < {r.ways}")


def replacement(r):
    r.method("selectWay", "fn selectWay(set: *Set) usize")
    at, (start,) = r.parse("for (&set.slots, NUMBER..) |*slot, idx| { if (slot.len == 0) return idx; }")
    r.goal(at, "empty way", [f"col < {r.ways}"], f"{start} + col < {r.ways}")
    at = r.take("var probes: usize = 0; while (probes < ways) : (probes += 1) {")
    r.goal(at, "probe increment", [f"probes < {r.ways}"], f"probes + 1 <= {USIZE}")
    r.take("const idx: usize = set.hand; set.hand +%= 1;")
    at = r.take("if (!set.slots[idx].referenced) return idx; set.slots[idx].referenced = false; }")
    r.goal(at, "probe way", ["hand < 4"], f"hand < {r.ways}")
    at = r.take("const victim: usize = set.hand; set.hand +%= 1; return victim; }")
    r.goal(at, "victim way", ["hand < 4"], f"hand < {r.ways}")

    r.method("evictForBudget", "fn evictForBudget(self: *Self, sets: *[num_sets]Set, needed: usize) void")
    r.take("""const total_slots = num_sets * ways;
        for ([_]bool{ false, true }) |ignore_ref| {
            var scanned: usize = 0;""")
    at = r.take("while (self.total_bytes + needed > max_bytes and scanned < total_slots) : (scanned += 1) {")
    budget = [f"total <= {r.budget}", f"needed <= {r.maximum}"]
    r.goal(at, "scan budget addition", budget, f"total + needed <= {USIZE}")
    r.goal(at, "scan increment", [f"scanned < {r.slots}"], f"scanned + 1 <= {USIZE}")
    r.take("const pos = self.evict_cursor;")
    at, (step,) = r.parse("self.evict_cursor = (pos + NUMBER) % total_slots;")
    pos = [f"pos < {r.slots}"]
    r.goal(at, "cursor addition", pos, f"pos + {step} <= {USIZE}")
    r.goal(at, "next cursor", pos, f"(pos + {step}) - ((pos + {step}) // {r.slots}) * {r.slots} < {r.slots}")
    at = r.take("const slot = &sets[pos / ways].slots[pos % ways];")
    row = pos + [f"row == pos // {r.ways}"]
    r.goal(at, "eviction set", row, f"row < {r.sets}")
    r.goal(at, "remainder subtraction", row, f"row * {r.ways} <= pos")
    index = row + [f"col == pos - row * {r.ways}"]
    r.goal(at, "eviction way", index, f"col < {r.ways}")
    r.take("""if (slot.len == 0) continue;
        if (!ignore_ref and slot.referenced) { slot.referenced = false; continue; }""")
    r.clear(index)
    r.increment("evictions")
    r.take("}")
    at = r.take("if (self.total_bytes + needed <= max_bytes) return; } }")
    r.goal(at, "final budget addition", budget, f"total + needed <= {USIZE}")


def insert(r):
    r.method("insert", """fn insert(self: *Self, set_idx: usize, fp: u64, code: []const u8,
        digest: [32]u8) ?[:0]const u8""")
    r.take("const sets = self.ensureSets() orelse return null;")
    at = r.take("const set = &sets[set_idx];")
    selected = [f"row < {r.sets}"]
    r.goal(at, "insertion set", selected, f"row < {r.sets}")
    r.take("const way =")
    at = r.take("selectWay(set);")
    first = len(r.claims)
    r.goal(at, "live set", selected, f"row < {r.sets}")
    r.contract(first, at, "selectWay", "The selected set is inside the allocated table.")
    at = r.take("const slot = &set.slots[way];")
    selected.append(f"col < {r.ways}")
    r.goal(at, "insertion way", selected, f"col < {r.ways}")
    r.take("if (slot.len != 0) {")
    r.clear(selected)
    r.increment("evictions")
    r.take("}")
    budget = r.eligible() + [f"total <= {r.budget}"]
    at = r.take("if (self.total_bytes + code.len > max_bytes) self.")
    r.goal(at, "initial budget addition", budget, f"total + size <= {USIZE}")
    at = r.take("evictForBudget(sets, code.len);")
    first = len(r.claims)
    r.goal(at, "eviction request", budget, f"size <= {r.maximum}")
    r.contract(first, at, "evictForBudget", "The requested bytes fit the cacheable input bound.")
    # Eviction only clears slots. Use the current total after that call,
    # including a full scan that did not recover enough space.
    at, (reject,) = r.parse("if (self.total_bytes + code.len ORDER max_bytes) return null;")
    r.goal(at, "retry budget addition", budget, f"total + size <= {USIZE}")
    fits = budget + [f"total + size {NEGATE[reject]} {r.budget}"]
    at = r.take("""const raw = self.allocator.alloc(u8, code.len + pad_len) catch |err| switch (err) {
        error.OutOfMemory => return null,
    };""")
    r.goal(at, "allocation size", r.eligible(), pad_regions.request("size", r.pad))
    allocated = r.eligible() + [f"extent == size + {r.pad}", f"base + extent <= {USIZE}"]
    at, (lower,) = r.parse("@memcpy(raw[NUMBER..code.len], code);")
    r.goal(at, "copy ordered", allocated, f"{lower} <= size")
    r.goal(at, "copy equal lengths", allocated, f"size - {lower} == size")
    r.goal(at, "copy read end", SOURCE + ["index < size"], f"src + index + 1 <= {USIZE}")
    r.goal(at, "copy write extent", allocated, "size <= extent")
    r.goal(at, "copy write end", allocated, f"base + size <= {USIZE}")
    at, (fill,) = r.parse("@memset(raw[code.len..], NUMBER);")
    r.goal(at, "suffix ordered", allocated, "size <= extent")
    r.goal(at, "suffix length", allocated, f"extent - size == {r.pad}")
    byte = allocated + [f"offset < {r.pad}"]
    r.goal(at, "pad write extent", byte, "size + offset < extent")
    r.goal(at, "pad write address", byte, f"base + size + offset + 1 <= {USIZE}")
    r.goal(at, "zero padding", [], f"{fill} == 0")
    r.goal(at, "PUSH32 data and STOP", allocated, "size + 32 < extent")
    at, (start, sentinel) = r.parse("const copy: [:0]const u8 = raw[NUMBER..code.len :NUMBER];")
    r.goal(at, "original allocation base", [], f"{start} == 0")
    r.goal(at, "slice ordered", allocated, f"{start} <= size")
    r.goal(at, "initialized prefix", [], f"{lower} <= {start}")
    r.goal(at, "sentinel extent", allocated, "size < extent")
    r.goal(at, "sentinel value", [], f"{sentinel} == {fill}")
    r.goal(at, "sentinel type", [], f"{sentinel} == 0")
    copy = allocated + [f"length == size - {start}"]
    r.take("slot.* = .{ .fingerprint = fp, .digest = digest, .bytes = copy,")
    at = r.take(".len = @intCast(code.len), .referenced = true, };")
    r.goal(at, "slot length fits u16", r.eligible(), f"size <= {2**16 - 1}")
    r.goal(at, "slot logical length", copy, "length == size")
    r.goal(at, "slot padded extent", copy, f"length + {r.pad} == extent")
    at = r.take("self.total_bytes += code.len;")
    r.goal(at, "updated total", fits, f"total + size <= {r.budget}")
    r.goal(at, "new slot contribution", fits + ["total == others"], "total + size == others + size")
    r.take('evm.invariant.assert(self.total_bytes <= max_bytes, "CodeDigestCache: total_bytes exceeds max_bytes");')
    at = r.take("return copy; }")
    r.publish(at, copy + [f"fill == {fill}"])


def read(raw, pad_raw):
    r = Cache(raw, pad_raw)
    for section in (lifetime, fingerprint, resolve, storage, replacement, insert):
        section(r)
    r.take("};")
    while r.peek():
        r.take("test")
        title, line = r.pop()
        require(title.startswith('"'), f"{PATH}:{line}: expected test title")
        r.group("{")
    return r


def result(raw, pad_raw):
    """Non-null padded result only, conditional on replaying this reader's goals."""
    return read(raw, pad_raw).success()


def analyze(raw, emit, pad_raw):
    r = read(raw, pad_raw)
    for claim in r.claims:
        emit(*claim)
    return dict(methods=r.methods, declaration_lines=r.lines, caller_contracts=r.contracts,
                external_preconditions=[
                    "Use 64-bit usize. Inputs are initialized, have representable ends and remain live "
                    "and disjoint from cache-owned storage throughout resolution. Direct fingerprint "
                    f"calls require size ≤ {USIZE // 2}.",
                    "Start with init and exclusive access. Preserve the table, allocator, cursor, "
                    "tracked byte sum and immutable zero-padded allocations between calls. End all padded "
                    "loans before the next mutation or deinit. Counters need room for each increment.",
                    "Allocator success supplies fresh storage of the requested type and extent with "
                    "a representable end. Allocation failure transfers no storage. "
                    "Callbacks neither re-enter nor mutate the cache or input."],
                limits=["Trust Zig array iteration, casts, unsigned masks, wrapping u2 arithmetic, "
                        "slicing, memcpy, memset and allocator semantics. Slot ownership, aliasing, "
                        "the sum over the other slots and loan lifetimes are abstract. Hash operations "
                        "are opaque. Test bodies, digest correctness and eviction progress are outside scope."])
