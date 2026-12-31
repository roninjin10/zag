"""Source-directed region and ownership checks for Guillotine's FrameMemoryPool.

The table contains pointers to separately allocated, distinct slot objects.
Track identity by old table index across a swap or removal. Track unpublished
resources separately across each allocation failure and errdefer edge.
"""
from .capture import require
from .stack_regions import NEGATE, Source

POOL = "src/memory/frame_memory_pool.zig"
END = 1 << 64
MAX = END - 1
TABLE = ["live <= count", f"count <= {MAX // 8}"]
EXTENT = [f"table + 8 * count <= {END}"]


class Pending:
    """Linear resources on one success path and its immediate error exits."""
    def __init__(self, pool, detached=False):
        self.pool = pool
        self.detached = detached
        self.owned = []
        self.deferred = []

    def obtain(self, *assets):
        for asset in assets:
            require(asset not in self.owned, f"pool: duplicate {asset}")
            self.owned.append(asset)

    def finish(self, branch, **actions):
        # Branches fork off the current success path, so cleanup on a failure
        # must not consume a resource still needed on the success edge.
        left = self.owned.copy()
        if branch.endswith("_oom") and self.deferred:
            actions["errdefer"] = self.deferred.copy()
        for action, assets in actions.items():
            for asset in assets:
                require(asset in left, f"pool: {branch} cannot {action} {asset}")
                left.remove(asset)
        require(not left, f"pool: {branch} leaves {left}")
        self.pool.exits[branch] = dict(line=self.pool.s.line, assets=self.owned.copy(), actions=actions)
        # At a method boundary every owned slot has exactly one mapping.
        # Count both resources independently. The unbounded ghost counters
        # include transfers into the pool as well as successful allocations.
        before = ["granted == retired + count"]
        after = "count + 1" if "publish" in actions else "count"
        if self.detached:
            before.append("count > 0")
            after = "(count - 1)"
        for asset in ("slot", "reservation"):
            grant = int(asset in self.owned and not self.detached)
            retire = sum(asset in assets for action, assets in actions.items() if action != "publish")
            self.pool.check(branch + "_" + asset + "_balance", before,
                            f"granted + {grant} == retired + {retire} + {after}")


class Pool:
    def __init__(self, raw):
        self.s = Source(POOL, raw)
        self.methods = []
        self.claims = []
        self.exits = {}

    def begin(self, header):
        self.s.take(header + " {")
        self.methods.append(header.split("fn ", 1)[1].split("(", 1)[0])

    def check(self, kind, facts, goal):
        self.claims.append((self.methods[-1], self.s.line, kind, list(facts), goal))

    def lookup(self, facts, index, kind):
        self.check(kind, facts, f"{index} < count")
        self.check(kind + "_bytes", facts + EXTENT, f"table + 8 * ({index} + 1) <= {END}")

    def append(self, facts, extra):
        # On successful ensureUnusedCapacity the table may have moved.
        growth = facts + [f"count + {extra} <= room", f"room <= {MAX // 8}"]
        self.check("append", growth, "count < room")
        self.check("append_bytes", growth + [f"table + 8 * room <= {END}"],
                   f"table + 8 * (count + 1) <= {END}")
        self.check("fresh_position", growth + ["old < count"], "old != count")
        return growth

    def dirty(self):
        # A Reservation tracks the high-water mark within its committed
        # prefix. Slot.dirty and Slot.recent only need the reservation bound.
        bounds = ["before <= capacity", "touched <= capacity", "capacity <= reserve"]
        for selected in ("before", "touched"):
            self.check("reservation_dirty", bounds + [f"dirty == {selected}"], "dirty <= capacity")
        self.check("slot_touched", bounds, "touched <= reserve")

    def reindex(self, facts, writes, length, boundary, removing):
        """Prove the parallel ownership relation induced by ordered stores.

        The last store to a position wins. Every remaining position keeps
        its old identity. Injectivity and the change in length then account
        for every old slot, including the self-swap case.
        """
        def cases(pos):
            unmatched = [f"{pos} < {length}"]
            for dest, old in reversed(writes):
                yield old, unmatched + [f"{pos} == {dest}"]
                unmatched.append(f"{pos} != {dest}")
            yield pos, unmatched

        for i, (owner, cond) in enumerate(cases("i")):
            path = facts + cond
            self.check("owner_exists", path, f"{owner} < count")
            if removing:
                self.check("removed_unreachable", path, f"{owner} != at")
                self.check("live_unchanged", path + ["i < live"], f"{owner} == i")
            else:
                self.check("remaining_live", path + [f"i < {boundary}"], f"{owner} < live")
                self.check("borrow_ended", path + [f"i < {boundary}"], f"{owner} != at")
                self.check("returned_slot", path + [f"i == {boundary}"], f"{owner} == at")
                self.check("free_unchanged", path + ["i >= live"], f"{owner} == i")
            for other, more in list(cases("j"))[i:]:
                self.check("unique_owner", path + more + [f"{owner} == {other}"], "i == j")

    def destroy_at(self, facts, index, live):
        self.check("destroy_free", facts, f"{index} >= {live}")
        self.check("destroy_present", facts, f"{index} < count")

    def setup(self):
        s = self.s
        s.take("""
            const std = @import("std"); const builtin = @import("builtin");
            const log = @import("../log.zig");
            const invariant = @import("../internal/invariant.zig");
            pub const Reservation = @import("reservation.zig").Reservation;
        """)
        self.begin("pub fn FrameMemoryPool(comptime memory_limit: usize) type")
        s.take("return struct { const Self = @This();")
        a, b, c = s.take("const max_reservable = $num * $num * $num;")
        maximum = int(a) * int(b) * int(c)
        s.take("pub const enabled = Reservation.supported and memory_limit <= max_reservable;")
        delta, = s.take("pub const reserve = std.mem.alignForward(usize, memory_limit + $num, Reservation.granule);")
        aligned = [f"limit <= {maximum}", "granule > 0", "granule <= 65536"]
        self.check("reserve_arithmetic", aligned, f"limit + {delta} + granule - 1 <= {MAX}")
        self.extent = aligned + [f"reserve >= limit + {delta}", f"reserve < limit + {delta} + granule"]
        self.check("reserve_covers_limit", self.extent, "reserve > limit")
        a, b = s.take("pub const nested_retain_limit = $num * $num;")
        self.nested = int(a) * int(b)
        self.retained, = s.take("pub const max_retained_buffers = $num;")
        self.table = TABLE + [f"count - live <= {self.retained}"]
        s.take("pub const trim_threshold = $num * $num;")
        s.take("const Slot = struct { reservation: Reservation, dirty: usize, recent: usize,")
        self.begin("fn held(slot: *const Slot) usize")
        s.take("return @max(slot.dirty, slot.reservation.committed());")
        for field in ("dirty", "committed"):
            self.check("held_" + field, ["dirty <= reserve", "committed <= reserve",
                                         f"held == {field}"], "held <= reserve")
        s.take("} }; allocator: std.mem.Allocator, buffers: std.ArrayList(*Slot), in_use: usize, needs_trim: bool = false,")
        self.begin("pub fn init(allocator: std.mem.Allocator) Self")
        initial, = s.take("return .{ .allocator = allocator, .buffers = .empty, .in_use = $num };")
        self.check("empty", [], f"{initial} == 0")
        s.take("}")

    def destruction(self):
        s = self.s
        self.begin("pub fn deinit(self: *Self) void")
        s.take("for (self.buffers.items) |slot| self.destroy(slot);")
        # Zig for traverses the fixed slice in order. The prefix [0,i) has
        # already been destroyed. No caller holds any borrow at this point.
        body = TABLE + ["i < count"]
        self.lookup(body, "i", "deinit_read")
        self.check("not_destroyed", body + ["prior < i"], "prior != i")
        self.check("outstanding_pair", body, "count - i > 0")
        self.check("destroy_prefix", body, "i + 1 <= count")
        s.take("self.buffers.deinit(self.allocator);")
        self.check("all_destroyed", TABLE + ["i <= count", "i >= count"], "i == count")
        s.take("self.in_use = 0; }")

        self.begin("fn destroy(self: *Self, slot: *Slot) void")
        owned = Pending(self, detached=True)
        owned.obtain("slot", "reservation")
        s.take("slot.reservation.unmap();")
        self.check("unmap_extent", self.extent, f"reserve <= {MAX}")
        s.take("self.allocator.destroy(slot);")
        owned.finish("destroy", unmap=["reservation"], destroy=["slot"])
        s.take("}")

        self.begin("fn destroyAt(self: *Self, index: usize) void")
        s.take("invariant.assert(index >= self.in_use and index < self.buffers.items.len, $str);")
        # Preconditions are discharged separately at every call, including
        # the transient state with one extra free slot inside release.
        free = TABLE + ["at >= live", "at < count"]
        s.take("const slot = self.buffers.items[index];")
        self.lookup(free, "at", "removed_slot")
        step, = s.take("const last = self.buffers.items.len - $num;")
        self.check("last_subtraction", free, f"count >= {step}")
        last = f"(count - {step})"
        s.take("self.buffers.items[index] = self.buffers.items[last];")
        self.lookup(free, last, "moved_slot")
        self.lookup(free, "at", "write_moved")
        s.take("self.buffers.items.len = last;")
        self.check("exactly_one_removed", free, f"{last} + 1 == count")
        self.check("live_prefix", free, f"live <= {last}")
        self.reindex(free, [("at", last)], last, "live", removing=True)
        s.take("self.destroy(slot); }")

        self.begin("pub inline fn hasFree(self: *const Self) bool")
        cmp, = s.take("return self.in_use $cmp self.buffers.items.len;")
        self.check("free_present", TABLE + [f"live {cmp} count"], "live < count")
        self.check("all_live", TABLE + [f"live {NEGATE[cmp]} count"], "live == count")
        s.take("}")

    def adopt(self):
        s = self.s
        self.begin("pub fn adopt(self: *Self, reservation: Reservation, touched: usize, nested: bool) void")
        s.take("invariant.assert(self.in_use <= self.buffers.items.len, $str);")
        owned = Pending(self)
        s.take("var owned = reservation;")
        owned.obtain("reservation")
        s.take("if ((nested and touched > nested_retain_limit) or")
        cmp, = s.take("(self.buffers.items.len - self.in_use $cmp max_retained_buffers)) {")
        self.check("free_subtraction", TABLE, "count >= live")
        s.take("owned.unmap(); return; }")
        owned.finish("adopt_rejected", unmap=["reservation"])
        keep = self.table + [f"count - live {NEGATE[cmp]} {self.retained}"]
        extra, = s.take("self.buffers.ensureUnusedCapacity(self.allocator, $num) catch {")
        self.check("growth_arithmetic", keep, f"count + {extra} <= {MAX}")
        s.take("owned.unmap(); return; };")
        owned.finish("adopt_table_oom", unmap=["reservation"])
        s.take("const slot = self.allocator.create(Slot) catch { owned.unmap(); return; };")
        owned.finish("adopt_slot_oom", unmap=["reservation"])
        owned.obtain("slot")
        s.take("owned.dirty = @max(owned.dirty, touched);")
        self.dirty()
        s.take("owned.list.items.len = 0;")
        s.take("slot.* = .{ .reservation = owned, .dirty = touched, .recent = touched };")
        s.take("self.buffers.appendAssumeCapacity(slot);")
        owned.finish("adopt_published", publish=["slot", "reservation"])
        growth = self.append(keep, extra)
        self.check("new_free", growth, "live <= count")
        self.check("retain_bound", growth, f"count + 1 - live <= {self.retained}")
        s.take("self.needs_trim = true;")
        s.take("invariant.assert(self.buffers.items.len - self.in_use <= max_retained_buffers, $str); }")

    def acquire(self):
        s = self.s
        self.begin("pub fn acquire(self: *Self) error{OutOfMemory}!*std.ArrayList(u8)")
        cmp, = s.take("if (self.in_use $cmp self.buffers.items.len) {")
        fresh = self.table + [f"live {cmp} count"]
        reuse = self.table + [f"live {NEGATE[cmp]} count"]
        owned = Pending(self)
        extra, = s.take("try self.buffers.ensureUnusedCapacity(self.allocator, $num);")
        self.check("growth_arithmetic", fresh, f"count + {extra} <= {MAX}")
        owned.finish("acquire_table_oom")
        s.take("const slot = try self.allocator.create(Slot);")
        owned.finish("acquire_slot_oom")
        owned.obtain("slot")
        s.take("errdefer self.allocator.destroy(slot);")
        owned.deferred.append("slot")
        s.take("slot.* = .{ .reservation = try Reservation.map(reserve), .dirty = 0, .recent = 0 };")
        owned.finish("acquire_map_oom")
        owned.obtain("reservation")
        s.take("self.buffers.appendAssumeCapacity(slot);")
        owned.finish("acquire_published", publish=["slot", "reservation"])
        growth = self.append(fresh, extra)
        s.take("}")
        s.take("const slot = self.buffers.items[self.in_use];")
        self.check("fresh_borrow", growth, "live == count")
        self.lookup(reuse, "live", "reuse_free")
        step, = s.take("self.in_use += $num;")
        for kind, path, count in (("fresh", growth, "(count + 1)"), ("reuse", reuse, "count")):
            self.check(kind + "_live_prefix", path, f"live + {step} <= {count}")
            self.check(kind + "_one_borrow", path, f"live + {step} == live + 1")
            self.check(kind + "_retained", path, f"{count} - (live + {step}) <= {self.retained}")
        s.take("self.needs_trim = true; slot.reservation.list.items.len = 0;")
        s.take("invariant.assert(self.in_use <= self.buffers.items.len, $str);")
        s.take("invariant.assert(slot.reservation.reserved == reserve, $str);")
        s.take("return &slot.reservation.list; }")

    def release(self):
        s = self.s
        self.begin("pub fn release(self: *Self, buffer: *std.ArrayList(u8)) bool")
        s.take("var index = self.in_use;")
        self.check("search_initial", TABLE + ["owner < live", "cursor == live"], "owner < cursor")
        cmp, = s.take("while (index $cmp 0) {")
        loop = self.table + ["cursor <= live"]
        self.check("search_complete", loop + [f"cursor {NEGATE[cmp]} 0"], "cursor == 0")
        body = loop + [f"cursor {cmp} 0"]
        step, = s.take("index -= $num;")
        self.check("search_subtraction", body, f"cursor >= {step}")
        at = body + [f"at == cursor - {step}"]
        self.check("search_progress", at, "at < cursor")
        s.take("const slot = self.buffers.items[index];")
        self.lookup(at, "at", "search_slot")
        self.check("search_live", at, "at < live")
        s.take("if (&slot.reservation.list != buffer) continue;")
        # If the caller supplied a live lease, pointer equality identifies
        # exactly its owner. No membership premise is needed for safe reads.
        self.check("search_preserve", at + ["owner < cursor", "owner != at"], "owner < at")
        step, = s.take("const last_in_use = self.in_use - $num;")
        self.check("release_subtraction", at, f"live >= {step}")
        matched = at + [f"last == live - {step}"]
        s.take("self.buffers.items[index] = self.buffers.items[last_in_use];")
        self.lookup(matched, "last", "swap_last")
        self.lookup(matched, "at", "write_survivor")
        s.take("self.buffers.items[last_in_use] = slot;")
        self.lookup(matched, "last", "write_returned")
        s.take("self.in_use = last_in_use;")
        self.check("one_returned", matched, "last + 1 == live")
        self.check("new_live_prefix", matched, "last <= count")
        self.reindex(matched, [("at", "last"), ("last", "at")], "count", "last", removing=False)
        s.take("const touched = buffer.items.len;")
        s.take("slot.reservation.dirty = @max(slot.reservation.dirty, touched);")
        self.dirty()
        s.take("buffer.items.len = 0; slot.dirty = @max(slot.dirty, touched);")
        s.take("slot.recent = @max(slot.recent, touched); self.needs_trim = true;")
        s.take("if (last_in_use > 0 and touched > nested_retain_limit) {")
        s.take("self.destroyAt(last_in_use);")
        self.destroy_at(matched, "last", "last")
        self.check("retain_after_nested", matched, f"(count - 1) - last <= {self.retained}")
        cmp, = s.take("} else if (self.buffers.items.len - self.in_use $cmp max_retained_buffers) {")
        self.check("free_subtraction", matched, "count >= last")
        full = matched + [f"count - last {cmp} {self.retained}"]
        step, = s.take("self.destroyAt(self.buffers.items.len - $num);")
        self.check("tail_subtraction", full, f"count >= {step}")
        self.destroy_at(full, f"(count - {step})", "last")
        self.check("retain_after_tail", full, f"(count - 1) - last <= {self.retained}")
        s.take("}")
        s.take("invariant.assert(self.buffers.items.len - self.in_use <= max_retained_buffers, $str);")
        keep = matched + [f"count - last {NEGATE[cmp]} {self.retained}"]
        self.check("retain_without_destroy", keep, f"count - last <= {self.retained}")
        s.take("return true; } return false; }")

    def trim(self):
        s = self.s
        self.begin("pub fn trim(self: *Self) void")
        s.take("invariant.assert(self.in_use <= self.buffers.items.len, $str);")
        s.take("if (!self.needs_trim) return; var still_needs_trim = self.in_use != 0;")
        s.take("var index = self.buffers.items.len;")
        self.check("trim_initial", self.table + ["cursor == count"], "cursor >= live")
        cmp, = s.take("while (index $cmp self.in_use) {")
        loop = self.table + ["cursor >= live", "cursor <= count"]
        self.check("trim_complete", loop + [f"cursor {NEGATE[cmp]} live"], "cursor == live")
        body = loop + [f"cursor {cmp} live"]
        step, = s.take("index -= $num;")
        self.check("trim_subtraction", body, f"cursor >= {step}")
        path = body + [f"at == cursor - {step}"]
        self.check("trim_progress", path, "at < cursor")
        self.check("trim_free", path, "at >= live")
        s.take("const slot = self.buffers.items[index];")
        self.lookup(path, "at", "trim_slot")
        # The next cursor is at. This covers every continue, even when
        # destroyAt shrinks the list and moves the last free entry.
        self.check("kept_cursor", path, "at <= count")
        self.check("removed_cursor", path, "at <= count - 1")
        self.check("removed_retained", path, f"count - 1 - live <= {self.retained}")
        s.take("const used = slot.recent; slot.recent = 0;")
        s.take("if (index != self.in_use) {")
        s.take("if (slot.dirty > nested_retain_limit) self.destroyAt(index);")
        self.destroy_at(path + ["at != live"], "at", "live")
        s.take("continue; }")
        s.take("const held = slot.held(); if (held <= trim_threshold) continue;")
        s.take("const keep = std.mem.alignForward(usize, @max(used, nested_retain_limit), std.heap.pageSize());")
        # Only the byte bounds of alignment are modeled. Page divisibility
        # is a library contract. If the aligned result is too large there
        # is no decommit call on this path.
        align = self.extent + ["used <= reserve", "page >= 1", "page <= granule"]
        for source in ("used", str(self.nested)):
            self.check("keep_arithmetic", align, f"{source} + page - 1 <= {MAX}")
        cmp, = s.take("if (held $cmp keep) {")
        s.take("if (used > 0) still_needs_trim = true; continue; }")
        shrink = ["held <= reserve", f"held {NEGATE[cmp]} keep"]
        s.take("if (!slot.reservation.decommit(keep)) {")
        self.check("decommit_prefix", shrink, "keep < reserve")
        self.check("decommit_unborrowed", path + ["at == live"], "at >= live")
        s.take("log.debug($str, .{held});")
        s.take("self.destroyAt(index);")
        self.destroy_at(path + ["at == live"], "at", "live")
        s.take("continue; }")
        s.take("slot.dirty = @min(slot.dirty, keep);")
        self.check("dirty_after_shrink", shrink + ["dirty_after <= keep"], "dirty_after <= reserve")
        s.take("if (slot.held() > trim_threshold) still_needs_trim = true;")
        s.take("} self.needs_trim = still_needs_trim; }")

    def read(self):
        self.setup()
        self.destruction()
        self.adopt()
        self.acquire()
        self.release()
        self.trim()
        self.s.take("}; }")
        self.s.take('test { _ = @import("reservation.zig"); }')
        self.s.tests_only()


def analyze(raw: bytes, emit) -> dict:
    p = Pool(raw)
    p.read()
    for vc in p.claims:
        emit(*vc)
    return {
        "methods": p.methods,
        "resource_exits": p.exits,
        "external_preconditions": [
            "Enabled 64-bit pool with eight-byte pointers, power-of-two page size dividing "
            "Reservation.granule and 0 < page size <= granule <= 65536.",
            "Exclusive access to an initialized pool. Its contiguous table owns distinct, stable slots "
            "and disjoint live reservations of reserve bytes. The live prefix is borrowed, the rest "
            "free and empty. Reservation length and dirty fit the committed capacity. Slot dirty and "
            "recent fit the reservation and the free count fits max_retained_buffers.",
            "An adopted reservation transfers exclusive ownership. Touched bytes fit the committed "
            "capacity. Release consumes a valid current borrow on a match, with no use after return. "
            "All outstanding borrows have ended before deinit.",
            "Allocator, ArrayList, Reservation, alignment, logging and assertions obey their contracts. "
            "Failures preserve existing slot objects. Fresh allocations and mappings are disjoint.",
        ],
        "limits": [
            "The source reader checks the control flow and linear cleanup of unpublished resources. "
            "Arithmetic obligations cover balances, ownership by table index, sizes and byte ranges.",
            "External callers, OS mappings, actual allocator behavior, data initialization inside "
            "reservations, identity of stale pointers and native-code correspondence remain outside.",
        ],
    }
