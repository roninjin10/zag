"""Reservation lifetime and spatial obligations for Guillotine's reservation.zig.

The reader consumes each member, including all failure exits, before publishing
any goals. The ghost byte counts issued and released describe one descriptor's
exclusive mapping. They are mathematical naturals, not machine counters.
"""
import re

from .capture import require

MAX = (1 << 64) - 1
GRANULE = 65536
PAGES = (4096, 16384, 65536)
FRAME = ["released + reserved == issued", f"base + reserved <= {MAX}",
         "cap <= reserved", "length <= cap", "dirty <= cap"]
ORDER = {"<": ">=", "<=": ">", ">": "<=", ">=": "<"}
TOKEN = re.compile(r'//[^\n]*|[ \t\n]+|"(?:[^"\n\\]|\\[^\n])*"|'
                   r"'(?:[^'\n\\]|\\[^\n])'|@[A-Za-z_][A-Za-z_0-9]*|[A-Za-z_0-9]+|"
                   r'\.\.\.?|[!=<>+]=|\*\||[{}()\[\];,.<>:=!&^|?*+~%/-]')


def tokens(text):
    text = text.replace("\r\n", "\n")
    require("\r" not in text and "\0" not in text, "reservation.zig: invalid character")
    i, line = 0, 1
    while i < len(text):
        m = TOKEN.match(text, i)
        require(m, f"reservation.zig:{line}: unsupported token")
        if not m[0].isspace() and not m[0].startswith("//"):
            yield m[0], line
        i = m.end()
        line += m[0].count("\n")


class Reader:
    def __init__(self, raw):
        self.source = list(tokens(raw.decode("utf-8")))
        self.pos = 0
        self.methods, self.claims = [], []

    def pop(self):
        require(self.pos < len(self.source), "reservation.zig: unexpected end of file")
        self.pos += 1
        return self.source[self.pos-1]

    def parse(self, syntax):
        values = []
        start = None
        for want, _ in tokens(syntax):
            word, line = self.pop()
            start = start or line
            if want == "NUMBER":
                ok = re.fullmatch("0|[1-9][0-9]{0,8}", word)
                values.append(word)
            elif want == "ORDER":
                ok = word in ORDER
                values.append(word)
            else:
                ok = word == want
            require(ok, f"reservation.zig:{line}: expected {want}, got {word}")
        return start, values

    def take(self, syntax):
        line, values = self.parse(syntax)
        require(not values, "unconsumed reservation operand")
        return line

    def method(self, name, signature):
        self.methods.append(name)
        return self.take(signature + " {")

    def goal(self, line, kind, facts, goal):
        self.claims.append((self.methods[-1], line, kind, list(facts), goal))

    def retained(self, line, path, facts):
        # On this return edge there has been no grant, release or field store.
        # The old writable prefix and all of its live items must still fit.
        self.goal(line, path + " retained grant", facts, "issued - released == reserved")
        self.goal(line, path + " retained prefix", facts, "released + cap <= issued")
        self.goal(line, path + " retained items", facts, "length <= issued - released")

    def pages(self, line, start, end):
        # The guard or entry predicate supplies page counts. Exhibit integer
        # witnesses for the aligned pointer cast and the syscall's page span.
        for p in PAGES:
            basis = [f"base == b * {p}", f"{start} == s * {p}", f"{end} == e * {p}", f"{start} < {end}"]
            self.goal(line, "page address", basis, f"base + {start} == (b + s) * {p}")
            self.goal(line, "page length", basis, f"{end} - {start} == (e - s) * {p}")

    def span(self, line, path, facts, start, end):
        self.goal(line, path + " live ownership", facts, "released < issued")
        self.goal(line, path + " nonempty", facts, f"{start} < {end}")
        self.goal(line, path + " suffix in mapping", facts, f"{end} <= issued - released")
        self.goal(line, path + " start address", facts, f"base + {start} <= {MAX}")
        self.goal(line, path + " end address", facts, f"base + {start} + ({end} - {start}) <= {MAX}")
        self.pages(line, start, end)

    def skip_block(self):
        # Only the test-only procStatusKb helper and tests follow Reservation.
        self.take("{")
        stack = ["}"]
        pairs = {"{": "}", "(": ")", "[": "]"}
        while stack:
            word, line = self.pop()
            if word in pairs:
                stack.append(pairs[word])
            elif word in pairs.values():
                require(stack.pop() == word, f"reservation.zig:{line}: unbalanced test block")


def mapping(r):
    r.method("map", "pub fn map(size: usize) error{OutOfMemory}!Reservation")
    unsupported = r.take("if (comptime !supported) return error.OutOfMemory;")
    invalid, (excluded,) = r.parse("if (size == NUMBER or size % granule != 0) return error.OutOfMemory;")
    call = r.take("""
        const mapping = std.posix.mmap(
            null, size, if (demand_commit) .{} else .{.READ = true, .WRITE = true},
            .{.TYPE = .PRIVATE, .ANONYMOUS = true}, -1, 0,
        )
    """)
    refusal = r.take("catch return error.OutOfMemory;")
    result, (start, initial, dirty) = r.parse("""
        return .{
            .list = .initBuffer(mapping[NUMBER..if (demand_commit) NUMBER else size]),
            .reserved = size, .dirty = NUMBER,
        };
    }""")
    empty = ["issued == released"]
    for at in (unsupported, invalid, refusal):
        r.goal(at, "map error no outstanding bytes", empty, "issued - released == 0")
    valid = [f"size != {excluded}", f"size == granules * {GRANULE}", f"size <= {MAX}"]
    r.goal(call, "nonempty map", valid, "size > 0")
    for p in PAGES:
        r.goal(call, "whole pages", valid, f"size == (granules * {GRANULE // p}) * {p}")
    # A successful mmap grants exactly size bytes at a fresh aligned base.
    success = valid + empty + [f"base + size <= {MAX}"]
    r.goal(result, "acquire ownership", success, "issued + size > released")
    r.goal(result, "new grant extent", success, "issued + size - released == size")
    r.goal(result, "preserve mapping base", success, f"base + {start} == base")
    for end in (initial, "size"):
        r.goal(result, "initial slice order", success, f"{start} <= {end}")
        r.goal(result, "initial slice bounds", success, f"{end} <= size")
        r.goal(result, "initial dirty bound", success, f"{dirty} <= {end} - {start}")
    r.goal(result, "no access before demand commit", success, f"{initial} - {start} == 0")


def release(r):
    r.method("unmap", "pub fn unmap(self: *Reservation) void")
    unsupported = r.take("if (comptime !supported) return;")
    guard, (skip,) = r.parse("if (self.reserved == NUMBER) return;")
    r.take('invariant.assert(self.list.capacity <= self.reserved, "Reservation.unmap: capacity > reserved");')
    call = r.take("std.posix.munmap(self.base()[0..self.reserved]);")
    r.take("self.list = .empty;")
    reset, (after, dirty) = r.parse("self.reserved = NUMBER; self.dirty = NUMBER; }")
    r.goal(unsupported, "unsupported empty", FRAME + ["reserved == 0"], "issued == released")
    r.goal(guard, "skip only when empty", FRAME + [f"reserved == {skip}"], "issued == released")
    live = FRAME + [f"reserved != {skip}"]
    r.goal(call, "release live mapping", live, "released < issued")
    r.goal(call, "release all owned bytes", live, "reserved == issued - released")
    r.goal(call, "release end address", live, f"base + (issued - released) <= {MAX}")
    r.goal(reset, "no ownership after release", live, f"released + reserved + {after} == issued")
    r.goal(reset, "repeat unmap skips release", live, f"{after} == {skip}")
    r.goal(reset, "empty dirty bound", live, f"{dirty} <= 0")


def metadata(r):
    r.method("of", "pub fn of(list: *std.ArrayList(u8)) *Reservation")
    line = r.take('return @fieldParentPtr("list", list); }')
    member = ["list_ptr == parent + offset", "offset + list_size <= header_size",
              f"parent + header_size <= {MAX}"]
    r.goal(line, "parent subtraction", member, "offset <= list_ptr")
    r.goal(line, "recover descriptor", member, "list_ptr - offset == parent")
    r.goal(line, "list field extent", member, "list_ptr + list_size <= parent + header_size")
    r.method("committed", "pub fn committed(self: *const Reservation) usize")
    line, (eager,) = r.parse("return if (demand_commit) self.list.capacity else NUMBER; }")
    for result in ("cap", eager):
        r.goal(line, "reported bytes in mapping", FRAME, f"{result} <= issued - released")


def commit(r):
    r.method("commit", "pub fn commit(list: *std.ArrayList(u8), required: usize) error{OutOfMemory}!void")
    fast, (fits,) = r.parse("if (required ORDER list.capacity) return;")
    r.take("""
        const self = of(list);
        invariant.assert(self.list.capacity <= self.reserved, "Reservation.commit: capacity > reserved");
    """)
    too_big, (exceeds,) = r.parse("if (required ORDER self.reserved) return error.OutOfMemory;")
    eager = r.take("if (comptime !demand_commit) return error.OutOfMemory;")
    align = r.take("const exact = std.mem.alignForward(usize, required, granule);")
    grow, (factor,) = r.parse("const doubled = @min(self.reserved, @max(exact, list.capacity *| NUMBER));")
    first = r.take("if (self.protectTo(doubled)) return;")
    retry = r.take("if (doubled != exact and self.protectTo(exact)) return;")
    refused = r.take("return error.OutOfMemory; }")

    entry = FRAME + [f"required <= {MAX}", f"reserved == units * {GRANULE}"]
    r.goal(fast, "existing prefix sufficient", entry + [f"required {fits} cap"], "required <= cap")
    need = entry + [f"required {ORDER[fits]} cap"]
    r.retained(too_big, "oversize error", need + [f"required {exceeds} reserved"])
    demand = need + [f"required {ORDER[exceeds]} reserved"]
    r.retained(eager, "eager error", demand)

    # Zig alignForward adds granule - 1 before clearing the low bits.
    bias = GRANULE - 1
    r.goal(align, "alignment addition", demand, f"required + {bias} <= {MAX}")
    rounded = demand + [f"blocks == (required + {bias}) // {GRANULE}", f"exact == blocks * {GRANULE}"]
    r.goal(align, "round up", rounded, "required <= exact")
    r.goal(align, "round within reservation", rounded, "exact <= reserved")
    r.goal(align, "growth needed", rounded, "cap < exact")

    # min(reserved, max(exact, saturating_product)) selects one of three
    # values. Even a saturated product selects reserved, which fits usize.
    known = demand + ["required <= exact", "exact <= reserved", "cap < exact"]
    product = f"cap * {factor}"
    # Nat subtraction saturates at zero. These three expressions represent
    # saturation, the inner maximum, and the outer minimum respectively.
    saturated = f"({MAX} - ({MAX} - {product}))"
    wanted = f"(exact + ({saturated} - exact))"
    selected = f"reserved - (reserved - {wanted})"
    candidates = (
        ("reserved", [f"{product} >= reserved"], "units", GRANULE),
        (product, [f"{product} < reserved", f"{product} >= exact"], "pages", int(factor)),
        ("exact", [f"{product} < exact"], "blocks", GRANULE),
    )
    for value, guards, witness, scale in candidates:
        r.goal(grow, "saturating selection", [f"reserved <= {MAX}", "exact <= reserved"] + guards,
               f"{selected} == {value}")
        path = known + guards + [f"doubled == {value}"]
        r.goal(first, "protectTo grows", path, "cap < doubled")
        r.goal(first, "protectTo within grant", path, "doubled <= reserved")
        r.goal(first, "retry target no larger", path, "exact <= doubled")
        r.goal(first, "first success covers request", path, "required <= doubled")
        for p in PAGES:
            if witness == "pages":
                basis = [f"cap == pages * {p}"]
                count = f"pages * {scale}"
            else:
                basis = [f"{value} == {witness} * {scale}"]
                count = f"{witness} * {scale // p}"
            r.goal(first, "protectTo page multiple", basis, f"{value} == ({count}) * {p}")

    # A failed protectTo leaves capacity and ownership unchanged. The retry
    # uses exactly the rounded target proved above, including its alignment.
    fallback = known + ["exact <= doubled", "doubled <= reserved", "doubled != exact"]
    r.goal(retry, "retry smaller", fallback, "exact < doubled")
    r.goal(retry, "retry after refusal", fallback, "released + exact <= issued")
    r.retained(refused, "protection error", known)


def decommit(r):
    r.method("decommit", "pub fn decommit(self: *Reservation, keep: usize) bool")
    eager = r.take("if (comptime !demand_commit) return false;")
    fast, (skip,) = r.parse("if (keep ORDER self.list.capacity) return true;")
    unaligned = r.take("if (keep % std.heap.pageSize() != 0) return false;")
    start = r.take("const tail: Page = @alignCast(self.base() + keep);")
    call = r.take("""
        _ = std.posix.mmap(tail, self.list.capacity - keep, .{},
            .{ .TYPE = .PRIVATE, .ANONYMOUS = true, .FIXED = true }, -1, 0,)
    """)
    failed = r.take("catch return false;")
    store = r.take("self.list.capacity = keep;")
    length = r.take("self.list.items.len = @min(self.list.items.len, keep);")
    dirty = r.take("self.dirty = @min(self.dirty, keep);")
    r.take("""
        invariant.assert(self.list.items.len <= self.list.capacity, "Reservation.decommit: len > capacity");
        return true;
    }""")
    entry = FRAME + [f"keep <= {MAX}"]
    r.retained(eager, "unsupported decommit", entry)
    r.goal(fast, "noop within keep", entry + [f"keep {skip} cap"], "cap <= keep")
    shrink = entry + [f"keep {ORDER[skip]} cap"]
    r.retained(unaligned, "unaligned refusal", shrink)
    r.span(start, "replacement", shrink, "keep", "cap")
    r.goal(call, "fixed replacement removes only tail", shrink, "keep + (cap - keep) == cap")
    r.retained(failed, "replacement refusal", shrink)
    r.goal(store, "retained prefix still owned", shrink, "released + keep <= issued")
    r.goal(store, "replacement conserves ownership", shrink,
           "released + keep + (cap - keep) + (reserved - cap) == issued")
    # min(a,b) = a - (a - b) using natural-number subtraction.
    for at, value in ((length, "length"), (dirty, "dirty")):
        after = f"{value} - ({value} - keep)"
        r.goal(at, "clamp " + value, shrink, f"{after} <= keep")
        r.goal(at, "no exposure on shrink", shrink, f"{after} <= {value}")


def protection(r):
    r.method("base", "fn base(self: *const Reservation) Page")
    cast = r.take("return @alignCast(self.list.items.ptr); }")
    r.goal(cast, "mapped base", FRAME + ["reserved > 0"], "released < issued")
    for p in PAGES:
        r.goal(cast, "minimum page alignment", [f"base == b * {p}"],
               f"base == (b * {p // min(PAGES)}) * {min(PAGES)}")

    r.method("protectTo", "fn protectTo(self: *Reservation, target: usize) bool")
    r.take("""
        invariant.assert(target > self.list.capacity and target <= self.reserved, "protectTo: target out of range");
        invariant.assert(target % std.heap.pageSize() == 0, "Reservation.protectTo: target not page-aligned");
    """)
    first = r.take("const first: Page = @alignCast(self.base() + self.list.capacity);")
    length = r.take("const len = target - self.list.capacity;")
    call = r.take("""
        const protection: std.posix.PROT = .{ .READ = true, .WRITE = true };
        const granted = if (builtin.link_libc)
            std.c.mprotect(@ptrCast(first), len, protection) == 0
        else std.os.linux.mprotect(first, len, protection) == 0;
    """)
    refused = r.take("if (!granted) return false;")
    success = r.take("self.list.capacity = target; return true; }")
    # The only caller is commit. Its obligations establish these inputs
    # separately on every success/failure edge. Assertions add no premises.
    need = FRAME + ["target > cap", "target <= reserved"]
    r.span(first, "protection", need, "cap", "target")
    r.goal(length, "checked subtraction", need, "cap <= target")
    r.goal(call, "protection covers extension", need, "cap + (target - cap) == target")
    r.retained(refused, "mprotect refusal", need)
    r.goal(success, "old items remain valid", need, "length <= target")
    r.goal(success, "dirty prefix remains valid", need, "dirty <= target")
    r.goal(success, "protection conserves ownership", need, "released + target + (reserved - target) == issued")


def analyze(raw: bytes, emit) -> dict:
    r = Reader(raw)
    r.take("""
        const std = @import("std");
        const builtin = @import("builtin");
        const invariant = @import("../internal/invariant.zig");
        pub const Reservation = struct {
            list: std.ArrayList(u8),
            reserved: usize,
            dirty: usize = 0,
            pub const supported = @sizeOf(usize) >= 8 and !builtin.cpu.arch.isWasm() and
                builtin.os.tag != .freestanding and builtin.os.tag != .windows and
                (builtin.os.tag == .linux or builtin.link_libc);
            pub const demand_commit = builtin.os.tag == .linux;
            pub const granule: usize = @max(64 * 1024, std.heap.page_size_max);
            const Page = [*]align(std.heap.page_size_min) u8;
    """)
    mapping(r)
    release(r)
    metadata(r)
    commit(r)
    decommit(r)
    protection(r)
    r.take("};")
    r.take("fn procStatusKb(comptime field: []const u8) !usize")
    r.skip_block()
    while r.pos < len(r.source):
        r.take("test")
        name, line = r.pop()
        require(name.startswith('"'), f"reservation.zig:{line}: expected test name")
        r.skip_block()
    for claim in r.claims:
        emit(*claim)
    return {
        "methods": r.methods,
        "uncovered": ["procStatusKb", "test blocks"],
        "external_preconditions": [
            "64-bit usize, 64 KiB granule. Page size 4, 16 or 64 KiB. page_size_min divides "
            "the actual page size and page_size_max is at most 64 KiB.",
            "Exclusive descriptor and mapping. A list pointer names its live Reservation.list. "
            "No stale pointers, duplicate owners, interfering accesses or conflicting remaps.",
            "Empty state or a page-aligned mapping with granule-multiple reserved extent, "
            "base + reserved fitting usize, writable page-multiple capacity <= reserved "
            "and both list length and dirty <= capacity. Unsupported platforms start empty.",
            "A successful anonymous mmap grants fresh storage. MAP_FIXED replaces exactly "
            "the requested tail. mprotect grants the requested permissions. Failed calls "
            "preserve the prior mapping and prefix. Whole-range munmap succeeds.",
        ],
        "limits": [
            "Per-method lifetime and bounds, conditional on OS, standard library, Zig layout "
            "and assertion behavior. No page residency, zero-content or OS failure-atomicity proof.",
            "The caller supplies valid owner transfers, revokes invalidated views and eventually "
            "unmaps the region. No whole-program release or concurrency guarantee.",
        ],
    }
