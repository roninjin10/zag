"""Source-directed byte range and cleanup obligations for Guillotine's Memory type.

The reader recognizes complete methods, including their signatures and error
exits. Each rule consumes the Zig it models. A checked addition contributes a
fact only on its success edge. Verification happens in the Zag arithmetic
backend, never by evaluating the guards with sample inputs here.
"""
from functools import lru_cache
import re

from .capture import require

USIZE = 2**64 - 1
U32 = 2**32 - 1
WORD = 32
HEADER = ["checkpoint <= " + str(U32), "total <= capacity", f"capacity <= {USIZE}"]
VIEW = HEADER + ["checkpoint <= total"]
LIMIT = [f"limit <= {U32}"]
ALLOCATOR = "allocator: std.mem.Allocator"
# Boolean fields are natural numbers. A valid header has at most one of
# the owned, reservation and inline modes. A borrowed header can have none.
MODES = ["enabled <= 1", "owns <= enabled", "owns + reserved + small <= 1"]

# Reject unrecognized lexical forms. In particular a quote, comment or
# delimiter cannot turn part of a different declaration into a checked body.
TOKEN = re.compile(r'//[^\n]*|[ \t\n]+|"(?:[^"\n\\]|\\[^\n])*"|'
                   r'[A-Za-z_0-9]+|\.\.\.?|\.\*|==|!=|<=|>=|<<|>>|'
                   r'[-+*](?:[|%]=?|=)|[{}()\[\];,.<>:=!&^|@?*+~%/-]')
PAIRS = {"(": ")", "[": "]", "{": "}"}
NEGATE = {"<": ">=", "<=": ">", ">": "<=", ">=": "<"}


def tokens(text):
    text = text.replace("\r\n", "\n")
    require("\r" not in text and "\0" not in text, "memory.zig: invalid character")
    pos, line = 0, 1
    while pos < len(text):
        m = TOKEN.match(text, pos)
        require(m, f"memory.zig:{line}: unsupported token {text[pos:pos+12]!r}")
        if not m[0].isspace() and not m[0].startswith("//"):
            yield m[0], line
        line += m[0].count("\n")
        pos = m.end()


@lru_cache(maxsize=256)
def pattern(text):
    return tuple(word for word, _ in tokens(text))


class Reader:
    def __init__(self, source):
        self.source = source
        self.pos = 0

    def peek(self):
        return self.source[self.pos][0] if self.pos < len(self.source) else ""

    def pop(self):
        require(self.peek(), "memory.zig: incomplete declaration")
        word, line = self.source[self.pos]
        self.pos += 1
        return word, line

    def read(self, text):
        captures = []
        for expected in pattern(text):
            word, line = self.pop()
            if expected == "NUMBER":
                ok = re.fullmatch(r"0|[1-9][0-9]{0,8}", word)
                captures.append(word)
            elif expected == "ORDER":
                ok = word in ("<", "<=", ">", ">=")
                captures.append(word)
            elif expected == "FLAG":
                ok = word in ("true", "false")
                captures.append(int(word == "true"))
            else:
                ok = word == expected
            require(ok, f"memory.zig:{line}: expected {expected!r}, found {word!r}")
        return captures

    def take(self, text):
        require(self.peek(), "memory.zig: incomplete declaration")
        line = self.source[self.pos][1]
        require(not self.read(text), "memory.zig: unused source operand")
        return line

    def group(self, opening):
        self.take(opening)
        stack = [PAIRS[opening]]
        while stack:
            word, line = self.pop()
            if word in PAIRS:
                stack.append(PAIRS[word])
            elif word in PAIRS.values():
                require(word == stack.pop(), f"memory.zig:{line}: mismatched delimiter")

    def function(self):
        start = self.pos
        for modifier in ("pub", "inline"):
            if self.peek() == modifier:
                self.pop()
        self.take("fn")
        name, line = self.pop()
        self.group("(")
        while self.peek() != "{":
            if self.peek() in ("[", "("):
                self.group(self.peek())
            else:
                word, n = self.pop()
                require(word not in (";", "}", "fn", ")", "]"), f"memory.zig:{n}: expected function body")
        self.group("{")
        return name, line, self.source[start:self.pos]


def definitions(raw):
    r = Reader(list(tokens(raw.decode("utf-8"))))
    r.take("""
        const std = @import("std");
        const builtin = @import("builtin");
        const invariant = @import("../internal/invariant.zig");
        pub const MemoryConfig = @import("memory_config.zig").MemoryConfig;
        const Reservation = @import("reservation.zig").Reservation;
    """)
    r.take(f"const WORD_SIZE = {WORD}; const WORD_SHIFT = 5; const WORD_MASK = {WORD - 1};")
    r.take("pub const MemoryError = error{ OutOfMemory, MemoryOverflow, OutOfBounds, };")
    functions = {}

    def collect():
        name, line, source = r.function()
        require(name not in functions, f"memory.zig:{line}: duplicate function {name}")
        functions[name] = (line, source)

    collect()
    collect()
    require(set(functions) == {"loadWordBigEndian", "storeWordBigEndian"},
            "memory.zig: expected both top-level word helpers")
    r.take("""
        pub fn Memory(config: MemoryConfig) type {
            config.validate();
            return struct {
                const Self = @This();
                pub const INITIAL_CAPACITY = config.initial_capacity;
                pub const MEMORY_LIMIT = config.memory_limit;
                pub const is_owned = config.owned;
                pub const is_flat = config.flat;
                const Flat = if (is_flat) struct { data: [*]u8, len: usize } else struct {};
                pub const inline_buffer_bytes: usize = 4096;
                pub const PoolOps = struct {
                    acquire: *const fn (*anyopaque) MemoryError!*std.ArrayList(u8),
                    release: *const fn (*anyopaque, *std.ArrayList(u8)) void,
                };
                pub const InlineBacking = struct {
                    list: std.ArrayList(u8), reservation: Reservation,
                    pool_ctx: ?*anyopaque = null, pool_ops: ?*const PoolOps = null,
                    buf: [inline_buffer_bytes]u8 align(32),
                };
                flat: Flat, checkpoint: u32, owns_buffer: bool, reserved: bool,
                inline_small: bool = false, buffer_ptr: *std.ArrayList(u8),
                pub const size_in_words: usize = 1 + (if (@sizeOf(usize) >= 8) @as(usize, 1) else 2)
                    + (if (is_flat) @as(usize, 2) else 0);
                comptime
    """)
    r.group("{")  # layout assertion
    while r.peek() != "}":
        collect()
    r.take("}; }")
    while r.peek():
        r.take("test")
        title, line = r.pop()
        require(title.startswith('"'), f"memory.zig:{line}: expected test title")
        r.group("{")
    return functions


class Method(Reader):
    def __init__(self, name, source):
        super().__init__(source)
        self.name = name
        self.claims = []

    def prove(self, line, kind, facts, goal):
        self.claims.append((self.name, line, kind, list(facts), goal))

    def span(self, line, kind, facts, start, end, bound):
        self.prove(line, kind + "-ordered", facts, f"{start} <= {end}")
        self.prove(line, kind + "-extent", facts, f"{end} <= {bound}")
        self.address(line, kind, facts, end, bound)

    def address(self, line, kind, facts, end, bound):
        self.prove(line, kind + "-address", facts + [f"base + ({bound}) <= {USIZE}"],
                   f"base + ({end}) <= {USIZE}")


class MemoryMethod(Method):
    def __init__(self, name, source):
        super().__init__(name, source)
        self.contracts = []

    def call(self, prefix, callee, tail):
        # Bind to the identifier even when Zig splits the statement over lines.
        self.take(prefix)
        return self.take(callee + tail)

    def contract(self, line, callee, requirement, *checks):
        self.contracts.append(dict(caller=self.name, callee=callee, line=line,
                                   requirement=requirement, checks=list(checks), same_line=True))


class Regions:
    def __init__(self, raw):
        self.functions = definitions(raw)
        self.checked = {}
        self.slice_guards = {}

    def method(self, name, signature):
        require(name in self.functions, f"memory.zig: missing function {name}")
        require(name not in self.checked, f"memory.zig: duplicate analysis of {name}")
        f = MemoryMethod(name, self.functions[name][1])
        self.checked[name] = f
        f.take(signature + " {")
        return f

    def finish(self, emit):
        # No partial stream escapes if a later declaration fails admission.
        missing = sorted(self.functions.keys() - self.checked.keys())
        require(not missing, f"memory.zig: unexpected methods {missing}")
        for f in self.checked.values():
            f.take("}")
            require(not f.peek() and f.claims, f"memory.zig: incomplete analysis of {f.name}")
        for f in self.checked.values():
            for claim in f.claims:
                emit(*claim)
        return {
            "methods": list(self.checked),
            "caller_contracts": [edge for f in self.checked.values() for edge in f.contracts],
            "uncovered": missing,
            "external_preconditions": PRECONDITIONS,
            "limits": LIMITS,
        }


class Duties:
    """Count outstanding releases for one allocation path, in acquisition order.

    For an owned ArrayList the header must stay live through list.deinit.
    Mapping and pool acquisitions each have one duty. A successful handoff
    cancels errdefers, while an error runs all registered handlers in reverse.
    """

    def __init__(self, method, *resources):
        self.f = method
        self.resources = resources
        self.handlers = []

    def errdefer(self, resource, call):
        # Absence and duplication both change the counts checked on error.
        while self.f.peek() == "errdefer":
            self.handlers.append((resource, self.f.take("errdefer " + call)))

    def failure(self, line, label):
        self.finish(line, label, [], 1, 0, reversed(self.handlers))

    def finish(self, line, label, facts, acquired, transferred, releases=()):
        used = dict.fromkeys(self.resources, 0)
        for name, at in releases:
            self.f.prove(at, f"{label}-{name}-live", facts, f"{used[name]} < {acquired}")
            # A release of the outer resource requires its inner resources
            # already closed. An inner release still needs a live parent.
            pos = self.resources.index(name)
            for parent in self.resources[:pos]:
                self.f.prove(at, f"{label}-{parent}-retained", facts, f"{used[parent]} < {acquired}")
            for child in self.resources[pos + 1:]:
                self.f.prove(at, f"{label}-{child}-closed", facts, f"{used[child]} == {acquired}")
            used[name] += 1
        for name, count in used.items():
            self.f.prove(line, f"{label}-{name}-balance", facts, f"{count} + {transferred} == {acquired}")


def ownership(regions):
    f = regions.method("ownsBuffer", "pub inline fn ownsBuffer(self: *const Self) bool")
    line = f.take("if (comptime !is_owned) return false;")
    f.prove(line, "disabled-no-owner", MODES + ["enabled == 0"], "owns == 0")
    line = f.take("return self.owns_buffer;")
    f.prove(line, "no-owned-backing-alias", MODES + ["enabled == 1", "owns != 0"],
            "reserved + small == 0")

    f = regions.method("deinit", f"pub fn deinit(self: *Self, {ALLOCATOR}) void")
    line = f.take("if (!self.ownsBuffer()) return;")
    # A unique token for this particular list and its header must correspond
    # to the incoming flag. The first two branches perform no pointer access.
    frame = MODES + ["token == owns"]
    f.prove(line, "borrowed-type-skip", frame + ["enabled == 0"], "token == 0")
    f.prove(line, "borrowed-instance-skip", frame + ["enabled == 1", "owns == 0"], "token == 0")
    active = frame + ["enabled == 1", "owns != 0"]
    f.prove(line, "unique-release", active, "token == 1")
    after, = f.read("self.owns_buffer = FLAG;")
    releases = []
    while f.peek() in ("self", "allocator"):
        if f.peek() == "self":
            at = f.take("self.buffer_ptr.deinit(allocator);")
            releases.append(("list", at))
        else:
            at = f.take("allocator.destroy(self.buffer_ptr);")
            releases.append(("header", at))
    Duties(f, "header", "list").finish(line, "deinit", active, "token", after, releases)
    f.prove(line, "second-call-skips", active, f"{after} == 0")


def constructors(regions):
    f = regions.method("view", """inline fn view(buffer_ptr: *std.ArrayList(u8), checkpoint: u32,
                        owns_buffer: bool, reserved: bool) Self""")
    f.take("""var self = Self{
                  .flat = if (comptime is_flat) .{ .data = buffer_ptr.items.ptr, .len = 0 } else .{},
                  .checkpoint = checkpoint, .owns_buffer = owns_buffer, .reserved = reserved,
                  .buffer_ptr = buffer_ptr,
              };""")
    line = f.take("self.sync(); return self;")
    f.prove(line, "synchronized-view", VIEW, "checkpoint + (total - checkpoint) == total")
    f.prove(line, "reservation-excludes-owner", MODES + ["reserved == 1"], "owns == 0")

    f = regions.method("init", f"pub fn init({ALLOCATOR}) !Self")
    f.take("if (is_owned) {")
    # create failure exits before acquiring anything. No fallible operation
    # occurs between successful create and initialization of the empty list.
    f.take("const buffer_ptr = try allocator.create(std.ArrayList(u8));")
    duties = Duties(f, "header", "list")
    duties.errdefer("header", "allocator.destroy(buffer_ptr);")
    f.take("buffer_ptr.* = std.ArrayList(u8).empty;")
    duties.errdefer("list", "buffer_ptr.deinit(allocator);")
    line = f.take("try buffer_ptr.ensureTotalCapacity(allocator, INITIAL_CAPACITY);")
    duties.failure(line, "capacity-error")
    line = f.call("return", "view", "")
    start, owner, reserved = f.read("(buffer_ptr, NUMBER, FLAG, FLAG);")
    duties.finish(line, "owned-return", [], 1, owner)
    f.prove(line, "owned-mode", ["enabled == 1"], f"{owner} + {reserved} <= enabled")
    f.prove(line, "initial-empty", [], f"{start} <= 0")
    f.contract(line, "view", "The checkpoint fits the empty list and only the owner receives both duties.",
               "initial-empty", "owned-mode", "owned-return-header-balance", "owned-return-list-balance")
    f.take('} else { @compileError("Cannot call init() on borrowed memory type. Use init_borrowed() instead."); }')

    f = regions.method("init_borrowed",
                       "pub fn init_borrowed(buffer_ptr: *std.ArrayList(u8), checkpoint: u32) !Self")
    line = f.call("return", "view", "")
    owner, reserved = f.read("(buffer_ptr, checkpoint, FLAG, FLAG);")
    f.prove(line, "caller-keeps-ownership", [], f"{owner} + {reserved} == 0")
    f.prove(line, "borrowed-extent", VIEW, "checkpoint + (total - checkpoint) <= capacity")
    f.contract(line, "view", "The borrowed suffix fits the supplied view and both backing flags are clear.",
               "borrowed-extent", "caller-keeps-ownership")

    f = regions.method("init_reserved", "pub fn init_reserved(buffer_ptr: *std.ArrayList(u8)) Self")
    line = f.call("return", "view", "")
    start, owner, reserved = f.read("(buffer_ptr, NUMBER, FLAG, FLAG);")
    f.prove(line, "reserved-borrow", [], f"{owner} == 0")
    f.prove(line, "reserved-mode", [], f"{reserved} == 1")
    f.prove(line, "whole-reservation", HEADER, f"{start} + total <= capacity")
    f.prove(line, "reservation-origin", [], f"{start} == 0")
    f.contract(line, "view", "The reserved view starts at zero and carries no ownership.",
               "reservation-origin", "reserved-borrow", "reserved-mode", "whole-reservation")

    config = ".initial_capacity = config.initial_capacity, .memory_limit = config.memory_limit, .owned = false,"
    f = regions.method("init_child", "pub fn init_child(self: *Self) !Memory(.{" + config + "})")
    f.take('if (comptime is_flat) @compileError("a flat Memory is its buffer\'s only user; it cannot have child views");')
    f.take("const BorrowedMemType = Memory(.{" + config + "});")
    line = f.take("return BorrowedMemType{ .flat = .{},")
    child, = f.read(".owns_buffer = FLAG, .reserved = self.reserved,")
    f.prove(line, "parent-keeps-ownership", MODES, f"owns + {child} == owns")
    f.prove(line, "borrowed-mode", MODES, f"{child} + reserved <= 1")
    line = f.take(""".checkpoint = std.math.cast(u32, self.buffer_ptr.*.items.len)
                          orelse return MemoryError.MemoryOverflow,
                      .buffer_ptr = self.buffer_ptr, };""")
    f.prove(line, "child-checkpoint-cast", LIMIT + ["total <= limit"], f"total <= {U32}")
    f.prove(line, "empty-child", ["child == total"], "total - child == 0")


def inline_constructor(regions, pooled):
    name = "init_inline_pooled" if pooled else "init_inline"
    args = "backing: *InlineBacking"
    if pooled:
        args += ", pool_ctx: *anyopaque, pool_ops: *const PoolOps,"
    f = regions.method(name, f"pub fn {name}({args}) Self")
    line = f.take("backing.list = std.ArrayList(u8).initBuffer(&backing.buf);")
    f.address(line, "inline-byte", ["index < 4096"], "index + 1", "4096")
    if pooled:
        f.take("backing.pool_ctx = pool_ctx; backing.pool_ops = pool_ops;")
    else:
        f.take("""backing.reservation = .{ .list = .empty, .reserved = 0 };
                  backing.pool_ctx = null; backing.pool_ops = null;""")
    line = f.take("return Self{")
    length, checkpoint, owner, reserved, small = f.read("""
        .flat = if (comptime is_flat) .{ .data = &backing.buf, .len = NUMBER } else .{},
        .checkpoint = NUMBER, .owns_buffer = FLAG, .reserved = FLAG, .inline_small = FLAG,
        .buffer_ptr = &backing.list,
    };""")
    f.prove(line, "inline-empty", [], f"{checkpoint} + {length} == 0")
    f.prove(line, "inline-borrow", [], f"{owner} + {reserved} == 0")
    f.prove(line, "inline-mode", [], f"{small} == 1")


def accessors(regions):
    f = regions.method("size", "pub fn size(self: *Self) usize")
    line = f.take("return self.size_internal();")
    f.prove(line, "relative-size", VIEW, "checkpoint + (total - checkpoint) == total")

    f = regions.method("resync", "pub fn resync(self: *Self) void")
    line = f.take("self.sync();")
    f.prove(line, "refreshed-end", VIEW, "checkpoint + (total - checkpoint) <= capacity")

    f = regions.method("get_buffer_ref", "pub inline fn get_buffer_ref(self: *Self) *std.ArrayList(u8)")
    line = f.take("return self.buffer_ptr;")
    borrowed = VIEW + ["index < total - checkpoint"]
    f.prove(line, "view-inside-loan", borrowed, "checkpoint + index < total")
    f.address(line, "borrowed-item", borrowed, "checkpoint + index + 1", "capacity")


def setters(regions, evm):
    suffix = "_evm" if evm else ""
    for kind, ty, size, rhs in (("byte", "u8", 1, "[_]u8{value}"),
                                ("u256", "u256", WORD, "u256_to_bytes(value)")):
        name = f"set_{kind}{suffix}"
        f = regions.method(name, f"pub fn {name}(self: *Self, {ALLOCATOR}, offset: usize, value: {ty}) !void")
        f.take(f"const bytes = {rhs};")
        line = f.call("try self.", "set_data" + suffix, "(allocator, offset, &bytes);")
        # On error the callee returns before the copy. On success its
        # destination covers the complete fixed-size local array.
        ok = VIEW + [f"offset + {size} <= total - checkpoint", f"index < {size}"]
        f.prove(line, "local-array-read", [f"index < {size}"], f"index + 1 <= {size}")
        f.prove(line, "local-array-copy", ok, "checkpoint + offset + index < total")
        f.address(line, "destination", ok, "checkpoint + offset + index + 1", "capacity")
        f.contract(line, "set_data" + suffix,
                   f"The local {size}-byte source covers each read. On success the destination fits the current view.",
                   "local-array-read", "local-array-copy", "destination-address")


def costs(regions):
    # No raw-buffer effect in these methods. Only the size projection,
    # rounding, shift bounds and linear arithmetic are checked here.
    f = regions.method("calculate_memory_cost", "fn calculate_memory_cost(words: u64) u64")
    line = f.take("if (words")
    op, threshold = f.read("ORDER NUMBER) { @branchHint(.unlikely); return std.math.maxInt(u64); }")
    factor, shift = f.read("return NUMBER * words + std.math.shr(u64, words * words, NUMBER);")
    f.prove(line, "linear-cost-term", [f"words {NEGATE[op]} {threshold}"], f"{factor} * words <= {USIZE}")
    f.prove(line, "cost-shift", [], f"{shift} < 64")

    f = regions.method("get_expansion_cost", "pub fn get_expansion_cost(self: *Self, new_size: usize) u64")
    f.take("""const new_size_u64 = @as(u64, new_size);
              const current_size = @as(u64, self.size_internal());
              if (new_size_u64 <= current_size) { @branchHint(.likely); return 0; }
              const new_size_rounded, const round_overflow = @addWithOverflow(new_size_u64, 31);
              if (round_overflow != 0) { @branchHint(.unlikely); return std.math.maxInt(u64); }""")
    line = f.take("const new_words = std.math.shr(u64, new_size_rounded, 5);")
    ok = LIMIT + VIEW + ["total <= limit", "requested > total - checkpoint", f"requested + 31 <= {USIZE}"]
    f.prove(line, "current-rounded", ok, f"(total - checkpoint) + 31 <= {USIZE}")
    line = f.take("const current_words = std.math.shr(u64, current_size + 31, 5);")
    f.prove(line, "rounded-order", ok, "((total - checkpoint) + 31) // 32 <= (requested + 31) // 32")
    f.take("""const new_cost = calculate_memory_cost(new_words);
              const current_cost = calculate_memory_cost(current_words);
              return new_cost - current_cost;""")


def limbs(regions, load):
    name = "loadWordBigEndian" if load else "storeWordBigEndian"
    head = "bytes: *const [WORD_SIZE]u8) u256" if load else "bytes: *[WORD_SIZE]u8, value: u256) void"
    f = regions.method(name, f"pub inline fn {name}({head}")
    previous = "0"
    for i in (3, 2, 1, 0):
        line = f.take(f"const limb{i} = std.mem.bigToNative(u64, @bitCast(bytes" if load else "bytes")
        lo, hi = f.read("[NUMBER..NUMBER].*")
        if load:
            f.take("));")
        else:
            shift = f" >> {i * 64}" if i else ""
            f.take(f"= @bitCast(std.mem.nativeToBig(u64, @truncate(value{shift})));")
        # The four u64 spans must form an exact partition. An arbitrary
        # byte of each limb must also fit the enclosing word.
        f.prove(line, "limb-contiguous", [], f"{lo} == {previous}")
        f.prove(line, "limb-width", [], f"{lo} + 8 == {hi}")
        f.prove(line, "limb-access", ["index < 8"], f"{lo} + index < {WORD}")
        f.address(line, "limb", ["index < 8"], f"{lo} + index + 1", WORD)
        previous = hi
    f.prove(line, "word-covered", [], f"{previous} == {WORD}")
    if load:
        f.take("""return (@as(u256, limb3) << 192) | (@as(u256, limb2) << 128) |
                         (@as(u256, limb1) << 64) | @as(u256, limb0);""")


def pointers(regions, word):
    name, width, result = ("word", WORD, "*[WORD_SIZE]u8") if word else ("byte", 1, "*u8")
    args = "(self: *const Self, offset: u256)"
    f = regions.method(name + "_in_bounds", f"pub inline fn {name}_in_bounds{args} bool")
    flat = f.take("if (comptime is_flat) return offset")
    rel, = f.read("ORDER self.flat.len")
    size = "(total - checkpoint)"
    if word:
        f.take("-| (WORD_SIZE - 1)")
        size += f" - {width - 1}"
    f.take("; const items = self.buffer_ptr.*.items; const checkpoint_usize = @as(usize, self.checkpoint);")
    guard = f.take("if (items.len")
    fail, = f.read("ORDER checkpoint_usize")
    minimum = "checkpoint"
    if word:
        f.take("+ WORD_SIZE")
        minimum += f" + {width}"
        f.prove(guard, "guard-no-overflow", HEADER, f"{minimum} <= {USIZE}")
    f.take(") return false;")
    success = [f"total {NEGATE[fail]} {minimum}"]
    f.prove(guard, "subtraction-defined", success, f"{minimum} <= total")
    normal = f.take("return offset")
    op, = f.read("ORDER items.len - checkpoint_usize")
    difference = "total - checkpoint"
    if word:
        f.take("- WORD_SIZE")
        difference += f" - {width}"
    f.take(";")
    paths = [("flat", flat, [f"offset {rel} {size}"]),
             ("buffer", normal, success + [f"offset {op} {difference}"])]
    contract = f"offset + {width} <= total - checkpoint"
    for path, line, facts in paths:
        f.prove(line, path + "-accepted", facts, contract)

    f = regions.method(name + "_ptr_unchecked", f"pub inline fn {name}_ptr_unchecked{args} {result}")
    cast = f.take("const offset_usize: usize = @truncate(offset);")
    active = HEADER + [contract]
    f.prove(cast, "truncate-exact", active, f"offset <= {USIZE}")
    if word:
        a = f.take("if (comptime is_flat) return @ptrCast(self.flat.data + offset_usize);")
        b = f.take("return @ptrCast(self.buffer_ptr.*.items.ptr + @as(usize, self.checkpoint) + offset_usize);")
    else:
        a = f.take("if (comptime is_flat) return &self.flat.data[offset_usize];")
        b = f.take("return &self.buffer_ptr.*.items.ptr[@as(usize, self.checkpoint) + offset_usize];")
    for path, line in (("flat", a), ("buffer", b)):
        f.prove(line, path + "-extent", active, f"checkpoint + offset + {width} <= total")
        f.address(line, path, active, f"checkpoint + offset + {width}", "capacity")
    f.prove(b, "checkpoint-add", active, f"checkpoint + offset <= {USIZE}")

    f = regions.method(name + "_ptr_in_bounds", f"pub inline fn {name}_ptr_in_bounds{args} ?{result}")
    f.take(f"if (!self.{name}_in_bounds(offset)) return null;")
    line = f.call("return self.", name + "_ptr_unchecked", "(offset);")
    for path, _, facts in paths:
        f.prove(line, path + "-requires", HEADER + facts, contract)
        f.prove(line, path + "-call", HEADER + facts, f"checkpoint + offset + {width} <= total")
        f.prove(line, path + "-truncate", HEADER + facts, f"offset <= {USIZE}")
    f.contract(line, name + "_ptr_unchecked",
               f"Both accepted paths establish {contract} and lossless truncation on the unchanged view.",
               "flat-requires", "buffer-requires", "flat-call", "buffer-call", "flat-truncate", "buffer-truncate")


def sizes(regions):
    f = regions.method("sync", "inline fn sync(self: *Self) void")
    f.take("""if (comptime !is_flat) return;
              const items = self.buffer_ptr.items;
              const checkpoint_usize = @as(usize, self.checkpoint);
              if (items.len <= checkpoint_usize) {""")
    line = f.take("self.flat = .{ .data = items.ptr, .len = 0 }; return; }")
    f.prove(line, "empty-view", ["total <= checkpoint"], "total - checkpoint == 0")
    line = f.take("self.flat = .{ .data = items.ptr + checkpoint_usize, .len = items.len - checkpoint_usize };")
    f.prove(line, "base-within-items", ["total > checkpoint"], "checkpoint < total")
    f.prove(line, "flat-end", ["total > checkpoint"], "checkpoint + (total - checkpoint) == total")

    f = regions.method("size_internal", "inline fn size_internal(self: *const Self) usize")
    f.take("""if (comptime is_flat) return self.flat.len;
              const total = self.buffer_ptr.*.items.len;
              const checkpoint_usize = @as(usize, self.checkpoint);""")
    line = f.take("if (total <= checkpoint_usize) return 0;")
    f.prove(line, "empty-size", ["total <= checkpoint"], "total - checkpoint == 0")
    line = f.take("return total - checkpoint_usize;")
    f.prove(line, "size-subtraction", ["total > checkpoint"], "checkpoint <= total")


def slices(regions, internal):
    prefix = "inline fn get_slice_internal(self: *const Self" if internal else "pub fn get_slice(self: *Self"
    name = "get_slice_internal" if internal else "get_slice"
    f = regions.method(name, prefix + ", offset: usize, len: usize) MemoryError![]const u8")
    f.take("""const offset_usize = offset; const len_usize = len;
              const end, const end_overflow = @addWithOverflow(offset_usize, len_usize);
              if (end_overflow != 0 or end""")
    fail, = f.read("ORDER self.size_internal())")
    regions.slice_guards[name] = NEGATE[fail]
    f.take("""{ @branchHint(.unlikely); return MemoryError.OutOfBounds; }
              const checkpoint_usize = @as(usize, self.checkpoint);""")
    ok = VIEW + [f"offset + size <= {USIZE}", f"offset + size {NEGATE[fail]} total - checkpoint"]
    start = f.take("const start_idx = checkpoint_usize + offset_usize;")
    f.prove(start, "start-no-overflow", ok, f"checkpoint + offset <= {USIZE}")
    line = f.take("return self.buffer_ptr.*.items[start_idx .. start_idx + len_usize];")
    f.prove(line, "end-no-overflow", ok, f"checkpoint + offset + size <= {USIZE}")
    f.span(line, "slice", ok, "checkpoint + offset", "checkpoint + offset + size", "total")


def rounded(size):
    # With a successful addWithOverflow, clearing the low 5 bits is
    # division by the word size followed by multiplication.
    return f"(({size} + {WORD - 1}) // {WORD}) * {WORD}"


def rounding(size):
    return [f"{size} + {WORD - 1} <= {USIZE}", f"aligned == {rounded(size)}"]


def checked_total():
    return [f"checkpoint + aligned <= {USIZE}", "checkpoint + aligned <= limit"]


def growth_call(f, line, callee, request, *, facts=()):
    """Instantiate the successful returns of the admitted growth bodies.

    'before' is the old items.len. A reserve can move the allocation. Carry
    only the new length to the consumer, never a pointer or an old capacity.
    """
    checks = []
    entry = list(facts)
    actual = request
    if callee != "growBuffer":
        actual = "end"
        entry += [f"end == {request}", f"{request} <= {USIZE}"]
        f.prove(line, "call-end-fits", entry, f"end <= {USIZE}")
        checks.append("call-end-fits")
    bound = f"checkpoint + {request} <= total"
    if callee == "ensure_capacity":
        flat = ["checkpoint <= before", "end <= before - checkpoint", "total == before"]
        f.prove(line, "call-flat-return", entry + flat, bound)
        checks.append("call-flat-return")
    # Neither a failed addition nor a failed reserve supplies a return fact.
    safe = entry + rounding(actual) + checked_total()
    for path, branch in (("covered", ["checkpoint + aligned <= before", "total == before"]),
                         ("expanded", ["checkpoint + aligned > before", "total == checkpoint + aligned"])):
        kind = "call-" + path
        f.prove(line, kind, safe + branch, bound)
        checks.append(kind)
    f.contract(line, callee, f"On each successful return the list covers {request} bytes past the checkpoint.", *checks)
    return bound


def fast_growth(regions, word):
    name = "growWithinCapacityForWordWrite" if word else "growWithinCapacityZeroed"
    arg = "offset" if word else "end"
    f = regions.method(name, f"pub inline fn {name}(self: *Self, {arg}: usize) bool")
    f.take("""if (comptime !is_flat) return false;
              if (self.checkpoint != 0) return false;""")
    if word:
        f.take("""const end, const overflow = @addWithOverflow(offset, WORD_SIZE);
                  if (overflow != 0 or end > MEMORY_LIMIT) return false;""")
        end = f"offset + {WORD}"
    else:
        f.take("if (end > MEMORY_LIMIT) return false;")
        end = "requested"
    f.take("""const rounded, const round_ov = @addWithOverflow(end, WORD_MASK);
              if (round_ov != 0) return false;""")
    line = f.take("const new_len = rounded & ~@as(usize, WORD_MASK);")
    safe = [f"{end} + {WORD - 1} <= {USIZE}", f"aligned == {rounded(end)}"]
    f.prove(line, "round-up", safe, f"{end} <= aligned")
    f.prove(line, "rounded-fits", safe, f"aligned <= {USIZE}")
    f.take("if (new_len > MEMORY_LIMIT or new_len > self.buffer_ptr.capacity) return false;")
    f.take("const old_len = self.flat.len; if (new_len > old_len) {")
    growth = ["aligned <= capacity", "aligned > total", "horizon <= aligned"]
    if word:
        f.take("""const data = self.flat.data; const hz = self.zeroHorizon(new_len);
                  const gap_end = @min(offset, hz); if (gap_end > old_len) {""")
        gap = growth + ["gapend <= offset", "gapend <= horizon", "gapend > total"]
        line = f.take("const gap = gap_end - old_len;")
        f.prove(line, "gap-subtraction", gap, "total <= gapend")
        for opening in ("if", "} else if"):
            f.take(opening)
            size, = f.read("(gap == NUMBER) {")
            line = f.take("@memset")
            count, = f.read("(data[old_len..][0..NUMBER], 0);")
            branch = gap + [f"gapend - total == {size}"]
            f.prove(line, "fixed-gap-zero", branch, f"total + {count} == gapend")
            f.prove(line, "fixed-gap-write", branch, f"total + {count} <= capacity")
            f.address(line, "fixed-gap", branch, f"total + {count}", "capacity")
        f.take("} else {")
        line = f.take("@memset(data[old_len..gap_end], 0);")
        f.span(line, "gap", gap, "total", "gapend", "capacity")
        f.take("} }")
        line = f.take("if (end < hz) @memset(data[end..hz], 0);")
        f.span(line, "tail", growth + [f"{end} < horizon"], end, "horizon", "capacity")
    else:
        f.take("const hz = self.zeroHorizon(new_len);")
        line = f.take("if (old_len < hz) @memset(self.flat.data[old_len..hz], 0);")
        f.span(line, "zero", growth + ["total < horizon"], "total", "horizon", "capacity")
    line = f.take("self.buffer_ptr.items.len = new_len; self.flat.len = new_len; }")
    f.prove(line, "monotone", ["aligned > total"], "total <= aligned")
    line = f.take("return true;")
    f.prove(line, "already-covered", safe + ["aligned <= total"], f"{end} <= total")
    f.prove(line, "newly-covered", safe + ["aligned <= capacity"], f"{end} <= capacity")


def capacity(regions):
    f = regions.method("zeroHorizon", "inline fn zeroHorizon(self: *const Self, limit: usize) usize")
    line = f.take("if (self.reserved) return @min(limit, Reservation.of(self.buffer_ptr).dirty);")
    f.take("return limit;")
    # The limit operand is already the bound. Check the other min branch.
    f.prove(line, "dirty-horizon", ["dirty < requested"], "dirty <= requested")

    f = regions.method("ensure_capacity",
                       f"pub inline fn ensure_capacity(self: *Self, {ALLOCATOR}, new_size: usize) !void")
    line = f.take("if (comptime is_flat) { if (new_size <= self.flat.len) return; }")
    f.prove(line, "flat-fast-return", VIEW + ["requested <= total - checkpoint"],
            "checkpoint + requested <= total")
    line = f.call("try self.", "growBuffer", "(allocator, new_size);")
    covered = growth_call(f, line, "growBuffer", "requested")
    f.take("self.sync();")
    line = f.take('invariant.assert(self.size_internal() >= new_size, "Memory.ensure_capacity: size < requested");')
    f.prove(line, "refreshed-size", [covered], "requested <= total - checkpoint")
    line = f.take('invariant.assert(self.size_internal() <= MEMORY_LIMIT, "Memory.ensure_capacity: size > limit");')
    f.prove(line, "refreshed-limit", ["total <= limit"], "total - checkpoint <= limit")


def grow(regions, zero):
    name = "growBuffer" if zero else "extendUninit"
    result = "void" if zero else "?usize"
    f = regions.method(name, f"inline fn {name}(self: *Self, {ALLOCATOR}, new_size: usize) !{result}")
    f.take(f"""const checkpoint_usize = @as(usize, self.checkpoint);
               const rounded, const round_overflow = @addWithOverflow(new_size, {WORD - 1});
               if (round_overflow != 0) {{
                   @branchHint(.unlikely); return MemoryError.MemoryOverflow;
               }}""")
    line = f.take(f"const new_size_usize = rounded & ~@as(usize, {WORD - 1});")
    safe = rounding("requested")
    f.prove(line, "round-up", safe, "requested <= aligned")
    f.prove(line, "rounded-fits", safe, f"aligned <= {USIZE}")
    f.take("""const required_total, const total_overflow = @addWithOverflow(checkpoint_usize, new_size_usize);
              if (total_overflow != 0 or required_total > MEMORY_LIMIT) {
                  @branchHint(.unlikely); return MemoryError.MemoryOverflow;
              }
              const old_len = self.buffer_ptr.*.items.len;""")
    ok = safe + checked_total()
    line = f.take("if (required_total <= old_len) return" + (";" if zero else " null;"))
    f.prove(line, "already-covered", ok + ["checkpoint + aligned <= total"], "checkpoint + requested <= total")
    expanding = ok + ["checkpoint + aligned > total"]
    if zero:
        f.take("if (required_total > self.buffer_ptr.*.capacity) {")
    reserve = f.call("try self.", "reserveTotal", "(allocator, required_total);")
    # extendUninit also calls reserveTotal when the old capacity suffices.
    at_call = expanding + (["checkpoint + aligned > capacity"] if zero else [])
    f.prove(reserve, "reserve-preserves", at_call, "total <= checkpoint + aligned")
    f.prove(reserve, "reserve-covers", at_call, "checkpoint + requested <= checkpoint + aligned")
    f.prove(reserve, "reserve-limit", at_call + LIMIT, f"checkpoint + aligned <= {U32}")
    f.contract(reserve, "reserveTotal",
               "The rounded absolute request covers the old bytes and the requested suffix and fits u32.",
               "reserve-preserves", "reserve-covers", "reserve-limit")
    if zero:
        f.take("}")
    line = f.take("self.buffer_ptr.*.items.len = required_total;")
    # Whether already sufficient or returned successfully from reserveTotal,
    # capacity now denotes the extent of the current (possibly moved) storage.
    live = expanding + ["checkpoint + aligned <= capacity"]
    f.prove(line, "newly-covered", live, "checkpoint + requested <= checkpoint + aligned")
    f.prove(line, "requested-fits", live, "checkpoint + requested <= capacity")
    if zero:
        f.take("const zero_end = self.zeroHorizon(required_total); if (old_len < zero_end) {")
        line = f.take("@memset(self.buffer_ptr.*.items[old_len..zero_end], 0);")
        f.span(line, "zero", ["horizon <= checkpoint + aligned", "total < horizon"],
               "total", "horizon", "checkpoint + aligned")
        f.take("}")
    else:
        f.take("""invariant.assert(self.buffer_ptr.*.items.len <= MEMORY_LIMIT, "extendUninit: len > MEMORY_LIMIT");
                  invariant.assert(self.buffer_ptr.*.items.len <= self.buffer_ptr.*.capacity, "extendUninit: len > cap");""")
        line = f.take('invariant.assert((self.buffer_ptr.*.items.len - checkpoint_usize) % WORD_SIZE == 0, "extendUninit: align");')
        f.prove(line, "word-multiple", safe,
                f"checkpoint + aligned - checkpoint == ((requested + {WORD - 1}) // {WORD}) * {WORD}")
        f.take("return old_len;")


def reserve(regions):
    signature = f"(self: *Self, {ALLOCATOR}, required_total: usize) !void"
    f = regions.method("reserveTotal", "inline fn reserveTotal" + signature)
    f.take("""if (required_total <= self.buffer_ptr.*.capacity) return;
              if (self.reserved) return Reservation.commit(self.buffer_ptr, required_total);
              if (self.inline_small) { @branchHint(.cold);""")
    line = f.call("return self.", "upgradeInline", "(allocator, required_total);")
    upgrading = HEADER + MODES + ["requested > capacity", "reserved == 0", "small == 1", "capacity <= 4096"]
    f.prove(line, "upgrade-space", upgrading, "total < requested")
    f.prove(line, "upgrade-source", upgrading, "total <= 4096")
    f.prove(line, "upgrade-borrow", upgrading, "owns == 0")
    f.contract(line, "upgradeInline",
               "The borrowed inline contents fit the inline array and the requested destination.",
               "upgrade-source", "upgrade-space", "upgrade-borrow")
    f.take("} return self.buffer_ptr.*.ensureTotalCapacity(allocator, required_total);")

    f = regions.method("upgradeInline", "fn upgradeInline" + signature)
    f.take("""const backing: *InlineBacking = @alignCast(@fieldParentPtr("list", self.buffer_ptr));
              const old_len = backing.list.items.len;
              invariant.assert(self.inline_small and !self.reserved, "upgradeInline: expected inline memory");
              invariant.assert(old_len <= inline_buffer_bytes, "upgradeInline: old_len > inline_buffer_bytes");
              if (backing.pool_ops) |ops| {
                  const ctx = backing.pool_ctx.?; const pooled = try ops.acquire(ctx);""")
    pool = Duties(f, "pool")
    pool.errdefer("pool", "ops.release(ctx, pooled);")
    line = f.take("try Reservation.commit(pooled, required_total);")
    pool.failure(line, "commit-error")
    mapping = Duties(f, "mapping")
    inline = MODES + ["small == 1"]
    old = ["total <= capacity", "capacity <= 4096", "requested > capacity", "requested <= extent"]
    for dest, label in (("pooled.items.ptr", "pool"), ("res.list.items.ptr", "mapping"), ("grown", "heap")):
        line = f.take(f"if (old_len > 0) @memcpy({dest}[0..old_len], backing.buf[0..old_len]);")
        f.prove(line, label + "-source", old, "total <= 4096")
        f.prove(line, label + "-destination", old, "total <= extent")
        if label == "pool":
            line = f.take("pooled.items.len = old_len; self.buffer_ptr = pooled;")
            small, reserved = f.read("self.inline_small = FLAG; self.reserved = FLAG; return; }")
            pool.finish(line, "pooled-return", inline, 1, reserved)
            f.prove(line, "pool-backed-borrow", inline, f"owns + {small} == 0")
            f.take("""const use_reservation = comptime (Reservation.supported and MEMORY_LIMIT <= 64 * 1024 * 1024);
                  if (comptime use_reservation) {""")
            line = f.take("const reserve_size = std.mem.alignForward(usize, MEMORY_LIMIT + 1, Reservation.granule);")
            f.prove(line, "mapping-size", LIMIT, f"limit + 1 <= {USIZE}")
            f.take("var res = try Reservation.map(reserve_size);")
            mapping.errdefer("mapping", "res.unmap();")
            line = f.take("try Reservation.commit(&res.list, required_total);")
            mapping.failure(line, "commit-error")
        elif label == "mapping":
            line = f.take("""res.list.items.len = old_len; backing.reservation = res;
                            self.buffer_ptr = &backing.reservation.list;""")
            small, reserved = f.read("self.inline_small = FLAG; self.reserved = FLAG; return; }")
            mapping.finish(line, "mapped-return", inline, 1, reserved)
            f.prove(line, "mapping-backed-borrow", inline, f"owns + {small} == 0")
            f.take("const grown = try allocator.alloc(u8, @max(required_total, inline_buffer_bytes * 2));")
        else:
            line = f.take("""backing.list = std.ArrayList(u8).initBuffer(grown);
                             backing.list.items.len = old_len;""")
            small, = f.read("self.inline_small = FLAG;")
            # The frame owns the upgraded allocation. Memory.deinit must
            # still treat this instance as borrowed.
            f.prove(line, "heap-backed-borrow", inline, f"owns + reserved + {small} == 0")


def padded_copy(regions):
    f = regions.method("copyPaddedGrowing", f"""pub inline fn copyPaddedGrowing(
        self: *Self, {ALLOCATOR}, dest: usize, source: []const u8, source_offset: usize, length: usize,
    ) !void""")
    f.take("""if (length == 0) return;
              const end, const end_overflow = @addWithOverflow(dest, length);
              if (end_overflow != 0) { @branchHint(.unlikely); return MemoryError.MemoryOverflow; }""")
    line = f.call("if (try self.", "extendUninit", "(allocator, end)) |old_len| {")
    covered = growth_call(f, line, "extendUninit", "dest + size", facts=["size > 0"])
    f.take("""self.sync();
                  const items = self.buffer_ptr.*.items;
                  const hz = self.zeroHorizon(items.len);""")
    # Both the null and successful growth returns establish this extent.
    target = VIEW + ["size > 0", f"dest + size <= {USIZE}", covered]
    line = f.take("const start = @as(usize, self.checkpoint) + dest;")
    f.prove(line, "start-no-overflow", target, f"checkpoint + dest <= {USIZE}")
    line = f.take("const tail = @max(start + length, old_len);")
    f.prove(line, "tail-no-overflow", target, f"checkpoint + dest + size <= {USIZE}")
    f.take("const gap_end = @min(start, hz);")
    line = f.take("if (gap_end > old_len) @memset(items[old_len..gap_end], 0);")
    f.span(line, "gap", ["gapend > old", "gapend <= horizon", "horizon <= total"], "old", "gapend", "total")
    line = f.take("if (tail < hz) @memset(items[tail..hz], 0);")
    f.span(line, "tail", ["tail < horizon", "horizon <= total"], "tail", "horizon", "total")
    f.take("}")
    line = f.take("const target = self.buffer_ptr.*.items[@as(usize, self.checkpoint) + dest ..][0..length];")
    f.prove(line, "target-base", target, "checkpoint + dest <= total")
    f.prove(line, "target-size", target, "size <= total - (checkpoint + dest)")
    line = f.take("const copied = if (source_offset < source.len) @min(source.len - source_offset, length) else 0;")
    f.prove(line, "source-subtraction", ["src < available"], "src <= available")
    line = f.take("if (copied != 0) @memmove(target[0..copied], source[source_offset..][0..copied]);")
    copied = ["src < available", "count <= available - src", "count <= size"]
    f.prove(line, "source-read", copied, "src + count <= available")
    f.prove(line, "target-write", copied + target, "checkpoint + dest + count <= total")
    f.address(line, "source", copied, "src + count", "available")
    f.address(line, "target", copied + target, "checkpoint + dest + count", "total")
    line = f.take("if (copied != length) @memset(target[copied..], 0);")
    f.prove(line, "padding", copied + ["count != size"], "count < size")
    f.prove(line, "empty-source-padding", ["size > 0"], "0 < size")


def writes(regions, evm):
    name = "set_data_evm" if evm else "set_data"
    f = regions.method(name, f"pub fn {name}(self: *Self, {ALLOCATOR}, offset: usize, data: []const u8) !void")
    f.take("""const offset_usize = offset;
              const end, const end_overflow = @addWithOverflow(offset_usize, data.len);
              if (end_overflow != 0) { @branchHint(.unlikely); return MemoryError.MemoryOverflow; }""")
    line = f.call("try self.", "ensure_capacity", "(allocator, end);")
    covered = growth_call(f, line, "ensure_capacity", "offset + size")
    f.take("const checkpoint_usize = @as(usize, self.checkpoint);")
    line = f.take("const start_idx = checkpoint_usize + offset_usize;")
    ok = VIEW + [f"offset + size <= {USIZE}", covered]
    f.prove(line, "start-no-overflow", ok, f"checkpoint + offset <= {USIZE}")
    f.prove(line, "end-no-overflow", ok, f"checkpoint + offset + size <= {USIZE}")
    dst = "self.buffer_ptr.*.items[start_idx .. start_idx + data.len]"
    if evm:
        f.take("if (config.vector_length > 1) { if (data.len >= config.vector_length * 4) {")
        line = f.take(f"const dst = {dst};")
        f.span(line, "vector-destination", ok, "checkpoint + offset", "checkpoint + offset + size", "total")
        f.take("""const dst_addr = @intFromPtr(dst.ptr);
                  const src_addr = @intFromPtr(data.ptr);
                  const alignment_ok = (dst_addr % @alignOf(@Vector(config.vector_length, u8))) == 0 and
                      (src_addr % @alignOf(@Vector(config.vector_length, u8))) == 0;
                  if (alignment_ok) {
                      const VectorType = @Vector(config.vector_length, u8);
                      var i: usize = 0;""")
        line = f.take("while (i + config.vector_length")
        guard, = f.read("ORDER data.len) : (i += config.vector_length) {")
        # Establish and preserve i <= size. Use the live view's limit for
        # the addition in the guard itself, even on the loop's last test.
        loop = ok + LIMIT + ["total <= limit", "width > 1", "size >= width * 4"]
        f.prove(line, "loop-entry", loop, "0 <= size")
        loop += ["index <= size"]
        f.prove(line, "loop-test", loop, f"index + width <= {USIZE}")
        step = loop + [f"index + width {guard} size"]
        f.prove(line, "loop-preservation", step, "index + width <= size")
        f.prove(line, "loop-progress", step, "index < index + width")
        line = f.take("const src_vec: VectorType = data[i..][0..config.vector_length].*;")
        f.prove(line, "vector-read", step, "width <= size - index")
        f.address(line, "vector-read", step, "index + width", "size")
        line = f.take("const dst_ptr: *VectorType = @ptrCast(@alignCast(dst.ptr + i));")
        f.prove(line, "vector-pointer", step, "checkpoint + offset + index < total")
        line = f.take("dst_ptr.* = src_vec; }")
        f.prove(line, "vector-write", step, "checkpoint + offset + index + width <= total")
        f.address(line, "vector-write", step, "checkpoint + offset + index + width", "total")
        line = f.take("if (i < data.len) { @memcpy(dst[i..], data[i..]); }")
        f.prove(line, "remainder-copy", loop + ["index < size"],
                "checkpoint + offset + index + (size - index) <= total")
    # The three scalar arms have identical byte bounds. Consume each, even
    # when a particular target folds its configuration branch at comptime.
    for _ in range(3 if evm else 1):
        if evm:
            f.take("} else {")
        line = f.take(f"@memcpy({dst}, data);")
        f.span(line, "copy", ok, "checkpoint + offset", "checkpoint + offset + size", "total")
        if evm:
            f.take("}")


def read_slice(regions, f, *, grown=None):
    callee = "get_slice" if grown is None else "get_slice_internal"
    line = f.call("const slice = try self.", callee, "(offset,")
    size, = f.read("NUMBER);")
    end = f"offset + {size}"
    guard = f"{end} {regions.slice_guards[callee]} total - checkpoint"
    fits = f"{end} <= {USIZE}"
    # Public get_slice may reject any out-of-range input. The EVM reader
    # has already grown the view, so it must also establish both checks.
    checks = ["returned-slice"]
    if grown is not None:
        f.prove(line, "slice-add", VIEW + [grown], fits)
        f.prove(line, "slice-guard", VIEW + [grown], guard)
        checks += ["slice-add", "slice-guard"]
    ok = VIEW + [fits, guard]
    f.prove(line, "returned-slice", ok, f"checkpoint + {end} <= total")
    f.contract(line, callee, f"The {size}-byte slice at offset fits the view " +
               ("on success." if grown is None else "after successful growth, including the slice guards."), *checks)
    return size, ok


def word_read(f, size, facts):
    line = f.call("return", "bytes_to_u256", "(slice);")
    f.prove(line, "word-slice", facts, f"checkpoint + offset + {WORD} <= total")
    f.prove(line, "whole-word", [], f"{size} == {WORD}")
    f.contract(line, "bytes_to_u256", "The returned slice supplies one complete word.",
               "word-slice", "whole-word")


def conversions(regions):
    f = regions.method("bytes_to_u256", "fn bytes_to_u256(bytes: []const u8) u256")
    f.take("if (bytes.len != WORD_SIZE) { var result: u256 = 0;")
    line = f.take("for (bytes) |byte| result = std.math.shl(u256, result, 8) | byte;")
    f.prove(line, "byte-iteration", ["index < size"], "index + 1 <= size")
    f.take("return result; }")
    line = f.call("return", "loadWordBigEndian", "(bytes[0..WORD_SIZE]);")
    f.prove(line, "word-read", [f"size == {WORD}"], f"{WORD} <= size")
    f.contract(line, "loadWordBigEndian", "The non-fallback slice contains 32 bytes.", "word-read")

    f = regions.method("u256_to_bytes", "fn u256_to_bytes(value: u256) [WORD_SIZE]u8")
    f.take("var bytes: [WORD_SIZE]u8 = undefined;")
    line = f.take("storeWordBigEndian(&bytes, value); return bytes;")
    f.prove(line, "local-write", [f"index < {WORD}"], f"index + 1 <= {WORD}")
    f.contract(line, "storeWordBigEndian", "Each word byte fits the local output array.", "local-write")

    f = regions.method("get_byte", "pub fn get_byte(self: *Self, offset: usize) !u8")
    size, _ = read_slice(regions, f)
    line = f.take("return slice")
    idx, = f.read("[NUMBER];")
    f.prove(line, "slice-index", [], f"{idx} < {size}")

    f = regions.method("get_u256", "pub fn get_u256(self: *Self, offset: usize) !u256")
    word_read(f, *read_slice(regions, f))

    f = regions.method("get_u256_evm", f"pub fn get_u256_evm(self: *Self, {ALLOCATOR}, offset: usize) !u256")
    f.take("""const end, const end_overflow = @addWithOverflow(offset, @as(usize, WORD_SIZE));
              if (end_overflow != 0) { @branchHint(.unlikely); return MemoryError.MemoryOverflow; }""")
    line = f.call("try self.", "ensure_capacity", "(allocator, end);")
    grown = growth_call(f, line, "ensure_capacity", f"offset + {WORD}")
    word_read(f, *read_slice(regions, f, grown=grown))


def clear(regions):
    f = regions.method("clear", "pub fn clear(self: *Self) void")
    f.take("""if (self.reserved) {
                  const res = Reservation.of(self.buffer_ptr);
                  res.dirty = @max(res.dirty, self.buffer_ptr.*.items.len);
              }
              if (self.ownsBuffer()) {
                  self.buffer_ptr.*.items.len = 0; self.checkpoint = 0;
              } else {""")
    line = f.take("self.checkpoint = @as(u32, @intCast(self.buffer_ptr.*.items.len));")
    f.prove(line, "checkpoint-cast", LIMIT + ["total <= limit"], f"total <= {U32}")
    f.take("} self.sync();")


PRECONDITIONS = [
    "64-bit usize. The configured memory limit fits u32. For live views checkpoint <= items.len <= limit "
    "and items.len <= capacity. Each byte extent, including its end address, fits usize.",
    "Self remains live. Until release or transfer, keep the list and backing live and aligned. "
    "A flat view is synchronized before use. Exclude interfering changes, initialize bytes before "
    "reads, grant writes exclusive access and retire pointers and slices on invalidation.",
    "The owns_buffer flag represents a unique release right for this list and header with the "
    "original allocator. Only an owned type may carry that right. Ownership, inline and reserved "
    "modes are mutually exclusive. Do not use a released buffer. Repeat deinit requires a live Self.",
    "Borrowed, child, reserved and inline views have external owners. The backing outlives all "
    "loans and supports the chosen growth path. Owners release any upgraded backing. Use a fresh "
    "InlineBacking and valid pool context. The imported child config defaults to non-flat.",
    "An unchecked pointer call requires its corresponding bounds predicate on the same unchanged "
    "view. Word helpers require 32 live bytes. A caller must initialize any newly exposed bytes "
    "left unwritten by extendUninit or the word-write fast path before reading them.",
    "Allocation, pool acquisition, mapping, commit and capacity APIs honor their contracts. "
    "Success supplies at least the requested live extent. Failure preserves required ownership. "
    "Inline and reserved flags denote the corresponding parent objects with valid contexts and "
    "callbacks. The inline list capacity is at most 4096.",
    "Input slices survive growth. memcpy regions are disjoint. The ABI and configured vector width "
    "permit vector access at the checked alignment with each full-vector stride.",
]
LIMITS = [
    "Spatial bounds, selected integer operations, local mode and release counts only. External "
    "ownership, borrow lifetimes, initialization, alias freedom, alignment, allocator and OS "
    "correctness and caller compliance remain assumptions.",
    "Gas helpers have no direct byte accesses. Gas cost correctness, nonlinear arithmetic and "
    "the final cost subtraction are outside the proof.",
    "The reader and Zig semantics of recognized declarations, including try and errdefer, are "
    "trusted. Imported bodies, compile-time layout and tests are outside this analysis.",
]


def analyze(raw: bytes, emit) -> dict:
    regions = Regions(raw)
    ownership(regions)
    constructors(regions)
    accessors(regions)
    costs(regions)
    sizes(regions)
    capacity(regions)
    for flag in (True, False):
        inline_constructor(regions, pooled=flag)
        setters(regions, evm=flag)
        limbs(regions, load=flag)
        pointers(regions, word=flag)
        slices(regions, internal=flag)
        grow(regions, zero=flag)
        fast_growth(regions, word=flag)
        writes(regions, evm=flag)
    reserve(regions)
    padded_copy(regions)
    conversions(regions)
    clear(regions)
    return regions.finish(emit)
