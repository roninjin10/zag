"""Bind the database test's stack-backed code to the borrowed input contract."""
from collections import Counter
import re

from . import pad_regions
from .capture import require
from .code_store_regions import DB, Store
from .word_regions import USIZE

TEST = ('test "Database set_code_borrowed registers padded code without copying '
        'and refuses inside snapshots/overlays"')
WRAPPER = "set_code_borrowed"
TARGET = "set_code_borrowed_hashed"


def borrowed(r, line, target, facts, start, fill, reason):
    # The same obligations are needed before inspecting the result, even
    # when the caller expects WriteProtection. Offset ranges over the entire
    # advertised suffix, not just the single sentinel guaranteed by [:0].
    first = len(r.claims)
    if target == TARGET:
        # The wrapper forwards the parameter directly. An oversized backing
        # alone would not establish that all 33 required bytes are zero.
        end = "length"
        r.goal(line, "advertised zero suffix", [], f"33 <= {r.pad}")
    else:
        end = f"{start} + length"
        r.goal(line, "unchanged slice base", facts, f"{start} == 0")
    r.goal(line, "borrowed extent", facts, f"{end} + {r.pad} <= extent")
    r.goal(line, "borrowed padded end", facts, f"base + {end} + {r.pad} <= {USIZE}")
    r.goal(line, "PUSH32 and STOP", facts, f"{end} + 32 < extent")
    byte = facts + [f"offset < {r.pad}"]
    r.goal(line, "borrowed byte in backing", byte, f"{end} + offset < extent")
    r.goal(line, "borrowed byte zero", byte, f"{fill} == 0")
    r.contract(first, line, target, reason)


def wrapper(r):
    # code_store_regions checks the target body. Pin its parameter order and
    # the exact forwarding statement here, including propagation of errors.
    r.seek("pub fn " + TARGET)
    r.take("""pub fn set_code_borrowed_hashed(self: *Database, hash: [32]u8,
              code: [:0]const u8) Error!void {""")
    r.declaration(WRAPPER, "(self: *Database, code: [:0]const u8) Error![32]u8", "pub fn")
    r.take("""var hash: [32]u8 = undefined;
        keccak_fast.keccak256Bytes(code, &hash);
        try self.""")
    at = r.take("set_code_borrowed_hashed(hash, code); return hash; }")
    facts = [f"length + {r.pad} <= extent", f"base + extent <= {USIZE}", "fill == 0"]
    borrowed(r, at, TARGET, facts, None, "fill",
             "Forward the unchanged input and its caller-supplied zero suffix on either outcome.")


def stack_input(r):
    r.take("const raw = [_]u8{")
    size = 0
    while r.peek() != "}":
        byte, line = r.pop()
        require(re.fullmatch(r"0x[0-9a-fA-F]{1,2}", byte), f"{DB}:{line}: expected a byte literal")
        size += 1
        if r.peek() != ",":
            break
        r.take(",")
    r.take("};")
    at, (fill,) = r.parse("var padded: [raw.len + Database.code_pad_len]u8 = @splat(NUMBER);")
    r.goal(at, "stack array length", [], pad_regions.request(str(size), r.pad))
    live = [f"extent == {size} + {r.pad}", f"base + extent <= {USIZE}"]
    at, (lower,) = r.parse("@memcpy(padded[NUMBER..raw.len], &raw);")
    r.goal(at, "copy ordered", [], f"{lower} <= {size}")
    r.goal(at, "copy equal lengths", [], f"{size} - {lower} == {size}")
    r.goal(at, "copy destination extent", live, f"{size} <= extent")
    r.goal(at, "copy write end", live, f"base + {size} <= {USIZE}")
    at, (start, sentinel) = r.parse("const slice: [:0]const u8 = padded[NUMBER..raw.len :NUMBER];")
    r.goal(at, "slice ordered", [], f"{start} <= {size}")
    r.goal(at, "slice begins in copied prefix", [], f"{lower} <= {start}")
    r.goal(at, "sentinel in backing", live, f"{size} < extent")
    r.goal(at, "sentinel matches fill", [], f"{sentinel} == {fill}")
    r.goal(at, "sentinel matches type", [], f"{sentinel} == 0")
    facts = live + [f"length == {size} - {start}"]
    r.goal(at, "logical length preserved", facts, f"length == {size}")
    # @splat initializes the entire array. The only write thereafter is
    # the half-open copy above, ending exactly where the suffix begins.
    r.goal(at, "pad untouched by copy", facts + [f"offset < {r.pad}"],
           f"{size} <= {start} + length + offset")
    return facts, start, fill


def caller(r):
    r.source, r.pos = r.file_tokens, 0
    r.seek(TEST)
    r.method(TEST, TEST)
    r.take("var db = Database.init(testing.allocator); defer db.deinit();")
    args = stack_input(r)
    r.take("const hash = try db.")
    at = r.take("set_code_borrowed(slice);")
    borrowed(r, at, WRAPPER, *args, "The stack-backed slice supplies the full zero suffix before registration.")
    r.take("""const fetched = try db.get_code(hash);
        try testing.expectEqual(@intFromPtr(slice.ptr), @intFromPtr(fetched.ptr));
        try testing.expectEqualSlices(u8, &raw, fetched);
        const dup_hash = try db.set_code(&raw);
        try testing.expectEqual(hash, dup_hash);
        try testing.expect(db.code_pool.slabs == null);
        const snap = try db.create_snapshot();""")
    for mode in ("snapshot", "ephemeral view"):
        if mode == "ephemeral view":
            r.take("try db.commit_snapshot(snap); try db.begin_ephemeral_view();")
        r.take("try testing.expectError(Database.Error.WriteProtection, db.")
        at = r.take("set_code_borrowed(slice));")
        borrowed(r, at, WRAPPER, *args, f"The {mode} attempt still passes the original padded slice.")
    r.take("db.discard_ephemeral_view(); }")


def analyze(raw, emit, pad_raw):
    r = Store(raw, "Database", pad_regions.padding(pad_raw), {})
    r.seek("pub const code_pad_len")
    r.take("pub const code_pad_len: usize = code_pad.len;")
    wrapper(r)
    caller(r)
    ts = r.file_tokens
    seen = Counter((at, name) for i, (name, at) in enumerate(ts[:-1])
                   if name in (WRAPPER, TARGET) and ts[i+1][0] == "(" and (not i or ts[i-1][0] != "fn"))
    require(seen == Counter((e["line"], e["callee"]) for e in r.contracts),
            f"{DB}: unaccounted direct borrowed code call")
    for claim in r.claims:
        emit(*claim)
    return dict(methods=r.methods, declaration_lines=r.lines, caller_contracts=r.contracts,
                partial_methods=r.methods,
                external_preconditions=[
                    "64-bit usize and representable ends for live stack arrays. Zig stack, slice, "
                    "splat, memcpy, try and defer semantics apply.",
                    "Callees preserve the borrowed storage, never release it and retain no reference "
                    "past database teardown. Other wrapper callers must supply live immutable code "
                    "with the full trailing zero pad."],
                limits=["Checks the test's three direct inputs and wrapper forwarding only. No proof of "
                        "database history, pointer deduplication, hash values, test outcomes or errors."])
