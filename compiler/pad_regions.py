"""Read the complete code_pad.zig module, including both local callers."""
from dataclasses import dataclass
import re

from .capture import require
from .handler_regions import Handlers
from .word_regions import USIZE

PATH = "src/storage/code_pad.zig"
ARENA = 'test "dupe copies the code and zeroes the pad after it"'
PAIR = 'test "alloc and free pair on the padded length"'


def header(r):
    r.take('const std = @import("std");')
    pad, = r.read("pub const len: usize = NUMBER;")
    return int(pad)


def padding(raw) -> int:
    return header(Handlers(raw))


def request(length: str, pad: int) -> str:
    return f"{length} + {pad} <= {USIZE}"


@dataclass(frozen=True)
class Copy:
    pad: int
    start: str
    fill: str

    def result(self, size):
        # Instantiate the returned slice with the actual lower bound from
        # the body. Even an empty slice retains the underlying pointer.
        return [f"length == {size} - {self.start}", f"extent == {size} + {self.pad}",
                f"base + extent <= {USIZE}"]


def constructor(r, name, pad):
    owned = name == "alloc"
    allocator = "allocator" if owned else "arena"
    ty = "[:0]" if owned else "[]"
    r.take("pub")
    r.method(name, f"fn {name}({allocator}: std.mem.Allocator, code: []const u8) std.mem.Allocator.Error!{ty}const u8")
    r.take(f"const padded = try {allocator}.")
    at = r.take("alloc(u8, code.len + len);")
    # This addition precedes the allocator's error/success split. On error,
    # try exits before there is a new allocation or any access to padded.
    r.goal(at, "allocation size", [f"size <= {USIZE - pad}"], request("size", pad))
    success = [f"extent == size + {pad}", f"base + extent <= {USIZE}"]
    at, (lower,) = r.parse("@memcpy(padded[NUMBER..code.len], code);")
    r.goal(at, "copy begins at allocation base", [], f"{lower} == 0")
    r.goal(at, "copy ordered", [], f"{lower} <= size")
    r.goal(at, "copy equal lengths", [], f"size - {lower} == size")
    r.goal(at, "copy extent", success, "size <= extent")
    r.goal(at, "copy write address", success, f"base + size <= {USIZE}")
    r.goal(at, "copy read address", [f"src + size <= {USIZE}", "index < size"],
           f"src + index + 1 <= {USIZE}")
    at, (fill,) = r.parse("@memset(padded[code.len..], NUMBER);")
    r.goal(at, "pad starts at copy end", success, "size <= extent")
    r.goal(at, "initialized suffix length", success, f"extent - size == {pad}")
    byte = success + [f"offset < {pad}"]
    r.goal(at, "pad write extent", byte, "size + offset < extent")
    r.goal(at, "pad write address", byte, f"base + size + offset + 1 <= {USIZE}")
    r.goal(at, "pad byte value", [], f"{fill} == 0")
    r.goal(at, "PUSH32 data and STOP", success, "size + 32 < extent")
    at, (start,) = r.parse("return padded[NUMBER..code.len")
    r.goal(at, "return original pointer", [], f"{start} == 0")
    r.goal(at, "return initialized prefix", [], f"{lower} <= {start}")
    r.goal(at, "return ordered", [], f"{start} <= size")
    r.goal(at, "return logical length", [], f"size - {start} == size")
    r.goal(at, "returned padded end", success,
           f"base + {start} + (size - {start}) + {pad} <= {USIZE}")
    if owned:
        sentinel, = r.read(":NUMBER")
        r.goal(at, "sentinel in initialized suffix", success, "size < extent")
        r.goal(at, "sentinel matches fill", [], f"{sentinel} == {fill}")
        r.goal(at, "sentinel matches result type", [], f"{sentinel} == 0")
    r.take("]; }")
    return Copy(pad, start, fill)


def release(r, pad):
    r.take("pub")
    r.method("free", "fn free(allocator: std.mem.Allocator, code: [:0]const u8) void")
    at, (start,) = r.parse("allocator.free(code.ptr[NUMBER .. code.len + len]); }")
    original = [f"extent == length + {pad}", f"base + extent <= {USIZE}"]
    r.goal(at, "free addition", original, request("length", pad))
    r.goal(at, "free original base", [], f"{start} == 0")
    r.goal(at, "free ordered", original, f"{start} <= length + {pad}")
    r.goal(at, "free exact allocation", original, f"length + {pad} - {start} == extent")
    r.goal(at, "free address", original, f"base + length + {pad} <= {USIZE}")


def array(r):
    r.take("const code = [_]u8{")
    count = 0
    while r.peek() != "}":
        byte, at = r.pop()
        require(re.fullmatch(r"0x[0-9A-Fa-f]{1,2}", byte), f"{PATH}:{at}: expected a byte literal")
        count += 1
        if r.peek() != ",":
            break
        r.take(",")
    r.take("};")
    return count


def call(r, copy, size, owned=False, empty=False):
    r.take("const empty = try" if empty else "const copy = try")
    target = "alloc" if owned else "dupe"
    allocator = "std.testing.allocator" if owned else "arena.allocator()"
    arg = "&.{}" if empty else "&code"
    at = r.take(f"{target}({allocator}, {arg});")
    start = len(r.claims)
    r.goal(at, "empty padded request" if empty else "padded request", [], request(str(size), copy.pad))
    r.contract(start, at, target, "The initialized literal's length plus the pad fits usize before allocation.")
    return copy.result(size)


def test_caller(r, copy, owned):
    title = PAIR if owned else ARENA
    require(r.peek(), f"{PATH}: missing {title}")
    r.method(title, title)
    if not owned:
        # This handler runs even when either dupe fails. In particular the
        # first allocation stays arena-owned across the second try.
        r.take("var arena = std.heap.ArenaAllocator.init(std.testing.allocator); defer arena.deinit();")
    size = array(r)
    success = call(r, copy, size, owned)
    if owned:
        # Registered only on success, before any fallible assertion. The
        # exact allocator, slice and registration count are structural.
        r.take("defer")
        at = r.take("free(std.testing.allocator, copy);")
        start = len(r.claims)
        r.goal(at, "same base", success, f"{copy.start} == 0")
        r.goal(at, "matching length", success, f"length + {copy.pad} == extent")
        r.goal(at, "representable allocation", success, request("length", copy.pad))
        r.contract(start, at, "free", "Every subsequent exit releases the successful result at its original extent.")
    at = r.take("try std.testing.expectEqualSlices(u8, &code, copy);")
    r.goal(at, "compare initialized prefix", success, f"{copy.start} + length == {size}")
    at, (expected,) = r.parse("""for (copy.ptr[copy.len .. copy.len + len]) |byte|
                                  try std.testing.expectEqual(@as(u8, NUMBER), byte);""")
    r.goal(at, "loop limit", success, request("length", copy.pad))
    r.goal(at, "loop ends at allocation end", success, f"{copy.start} + length + {copy.pad} == extent")
    body = success + ["length <= index", f"index < length + {copy.pad}"]
    r.goal(at, "read filled suffix", body, f"{size} <= {copy.start} + index")
    r.goal(at, "pad read extent", body, f"{copy.start} + index < extent")
    r.goal(at, "pad read address", body, f"base + {copy.start} + index + 1 <= {USIZE}")
    r.goal(at, "observed fill", body, f"{copy.fill} == {expected}")
    if not owned:
        success = call(r, copy, 0, empty=True)
        at, (expected,) = r.parse("try std.testing.expectEqual(@as(usize, NUMBER), empty.len);")
        r.goal(at, "empty length", success, f"length == {expected}")
        at, (expected, index) = r.parse("try std.testing.expectEqual(@as(u8, NUMBER), empty.ptr[NUMBER]);")
        r.goal(at, "empty pad read", success, f"{copy.start} + {index} < extent")
        r.goal(at, "empty pad address", success, f"base + {copy.start} + {index} + 1 <= {USIZE}")
        r.goal(at, "empty fill", success, f"{copy.fill} == {expected}")
    r.take("}")


def analyze(raw, emit):
    r = Handlers(raw)
    pad = header(r)
    arena = constructor(r, "dupe", pad)
    owned = constructor(r, "alloc", pad)
    release(r, pad)
    test_caller(r, arena, False)
    test_caller(r, owned, True)
    require(not r.peek(), f"{PATH}: unexpected trailing declaration")
    for claim in r.claims:
        emit(*claim)
    return dict(methods=r.methods, declaration_lines=r.lines, caller_contracts=r.contracts,
                external_preconditions=[
                    "64-bit usize. External copy inputs are initialized, live across allocation "
                    f"and have length ≤ {USIZE - pad}.",
                    "Live ranges have representable end addresses. Allocator success supplies fresh "
                    "disjoint storage of the requested length. Failure transfers no storage.",
                    "Keep arena backing live for dupe loans. Pass free the unchanged live alloc result "
                    "exactly once with its original allocator, after the last use."],
                limits=["The reader relies on Zig slice, pointer, memcpy, memset, try and defer semantics "
                        "and standard allocator and test library contracts. Arithmetic does not prove "
                        "pointer identity or allocator behavior."])
