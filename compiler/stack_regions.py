"""Word-region verification conditions for Guillotine's downward-growing Zig Stack.

Match whole statements in execution order. Only successful guard continuations
can contribute facts. In particular an assert is never a premise. All results
are conditional on the frame contracts returned by analyze().
"""
import re

from .capture import require

STACK = "src/stack/stack.zig"
OPS = "src/core/verified_ops.zig"
MAX = 18446744073709551615
U12 = ["cap <= 4095"]
BUFFER = U12 + [f"base + 32 * (cap + 1) <= {MAX + 1}"]
FRAME = BUFFER + ["sp <= cap"]
OPERAND = ["n <= 255"]
TOP = [f"words * 32 <= {MAX}", f"top + 32 * words <= {MAX + 1}"]
NEED = {
    "push_unsafe": ["sp > 0"],
    "pop_unsafe": ["sp < cap"],
    "peek_unsafe": ["sp < cap"],
    "set_top_unsafe": ["sp < cap"],
    "binary_op_unsafe": ["sp + 2 <= cap"],
    "dup_n_unsafe": ["n > 0", "sp + n <= cap", "sp > 0"],
    "swap_n_unsafe": ["sp + n < cap"],
    "stackSwap1Top": ["words >= 2"],
}
TOP_OPS = {"Add": "+%", "Sub": "-%", "Mul": "*%", "And": "&", "Xor": "^"}
NEED.update({f"stackPush{name}Top": ["words >= 1"] for name in TOP_OPS})
NEGATE = {"==": "!=", "!=": "==", "<": ">=", ">": "<=", "<=": ">", ">=": "<"}
ADDRESS = "base + 32 * sp"
END = "base + 32 * cap"

# Quoted tokens are opaque. Reject character and multiline literals in this
# profile so they cannot hide delimiters or introduce apparent declarations.
LEX = re.compile(r'//[^\n]*|[ \t\n]+|@?"[^"\\\n]*"|[@$]?[a-zA-Z_][a-zA-Z_0-9]*|'
                 r'[0-9][a-zA-Z_0-9]*|[<>!=+-]=|[+*-]%|\.\.|[^\s"\'\\$]')
NUMBER = re.compile(r'0|[1-9][0-9]{0,8}')


def tokens(text, path):
    pos, line = 0, 1
    while pos < len(text):
        m = LEX.match(text, pos)
        require(m, f"{path}:{line}: unsupported token")
        if not m[0].isspace() and not m[0].startswith("//"):
            yield m[0], line
        pos = m.end()
        line += m[0].count("\n")


class Source:
    def __init__(self, path, raw):
        self.path = path
        text = raw.decode().replace("\r\n", "\n")
        require("\r" not in text and "\0" not in text, f"{path}: invalid character")
        self.ts = list(tokens(text, path))
        self.pos = self.line = 0

    def take(self, pattern):
        """Consume exact Zig syntax with typed holes for proof operands."""
        captures = []
        for i, (want, _) in enumerate(tokens(pattern, "pattern")):
            require(self.pos < len(self.ts), f"{self.path}: expected {want} at end of file")
            got, line = self.ts[self.pos]
            if i == 0:
                self.line = line
            if want == "$num":
                ok = NUMBER.fullmatch(got)
            elif want == "$cmp":
                ok = got in NEGATE
            elif want == "$str":
                ok = got.startswith('"')
            else:
                ok = got == want
            require(ok, f"{self.path}:{line}: expected {want}, found {got}")
            if want.startswith("$"):
                captures.append(got)
            self.pos += 1
        return captures

    def balanced(self, start=0):
        """Yield top-level tokens only, including delimiters around each group."""
        closer = {"(": ")", "[": "]", "{": "}"}
        pending = []
        for i in range(start, len(self.ts)):
            t, line = self.ts[i]
            if t in closer.values():
                require(pending and pending.pop() == t, f"{self.path}:{line}: mismatched delimiter")
            if not pending:
                yield i, t
            if t in closer:
                pending.append(closer[t])
        require(not pending, f"{self.path}: unclosed group")

    def functions(self):
        # Only a top-level declaration in the imported module can resolve.
        out = {}
        for i, token in self.balanced():
            if token == "fn" and i >= 2 and i + 1 < len(self.ts):
                name = self.ts[i+1][0]
                require(name not in out, f"{self.path}: duplicate function {name}")
                out[name] = i - 2
        return out

    def tests_only(self):
        # The complete returned Stack struct has been consumed. No additional
        # production declarations are allowed in this module.
        outer = iter(self.balanced(self.pos))
        for i, token in outer:
            require(token == "test", f"{self.path}:{self.ts[i][1]}: expected test")
            self.pos = i
            self.take("test $str {")
            require([next(outer, (0, ""))[1] for _ in range(3)] ==
                    [self.ts[i+1][0], "{", "}"], f"{self.path}: malformed test")


class Proof:
    def __init__(self, source, origins, obligations):
        self.s = source
        self.origins = origins
        self.obligations = obligations
        self.contracts = []

    def begin(self, header, facts=FRAME):
        self.s.take(header + " {")
        self.name = header.split("fn ", 1)[1].split("(", 1)[0]
        self.origins[self.name] = self.s.path
        self.facts = facts + NEED.get(self.name, [])

    def prove(self, kind, goal, extra=()):
        self.obligations.append((self.name, self.s.line, kind, self.facts + list(extra), goal))

    def guard(self, bound, error, block=False):
        cmp, = self.s.take(f"if (@intFromPtr(self.stack_ptr) $cmp @intFromPtr(self.stack_{bound}()))")
        if block:
            self.s.take("{ @branchHint(.cold);")
        self.s.take(f"return Error.Stack{error};")
        if block:
            self.s.take("}")
        limit = {"limit": "base", "base": END}[bound]
        self.facts.append(f"{ADDRESS} {NEGATE[cmp]} {limit}")

    def call(self, callee, takes_value):
        call = f"self.{callee}(value);" if takes_value else f"return self.{callee}();"
        self.s.take(call)
        self.contracts.append(dict(caller=self.name, callee=callee, line=self.s.line,
                                   checks=["call_" + callee], same_line=True,
                                   requirement=" and ".join(NEED[callee])))
        for pre in NEED[callee]:
            self.prove("call_" + callee, pre)

    def access(self, offset, kind="read"):
        # All pre-move accesses have a Nat offset from the current sp. Staying
        # strictly below cap excludes the initialized, non-item sentinel.
        self.prove(kind, f"sp + ({offset}) < cap")

    def advance(self):
        step, = self.s.take("self.stack_ptr += $num;")
        self.prove("one_slot_effect", f"{step} == 1")
        new = f"sp + {step}"
        self.prove("pointer", f"{new} <= cap")
        self.prove("initialized_suffix", "slot >= sp", [f"slot >= {new}", "slot <= cap"])

    def top_bytes(self, index, kind):
        end = f"32 * ({index} + 1)"
        self.prove(kind + "_bytes", f"{end} <= 32 * words")
        self.prove(kind + "_address", f"top + {end} <= {MAX + 1}")


def helpers(source, origins, obligations):
    p = Proof(source, origins, obligations)
    functions = source.functions()

    def select(name):
        require(name in functions, f"{OPS}: missing {name}")
        source.pos = functions[name]

    results = {}
    for op in ("Dup", "Swap"):
        name = f"checked{op}Index"
        select(name)
        p.begin(f"pub inline fn {name}(n: u8, height: usize) ?usize", OPERAND + [f"height <= {MAX}"])
        first, = source.take("if (n $cmp 0) return null;")
        source.take("const depth: usize = n;")
        second, = source.take("if (depth $cmp height) return null;")
        guards = [f"n {NEGATE[first]} 0", f"n {NEGATE[second]} height"]
        p.facts.extend(guards)
        if op == "Dup":
            step, = source.take("return depth - $num;")
            p.prove("index_subtraction", f"n >= {step}")
            index = f"n - {step}"
        else:
            source.take("return depth;")
            index = "n"
            p.prove("distinct_from_top", "n > 0")
        p.prove("index", f"{index} < height")
        source.take("}")
        results[op] = (guards, index)

    for name, operator in TOP_OPS.items():
        method = f"stackPush{name}Top"
        select(method)
        p.begin(f"pub inline fn {method}(top: *u256, imm: u256) void", TOP)
        source.take(f"top.* = imm {operator} top.*;")
        p.top_bytes("0", "read_write")
        source.take("}")

    select("stackSwap1Top")
    p.begin("pub inline fn stackSwap1Top(top: [*]u256) void", TOP)
    for statement, kind in (("const a = top[$num];", "read"), ("const b = top[$num];", "read"),
                            ("top[$num] = b;", "write"), ("top[$num] = a;", "write")):
        index, = source.take(statement)
        p.top_bytes(index, kind)
    source.take("}")
    return results


HEADER = """
const std = @import("std");
const builtin = @import("builtin");
const root = @import("root");
const StackConfig = @import("stack_config.zig").StackConfig;
const verified_ops = @import("../core/verified_ops.zig");
const embedded_build = @hasDecl(root, "guillotine_embedded") and root.guillotine_embedded;
pub fn Stack(config: StackConfig) type {
    config.validate();
    return struct {
        const Self = @This();
        pub const WordType = config.WordType;
        pub const IndexType = config.StackIndexType();
        pub const stack_capacity = config.stack_size;
        pub const buffer_len = @as(usize, stack_capacity) + 1;
        pub const Error = error{StackOverflow, StackUnderflow, AllocationError,};
        buf_ptr: [*]align(64) WordType,
        stack_ptr: [*]WordType,
        comptime {
            if (@sizeOf(Self) != 2 * @sizeOf(usize)) {
                @compileError(std.fmt.comptimePrint($str, .{ 2 * @sizeOf(usize), @sizeOf(Self) },));
            }
        }
"""


def storage(p):
    s = p.s
    s.take(HEADER)
    p.begin("pub fn init(allocator: std.mem.Allocator, tracer: ?*anyopaque) Error!Self", U12)
    s.take("return initWithTracer(allocator, tracer); }")
    p.begin("pub fn initWithTracer(allocator: std.mem.Allocator, tracer: anytype) Error!Self", U12)
    s.take('_ = tracer; const align64: std.mem.Alignment = .@"64";')
    s.take("const memory = allocator.alignedAlloc(WordType, align64, buffer_len) catch return Error.AllocationError;")
    p.prove("allocation_bytes", f"32 * (cap + 1) <= {MAX}")
    start, = s.take("return initBorrowed(memory[$num..buffer_len]);")
    p.prove("allocation_origin", f"{start} == 0")
    s.take("}")
    p.begin("pub fn initBorrowed(memory: *align(64) [buffer_len]WordType) Self", BUFFER)
    # Bridge all word-index proofs (including the sentinel) to concrete
    # last-byte addresses. The exclusive endpoint may be 2^64.
    p.prove("word_extent", "base + 32 * slot + 32 <= base + 32 * (cap + 1)", ["slot <= cap"])
    p.prove("last_byte", f"base + 32 * slot + 31 <= {MAX}", ["slot <= cap"])
    s.take("memory[stack_capacity] = 0;")
    p.prove("sentinel_write", "cap < cap + 1")
    s.take("return Self{ .buf_ptr = memory, .stack_ptr = @as([*]WordType, memory) + stack_capacity, };")
    p.prove("initialized_empty", "slot == cap", ["slot >= cap", "slot < cap + 1"])
    s.take("}")
    p.begin("pub fn deinit(self: *Self, allocator: std.mem.Allocator) void")
    s.take("self.assert(@intFromPtr(self.stack_ptr) >= @intFromPtr(self.stack_limit()), $str);")
    s.take("self.assert(@intFromPtr(self.stack_ptr) <= @intFromPtr(self.stack_base()), $str);")
    start, = s.take("const memory_slice = self.buf_ptr[$num..buffer_len];")
    p.prove("free_original_slice", f"{start} == 0")
    s.take("allocator.free(memory_slice); }")
    p.begin("inline fn stack_base(self: *const Self) [*]WordType")
    s.take("return self.buf_ptr + stack_capacity;")
    p.prove("base_address", f"{END} <= {MAX}")
    s.take("}")
    p.begin("inline fn stack_limit(self: *const Self) [*]WordType")
    s.take("return self.buf_ptr; }")
    p.begin("inline fn assert(self: *const Self, condition: bool, comptime message: []const u8) void")
    s.take("""_ = self;
        if (comptime (builtin.mode == .debug or builtin.mode == .safe) and !embedded_build) {
            if (!condition) { @branchHint(.cold); @panic(message); }
        }
    }""")


def primitives(p):
    s = p.s
    for name in ("push", "pop", "set_top", "peek"):
        arg = ", value: WordType" if name in ("push", "set_top") else ""
        result = "void" if arg else "WordType"
        receiver = "*const Self" if name == "peek" else "*Self"
        p.begin(f"pub inline fn {name}_unsafe(self: {receiver}{arg}) {result}")
        if name == "push":
            s.take("@branchHint(.likely);")
            s.take("self.assert(@intFromPtr(self.stack_ptr) > @intFromPtr(self.stack_limit()), $str);")
            step, = s.take("self.stack_ptr -= $num;")
            p.prove("one_slot_effect", f"{step} == 1")
            p.prove("pointer_subtraction", f"sp >= {step}")
            new = f"(sp - {step})"
            offset, = s.take("self.stack_ptr[$num] = value;")
            write = f"{new} + {offset}"
            p.prove("write", f"{write} < cap")
            # Each newly visible word was just stored. Every other word in
            # the post-state suffix must already have been initialized.
            p.prove("initialized_suffix", "slot >= sp",
                    [f"slot >= {new}", "slot <= cap", f"slot != {write}"])
        else:
            comma = "," if name == "set_top" else ""
            s.take(f"self.assert(@intFromPtr(self.stack_ptr) < @intFromPtr(self.stack_base()), $str{comma});")
            if name == "pop":
                offset, = s.take("const value = self.stack_ptr[$num];")
                p.access(offset)
                p.advance()
                s.take("return value;")
            elif name == "peek":
                offset, = s.take("return self.stack_ptr[$num];")
                p.access(offset)
            else:
                offset, = s.take("self.stack_ptr[$num] = value;")
                p.access(offset, "write")
        s.take("}")
        p.begin(f"pub inline fn {name}(self: *Self{arg}) Error!{result}")
        if name == "push":
            p.guard("limit", "Overflow")
        else:
            p.guard("base", "Underflow", block=name == "peek")
        p.call(name + "_unsafe", takes_value=bool(arg))
        s.take("}")

    p.begin("pub inline fn binary_op_unsafe(self: *Self, comptime op: fn (a: WordType, b: WordType) WordType) void")
    s.take("@branchHint(.likely);")
    s.take("self.assert(@intFromPtr(self.stack_ptr) + @sizeOf(WordType) < @intFromPtr(self.stack_base()), $str,);")
    p.prove("assert_addition", f"{ADDRESS} + 32 <= {MAX}")
    for name in ("top", "second"):
        index, = s.take(f"const {name} = self.stack_ptr[$num];")
        p.access(index)
    index, = s.take("self.stack_ptr[$num] = op(top, second);")
    p.access(index, "write")
    p.advance()
    s.take("}")


def indexed(p, op, result):
    s = p.s
    name = op.lower()
    p.begin(f"pub fn {name}_n(self: *Self, n: u8) Error!void", FRAME + OPERAND)
    s.take(f"const index = verified_ops.checked{op}Index(n, self.size_internal()) orelse {{")
    s.take("@branchHint(.cold); return Error.StackUnderflow; };")
    # Inline the non-null path with size_internal's separately checked result.
    guards, index = result
    p.facts.extend(g.replace("height", "(cap - sp)") for g in guards)
    if op == "Dup":
        p.guard("limit", "Overflow", block=True)
        s.take("self.assert(index < self.size_internal(), $str);")
        s.take("const value = self.stack_ptr[index];")
        p.access(index)
        p.call("push_unsafe", takes_value=True)
    else:
        s.take("self.assert(index > 0 and index < self.size_internal(), $str);")
        first, = s.take("std.mem.swap(WordType, &self.stack_ptr[$num], &self.stack_ptr[index]);")
        p.access(first, "swap_first")
        p.access(index, "swap_second")
        p.prove("disjoint", f"{first} != {index}")
    s.take("}")

    p.begin(f"pub inline fn {name}_n_unsafe(self: *Self, n: u8) void", FRAME + OPERAND)
    if op == "Dup":
        s.take("self.assert(self.size_internal() >= n, $str);")
        s.take("self.assert(@intFromPtr(self.stack_ptr) > @intFromPtr(self.stack_limit()), $str,);")
        step, = s.take("const value = self.stack_ptr[n - $num];")
        p.prove("index_subtraction", f"n >= {step}")
        p.access(f"n - {step}")
        p.call("push_unsafe", takes_value=True)
    else:
        s.take("self.assert(self.size_internal() >= @as(usize, n) + 1, $str);")
        p.prove("assert_addition", f"n + 1 <= {MAX}")
        index, = s.take("const tmp = self.stack_ptr[$num];")
        p.access(index)
        dest, = s.take("self.stack_ptr[$num] = self.stack_ptr[n];")
        p.access("n")
        p.access(dest, "write")
        s.take("self.stack_ptr[n] = tmp;")
        p.access("n", "write")
    s.take("}")

    for i in range(1, 17):
        p.begin(f"pub fn {name}{i}(self: *Self) Error!void")
        literal, = s.take(f"return self.{name}_n($num);")
        p.prove("operand_u8", f"{literal} <= 255")
        s.take("}")


def views(p):
    s = p.s
    p.begin("inline fn size_internal(self: *const Self) usize")
    s.take("self.assert(@intFromPtr(self.stack_ptr) <= @intFromPtr(self.stack_base()), $str);")
    s.take("self.assert(@intFromPtr(self.stack_ptr) >= @intFromPtr(self.stack_limit()), $str);")
    s.take("const bytes_used = @intFromPtr(self.stack_base()) - @intFromPtr(self.stack_ptr);")
    p.prove("byte_subtraction", f"{END} >= {ADDRESS}")
    s.take("return bytes_used / @sizeOf(WordType);")
    p.prove("height", f"(({END}) - ({ADDRESS})) // 32 == cap - sp")
    s.take("}")
    p.begin("pub inline fn size(self: *Self) usize")
    s.take("return self.size_internal(); }")
    p.begin("pub inline fn get_slice(self: *Self) []const WordType")
    s.take("const count = self.size_internal();")
    s.take("if (count == 0) return &[_]WordType{};")
    p.facts.append("cap - sp != 0")
    first, = s.take("return self.stack_ptr[$num..count];")
    p.prove("slice_order", f"{first} <= cap - sp")
    p.prove("slice_end", "sp + (cap - sp) <= cap")
    p.prove("initialized_slice", "sp + i < cap", [f"i >= {first}", "i < cap - sp"])
    s.take("}")


def analyze(raw: bytes, emit, verified_ops: bytes) -> dict:
    """Emit all source-linked sequents after checking both input modules."""
    origins, obligations = {}, []
    results = helpers(Source(OPS, verified_ops), origins, obligations)
    p = Proof(Source(STACK, raw), origins, obligations)
    storage(p)
    primitives(p)
    for op in ("Dup", "Swap"):
        indexed(p, op, results[op])
    views(p)
    p.s.take("}; }")
    p.s.tests_only()
    for obligation in obligations:
        emit(*obligation)
    return {
        "methods": list(origins),
        "caller_contracts": p.contracts,
        "sources": origins,
        "requirements": {name: list(facts) for name, facts in NEED.items()},
        "external_preconditions": [
            "u256 WordType (32 bytes), u12 capacity cap, 64-bit usize, ordinary flat byte addresses.",
            "A live aligned Stack header, disjoint from a live 64-byte-aligned buffer of cap + 1 words. "
            "The stack pointer is at word sp <= cap. Words sp through cap inclusive are initialized. "
            "Only the current call can mutate the frame and every input value is defined.",
            "initBorrowed receives writable storage of this extent without an initialization requirement. "
            "Only a unique owned allocation may be freed once with its original allocator.",
            "Direct _unsafe callers must establish requirements, including n > 0 for dup_n_unsafe.",
            "The binary callback is memory-safe, preserves the frame and returns a defined word. "
            "Allocator, panic and std.mem.swap obey their library contracts.",
            "For verified_ops top helpers, words counts consecutive live, aligned, initialized writable "
            "u256 words starting at top. Provide at least one for stackPush*Top and two for stackSwap1Top.",
        ],
        "limits": [
            "Conditional stack region and initialization proofs only. Call sites, ownership, lifetimes "
            "of returned slices, register-cached StackView and other configurations remain outside.",
            "The source matcher and its Zig semantics are trusted. No native-code correspondence, "
            "functional behavior of word operations or other verified_ops declarations is proved.",
        ],
    }
