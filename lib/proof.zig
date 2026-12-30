//! Zag's proof phase. Only data crosses the compiler boundary.
//! The wire format is private. The backend checks every constructor again.
const std = @import("std");
const Str = []const u8;
fn number(comptime x: anytype) Str {
    return std.fmt.comptimePrint("{d}", .{x});
}
fn ident(comptime s: Str) Str {
    if (s.len == 0) @compileError("empty name");
    for (s, 0..) |c, i| {
        if (!(std.ascii.isAlphabetic(c) or (i > 0 and (std.ascii.isDigit(c) or c == '_'))))
            @compileError("expected an ASCII proof identifier: " ++ s);
    }
    return "\"" ++ s ++ "\"";
}
fn list(comptime xs: anytype) Str {
    var out: Str = "[";
    for (xs, 0..) |x, i| out = out ++ (if (i == 0) "" else ",") ++ x.ir;
    return out ++ "]";
}
fn unary(comptime tag: Str, comptime x: Str) Str {
    return "[" ++ ident(tag) ++ "," ++ x ++ "]";
}
fn binary(comptime tag: Str, comptime x: Str, comptime y: Str) Str {
    return "[" ++ ident(tag) ++ "," ++ x ++ "," ++ y ++ "]";
}
pub const Code = struct {
    name: Str,
    params: []const Ty,
    result: Ty,
    blocks: []const Block,
    pub const Ty = enum { ptr, readonly, byte, u32word, u64word, unit };
    pub const Operand = union(enum) { reg: usize, lit: u64 };
    pub const Op = enum { add, sub, mul, ult, ule, eq, ne, lshr };
    pub const Block = struct {
        label: usize,
        instructions: []const Instruction,
        exit: union(enum) {
            jump: usize,
            branch: struct { condition: Operand, yes: usize, no: usize },
            ret: ?Operand,
        },
    };
    pub const Instruction = struct {
        tag: enum { alloc, load, store, offset, binary, extend },
        result: ?usize = null,
        ty: ?Ty = null,
        op: ?Op = null,
        bits: ?usize = null,
        nuw: bool = false,
        lhs: ?Operand = null,
        rhs: ?Operand = null,
    };
    pub fn block(comptime code: Code, comptime label: usize) Block {
        for (code.blocks) |b| if (b.label == label) return b;
        @compileError("unknown block");
    }
};
pub const Air = struct {
    name: Str,
    arity: usize,
    body: []const struct { op: enum { add, sub, mul }, lhs: usize, rhs: usize },
    result: usize,
    pub fn operand(comptime self: Air, i: usize, which: enum { lhs, rhs }) Nat {
        return .{ .ir = binary("airOperand", ident(self.name), number(i) ++ "," ++ ident(@tagName(which))) };
    }
    pub fn is(comptime self: Air, i: usize, op: enum { add, sub, mul }) Prop {
        return .{ .ir = binary("airIs", ident(self.name), number(i) ++ "," ++ ident(@tagName(op))) };
    }
    pub fn resultIndex(comptime self: Air) Nat {
        return .{ .ir = unary("airResult", ident(self.name)) };
    }
    pub fn matches(comptime self: Air) Prop {
        var xs: Str = "[";
        for (self.body, 0..) |ins, i| xs = xs ++ (if (i == 0) "" else ",") ++
            binary(@tagName(ins.op), number(ins.lhs), number(ins.rhs));
        return .{ .ir = binary("air", ident(self.name), number(self.arity) ++ "," ++ xs ++ "]," ++ number(self.result)) };
    }
};
pub const Text = struct {
    name: Str,
    words: []const u32,
    pub fn at(comptime self: Text, i: usize) Nat {
        return .{ .ir = binary("textWord", ident(self.name), number(i)) };
    }
    pub fn matches(comptime self: Text) Prop {
        var xs: Str = "[";
        for (self.words, 0..) |w, i| xs = xs ++ (if (i == 0) "" else ",") ++ number(w);
        return .{ .ir = binary("text", ident(self.name), xs ++ "]") };
    }
};

pub const Nat = struct {
    ir: Str,
    pub fn add(x: Nat, y: Nat) Nat {
        return .{ .ir = binary("add", x.ir, y.ir) };
    }
    pub fn sub(x: Nat, y: Nat) Nat {
        return .{ .ir = binary("sub", x.ir, y.ir) };
    }
    pub fn mul(x: Nat, y: Nat) Nat {
        return .{ .ir = binary("mul", x.ir, y.ir) };
    }
    pub fn div(x: Nat, y: Nat) Nat {
        return .{ .ir = binary("div", x.ir, y.ir) };
    }
    pub fn mod(x: Nat, y: Nat) Nat {
        return .{ .ir = binary("mod", x.ir, y.ir) };
    }
    pub fn eq(x: Nat, y: Nat) Prop {
        return .{ .ir = binary("eq", x.ir, y.ir) };
    }
    pub fn lt(x: Nat, y: Nat) Prop {
        return .{ .ir = binary("lt", x.ir, y.ir) };
    }
    pub fn le(x: Nat, y: Nat) Prop {
        return .{ .ir = binary("le", x.ir, y.ir) };
    }
};
pub const Prop = struct {
    ir: Str,
    pub fn both(p: Prop, q: Prop) Prop {
        return .{ .ir = binary("and", p.ir, q.ir) };
    }
    pub fn either(p: Prop, q: Prop) Prop {
        return .{ .ir = binary("or", p.ir, q.ir) };
    }
    pub fn implies(p: Prop, q: Prop) Prop {
        return .{ .ir = binary("implies", p.ir, q.ir) };
    }
    pub fn neg(p: Prop) Prop {
        return .{ .ir = unary("not", p.ir) };
    }
    pub fn choose(p: Prop, a: Nat, b: Nat) Nat {
        return .{ .ir = binary("ite", p.ir, a.ir ++ "," ++ b.ir) };
    }
};
pub const Heap = struct {
    ir: Str,
    pub fn get(m: Heap, i: Nat) Nat {
        return .{ .ir = binary("get", m.ir, i.ir) };
    }
    pub fn set(m: Heap, i: Nat, v: Nat) Heap {
        return .{ .ir = binary("set", m.ir, i.ir ++ "," ++ v.ir) };
    }
    pub fn eq(m: Heap, n: Heap) Prop {
        return .{ .ir = binary("eq", m.ir, n.ir) };
    }
};
pub fn num(comptime n: comptime_int) Nat {
    if (n < 0) @compileError("expected a natural number");
    return .{ .ir = unary("num", number(n)) };
}
pub fn nat(comptime name: Str) Nat {
    return .{ .ir = unary("nat", ident(name)) };
}
pub fn heap(comptime name: Str) Heap {
    return .{ .ir = unary("heap", ident(name)) };
}
pub fn constant(x: Nat) Heap {
    return .{ .ir = unary("constant", x.ir) };
}
pub fn all(comptime vars: anytype, p: Prop) Prop {
    return .{ .ir = binary("all", list(vars), p.ir) };
}
pub fn exists(comptime vars: anytype, p: Prop) Prop {
    return .{ .ir = binary("exists", list(vars), p.ir) };
}
pub const Arg = struct { ir: Str };
pub fn word(n: Nat) Arg {
    return .{ .ir = unary("word", n.ir) };
}
pub fn buf(base: Nat, offset: Nat) Arg {
    return .{ .ir = binary("buf", base.ir, offset.ir) };
}

pub fn Read(comptime S: type) type {
    return struct { value: Nat, state: S, allow: Prop = num(0).eq(num(0)) };
}
pub fn Write(comptime S: type) type {
    return struct { state: S, allow: Prop = num(0).eq(num(0)) };
}
pub const Pure = struct {
    pub const State = struct {};
    pub fn read(_: Pure, s: State, _: Nat, _: Nat) Read(State) {
        return .{ .state = s, .value = num(0), .allow = num(0).eq(num(1)) };
    }
    pub fn write(_: Pure, s: State, _: Nat, _: Nat, _: Nat) Write(State) {
        return .{ .state = s, .allow = num(0).eq(num(1)) };
    }
};
fn fields(comptime S: type, comptime s: S) Str {
    var out: Str = "[";
    for (std.meta.fieldNames(S), 0..) |f, i| {
        if (@FieldType(S, f) != Nat and @FieldType(S, f) != Heap) @compileError("model fields must be Nat or Heap");
        out = out ++ (if (i == 0) "" else ",") ++ @field(s, f).ir;
    }
    return out ++ "]";
}
fn symbolic(comptime S: type, comptime role: Str) S {
    var s: S = undefined;
    for (std.meta.fieldNames(S), 0..) |f, i| {
        @field(s, f) = .{ .ir = unary(role, number(i)) };
    }
    return s;
}
fn sorts(comptime S: type) Str {
    var out: Str = "[";
    for (std.meta.fieldNames(S), 0..) |f, i|
        out = out ++ (if (i == 0) "" else ",") ++ ident(if (@FieldType(S, f) == Nat) "nat" else "heap");
    return out ++ "]";
}
pub const returned: Nat = .{ .ir = "[\"returned\"]" };

pub fn Result(comptime S: type) type {
    return struct {
        ir: Str,
        const Self = @This();
        pub fn observeWord(self: Self, comptime view: anytype) Result(@TypeOf(view)) {
            return .{ .ir = binary("observeWord", self.ir, fields(@TypeOf(view), view)) };
        }
        pub fn observeVoid(self: Self, comptime view: anytype) Result(@TypeOf(view)) {
            return .{ .ir = binary("observeVoid", self.ir, fields(@TypeOf(view), view)) };
        }
        pub fn finishes(self: Self, s: S) Prop {
            return .{ .ir = binary("finish", self.ir, fields(S, s)) };
        }
        pub fn returns(self: Self, value: Nat, s: S) Prop {
            return .{ .ir = binary("returns", self.ir, value.ir ++ "," ++ fields(S, s)) };
        }
        pub fn eq(self: Self, other: Self) Prop {
            return .{ .ir = binary("eq", self.ir, other.ir) };
        }
        pub fn fault(self: Self) Prop {
            return .{ .ir = unary("fault", self.ir) };
        }
        pub fn ensures(self: Self, property: Prop) Prop {
            return .{ .ir = binary("ensures", self.ir, property.ir) };
        }
    };
}
pub fn after(comptime S: type) S {
    return symbolic(S, "after");
}
pub fn run(comptime code: Code, comptime model: anytype, comptime fuel: Nat, comptime args: anytype, comptime initial: @TypeOf(model).State) Result(@TypeOf(model).State) {
    const S = @TypeOf(model).State;
    const s = symbolic(S, "state");
    const base: Nat = .{ .ir = "[\"base\"]" };
    const index: Nat = .{ .ir = "[\"index\"]" };
    const value: Nat = .{ .ir = "[\"value\"]" };
    const r: Read(S) = model.read(s, base, index);
    const w: Write(S) = model.write(s, base, index, value);
    for (args) |arg| if (@TypeOf(arg) != Arg) @compileError("expected word() or buf()");
    const handler = "[" ++ sorts(S) ++ "," ++ r.allow.ir ++ "," ++ r.value.ir ++ "," ++
        fields(S, r.state) ++ "," ++ w.allow.ir ++ "," ++ fields(S, w.state) ++ "]";
    return .{ .ir = binary("run", ident(code.name), handler ++ "," ++ fuel.ir ++ "," ++
        list(args) ++ "," ++ fields(S, initial)) };
}
pub fn pure(code: Code, comptime args: anytype) Result(Pure.State) {
    return run(code, Pure{}, num(1), args, .{});
}

pub const Proof = struct { ir: Str };
pub const refl: Proof = .{ .ir = "[\"refl\"]" };
pub const linear: Proof = .{ .ir = "[\"linear\"]" };
pub const reduce: Proof = .{ .ir = "[\"reduce\"]" };
pub const decide: Proof = .{ .ir = "[\"decide\"]" };
pub const assumption: Proof = .{ .ir = "[\"assumption\"]" };
pub fn seq(comptime steps: anytype) Proof {
    for (steps) |p| if (@TypeOf(p) != Proof) @compileError("expected proof step");
    return .{ .ir = unary("seq", list(steps)) };
}
pub fn intro(comptime names: anytype) Proof {
    var out: Str = "[";
    for (names, 0..) |name, i| out = out ++ (if (i == 0) "" else ",") ++ ident(name);
    return .{ .ir = unary("intro", out ++ "]") };
}
pub fn pair(left: Proof, right: Proof) Proof {
    return .{ .ir = binary("pair", left.ir, right.ir) };
}
pub fn cases(p: Prop, yes: Proof, no: Proof) Proof {
    return .{ .ir = binary("cases", p.ir, yes.ir ++ "," ++ no.ir) };
}
pub fn have(comptime name: Str, p: Prop, proof: Proof) Proof {
    return .{ .ir = binary("have", ident(name), p.ir ++ "," ++ proof.ir) };
}
pub fn use(comptime name: Str, comptime args: anytype) Proof {
    return .{ .ir = binary("use", ident(name), list(args)) };
}
pub fn exact(comptime name: Str) Proof {
    return .{ .ir = unary("exact", ident(name)) };
}
pub fn rewrite(comptime name: Str) Proof {
    return .{ .ir = unary("rewrite", ident(name)) };
}
pub fn witness(x: Nat) Proof {
    return .{ .ir = unary("witness", x.ir) };
}
pub fn induction(comptime name: Str, base: Proof, step: Proof) Proof {
    return .{ .ir = binary("induction", ident(name), base.ir ++ "," ++ step.ir) };
}

pub const Claim = struct { ir: Str };
fn build(comptime kind: Str, comptime loc: std.builtin.SourceLocation, comptime name: Str, comptime p: Prop, comptime proof: Proof) Claim {
    return .{ .ir = "[" ++ ident(kind) ++ "," ++ ident(name) ++ "," ++ number(loc.line) ++
        ",\"" ++ loc.file ++ "\"," ++ p.ir ++ "," ++ proof.ir ++ "]" };
}
pub fn lemma(comptime loc: std.builtin.SourceLocation, comptime name: Str, p: Prop, proof: Proof) Claim {
    return build("lemma", loc, name, p, proof);
}
pub fn claim(comptime loc: std.builtin.SourceLocation, comptime name: Str, p: Prop, proof: Proof) Claim {
    return build("claim", loc, name, p, proof);
}
pub fn encode(comptime results: []const Claim) Str {
    return list(results);
}

pub fn current(comptime S: type) S {
    return symbolic(S, "current");
}
pub fn slot(id: usize) Arg {
    return .{ .ir = unary("slot", number(id)) };
}
pub const Binding = struct { bank: enum { reg, cell }, id: usize, value: Arg };

/// An invariant at a block boundary. The index is z.nat("index").
/// base, advance, and finish are checked against the actual symbolic execution.
pub const Loop = struct {
    count: Nat,
    head: usize,
    stride: usize,
    tail: usize,
    entry: usize,
    bindings: []const Binding,
    invariant: Prop,
    base: Proof,
    advance: Proof,
    finish: Proof,
};
pub fn loop(comptime result: anytype, comptime post: Prop, comptime l: Loop) Proof {
    const rows = bindingList(l.bindings);
    return .{ .ir = binary("loop", result.ir, post.ir ++ "," ++ l.count.ir ++ "," ++
        number(l.head) ++ "," ++ number(l.stride) ++ "," ++ number(l.tail) ++ "," ++
        number(l.entry) ++ "," ++ rows ++ "," ++ l.invariant.ir ++ "," ++ l.base.ir ++
        "," ++ l.advance.ir ++ "," ++ l.finish.ir) };
}
pub fn specialize(comptime name: Str, comptime args: anytype) Proof {
    return .{ .ir = binary("specialize", ident(name), list(args)) };
}
pub const split: Proof = .{ .ir = "[\"split\"]" };
pub fn each(p: Proof) Proof {
    return .{ .ir = unary("each", p.ir) };
}

pub fn natCases(comptime name: Str, zero: Proof, succ: Proof) Proof {
    return .{ .ir = binary("natCases", ident(name), zero.ir ++ "," ++ succ.ir) };
}

pub fn done(comptime state: anytype) Result(@TypeOf(state)) {
    return .{ .ir = unary("done", fields(@TypeOf(state), state)) };
}
pub fn change(goal: Prop) Proof {
    return .{ .ir = unary("change", goal.ir) };
}

/// Identify the policy supplying a proof procedure for diagnostics.
pub fn inModule(comptime M: type, p: Proof) Proof {
    // Specializations have names like module_1.Cost(2). Only the file
    // component identifies the source and belongs in the wire format.
    const full = @typeName(M);
    const end = std.mem.indexOfScalar(u8, full, '.') orelse full.len;
    return .{ .ir = binary("context", ident(full[0..end]), p.ir) };
}

/// One arbitrary state type, handler and initial world, shared by every
/// abstractRun in the body. No laws or purity assumptions on the handler.
pub fn forHandlers(p: Prop) Prop {
    return .{ .ir = unary("forHandlers", p.ir) };
}
pub const AbstractResult = struct {
    ir: Str,
    pub fn eq(self: AbstractResult, other: AbstractResult) Prop {
        return .{ .ir = binary("eq", self.ir, other.ir) };
    }
};
pub fn abstractRun(comptime f: Code, fuel: Nat, comptime args: anytype) AbstractResult {
    for (args) |arg| if (@TypeOf(arg) != Arg) @compileError("expected word() or buf()");
    return .{ .ir = binary("abstractRun", ident(f.name), fuel.ir ++ "," ++ list(args)) };
}
pub const Path = struct {
    code: Code,
    head: usize,
    entry: usize,
    stride: usize,
    tail: usize,
    bindings: []const Binding,
    pub fn fuel(comptime self: Path, count: Nat) Nat {
        return num(self.stride).mul(count).add(num(self.entry + self.tail));
    }
    fn encodePath(comptime self: Path) Str {
        return binary("path", ident(self.code.name), number(self.head) ++ "," ++
            number(self.entry) ++ "," ++ number(self.stride) ++ "," ++ number(self.tail) ++ "," ++
            bindingList(self.bindings));
    }
};
pub const introHandler: Proof = .{ .ir = "[\"handler\"]" };
pub const executeBoth: Proof = .{ .ir = "[\"both\"]" };
pub const resumeBoth: Proof = .{ .ir = "[\"resume\"]" };
pub fn readCases(base: Nat, index: Nat, comptime value: Str, denied: Proof, allowed: Proof) Proof {
    return .{ .ir = binary("readCases", base.ir, index.ir ++ "," ++ ident(value) ++ "," ++ denied.ir ++ "," ++ allowed.ir) };
}
pub fn writeCases(base: Nat, index: Nat, value: Nat, denied: Proof, allowed: Proof) Proof {
    return .{ .ir = binary("writeCases", base.ir, index.ir ++ "," ++ value.ir ++ "," ++ denied.ir ++ "," ++ allowed.ir) };
}
pub fn lockstep(count: Nat, comptime left: Path, comptime right: Path, exit: Proof, trip: Proof) Proof {
    return .{ .ir = binary("lockstep", count.ir, left.encodePath() ++ "," ++ right.encodePath() ++ "," ++ exit.ir ++ "," ++ trip.ir) };
}

fn bindingList(comptime bindings: []const Binding) Str {
    var rows: Str = "[";
    for (bindings, 0..) |b, i| rows = rows ++ (if (i == 0) "" else ",") ++
        binary(@tagName(b.bank), number(b.id), b.value.ir);
    return rows ++ "]";
}

/// A local symbolic definition inside a term, reduced during kernel replay.
pub fn letIn(comptime variable: anytype, value: @TypeOf(variable), body: anytype) @TypeOf(body) {
    return .{ .ir = binary("let", variable.ir, value.ir ++ "," ++ body.ir) };
}

/// Complete paths through the supported interprocedural LLVM fragment.
pub const Flow = struct {
    name: Str,
    functions: []const Str,
    paths: []const []const Flow.Event,

    pub const Tag = enum { enter, param, local, offset, read, write, leave, end, @"resume" };
    pub const Event = struct {
        tag: Tag,
        function: usize,
        frame: usize,
        dst: usize,
        src: usize,
        index: usize,
        readonly: usize,
        width: usize,
        serial: usize,
    };
    pub fn functionId(comptime f: Flow, comptime name: Str) Nat {
        for (f.functions, 0..) |s, i| {
            if (std.mem.eql(u8, s, name)) return num(i);
        }
        @compileError("unknown function in the captured call graph: " ++ name);
    }
};

/// Symbolic fields are projections of the kernel's subject, including for
/// users who construct an alternative comptime view of a Flow.
pub const Event = struct {
    function: Nat,
    frame: Nat,
    dst: Nat,
    src: Nat,
    index: Nat,
    readonly: Nat,
    width: Nat,
    serial: Nat,
};

pub fn Transition(comptime S: type) type {
    return struct { state: S, fault: Nat = num(0) };
}

pub fn walk(comptime f: Flow, comptime policy: anytype) Nat {
    const S = @TypeOf(policy).State;
    const state = symbolic(S, "state");
    var event: Event = undefined;
    for (std.meta.fieldNames(Event)) |key|
        @field(event, key) = .{ .ir = unary("event", ident(key)) };
    var steps: Str = "[";
    for (std.meta.fieldNames(Flow.Tag), 0..) |tag, i| {
        const result: Transition(S) = policy.step(state, @field(Flow.Tag, tag), event);
        steps = steps ++ (if (i == 0) "" else ",") ++ "[" ++ result.fault.ir ++ "," ++
            fields(S, result.state) ++ "]";
    }
    return .{ .ir = binary("walk", ident(f.name), sorts(S) ++ "," ++ fields(S, policy.initial()) ++ "," ++
        steps ++ "]," ++ policy.finish(state).ir) };
}

/// Reduce an entire flow to zero, with library-defined names for diagnostics.
pub fn walkProof(comptime Fault: type) Proof {
    var names: Str = "[";
    for (std.meta.fieldNames(Fault), 0..) |field, i| {
        if (i != @backingInt(@field(Fault, field)) or i >= 1000) @compileError("expected consecutive fault codes from zero");
        names = names ++ (if (i == 0) "" else ",") ++ ident(field);
    }
    return .{ .ir = unary("walkRefl", names ++ "]") };
}
