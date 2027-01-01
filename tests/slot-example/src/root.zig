const Pair = struct { a: u64, b: u64 };

noinline fn fill(out: *u64, value: u64) void {
    out.* = value;
}

noinline fn pair(value: u64, out: *Pair) void {
    out.* = Pair{ .a = value, .b = value +% 1 };
}

noinline fn partial(out: *Pair, value: u64) void {
    out.a = value;
}

noinline fn conditional(out: *u64, ok: bool) void {
    if (ok) out.* = 1;
}

noinline fn consume(out: *const u64) u64 {
    return out.*;
}

export fn supplied(value: u64) u64 {
    var x: u64 = undefined;
    fill(&x, value);
    return consume(&x);
}

export fn together(value: u64) u64 {
    var x: Pair = undefined;
    pair(value, &x);
    return x.b;
}

export fn incomplete(value: u64) u64 {
    var x: Pair = undefined;
    partial(&x, value);
    return x.b;
}

export fn possibly(ok: bool) u64 {
    var x: u64 = undefined;
    conditional(&x, ok);
    return x;
}

export fn skipped(value: u64, ok: bool) u64 {
    var x: u64 = undefined;
    if (ok) fill(&x, value);
    return x;
}

export fn local(value: u64) u64 {
    var x: Pair = undefined;
    x.a = value;
    return consume(&x.a);
}

export fn other(value: u64) u64 {
    var x: Pair = undefined;
    x.a = value;
    return consume(&x.b);
}

export fn early(value: u64, p: [*]const u64, n: usize) u64 {
    var x: u64 = undefined;
    fill(&x, value);
    const y = consume(&x);
    return p[n] +% y;
}

export fn clobber(value: u64) u64 {
    var x: u64 = undefined;
    fill(&x, value);
    x = undefined;
    return x;
}
