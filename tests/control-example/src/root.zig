noinline fn peek(x: *const u8) u8 {
    return x.*;
}

noinline fn poke(p: *u8, n: u8) void {
    p.* = n;
}

var global: u8 = 0;

noinline fn change() u8 {
    global +%= 1;
    return global;
}

export fn alternative(p: *const u8, flag: bool) u8 {
    if (flag) return change();
    return peek(p);
}

export fn localEffect(p: *const u8, flag: bool) u8 {
    if (flag) return global;
    return peek(p);
}

export fn continuation(p: *const u8, flag: bool) u8 {
    if (flag) _ = change();
    return peek(p);
}

export fn nested(p: *const u8, q: *const u8, a: bool, b: bool) u8 {
    const n = peek(p);
    if (a) {
        if (b) return n +% change();
        return n +% peek(q);
    }
    return peek(p) +% n;
}

export fn select(p: *u8, index: u8) u8 {
    switch (index) {
        0 => return change(),
        1 => poke(p, 8),
        2 => return peek(p),
        else => return 0,
    }
    return peek(p);
}

export fn optional(p: ?*const u8) u8 {
    const ptr = p orelse return change();
    return peek(ptr);
}

export fn repeat(p: *const u8, flags: [*]const bool, n: usize) u8 {
    var total: u8 = 0;
    for (flags[0..n]) |flag| {
        total +%= if (flag) change() else peek(p);
    }
    return total;
}

export fn after(p: *const u8, flag: bool) u8 {
    _ = change();
    if (flag) return peek(p);
    return 0;
}

export fn loopElse(p: *const u8, n: usize) u8 {
    if (n != 0) {
        var v: u8 = 0;
        for (0..n) |_| v +%= change();
        return v;
    }
    return peek(p);
}

export fn private(flag: bool, n: u8) u8 {
    if (flag) return change();
    var cell: u8 = undefined;
    poke(&cell, n);
    return peek(&cell);
}

export fn both(p: *const u8, a: bool, b: bool) u8 {
    if (a) _ = change();
    return if (b) peek(p) else 0;
}

export fn demand(p: *const u8, q: [*]const u8, flag: bool) u8 {
    const first = peek(p);
    if (flag) return change();
    const third = q[2];
    return first +% third +% peek(p);
}

export fn omit(p: *const u8, q: [*]const u8, flag: bool) u8 {
    if (flag) return q[7] +% change();
    return peek(p);
}

export fn aliasing(p: *u8, n: u8, flag: bool) u8 {
    if (flag) return change();
    poke(p, n);
    return peek(p);
}

export fn trySuccess(p: *const u8, n: u8) u8 {
    const result = byte(n) catch return change();
    return result +% peek(p);
}

noinline fn byte(n: u8) error{Empty}!u8 {
    if (n == 0) return error.Empty;
    return n;
}
