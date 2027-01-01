const Box = struct {
    borrows: usize,
    value: usize,
};

noinline fn acquire(input: ?*Box) ?*Box {
    const b = input orelse return null;
    b.borrows += 1;
    return b;
}

noinline fn release(b: *Box) void {
    b.borrows -= 1;
}

export fn inspect(input: ?*Box, n: usize) usize {
    const b = acquire(input) orelse return 0;
    defer release(b);
    if (n == 0) return b.value;
    var sum: usize = 0;
    var i: usize = 0;
    while (i < n) : (i += 1) {
        if (i == b.value) return sum;
        sum +%= 1;
    }
    return sum;
}

export fn missing(input: ?*Box, flag: bool) void {
    const b = acquire(input) orelse return;
    if (flag) return;
    release(b);
}

export fn twice(input: ?*Box) void {
    const b = acquire(input) orelse return;
    release(b);
    release(b);
}

export fn unrelated(input: ?*Box, other: *Box) usize {
    const b = acquire(input) orelse return 0;
    defer release(other);
    return b.value;
}

export fn relay(input: ?*Box) usize {
    return inspect(input, 9);
}
