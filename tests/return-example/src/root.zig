const Box = struct {
    cursor: *const u64,
    index: u32,
};

noinline fn seed(item: *const u64) Box {
    return .{ .cursor = item, .index = 0 };
}

noinline fn first(item: *const u64) Box {
    return seed(item);
}

noinline fn relay(item: *const u64) Box {
    return first(item);
}

noinline fn selected(item: *const u64, pick: bool) Box {
    if (pick) return first(item);
    return relay(item);
}

noinline fn read(value: *const Box) u32 {
    return value.index;
}

export fn position(item: *const u64, pick: bool) u32 {
    const result = selected(item, pick);
    return read(&result);
}

export fn noPointee(item: *const u64) u64 {
    const result = relay(item);
    return result.cursor.*;
}

noinline fn incomplete(item: *const u64, pick: bool) Box {
    if (pick) return seed(item);
    return undefined;
}

export fn partial(item: *const u64, pick: bool) u32 {
    const result = incomplete(item, pick);
    return read(&result);
}

const Pair = struct { left: u32, right: u32 };

noinline fn direct(x: u32) Pair {
    return Pair{ .left = x, .right = 1 };
}

noinline fn forward(x: u32) Pair {
    return direct(x);
}

export fn sum(x: u32) u32 {
    const result = forward(x);
    return result.left +% result.right;
}

export fn output(x: u32, dst: *Pair) void {
    dst.* = forward(x);
}

noinline fn split(x: u32, flag: bool) Pair {
    if (flag) return direct(x);
    return Pair{ .left = x, .right = 2 };
}

export fn mixed(x: u32, flag: bool) u32 {
    const result = split(x, flag);
    return result.left;
}
