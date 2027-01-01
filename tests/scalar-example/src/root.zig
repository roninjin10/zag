const std = @import("std");

noinline fn predicate(x: usize) bool {
    std.debug.assert(x > 0);
    return x & (x - 1) == 0;
}

noinline fn demand(x: usize) void {
    std.debug.assert(predicate(x));
}

export fn precise() void {
    demand(8);
}

export fn different() void {
    demand(32);
}

export fn arbitrary(x: usize) void {
    demand(x);
}

export fn zero() void {
    demand(0);
}

export fn mismatched() void {
    demand(3);
}

export fn prefix(p: [*]const u8, i: usize) u8 {
    demand(8);
    return p[i];
}

export fn before(p: [*]const u8, i: usize) u8 {
    const a = p[i];
    demand(8);
    return a;
}

export fn rounded(x: usize) usize {
    return std.mem.alignForward(usize, x, 16);
}

export fn fromBytes() usize {
    return std.mem.Alignment.fromByteUnits(64).toByteUnits();
}
