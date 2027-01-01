const Pair = extern struct { key: u32, val: u32 };
noinline fn read(p: *const u32) u32 {
    return p.*;
}
noinline fn extra(p: *const Pair) u32 {
    return read(&p.val);
}
export fn compose(p: *const Pair) u32 {
    return extra(p);
}
export fn forward(x: u32) u32 {
    return read(&x);
}
export fn default(p: ?*u32) void {
    const v = p orelse return;
    v.* = 9;
}
noinline fn select(p: []const u32, i: usize) u32 {
    if (i < p.len) return p[i];
    return 0;
}
export fn within(a: *const [4]u32, i: usize) u32 {
    return select(a, i);
}
export fn fixed(a: *const [4]u32) u32 {
    return read(&a[2]);
}
export fn fill(p: *u32) void {
    p.* = 5;
}
export fn assign(p: *u32) void {
    fill(p);
}
noinline fn project(p: *const Pair) *const u32 {
    return &p.val;
}
export fn roundtrip(p: *const Pair) u32 {
    return read(project(p));
}
export fn relay(p: *const Pair) u32 {
    return forward(roundtrip(p));
}
export fn initial(p: *const Pair, list: [*]const u32, pos: usize) u32 {
    const v = read(project(p));
    return v +% list[pos];
}
