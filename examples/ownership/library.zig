const ops = @import("src/operations.zig");

export fn update(dst: *u8, src: *const u8, choice: u8) void {
    ops.update(dst, src, choice);
}

export fn select(x: *u8) *u8 {
    return ops.lend(x);
}
