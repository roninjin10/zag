const std = @import("std");
const Allocator = std.mem.Allocator;

noinline fn checked(a: Allocator, n: usize) ![]u32 {
    const s = try a.alloc(u32, n);
    @memset(s, 0);
    return s;
}

export fn forward(a: *const Allocator, n: usize) ?[*]u32 {
    const words = checked(a.*, n) catch return null;
    return words.ptr;
}

export fn reserve(a: *const Allocator, n: usize) ?[*]u64 {
    const slots = a.alloc(u64, n) catch return null;
    @memset(slots, 4);
    return slots.ptr;
}

export fn literal(a: *const Allocator) ?[*]u64 {
    const slots = a.alloc(u64, 16) catch return null;
    return slots.ptr;
}

export fn recover(a: *const Allocator, n: usize, previous: *usize) ?[*]u64 {
    const slots = a.alloc(u64, n) catch {
        previous.* = n;
        return null;
    };
    return slots.ptr;
}
