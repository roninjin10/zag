const std = @import("std");

noinline fn head(s: []const u8) u8 {
    if (s.len == 0) return 0;
    return s[0];
}

noinline fn pick(s: []const u16, i: usize) u16 {
    return if (i < s.len) s[i] else 0;
}

export fn fromString() u8 {
    return head("zag");
}

export fn fromNumbers(i: usize) u16 {
    return pick(&.{ 7, 11, 23, 44 }, i);
}

export fn fromArgument(data: [*]const u8, n: usize) u8 {
    return head(data[0..n]);
}

export fn copy(a: *const std.mem.Allocator) ?[*]u8 {
    const s = a.dupe(u8, "proof") catch return null;
    return s.ptr;
}

export fn copyView(a: *const std.mem.Allocator, p: [*]const u8, n: usize) ?[*]u8 {
    const s = a.dupe(u8, p[0..n]) catch return null;
    return s.ptr;
}

var bytes: [4]u8 = .{ 1, 2, 3, 4 };
export fn mutable(value: u8) u8 {
    bytes[0] = value;
    return head(&bytes);
}

export fn copyUnrelatedCount(a: *const std.mem.Allocator, p: [*]const u8, n: usize, other: usize) ?[*]u8 {
    _ = n;
    const s = a.dupe(u8, p[0..other]) catch return null;
    return s.ptr;
}

export fn padded(a: *const std.mem.Allocator) ?[*]u24 {
    const s = a.dupe(u24, &.{ 7, 8, 9 }) catch return null;
    return s.ptr;
}

export fn secondPadded(a: *const std.mem.Allocator) ?[*]u24 {
    const s = a.dupe(u24, &.{ 10, 11, 12 }) catch return null;
    return s.ptr;
}

noinline fn pair(s: []const u8, t: []const u8) u8 {
    if (s.len == 0 or t.len == 0) return 0;
    return s[0] +% t[0];
}

export fn twoStrings() u8 {
    return pair("zag", "air");
}
