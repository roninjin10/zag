const std = @import("std");
const codes = [_]u16{ 17, 29, 43, 61 };
var changing = [_]u16{ 17, 29, 43, 61 };

noinline fn guarded(i: usize) u16 {
    const table: []const u16 = &codes;
    if (i >= table.len) return 0;
    return table[i];
}

export fn read(i: usize) u16 {
    return guarded(i);
}

export fn scan(value: u16) u8 {
    const table: []const u16 = &codes;
    for (table) |code| {
        if (value == code) return 1;
    }
    return 0;
}

export fn unchecked(i: usize) u16 {
    const table: []const u16 = &codes;
    return table[i];
}

export fn unrelated(i: usize, j: usize) u16 {
    const table: []const u16 = &codes;
    if (j < table.len) return table[i];
    return 0;
}

export fn mutable(i: usize) u16 {
    const table: []const u16 = &changing;
    if (i < table.len) return table[i];
    return 0;
}

export fn inArray(a: *const [4]u16, i: usize) u16 {
    if (i > 3) return 0;
    return a[i];
}

export fn tooLarge(a: *const [4]u16, i: usize) u16 {
    if (i > 4) return 0;
    return a[i];
}

const Tag = enum(u8) { red, green, blue, orange, black, turquoise, grey, rose };

export fn recognized(byte: u8) bool {
    return std.enums.fromInt(Tag, byte) != null;
}

export fn byBucket(a: *const [4]u16, i: usize) u16 {
    if (i >= 28) return 0;
    return a[i / 7];
}

export fn lastBucketTooLarge(a: *const [4]u16, i: usize) u16 {
    if (i >= 29) return 0;
    return a[i / 7];
}

export fn roundRobin(i: usize) u16 {
    const table: []const u16 = &codes;
    return table[i % 3];
}

export fn wrongModulo(i: usize) u16 {
    const table: []const u16 = &codes;
    return table[i % 5];
}

export fn offset(i: usize) u16 {
    const table: []const u16 = codes[1..];
    if (i >= table.len) return 0;
    return table[i];
}

export fn partial(i: usize) u16 {
    const table: []const u16 = &.{ 2, 3, undefined, 5 };
    if (i >= table.len) return 0;
    return table[i];
}

export fn prefix(i: usize, data: [*]const u16) u16 {
    const table: []const u16 = &codes;
    if (i >= table.len) return 0;
    const value = table[i];
    const other = guarded(i);
    return value +% other +% data[i];
}

export fn suffix(i: usize, data: [*]const u16) u16 {
    const a = data[i];
    const table: []const u16 = &codes;
    if (i >= table.len) return 0;
    return a +% table[i] +% guarded(i);
}
