const std = @import("std");

const Color = enum(u8) {
    red = 1,
    blue = 7,
    green = 23,
};

noinline fn lookup(input: u8) [*:0]const u8 {
    const color = std.enums.fromInt(Color, input) orelse return "unknown";
    return @tagName(color).ptr;
}

noinline fn forward(input: u8) [*:0]const u8 {
    return lookup(input);
}

export fn label(input: u8) [*:0]const u8 {
    return forward(input);
}

export fn literal(input: u8) [*:0]const u8 {
    if (input == 0) return "";
    return "a\x00b";
}

export fn arbitrary(input: [*:0]const u8) [*:0]const u8 {
    return input;
}

export fn mixed(input: u8, fallback: [*:0]const u8) [*:0]const u8 {
    if (input == 0) return fallback;
    return "exact";
}

var bytes: [4:0]u8 = "text".*;

export fn writable() [*:0]const u8 {
    return &bytes;
}

export fn offset() [*:0]const u8 {
    return "abcde"[1..].ptr;
}

const Extended = enum(u8) { first = 1, _ };

export fn uncertain(input: u8) [*:0]const u8 {
    const example: Extended = @fromBackingInt(@intCast(input));
    return @tagName(example).ptr;
}

export fn callback(f: *const fn () callconv(.c) [*:0]const u8) [*:0]const u8 {
    return f();
}

export fn amount() usize {
    return 37;
}

export fn disabled() bool {
    return false;
}

export fn enabled() bool {
    return true;
}

export fn other(input: u8) usize {
    _ = input;
    return 37;
}

noinline fn recognized(input: u8) c_int {
    _ = std.enums.fromInt(Color, input) orelse return 0;
    return 1;
}

export fn member(input: u8) c_int {
    return recognized(input);
}

export fn noValue() ?*const u8 {
    return null;
}
