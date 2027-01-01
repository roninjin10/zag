noinline fn readBounded(bytes: [*]const u8, n: usize, offset: usize) u8 {
    if (offset >= n) return 0;
    return bytes[offset];
}

export fn relayCount(bytes: [*]const u8, n: usize, offset: usize) u8 {
    return readBounded(bytes, n, offset);
}

export fn independentCount(bytes: [*]const u8, n: usize, use: usize, offset: usize) u8 {
    _ = n;
    return readBounded(bytes, use, offset);
}

export fn lookup(table: *const [256]u32, selector: u8) u32 {
    return table[selector];
}

noinline fn select(bytes: []const u8, offset: usize) u8 {
    if (offset < bytes.len) return bytes[offset];
    return 0;
}

export fn asSlice(bytes: ?[*]const u8, n: usize, offset: usize) u8 {
    const base = bytes orelse return 0;
    return select(base[0..n], offset);
}

const Line = extern struct { start: u32, end: u32 };
noinline fn width(line: Line) u32 {
    return line.end -% line.start;
}

export fn range(start: u32, end: u32) u32 {
    return width(.{ .start = start, .end = end });
}
