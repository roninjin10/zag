const Words = struct { words: [5]u64 };
const Bytes = struct { bytes: [12]u8 };

noinline fn full(seed: u64) Words {
    var words: [5]u64 = undefined;
    for (&words, 0..) |*word, i| word.* = seed +% i;
    return .{ .words = words };
}

noinline fn split(seed: u64) Words {
    var words: [5]u64 = undefined;
    for (&words, 0..) |*word, i| {
        word.* = if (i < 3) seed else i;
    }
    return .{ .words = words };
}

noinline fn bytes() Bytes {
    var a: [12]u8 = undefined;
    for (&a) |*b| b.* = 7;
    return .{ .bytes = a };
}

noinline fn short(seed: u64) Words {
    var words: [5]u64 = undefined;
    for (words[0..4]) |*word| word.* = seed;
    return .{ .words = words };
}

noinline fn skipped(seed: u64) Words {
    var words: [5]u64 = undefined;
    for (&words, 0..) |*word, i| {
        if (i == 2) continue;
        word.* = seed;
    }
    return .{ .words = words };
}

export fn end(seed: u64) u64 {
    const result = full(seed);
    return result.words[4];
}

export fn last(seed: u64) u64 {
    const result = split(seed);
    return result.words[4];
}

export fn firstByte() u8 {
    const result = bytes();
    return result.bytes[0];
}

export fn shortRead(seed: u64) u64 {
    const result = short(seed);
    return result.words[4];
}

export fn hole(seed: u64) u64 {
    const result = skipped(seed);
    return result.words[2];
}
