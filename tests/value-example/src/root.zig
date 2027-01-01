const Log = struct { id: u64, count: usize };
const Outcome = struct {
    success: bool,
    left: u64,
    bytes: []const u8,
    logs: []const Log = &.{},
    details: ?u64 = null,
};

noinline fn cold(left: u64) Outcome {
    return Outcome{ .success = false, .left = left, .bytes = &.{} };
}

noinline fn select(left: u64, short: bool) Outcome {
    if (short) return Outcome{ .success = false, .left = left -% 1, .bytes = &.{} };
    return Outcome{ .success = true, .left = left, .bytes = &.{} };
}

noinline fn broken(left: u64, short: bool) Outcome {
    if (short) return Outcome{ .success = true, .left = left, .bytes = &.{} };
    return Outcome{ .success = short, .left = undefined, .bytes = &.{} };
}

noinline fn read(value: *const Outcome) u64 {
    return value.left;
}

export fn remaining(left: u64) u64 {
    const result = cold(left);
    return read(&result);
}

export fn chosen(left: u64, short: bool) u64 {
    const result = select(left, short);
    return read(&result);
}

export fn missing(left: u64, short: bool) u64 {
    const result = broken(left, short);
    return read(&result);
}

export fn noAuthority(left: u64, i: usize) u8 {
    const result = cold(left);
    return result.bytes[i];
}

export fn first(left: u64, input: [*]const u64, i: usize) u64 {
    const result = cold(left);
    const saved = read(&result);
    return saved +% input[i];
}

noinline fn plain(x: u32) struct { a: u32, b: u32 } {
    return .{ .a = x, .b = 13 };
}

export fn sum(x: u32) u32 {
    const pair = plain(x);
    return pair.a +% pair.b;
}

const Box = struct { item: *const u64, count: usize };

noinline fn wrap(item: *const u64) Box {
    return Box{ .item = item, .count = 1 };
}

export fn noPointeePermission(item: *const u64) u64 {
    const box = wrap(item);
    return box.item.*;
}

export fn guardedView(left: u64, i: usize) u8 {
    const result = cold(left);
    if (i < result.bytes.len) return result.bytes[i];
    return 0;
}
