// The old buffer contains a user byte when the second request is made.
const safe = @import("safe.zig");

pub fn resizeByte(value: u64, size: u64) safe.Error!u64 {
    var bytes = try safe.alloc(1);
    defer safe.free(bytes);
    try safe.write(bytes, 0, value);
    bytes = try safe.resize(bytes, size);
    return try safe.read(bytes, 0);
}
