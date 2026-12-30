const safe = @import("safe.zig");
const bytes = @import("bytes.zig");
const pixels = @import("pixels.zig");

// Store a ramp, append a checksum byte and sum the result.
pub fn checksum(n: u64) safe.Error!u64 {
    var image = try safe.alloc(n);
    defer safe.free(image);
    try pixels.fill(image, 1);
    const sum = bytes.sum(image);
    image = try safe.resize(image, n +% 1);
    const frame = safe.take(&image);
    defer safe.free(frame);
    {
        const last = try safe.window(frame, n, frame.len);
        try safe.write(last, 0, sum);
    }
    const data = try pixels.prefix(frame, frame.len);
    return try pixels.sum(data);
}

pub fn lookup(n: u64, index: u64) safe.Error!u64 {
    const image = try safe.alloc(n);
    defer safe.free(image);
    try pixels.fill(image, 1);
    return try safe.read(image, index);
}
