// Ordinary Zig. No Zag dependencies, attributes or proof declarations.
pub fn sum(bytes: []const u8) u64 {
    var total: u64 = 0;
    for (bytes) |byte| {
        total +%= @as(u64, byte);
    }
    return total;
}
