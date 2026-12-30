// This module has no dependency on Zag.
pub fn transfer(dst: [*]u8, src: [*]const u8, length: usize) void {
    var pos: usize = 0;
    while (pos < length) : (pos += 1) {
        dst[pos] = src[pos];
    }
}
