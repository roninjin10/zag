// Each function expects one initialized, writable four-byte pixel.
pub fn rgbaToBgra(p: [*]u8) void {
    const red = p[0];
    p[0] = p[2];
    p[2] = red;
}

pub fn argbToRgba(p: [*]u8) void {
    const alpha = p[0];
    p[0] = p[1];
    p[1] = p[2];
    p[2] = p[3];
    p[3] = alpha;
}
