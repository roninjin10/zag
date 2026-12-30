//! Trusted runtime for the sequential Safe Zag source profile.
//! Only the admitted caller discipline makes the owning slice API safe.
const root = @import("root");
const libc = struct {
    extern "c" fn calloc(count: usize, size: usize) ?[*]u8;
    extern "c" fn free(ptr: [*]u8) void;
};

pub const Error = error{ OutOfMemory, Bounds };

pub fn alloc(size: u64) Error![]u8 {
    if (@hasDecl(root, "zagFailRequest")) {
        if (root.zagFailRequest()) return error.OutOfMemory;
    }
    if (size == 0) return &.{};
    if (size > 0x7fff_ffff_ffff_ffff) return error.OutOfMemory;
    const ptr = libc.calloc(size, 1) orelse return error.OutOfMemory;
    return ptr[0..size];
}

pub fn free(bytes: []u8) void {
    if (bytes.len != 0) libc.free(bytes.ptr);
}

pub fn resize(bytes: []u8, size: u64) Error![]u8 {
    // Allocate first. On failure the old contents and owner are unchanged.
    const fresh = try alloc(size);
    const n = @min(bytes.len, size);
    if (n != 0) @memcpy(fresh[0..n], bytes[0..n]);
    free(bytes);
    return fresh;
}

pub fn take(owner: *[]u8) []u8 {
    const value = owner.*;
    owner.* = &.{};
    return value;
}

pub fn read(bytes: []const u8, index: u64) Error!u64 {
    if (index >= bytes.len) return error.Bounds;
    return bytes[index];
}

pub fn write(bytes: []u8, index: u64, value: u64) Error!void {
    if (index >= bytes.len) return error.Bounds;
    bytes[index] = @truncate(value);
}

pub fn view(bytes: []const u8, lo: u64, hi: u64) Error![]const u8 {
    if (lo > hi or hi > bytes.len) return error.Bounds;
    return bytes[lo..hi];
}

pub fn window(bytes: []u8, lo: u64, hi: u64) Error![]u8 {
    if (lo > hi or hi > bytes.len) return error.Bounds;
    return bytes[lo..hi];
}
