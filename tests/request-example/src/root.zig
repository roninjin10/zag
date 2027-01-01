const std = @import("std");

const Record = extern struct { a: u64, b: u64, c: u64 };

export fn reserveRecords(allocator: *const std.mem.Allocator, count: usize) ?[*]Record {
    const records = allocator.alloc(Record, count) catch return null;
    return records.ptr;
}

export fn reserveBytes(allocator: *const std.mem.Allocator, count: usize) ?[*]u8 {
    const bytes = allocator.alloc(u8, count) catch return null;
    return bytes.ptr;
}
