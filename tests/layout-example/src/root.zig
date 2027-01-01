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

const Outer = extern struct { id: u8, record: Record, final: u32 };

noinline fn create(id: u8, value: u64) Outer {
    return .{
        .id = id,
        .record = .{ .a = value, .b = 2, .c = 3 },
        .final = 0,
    };
}

noinline fn read(result: Outer) u64 {
    return result.record.a;
}

export fn readConstructed(id: u8, value: u64) u64 {
    return read(create(id, value));
}
