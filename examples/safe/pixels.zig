const safe = @import("safe.zig");

pub fn fill(bytes: []u8, start: u64) safe.Error!void {
    var i: u64 = 0;
    while (i < bytes.len) {
        try safe.write(bytes, i, start +% i);
        i +%= 1;
    }
}

pub fn prefix(bytes: []const u8, n: u64) safe.Error![]const u8 {
    return try safe.view(bytes, 0, n);
}

pub fn sum(bytes: []const u8) safe.Error!u64 {
    var total: u64 = 0;
    var i: u64 = 0;
    while (i < bytes.len) {
        const x = try safe.read(bytes, i);
        if (x != 0) {
            total +%= x;
        }
        i +%= 1;
    }
    return total;
}
