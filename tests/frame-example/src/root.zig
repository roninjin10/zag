const std = @import("std");

const Context = struct {
    allocator: std.mem.Allocator,
    saved: ?anyerror = null,
};

const Report = struct {
    count: usize,
    text: ?[]const u8 = null,
    code: u8,
};

noinline fn defaults(n: usize) Report {
    return Report{ .count = n, .text = null, .code = 3 };
}

noinline fn remember(ctx: *Context, reason: anyerror) void {
    if (ctx.saved == null) ctx.saved = reason;
}

noinline fn copy(ctx: *Context, n: usize) Report {
    var result = defaults(n);
    result.text = ctx.allocator.dupe(u8, "zag") catch |err| {
        remember(ctx, err);
        return result;
    };
    return result;
}

export fn use(ctx: *Context, n: usize, output: *Report) void {
    output.* = copy(ctx, n);
}

noinline fn other(ctx: *Context, n: usize, input: []const u8) Report {
    var result = defaults(n);
    result.text = ctx.allocator.dupe(u8, input) catch |err| {
        remember(ctx, err);
        return result;
    };
    return result;
}

export fn dynamic(ctx: *Context, n: usize, ptr: [*]const u8, output: *Report) void {
    output.* = other(ctx, n, ptr[0..n]);
}

noinline fn nonempty(ctx: *Context, n: usize) Report {
    var result = defaults(n);
    result.text = ctx.allocator.dupe(u8, "wider copy") catch |err| {
        remember(ctx, err);
        return result;
    };
    return result;
}

export fn second(ctx: *Context, n: usize, output: *Report) void {
    output.* = nonempty(ctx, n);
}

noinline fn changed(ctx: *Context, n: usize) Report {
    var result = defaults(n);
    result.text = ctx.allocator.dupe(u8, "bytes") catch |err| {
        result.code = 9;
        remember(ctx, err);
        return result;
    };
    return result;
}

export fn changedError(ctx: *Context, n: usize, output: *Report) void {
    output.* = changed(ctx, n);
}
