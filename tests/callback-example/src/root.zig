const Table = extern struct {
    destroy: *const fn (*Table) callconv(.c) void,
    read: *const fn (*Table) callconv(.c) u32,
    query: *const fn (*Table) callconv(.c) u32,
    check: *const fn (*Table, u32) callconv(.c) bool,
    count: u32,
};

fn destroy(t: *Table) callconv(.c) void {
    t.count = 0;
}

fn read(t: *Table) callconv(.c) u32 {
    return t.count;
}

fn query(_: *Table) callconv(.c) u32 {
    return 7;
}

fn check(_: *Table, _: u32) callconv(.c) bool {
    return false;
}

export fn install(t: *Table) void {
    t.destroy = destroy;
    t.read = read;
    t.query = query;
    t.check = check;
}

export fn replace(t: *Table, f: *const fn (*Table) callconv(.c) u32) void {
    t.query = f;
}

export fn dynamic(t: *Table) u32 {
    return t.query(t);
}

export fn roundtrip(t: *Table) u32 {
    t.query = query;
    return t.query(t);
}

export fn overwritten(t: *Table) u32 {
    t.query = query;
    t.query = read;
    return t.query(t);
}

export fn dependsOnInput(t: *Table, which: bool) u32 {
    if (which) t.query = query;
    return t.query(t);
}

export fn fixed(_: *const u32) u32 {
    return 0xffffffff;
}

const Object = struct { table: Table, enabled: bool };
var storage: Object = undefined;

noinline fn acquire(ok: bool) error{Unavailable}!*Object {
    if (!ok) return error.Unavailable;
    return &storage;
}

extern fn available() bool;

noinline fn allocate() error{Unavailable}!*Object {
    return acquire(available());
}

export fn create() ?*Table {
    const obj = allocate() catch return null;
    obj.* = .{
        .table = .{ .destroy = destroy, .read = read, .query = query, .check = check, .count = 0 },
        .enabled = true,
    };
    return &obj.table;
}

export fn alias() ?*Table {
    return create();
}
