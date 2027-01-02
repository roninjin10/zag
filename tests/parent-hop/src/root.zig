const Node = extern struct { id: u64 };
const Owner = extern struct { node: Node, cost: u64 };
const Table = extern struct { get: *const fn (*const Node) callconv(.c) u64 };

fn read(n: *const Node) callconv(.c) u64 {
    const o: *const Owner = @fieldParentPtr("node", n);
    return o.cost;
}

noinline fn identity(o: *const Owner) *const Owner {
    return o;
}

extern fn finish() void;

export fn fromReturn(o: *const Owner) u64 {
    return read(&identity(o).node);
}

export fn beforeFinish(o: *const Owner) u64 {
    const x = read(&o.node);
    finish();
    return x;
}

export fn branch(o: *const Owner, done: bool) u64 {
    if (done) {
        finish();
        return 0;
    }
    return read(&identity(o).node);
}

export fn viaSlot(t: *Table, o: *const Owner) u64 {
    t.get = read;
    return t.get(&o.node);
}
