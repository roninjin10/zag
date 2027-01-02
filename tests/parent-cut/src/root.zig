const Node = extern struct { id: u64 };
const Owner = extern struct { node: Node, cost: u64 };

noinline fn identity(o: *const Owner) *const Owner {
    return o;
}

noinline fn get(o: *const Owner) u64 {
    return o.cost;
}

extern fn finish() void;

export fn projected(o: *const Owner, done: bool) u64 {
    if (done) {
        finish();
        return 0;
    }
    const field = &identity(o).node;
    const recovered: *const Owner = @fieldParentPtr("node", field);
    return get(recovered);
}

noinline fn set(n: *Node, value: *const u64) void {
    const o: *Owner = @fieldParentPtr("node", n);
    o.cost = value.*;
}

export fn sibling(o: *Owner) void {
    set(&o.node, &o.cost);
}

export fn separate(o: *Owner, v: *const u64) void {
    set(&o.node, v);
}
