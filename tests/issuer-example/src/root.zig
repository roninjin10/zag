const Node = extern struct { n: usize };
const Object = extern struct { tag: usize, node: Node, size: usize };
const Box = extern struct { header: usize, object: Object };
const View = extern struct { ready: bool, link: *Node };
const Method = *const fn (*anyopaque) error{OutOfMemory}!*Node;
const Ops = struct { get: Method };
const ops: Ops = .{ .get = relay };

export fn owner(node: *Node) *Object {
    return @fieldParentPtr("node", node);
}

export fn read(v: *const View) usize {
    const view = v;
    if (view.ready) {
        const parent = owner(view.link);
        return parent.size;
    }
    return 0;
}

export fn publish(v: *View, box: *Box, src: *const Object) void {
    const view = v;
    const backing = box;
    const tmp = src.*;
    backing.object = tmp;
    view.link = &backing.object.node;
    view.ready = true;
}

noinline fn select(box: *Box) error{OutOfMemory}!*Node {
    const backing = box;
    if (box.header == 0) return error.OutOfMemory;
    return &backing.object.node;
}

fn relay(ctx: *anyopaque) error{OutOfMemory}!*Node {
    const box: *Box = @ptrCast(@alignCast(ctx));
    return select(box) catch return error.OutOfMemory;
}

noinline fn dispatch(ctx: *anyopaque, table: *const Ops) usize {
    const value = table.get(ctx) catch return 0;
    return value.n;
}

export fn run(box: *Box) usize {
    return dispatch(box, &ops);
}
