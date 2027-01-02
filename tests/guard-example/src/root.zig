const Node = extern struct { value: usize };
const Container = extern struct { tag: usize, link: Node, count: usize };
const View = extern struct { flag: bool, link: *Node };

export fn owner(n: *Node) *Container {
    return @fieldParentPtr("link", n);
}

export fn maybe(n: *Node, required: usize) usize {
    const copy = n;
    if (copy.value >= required) return 0;
    const parent = owner(n);
    return parent.count;
}

export fn direct(v: *const View) usize {
    const view = v;
    if (view.flag) {
        const parent = owner(view.link);
        return parent.count;
    }
    return 0;
}

export fn nested(v: *const View, limit: usize) usize {
    const view = v;
    if (view.flag) return maybe(view.link, limit);
    return 0;
}

export fn mismatch(v: *const View, w: *const View) usize {
    const view = v;
    const other = w;
    if (view.flag) return owner(other.link).count;
    return 0;
}

export fn unchecked(v: *const View) usize {
    return owner(v.link).count;
}

extern fn change(v: *const View) void;

export fn interrupted(v: *const View) usize {
    const view = v;
    if (view.flag) {
        change(view);
        return owner(view.link).count;
    }
    return 0;
}
