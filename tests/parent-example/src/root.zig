const Counter = extern struct { count: u32 };
const Object = extern struct { tag: u64, counter: Counter, other: Counter };
const Wrapper = extern struct { serial: u64, object: Object };

export fn read(c: *const Counter) u64 {
    const o: *const Object = @alignCast(@fieldParentPtr("counter", c));
    return o.tag;
}

export fn clear(c: *Counter) void {
    const o: *Object = @alignCast(@fieldParentPtr("counter", c));
    o.tag = 0;
}

export fn exact(o: *const Object) u64 {
    return read(&o.counter);
}

export fn update(o: *Object) void {
    clear(&o.counter);
}

export fn nested(w: *const Wrapper) u64 {
    return read(&w.object.counter);
}

export fn unbound(c: *const Counter) u64 {
    return read(c);
}

export fn local(o: *const Object) u64 {
    const c = &o.counter;
    const again: *const Object = @alignCast(@fieldParentPtr("counter", c));
    return again.tag;
}

export fn forward(o: *const Object) u64 {
    return exact(o);
}
