noinline fn take(n: u64) u64 {
    return n +% 1;
}

noinline fn choose(value: u64, ok: bool) ?u64 {
    if (ok) return value;
    return null;
}

noinline fn checked(value: u64, ok: bool) error{Absent}!u64 {
    if (ok) return value;
    return error.Absent;
}

noinline fn twice(value: u64, ok: bool) error{Absent}!u64 {
    const x = try checked(value, ok);
    return take(x);
}

export fn fallback(value: u64, ok: bool) u64 {
    return take(choose(value, ok) orelse 3);
}

export fn stop(value: u64, ok: bool) u64 {
    const x = choose(value, ok) orelse return 1;
    return take(x);
}

export fn branch(value: u64, other: u64, ok: bool) u64 {
    return take(if (ok) value else other);
}

export fn partial(value: u64, ok: bool) u64 {
    return take(if (ok) value else undefined);
}

export fn recover(value: u64, ok: bool) u64 {
    const x = twice(value, ok) catch return 1;
    return take(x);
}

noinline fn maybeRef(p: *const u64, ok: bool) ?*const u64 {
    return if (ok) p else null;
}

export fn opaqueLoad(p: *const u64, ok: bool) u64 {
    const q = maybeRef(p, ok) orelse return 0;
    return q.*;
}

export fn early(value: u64, ok: bool, p: [*]const u64, i: usize) u64 {
    const a = take(choose(value, ok) orelse 1);
    return a +% p[i];
}

export fn later(value: u64, ok: bool, p: [*]const u64, i: usize) u64 {
    const a = p[i];
    return a +% take(choose(value, ok) orelse 1);
}
