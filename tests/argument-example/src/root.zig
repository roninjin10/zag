const Settings = struct {
    limit: u64,
    label: []const u8,
    active: bool,
    tags: []const u32 = &.{},
    quota: ?u64 = null,
};

const full = Settings{ .limit = 42, .label = "unit", .active = true, .quota = 11 };
const empty = Settings{ .limit = 13, .label = &.{}, .active = false };

noinline fn bound(settings: Settings) u64 {
    return settings.limit;
}

noinline fn choose(left: Settings, right: Settings, take_left: bool) u64 {
    return if (take_left) left.limit else right.limit;
}

noinline fn useLabel(settings: Settings) u8 {
    return settings.label[0];
}

export fn first() u64 {
    return bound(full);
}

export fn second() u64 {
    return bound(empty);
}

export fn both(flag: bool) u64 {
    return choose(full, empty, flag);
}

export fn before(callback: *const fn () callconv(.c) void) u64 {
    const value = bound(full);
    callback();
    return value;
}

export fn missingField() u64 {
    return bound(.{ .limit = undefined, .label = "unit", .active = true });
}

export fn missingSlice() u64 {
    return bound(.{ .limit = 11, .label = undefined, .active = false });
}

export fn noReadGrant() u8 {
    return useLabel(full);
}
