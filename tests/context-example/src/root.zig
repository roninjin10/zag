const Slot = extern struct { value: usize };
const Other = extern struct { value: usize };

export fn inspect(ctx: *const anyopaque) usize {
    const slot: *const Slot = @ptrCast(@alignCast(ctx));
    return slot.value;
}

export fn update(ctx: *anyopaque, value: usize) void {
    const slot: *Slot = @ptrCast(@alignCast(ctx));
    slot.value = value;
}

export fn read(slot: *const Slot) usize {
    return inspect(slot);
}

export fn write(slot: *Slot, value: usize) void {
    update(slot, value);
}

export fn erased(ctx: *const anyopaque) usize {
    return inspect(ctx);
}

export fn entry(slot: *const Slot) usize {
    return read(slot);
}

export fn separate(other: *const Other) usize {
    return other.value;
}

export fn pass(slot: *const Slot, f: *const fn () callconv(.c) void) usize {
    const value = inspect(slot);
    f();
    return value;
}
