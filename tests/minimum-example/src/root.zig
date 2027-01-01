noinline fn head(data: [*]const u32) u32 {
    return data[0];
}

noinline fn pairEnd(data: [*]const u32) u32 {
    return data[1];
}

noinline fn pair(data: [*]const u32) u32 {
    return head(data) +% pairEnd(data);
}

export fn outer(data: [*]const u32) u32 {
    return pair(data) +% data[4];
}

export fn forwardTwo(right: [*]const u32, left: [*]const u32) u32 {
    return head(left) +% pairEnd(right);
}

export fn replace(data: [*]u32, value: u32) void {
    data[3] = value;
}

export fn unknown(data: [*]const u32, which: u32) u32 {
    return data[which];
}

export fn counted(data: [*]const u32, count: usize) u32 {
    if (count == 0) return 0;
    return pairEnd(data);
}

export fn checkedPair(data: [*]const u32, count: usize) u32 {
    if (count <= 1) return 0;
    return pair(data);
}

export fn unrelated(data: [*]const u32, count: usize, other: usize) u32 {
    _ = count;
    if (other <= 1) return 0;
    return pair(data);
}
