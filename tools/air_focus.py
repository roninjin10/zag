"""Bounded capture for proof runs on large module graphs."""
import json
import re


def focus(source, selection):
    names = selection.split(",")
    if not all(re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]*", n) for n in names):
        raise ValueError("expected comma-separated function names for ZAG_AIR_FOCUS")
    guard = " or\n        ".join("std.mem.endsWith(u8, name, " + json.dumps("." + n) + ")"
                                 for n in names)
    for anchor, new in [
        ("    const name = nav.fqn.toSlice(ip);\n    const declaration =",
         "    const name = nav.fqn.toSlice(ip);\n    if (!(" + guard + ")) return;\n    const declaration ="),
        ("oksolc.fresh-air.v3", "zag.air-focus.v1"),
        (".array_to_slice, .trunc, .load,", ".array_to_slice, .trunc, .byte_swap, .load,"),
        ("    if (ty.zigTypeTag(zcu) == .void) return json(w, .{ .kind = \"unit\" });",
         ARRAY + "    if (ty.zigTypeTag(zcu) == .void) return json(w, .{ .kind = \"unit\" });"),
    ]:
        if source.count(anchor) != 1:
            raise ValueError("unexpected Zean encoder at " + anchor)
        source = source.replace(anchor, new)
    return source


ARRAY = r'''    if (ty.zigTypeTag(zcu) == .array and ty.childType(zcu).toIntern() == .u8_type and
        ty.sentinel(zcu) == null and ty.arrayLen(zcu) <= 4096)
    {
        const ip = &zcu.intern_pool;
        const storage = switch (ip.indexToKey(value.toIntern())) {
            .aggregate => |a| a.storage,
            else => return json(w, .{ .kind = "unsupported", .reason = "byte-array-storage" }),
        };
        var buf: [4096]u8 = undefined;
        const n: usize = @intCast(ty.arrayLen(zcu));
        for (0..n) |i| {
            const child = switch (storage) {
                .elems => |elems| elems[i],
                .repeated_elem => |elem| elem,
                .bytes => |bytes| {
                    buf[i] = bytes.at(i, ip);
                    continue;
                },
            };
            if (ip.indexToKey(child) != .int)
                return json(w, .{ .kind = "unsupported", .reason = "noninteger-byte" });
            const raw = Value.fromInterned(child).getUnsignedInt(zcu) orelse
                return json(w, .{ .kind = "unsupported", .reason = "unknown-byte" });
            buf[i] = @intCast(raw);
        }
        try w.writeAll("{\"kind\":\"bytes\",\"type\":");
        try writeType(w, ty, zcu);
        try w.writeAll(",\"data\":[");
        for (buf[0..n], 0..) |b, i| {
            if (i != 0) try w.writeByte(',');
            try w.print("{d}", .{b});
        }
        return w.writeAll("]}");
    }
'''


def compact(source):
    """Keep only call targets and instruction tags. Use build-local IDs for joins."""
    if source.count("oksolc.fresh-air.v3") != 1:
        raise ValueError("unexpected Zean schema")
    source = source.replace("oksolc.fresh-air.v3", "zag.air-inventory.v2")
    i = source.index("    if (depth >= 16) return json(w,")
    source = source[:i] + '''    switch (ty.zigTypeTag(zcu)) {
        .@"struct", .@"enum", .array, .@"union" =>
            return json(w, .{ .kind = "unsupported", .zigTypeTag = @tagName(ty.zigTypeTag(zcu)) }),
        else => {},
    }
''' + source[i:]
    i = source.index("    if (!visited) {", source.index("fn writeInstruction("))
    j = source.index("fn writeSwitchRange(", i)
    source = source[:i] + r'''    if (visited) switch (inst.tag) {
        .call, .call_always_tail, .call_never_tail, .call_never_inline => {
            try w.writeAll(",\"callee\":");
            try writeRef(w, air.unwrapCall(index).callee, zcu);
        },
        else => {},
    };
    try w.writeByte('}');
}

''' + source[j:]
    # Do not decode generic parameters or source validity in a coverage run.
    i = source.index("    // The v1 extension is emitted")
    j = source.index("    for (0..air.instructions.len)", i)
    source = source[:i] + r'''    try w.writeAll(",\"instructions\":[");
''' + source[j:]
    for anchor, new in [
        ("    const name = nav.fqn.toSlice(ip);",
         '''    const name = try std.fmt.allocPrint(comp.gpa, "{s}#{d}", .{ nav.fqn.toSlice(ip), @backingInt(func_index) });
    defer comp.gpa.free(name);'''),
        ("writeFunctionIdentity(w, func, zcu)", "writeFunctionIdentity(w, func, value.toIntern(), zcu)"),
        ("writeFunctionIdentity(w, owner, zcu)", "writeFunctionIdentity(w, owner, func.generic_owner, zcu)"),
        ("fn writeFunctionIdentity(w: *Writer, func: InternPool.Key.Func, zcu:",
         "fn writeFunctionIdentity(w: *Writer, func: InternPool.Key.Func, id: InternPool.Index, zcu:"),
        ("    try json(w, .{ .name = nav.fqn.toSlice(ip),",
         '''    const name = std.fmt.allocPrint(zcu.comp.gpa, "{s}#{d}", .{ nav.fqn.toSlice(ip), @backingInt(id) }) catch return error.WriteFailed;
    defer zcu.comp.gpa.free(name);
    try json(w, .{ .name = name,'''),
    ]:
        if source.count(anchor) != 1:
            raise ValueError("unexpected Zean encoder at " + anchor)
        source = source.replace(anchor, new)
    return source
