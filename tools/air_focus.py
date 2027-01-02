"""Bounded capture for proof runs on large module graphs."""
import json
import re


def match(selection):
    names = selection.split(",")
    if not all(re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]*", n) for n in names):
        raise ValueError("expected comma-separated function names for ZAG_AIR_FOCUS")
    return " or\n        ".join("std.mem.endsWith(u8, name, " + json.dumps("." + n) + ")"
                                 for n in names)


def focus(source, selection, *, callers=False, via=None):
    guard = match(selection)
    if via and not callers:
        raise ValueError("ZAG_AIR_VIA requires ZAG_AIR_CALLERS=1")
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
    if callers:
        source = caller_export(source, guard, match(selection + "," + via) if via else guard)
    # Match selectors before appending the compiler's specialization ID.
    marker = "    const selected = " if callers else "    if (!("
    source = source.replace(marker + guard, marker + guard.replace("u8, name,", "u8, nav.fqn.toSlice(ip),"))
    return indexed(source.replace("zag.air-focus.v1", "zag.air-focus.v2")
                         .replace("zag.air-caller.v1", "zag.air-caller.v2"))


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
    return indexed(source)


def indexed(source):
    """Pair definitions and direct calls using Zig's build-local function index."""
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


def caller_export(source, guard, incoming):
    """Export an independent scalar projection at direct callers."""
    i = source.index("pub fn captureFunction(")
    source = source[:i] + PROJECT.replace("SELECT", incoming) + source[i:]
    a = '    const path = try std.mem.print(&path_buffer, "{x}.json", .{&hash});'
    b = r'    try w.writeAll("{\"schema\":\"zag.air-focus.v1\",\"capturePoint\":\"after-sema-before-legalize\",\"name\":");'
    c = r'    try w.writeAll(",\"signature\":{\"callingConvention\":");'
    for anchor, new in [
        ("    if (!(" + guard + ")) return;", "    const selected = " + guard + ";"),
        ("    defer visited.deinit(comp.gpa);", """    defer visited.deinit(comp.gpa);
    if (!selected) {
        for (0..air.instructions.len) |i| {
            if (visited.isSet(i) and isSelectedCall(air, @fromBackingInt(@intCast(i)), zcu)) break;
        } else return;
    }"""),
        (a, """    const path = if (selected) try std.mem.print(&path_buffer, "{x}.json", .{&hash})
        else try std.mem.print(&path_buffer, "{d}.caller", .{@backingInt(func_index)});"""),
        (b, "    if (selected) " + b.strip()[:-1] + "\n    else " +
         b.strip().replace("zag.air-focus.v1", "zag.air-caller.v1")),
        (c, r'''    if (!selected) {
        try w.writeAll(",\"body\":");
        try writeIndices(w, air.getMainBody());
        try w.writeAll(",\"instructions\":[");
        for (0..air.instructions.len) |i| {
            if (i != 0) try w.writeByte(',');
            try writeProjection(w, air, @fromBackingInt(@intCast(i)), visited.isSet(i), zcu);
        }
        try w.writeAll("]}\n");
        return w.flush();
    }
''' + c),
    ]:
        if source.count(anchor) != 1:
            raise ValueError("unexpected caller anchor " + anchor)
        source = source.replace(anchor, new)
    return source


PROJECT = r'''fn isSelectedCall(air: *const Air, index: Air.Inst.Index, zcu: *Zcu) bool {
    switch (air.instructions.items(.tag)[@backingInt(index)]) {
        .call, .call_always_tail, .call_never_tail, .call_never_inline => {},
        else => return false,
    }
    const ref = air.unwrapCall(index).callee.toInterned() orelse return false;
    const ip = &zcu.intern_pool;
    const func = switch (ip.indexToKey(ref)) {
        .func => |f| f,
        else => return false,
    };
    const name = ip.getNav(func.owner_nav).fqn.toSlice(ip);
    return SELECT;
}

fn writeProjection(w: *Writer, air: *const Air, index: Air.Inst.Index, visited: bool, zcu: *Zcu) Writer.Error!void {
    if (!visited) return w.writeAll("null");
    const inst = air.instructions.get(@backingInt(index));
    if (isSelectedCall(air, index, zcu)) return writeInstruction(w, air, index, true, zcu);
    switch (inst.tag) {
        .block, .loop, .cond_br, .switch_br, .@"try", .try_cold, .br, .repeat,
        .add, .sub, .int_cast, .bit_cast, .trunc, .bit_and,
        .cmp_eq, .cmp_neq, .cmp_lt, .cmp_lte, .cmp_gt, .cmp_gte,
        .wrap_optional, .optional_payload, .is_non_null, .is_null,
        .slice_len, .slice_ptr, .slice, .ptr_add,
        => return writeInstruction(w, air, index, true, zcu),
        else => {},
    }
    const ty = air.typeOfIndex(index, &zcu.intern_pool);
    try w.print("{{\"index\":{d},\"tag\":", .{@backingInt(index)});
    try json(w, @tagName(inst.tag));
    if (inst.tag == .arg) try w.print(",\"zirParameterIndex\":{d}", .{inst.data.arg.zir_param_index});
    if (inst.tag == .optional_payload_ptr_set) {
        if (inst.data.ty_op.operand.toIndex()) |dst| {
            try w.print(",\"destination\":{d}", .{@backingInt(dst)});
        }
    }
    if (inst.tag == .store) {
        if (inst.data.bin_op.lhs.toIndex()) |dst| {
            try w.print(",\"destination\":{d}", .{@backingInt(dst)});
        }
    }
    if (inst.tag == .store) {
        if (inst.data.bin_op.rhs.toIndex()) |src| {
            try w.print(",\"storedValue\":{d}", .{@backingInt(src)});
        }
    }
    const slice = ty.zigTypeTag(zcu) == .pointer and ty.isSlice(zcu) and ty.childType(zcu).toIntern() == .u8_type;
    const descriptor = (inst.tag == .alloc or inst.tag == .ptr_cast) and ty.zigTypeTag(zcu) == .pointer and
        ty.childType(zcu).zigTypeTag(zcu) == .pointer and ty.childType(zcu).isSlice(zcu) and
        ty.childType(zcu).childType(zcu).toIntern() == .u8_type;
    if ((inst.tag == .load and slice) or (inst.tag == .ptr_cast and descriptor)) {
        try w.writeAll(",\"operand\":");
        try writeRef(w, inst.data.ty_op.operand, zcu);
    }
    if (slice) switch (inst.tag) {
        .call, .call_always_tail, .call_never_tail, .call_never_inline => {
            try w.writeAll(",\"returnedBy\":");
            try writeRef(w, air.unwrapCall(index).callee, zcu);
        },
        else => {},
    };
    if (ty.zigTypeTag(zcu) == .int or slice or descriptor)
    {
        try w.writeAll(",\"type\":");
        try writeType(w, ty, zcu);
    }
    try w.writeAll(",\"opaque\":true}");
}

'''


def access(source):
    """Retain a compact structured, indexed memory projection of every body."""
    from pathlib import Path
    source = compact(source).replace("zag.air-inventory.v2", "zag.air-access.v14")
    i = source.index("fn writeInstruction(")
    j = source.index("fn writeSwitchRange(", i)
    source = source[:i] + Path(__file__).with_name("air_access.zig").read_text() + "\n" + source[j:]
    i = source.index('    try w.writeAll(",\\"signature\\":')
    j = source.index('    try w.writeAll(",\\"instructions\\":[");', i)
    source = source[:i] + r'''    try w.print(",\"varargs\":{},\"parameters\":[", .{signature.is_var_args});
    for (signature.param_types.get(ip), 0..) |ty, i| {
        if (i != 0) try w.writeByte(',');
        try accessType(w, .fromInterned(ty), zcu);
    }
    try w.writeAll("],\"result\":");
    try accessType(w, .fromInterned(signature.return_type), zcu);
    try w.writeAll(",\"immutableArguments\":");
    try accessArguments(w, air, visited, zcu);
    try w.writeAll(",\"structArguments\":");
    try accessStructArguments(w, air, visited, zcu);
    try w.writeAll(",\"resultLayout\":");
    try accessResultLayout(w, air, visited, zcu, .fromInterned(signature.return_type));
    try w.writeAll(",\"returnConstants\":");
    try accessReturns(w, air, visited, zcu, .fromInterned(signature.return_type));
    try w.print(",\"functionType\":{d},\"callingConvention\":", .{@backingInt(func.ty)});
    try json(w, @tagName(signature.cc));
    try w.writeAll(",\"functionStores\":");
    try accessFunctions(w, air, visited, zcu);
    try w.writeAll(",\"fieldLayouts\":");
    try accessFields(w, air, visited, zcu);
    try w.writeAll(",\"booleanOperands\":");
    try accessBools(w, air, visited, zcu);
    try w.writeAll(",\"body\":");
    try writeIndices(w, air.getMainBody());
''' + source[j:]
    tail = r'    try w.writeAll("]}\n");'
    body = source.index("pub fn captureFunction(")
    if source.count(tail, body) != 1:
        raise ValueError("unexpected capture footer")
    return source[:body] + source[body:].replace(
        tail, "    try accessMethods(&file_writer, path_buffer, air, visited, zcu);")
