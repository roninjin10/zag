// Inserted into the pinned Zean exporter by air_focus.access().
// The primitive ids used by the execution rules must agree with the
// compiler actually producing the projection. All other IDs are local.
comptime {
    if (@backingInt(InternPool.Index.u32_type) != 7 or @backingInt(InternPool.Index.usize_type) != 15 or
        @backingInt(InternPool.Index.anyopaque_type) != 32 or @backingInt(InternPool.Index.bool_type) != 33) @compileError("unexpected Zig primitive indices");
}

// The first column is a build-local Zig intern pool type identity.
fn accessType(w: *Writer, ty: Type, zcu: *Zcu) Writer.Error!void {
    const opt = ty.zigTypeTag(zcu) == .optional;
    const base = if (opt) ty.optionalChild(zcu) else ty;
    try w.print("[{d},", .{@backingInt(ty.toIntern())});
    if (base.zigTypeTag(zcu) != .pointer) {
        try json(w, @tagName(ty.zigTypeTag(zcu)));
        return w.writeByte(']');
    }
    const p = base.ptrInfo(zcu);
    const plain = p.flags.address_space == .generic and !p.flags.is_volatile and !p.flags.is_allowzero and
        p.flags.vector_index == .none and p.packed_offset.host_size == 0 and p.packed_offset.bit_offset == 0 and
        p.flags.alignment.toByteUnits() == null and base.sentinel(zcu) == null;
    try json(w, @tagName(p.flags.size));
    try w.print(",{d},{},{},{}]", .{ @backingInt(base.childType(zcu).toIntern()), p.flags.is_const, opt, plain });
}

// A defined *representation* is never a grant to dereference a pointer.
// Stay conservative for pointer-bearing, packed and untagged constants.
fn accessDefined(value: Value, zcu: *Zcu, depth: usize) bool {
    const id = value.toIntern();
    if (depth == 32 or id == .none or value.isUndef(zcu)) return false;
    switch (zcu.intern_pool.indexToKey(id)) {
        .aggregate => |a| {
            for (a.storage.values()) |e| {
                if (!accessDefined(.fromInterned(e), zcu, depth + 1)) return false;
            }
            // Byte string storage has no undef elements.
            return true;
        },
        .opt => |o| return o.val == .none or accessDefined(.fromInterned(o.val), zcu, depth + 1),
        .un => |u| return u.tag != .none and accessDefined(.fromInterned(u.val), zcu, depth + 1),
        .err, .int, .float, .enum_tag => return true,
        .simple_value => return switch (value.typeOf(zcu).zigTypeTag(zcu)) {
            .bool, .void => true,
            else => false,
        },
        else => return false,
    }
}

// Maximum unsigned subscript implied by its representation. A defined
// int_cast preserves its mathematical value. Never strip a bit_cast here.
fn accessMax(w: *Writer, air: *const Air, operand: Air.Inst.Ref, zcu: *Zcu) Writer.Error!void {
    var it = operand;
    var bits: u16 = 64;
    const ip = &zcu.intern_pool;
    for (0..12) |_| {
        if (it == .none) break;
        const ty = air.typeOf(it, ip);
        if (ty.zigTypeTag(zcu) != .int) break;
        const info = ty.intInfo(zcu);
        if (info.signedness != .unsigned) break;
        bits = @min(bits, info.bits);
        const index = it.toIndex() orelse break;
        const source = air.instructions.get(@backingInt(index));
        if (source.tag != .int_cast) break;
        it = source.data.ty_op.operand;
    }
    if (bits >= 64) return w.writeAll("null");
    const ceiling: u64 = (@as(u64, 1) << @intCast(bits)) - 1;
    try w.print("{d}", .{ceiling});
}

// SSA references are nonnegative. Separate defined scalar constants from
// literal undefined operands and all other non-instruction references.
fn accessRef(w: *Writer, ref: Air.Inst.Ref, zcu: *Zcu) Writer.Error!void {
    if (ref == .none) return w.writeAll("-1");
    if (ref.toIndex()) |i| return w.print("{d}", .{@backingInt(i)});
    const value: Value = .fromInterned(ref.toInterned().?);
    if (value.isUndef(zcu)) return w.writeAll("-2");
    // -4 - n encodes an exact, nonnegative integer literal. Other
    // constants never supply a numerical bound.
    if (zcu.intern_pool.indexToKey(value.toIntern()) == .int) {
        if (value.getUnsignedInt(zcu)) |n| return w.print("{d}", .{-4 - @as(i128, n)});
    }
    return w.writeAll(if (accessDefined(value, zcu, 0)) "-3" else "-1");
}

// This is only requested for an actual return slot with resolved layout.
// Emit immediate subobjects, never padding or the referent of a pointer.
// A leaf can still be initialized by a store of the entire value.
fn accessLayout(w: *Writer, ty: Type, zcu: *Zcu, budget: *usize, depth: usize) Writer.Error!void {
    const ip = &zcu.intern_pool;
    try w.print("[{d},{d},", .{ @backingInt(ty.toIntern()), ty.abiSize(zcu) });
    if (depth >= 5 or ip.indexToKey(ty.toIntern()) != .struct_type) return w.writeAll("null]");
    const info = ip.loadStructType(ty.toIntern());
    if (info.layout == .@"packed" or info.field_is_comptime_bits.len != 0 or
        info.field_types.len > budget.*) return w.writeAll("null]");
    budget.* -= info.field_types.len;
    try w.writeByte('[');
    for (info.field_types.get(ip), 0..) |id, i| {
        if (i != 0) try w.writeByte(',');
        const child = Type.fromInterned(id);
        if (!child.hasRuntimeBits(zcu)) {
            try w.writeAll("null");
            continue;
        }
        try w.print("[{d},", .{ty.structFieldOffset(i, zcu)});
        try accessLayout(w, child, zcu, budget, depth + 1);
        try w.writeByte(']');
    }
    try w.writeAll("]]");
}

// By-value result fields are indexed by their declaration order. Supply
// actual byte offsets only when this function materializes its own result
// type on the stack. A return signature by itself supplies no field facts.
fn accessResultLayout(w: *Writer, air: *const Air, visited: std.bit_set.Dynamic, zcu: *Zcu, result: Type) Writer.Error!void {
    if (result.zigTypeTag(zcu) == .@"struct") {
        const ip = &zcu.intern_pool;
        for (air.instructions.items(.tag), 0..) |tag, pc| {
            if (!visited.isSet(pc) or tag != .alloc) continue;
            const ty = air.typeOfIndex(@fromBackingInt(@intCast(pc)), ip);
            if (ty.childType(zcu).toIntern() != result.toIntern()) continue;
            var remaining: usize = 64;
            return accessLayout(w, result, zcu, &remaining, 0);
        }
    }
    try w.writeAll("null");
}

fn accessBacking(ptr: InternPool.Key.Ptr, zcu: *Zcu) ?Value {
    const ip = &zcu.intern_pool;
    if (ptr.byte_offset != 0) return null;
    return switch (ptr.base_addr) {
        .uav => |u| blk: {
            const original = Type.fromInterned(u.orig_ty).ptrInfo(zcu);
            if (original.flags.alignment.toByteUnits() != null or original.flags.address_space != .generic) return null;
            break :blk Value.fromInterned(u.val);
        },
        .nav => |nav| blk: {
            const n = ip.getNav(nav).resolved orelse return null;
            if (!n.@"const" or n.is_extern_decl or n.@"threadlocal" or n.value == .none or
                n.@"addrspace" != .generic or n.@"align".toByteUnits() != null) return null;
            break :blk Value.fromInterned(n.value);
        },
        else => return null,
    };
}

// Only a zero-offset view of an immutable, initialized [n:0]u8
// object supports a static string return. The pointer type is not
// evidence of the allocation, extent, or contents of that object.
fn accessLiteral(id: InternPool.Index, zcu: *Zcu) ?[7]u64 {
    const ip = &zcu.intern_pool;
    const ptr = ip.indexToKey(id).ptr;
    if (ptr.ty != .manyptr_const_u8_sentinel_0_type) return null;
    const backing = accessBacking(ptr, zcu) orelse return null;
    const array = backing.typeOf(zcu);
    if (array.zigTypeTag(zcu) != .array or array.childType(zcu).toIntern() != .u8_type or
        !accessDefined(backing, zcu, 0)) return null;
    const sentinel = array.sentinel(zcu) orelse return null;
    if (sentinel.isUndef(zcu) or (sentinel.getUnsignedInt(zcu) orelse return null) != 0) return null;
    const n = array.arrayLen(zcu);
    if (n == std.math.maxInt(u64) or array.abiSize(zcu) != n + 1) return null;
    return .{ @backingInt(id), @backingInt(ptr.ty), @backingInt(backing.toIntern()), @backingInt(array.toIntern()), n, array.abiSize(zcu), 0 };
}

// Preserve constant identity for returns whose compact reference code
// only says "defined". In particular a null optional and a full payload
// must never be inferred from the same negative reference marker.
fn accessReturns(w: *Writer, air: *const Air, visited: std.bit_set.Dynamic, zcu: *Zcu, result: Type) Writer.Error!void {
    const ip = &zcu.intern_pool;
    try w.writeByte('[');
    var comma = false;
    const opt = result.zigTypeTag(zcu) == .optional;
    if (opt or result.toIntern() == .bool_type) {
        for (air.instructions.items(.tag), 0..) |tag, pc| {
            if (!visited.isSet(pc) or tag != .ret) continue;
            const operand = air.instructions.items(.data)[pc].un_op;
            const id = operand.toInterned() orelse continue;
            if (id == .none or air.typeOf(operand, ip).toIntern() != result.toIntern()) continue;
            if (opt) {
                const key = ip.indexToKey(id);
                if (key != .opt or key.opt.val != .none) continue;
                if (comma) try w.writeByte(',');
                try w.print("[{d},\"null\",{d}]", .{ pc, @backingInt(result.optionalChild(zcu).toIntern()) });
            } else {
                if (id != .bool_true and id != .bool_false) continue;
                if (comma) try w.writeByte(',');
                try w.print("[{d},\"bool\",{}]", .{ pc, id == .bool_true });
            }
            comma = true;
        }
    }
    try w.writeByte(']');
}

fn accessNames(w: *Writer, air: *const Air, index: Air.Inst.Index, operand: Air.Inst.Ref, zcu: *Zcu) Writer.Error!void {
    const ip = &zcu.intern_pool;
    const ty = air.typeOf(operand, ip);
    const loaded = resolvedEnum(ty, zcu) orelse return;
    if (loaded.nonexhaustive or loaded.field_names.len == 0 or
        air.typeOfIndex(index, ip).toIntern() != .slice_const_u8_sentinel_0_type) return;
    try w.writeByte(',');
    try accessRef(w, operand, zcu);
    try w.print(",{d},{d},{d},{d},[", .{
        @backingInt(ty.toIntern()),                                     @backingInt(InternPool.Index.slice_const_u8_sentinel_0_type),
        @backingInt(InternPool.Index.manyptr_const_u8_sentinel_0_type), loaded.field_names.len,
    });
    for (loaded.field_names.get(ip), 0..) |name, i| {
        if (i != 0) try w.writeByte(',');
        const n = name.toSlice(ip).len;
        try w.print("[{d},{d},{d},{d},0]", .{ i, @backingInt(name), n, n + 1 });
    }
    try w.print("],{d}", .{@backingInt(loaded.int_tag_type)});
}

// An immutable table needs a real backing object. Reject derived
// addresses, offsets, unresolved externs and mutable global initializers.
// Element values must be defined throughout the original array.
fn accessTable(ref: Air.Inst.Ref, zcu: *Zcu) ?[6]u64 {
    const ip = &zcu.intern_pool;
    const id = ref.toInterned() orelse return null;
    if (id == .none) return null;
    const slice = switch (ip.indexToKey(id)) {
        .slice => |s| s,
        else => return null,
    };
    const view = Type.fromInterned(slice.ty);
    const info = view.ptrInfo(zcu);
    if (!info.flags.is_const or info.flags.is_volatile or info.flags.is_allowzero or
        info.flags.address_space != .generic or info.flags.vector_index != .none or
        info.packed_offset.host_size != 0 or info.packed_offset.bit_offset != 0 or
        info.flags.alignment.toByteUnits() != null or view.sentinel(zcu) != null) return null;
    const ptr = switch (ip.indexToKey(slice.ptr)) {
        .ptr => |p| p,
        else => return null,
    };
    const backing = accessBacking(ptr, zcu) orelse return null;
    const array = backing.typeOf(zcu);
    if (array.zigTypeTag(zcu) != .array or array.childType(zcu).toIntern() != info.child) return null;
    const elem = array.childType(zcu);
    switch (elem.zigTypeTag(zcu)) {
        .int, .bool, .@"enum" => {},
        else => return null,
    }
    if (slice.len == .none or ip.indexToKey(slice.len) != .int) return null;
    const count = Value.fromInterned(slice.len).getUnsignedInt(zcu) orelse return null;
    if (count == 0 or count > array.arrayLen(zcu) or array.arrayLen(zcu) > 65536 or
        !accessDefined(backing, zcu, 0) or !elem.hasRuntimeBits(zcu)) return null;
    return .{ @backingInt(slice.ptr), @backingInt(info.child), count, array.arrayLen(zcu), elem.abiSize(zcu), array.abiSize(zcu) };
}

// Empty views occur in ordinary aggregate results. Keep the pointer
// identity for auditing, but never grant access to its storage. A value
// with an undefined pointer or length cannot use this representation rule.
fn accessEmpty(ref: Air.Inst.Ref, zcu: *Zcu) ?[3]u64 {
    const ip = &zcu.intern_pool;
    const id = ref.toInterned() orelse return null;
    if (id == .none) return null;
    const slice = switch (ip.indexToKey(id)) {
        .slice => |s| s,
        else => return null,
    };
    const ty = Type.fromInterned(slice.ty);
    const info = ty.ptrInfo(zcu);
    if (!info.flags.is_const or info.flags.is_volatile or info.flags.is_allowzero or
        info.flags.address_space != .generic or info.flags.vector_index != .none or
        info.packed_offset.host_size != 0 or info.packed_offset.bit_offset != 0 or
        info.flags.alignment.toByteUnits() != null or ty.sentinel(zcu) != null) return null;
    if (slice.len == .none or ip.indexToKey(slice.len) != .int) return null;
    const count = Value.fromInterned(slice.len).getUnsignedInt(zcu) orelse return null;
    if (count != 0 or slice.ptr == .none or ip.indexToKey(slice.ptr) != .ptr) return null;
    return .{ @backingInt(slice.ptr), @backingInt(info.child), count };
}

// Retain the exact call operand separately from the generic opaque
// reference marker. Only a validated immutable slice gets a descriptor.
fn accessArguments(w: *Writer, air: *const Air, visited: std.bit_set.Dynamic, zcu: *Zcu) Writer.Error!void {
    try w.writeByte('[');
    var first = true;
    for (air.instructions.items(.tag), 0..) |tag, pc| {
        if (!visited.isSet(pc) or tag != .call) continue;
        const call = air.unwrapCall(@fromBackingInt(@intCast(pc)));
        for (call.args, 0..) |arg, i| {
            const info = accessTable(arg, zcu) orelse continue;
            if (!first) try w.writeByte(',');
            first = false;
            try w.print("[{d},{d},", .{ pc, i });
            try accessType(w, air.typeOf(arg, &zcu.intern_pool), zcu);
            try w.writeByte(',');
            try json(w, info);
            try w.writeByte(']');
        }
    }
    try w.writeByte(']');
}

fn accessFieldPointer(ty: Type, zcu: *Zcu) bool {
    const p = ty.ptrInfo(zcu);
    return p.flags.size == .one and p.flags.address_space == .generic and
        !p.flags.is_volatile and !p.flags.is_allowzero and p.flags.vector_index == .none and
        p.packed_offset.host_size == 0 and p.packed_offset.bit_offset == 0 and ty.sentinel(zcu) == null;
}

// Record the compiler's actual layout at each forward and inverse
// projection. An unmodelled field stays opaque. Neither a shared type nor
// a matching address alone establishes the identity of an enclosing object.
fn accessFields(w: *Writer, air: *const Air, visited: std.bit_set.Dynamic, zcu: *Zcu) Writer.Error!void {
    const ip = &zcu.intern_pool;
    try w.writeByte('[');
    var comma = false;
    for (air.instructions.items(.tag), 0..) |tag, pc| {
        if (!visited.isSet(pc)) continue;
        const data = air.instructions.items(.data)[pc];
        const operand, const ordinal = switch (tag) {
            .struct_field_ptr_index_0, .struct_field_ptr_index_1, .struct_field_ptr_index_2, .struct_field_ptr_index_3 => .{
                data.ty_op.operand, @as(u32, @backingInt(tag) - @backingInt(Air.Inst.Tag.struct_field_ptr_index_0)),
            },
            .struct_field_ptr => blk: {
                const f = air.extraData(Air.StructField, data.ty_pl.payload).data;
                break :blk .{ f.struct_operand, f.field_index };
            },
            .field_parent_ptr => blk: {
                const f = air.extraData(Air.FieldParentPtr, data.ty_pl.payload).data;
                break :blk .{ f.field_ptr, f.field_index };
            },
            else => continue,
        };
        const inverse = tag == .field_parent_ptr;
        const input = air.typeOf(operand, ip);
        const result = air.typeOfIndex(@fromBackingInt(@intCast(pc)), ip);
        const outer = if (inverse) result else input;
        const inner = if (inverse) input else result;
        if (outer.zigTypeTag(zcu) != .pointer or inner.zigTypeTag(zcu) != .pointer) continue;
        if (!accessFieldPointer(outer, zcu) or !accessFieldPointer(inner, zcu)) continue;
        const parent = outer.childType(zcu);
        if (ip.indexToKey(parent.toIntern()) != .struct_type) continue;
        const info = ip.loadStructType(parent.toIntern());
        if (!info.want_layout or info.layout == .@"packed" or info.field_is_comptime_bits.len != 0 or
            ordinal >= info.field_types.len) continue;
        const child = inner.childType(zcu);
        if (info.field_types.get(ip)[ordinal] != child.toIntern() or !child.hasRuntimeBits(zcu)) continue;
        if (comma) try w.writeByte(',');
        comma = true;
        try w.print("[{d},", .{pc});
        try accessRef(w, operand, zcu);
        try w.print(",{},{d},", .{ inverse, ordinal });
        try accessType(w, outer, zcu);
        try w.writeByte(',');
        try accessType(w, inner, zcu);
        try w.print(",{d},{d},{d},{d},{d},{d},{d}]", .{
            parent.structFieldOffset(ordinal, zcu),   parent.abiSize(zcu),                     child.abiSize(zcu),
            parent.abiAlignment(zcu).toByteUnits().?, child.abiAlignment(zcu).toByteUnits().?, outer.ptrAlignment(zcu).toByteUnits().?,
            inner.ptrAlignment(zcu).toByteUnits().?,
        });
    }
    try w.writeByte(']');
}

// Capture constants at their original operand position. A single opaque
// reference number can denote arbitrarily many different values.
fn accessBool(w: *Writer, ref: Air.Inst.Ref, pc: usize, pos: usize, comma: *bool) Writer.Error!void {
    const id = ref.toInterned() orelse return;
    if (id != .bool_true and id != .bool_false) return;
    if (comma.*) try w.writeByte(',');
    comma.* = true;
    try w.print("[{d},{d},{}]", .{ pc, pos, id == .bool_true });
}

fn accessBools(w: *Writer, air: *const Air, visited: std.bit_set.Dynamic, zcu: *Zcu) Writer.Error!void {
    try w.writeByte('[');
    var comma = false;
    for (air.instructions.items(.tag), 0..) |tag, pc| {
        if (!visited.isSet(pc)) continue;
        const index: Air.Inst.Index = @fromBackingInt(@intCast(pc));
        const data = air.instructions.items(.data)[pc];
        switch (tag) {
            .store, .store_safe => try accessBool(w, data.bin_op.rhs, pc, 1, &comma),
            .br => try accessBool(w, data.br.operand, pc, 0, &comma),
            .call => for (air.unwrapCall(index).args, 0..) |arg, pos| {
                try accessBool(w, arg, pc, pos, &comma);
            },
            .aggregate_init => {
                const n: usize = @intCast(air.typeOfIndex(index, &zcu.intern_pool).arrayLen(zcu));
                const elems: []const Air.Inst.Ref = @ptrCast(air.extra.items[data.ty_pl.payload..][0..n]);
                for (elems, 0..) |val, pos| try accessBool(w, val, pc, pos, &comma);
            },
            else => {},
        }
    }
    try w.writeByte(']');
}

// A pointer to a constant struct may carry functions, even though no
// function address is stored by any runtime instruction in this caller.
// Only exact, non-null, unadjusted direct fields are exported. This
// evidence says nothing about the resolution of an arbitrary later load.
const Operand = struct { pc: usize, pos: usize, id: InternPool.Index };

pub const PendingMethods = struct {
    path: [69]u8,
    offset: u64,
    operands: []Operand,
};

// A named constant may have a type before its value is analyzed.
// Freeze only the call operand identities here, never a borrowed AIR
// reference. Seal the JSON line once all named constants are resolved.
fn accessMethods(file: *std.Io.File.Writer, path: [69]u8, air: *const Air, visited: std.bit_set.Dynamic, zcu: *Zcu) !void {
    const ip = &zcu.intern_pool;
    const comp = zcu.comp;
    var items: std.ArrayList(Operand) = .empty;
    defer items.deinit(comp.gpa);
    for (air.instructions.items(.tag), 0..) |tag, pc| {
        if (!visited.isSet(pc) or tag != .call) continue;
        const call = air.unwrapCall(@fromBackingInt(@intCast(pc)));
        for (call.args, 0..) |arg, pos| {
            const id = arg.toInterned() orelse continue;
            if (id == .none or ip.indexToKey(id) != .ptr) continue;
            const ty = air.typeOf(arg, ip);
            if (ty.zigTypeTag(zcu) != .pointer or !accessFieldPointer(ty, zcu) or
                !ty.ptrInfo(zcu).flags.is_const or ip.indexToKey(ty.childType(zcu).toIntern()) != .struct_type) continue;
            try items.append(comp.gpa, .{ .pc = pc, .pos = pos, .id = id });
        }
    }
    const w = &file.interface;
    try w.writeAll("],\"methodArguments\":[");
    if (items.items.len == 0) return w.writeAll("]}\n");
    try w.flush();
    comp.zag_methods_mutex.lockUncancelable(comp.io);
    defer comp.zag_methods_mutex.unlock(comp.io);
    const operands = try items.toOwnedSlice(comp.gpa);
    errdefer comp.gpa.free(operands);
    try comp.zag_methods.append(comp.gpa, .{ .path = path, .offset = file.pos, .operands = operands });
}

pub fn finishMethods(zcu: *Zcu) !void {
    const comp = zcu.comp;
    if (comp.zag_methods.items.len == 0) return;
    const ip = &zcu.intern_pool;
    const dir = try std.Io.Dir.cwd().openDir(comp.io, comp.semantic_export_dir.?, .{});
    defer dir.close(comp.io);
    for (comp.zag_methods.items) |record| {
        const output = try dir.openFile(comp.io, &record.path, .{ .mode = .write_only });
        defer output.close(comp.io);
        var buffer: [4096]u8 = undefined;
        var writer = output.writer(comp.io, &buffer);
        try writer.seekTo(record.offset);
        const w = &writer.interface;
        var comma = false;
        for (record.operands) |op| {
            const pc = op.pc;
            const pos = op.pos;
            const id = op.id;
            const ptr = switch (ip.indexToKey(id)) {
                .ptr => |p| p,
                else => continue,
            };
            const ty = Type.fromInterned(ptr.ty);
            if (ty.zigTypeTag(zcu) != .pointer or
                !accessFieldPointer(ty, zcu) or !ty.ptrInfo(zcu).flags.is_const or
                ty.ptrInfo(zcu).flags.alignment.toByteUnits() != null) continue;
            const owner = ty.childType(zcu);
            if (ip.indexToKey(owner.toIntern()) != .struct_type) continue;
            const value = accessBacking(ptr, zcu) orelse continue;
            const backing = switch (ip.indexToKey(value.toIntern())) {
                .aggregate => |a| a,
                else => continue,
            };
            if (backing.ty != owner.toIntern() or backing.storage == .bytes) continue;
            const info = ip.loadStructType(owner.toIntern());
            if (!info.want_layout or info.layout == .@"packed" or info.field_is_comptime_bits.len != 0) continue;
            for (info.field_types.get(ip), 0..) |field, ordinal| {
                const member = Type.fromInterned(field);
                if (member.zigTypeTag(zcu) != .pointer or !accessFieldPointer(member, zcu) or
                    !member.ptrInfo(zcu).flags.is_const or member.ptrInfo(zcu).flags.alignment.toByteUnits() != null or
                    member.childType(zcu).zigTypeTag(zcu) != .@"fn") continue;
                const key = switch (backing.storage) {
                    .elems => |elems| elems[ordinal],
                    .repeated_elem => |e| e,
                    .bytes => unreachable,
                };
                if (key == .none) continue;
                const method = switch (ip.indexToKey(key)) {
                    .ptr => |p| p,
                    else => continue,
                };
                if (method.ty != field) continue;
                const addr = accessBacking(method, zcu) orelse continue;
                const func = addr.getFunction(zcu) orelse continue;
                if (func.ty != member.childType(zcu).toIntern()) continue;
                if (comma) try w.writeByte(',');
                comma = true;
                try w.print("[{d},{d},{d},{d},", .{ pc, pos, @backingInt(id), @backingInt(value.toIntern()) });
                try accessType(w, ty, zcu);
                try w.print(",{d},{d},{d},", .{ ordinal, @backingInt(key), @backingInt(addr.toIntern()) });
                try accessType(w, member, zcu);
                try w.writeByte(']');
            }
        }
        try w.writeAll("]}\n");
        try w.flush();
    }
}

// Function pointer assignments can publish new entry points without a
// direct call. Retain only resolved, type-identical function addresses.
// Never resolve an indirect call just because its signature matches.
fn accessFunctions(w: *Writer, air: *const Air, visited: std.bit_set.Dynamic, zcu: *Zcu) Writer.Error!void {
    const ip = &zcu.intern_pool;
    try w.writeByte('[');
    var comma = false;
    for (air.instructions.items(.tag), 0..) |tag, pc| {
        if (!visited.isSet(pc) or (tag != .store and tag != .store_safe)) continue;
        const op = air.instructions.get(pc).data.bin_op;
        const id = op.rhs.toInterned() orelse continue;
        if (id == .none) continue;
        const ty = air.typeOf(op.rhs, ip);
        const base = if (ty.zigTypeTag(zcu) == .optional) ty.optionalChild(zcu) else ty;
        if (base.zigTypeTag(zcu) != .pointer or base.ptrInfo(zcu).flags.size != .one or
            base.childType(zcu).zigTypeTag(zcu) != .@"fn") continue;
        const payload = switch (ip.indexToKey(id)) {
            .opt => |o| o.val,
            else => id,
        };
        if (payload == .none) continue;
        const ptr = switch (ip.indexToKey(payload)) {
            .ptr => |p| p,
            else => continue,
        };
        if (ptr.ty != base.toIntern()) continue;
        const val = accessBacking(ptr, zcu) orelse continue;
        const func = val.getFunction(zcu) orelse continue;
        if (func.ty != base.childType(zcu).toIntern()) continue;
        const slot = air.typeOf(op.lhs, ip);
        if (slot.zigTypeTag(zcu) != .pointer or slot.childType(zcu).toIntern() != ty.toIntern()) continue;
        if (comma) try w.writeByte(',');
        comma = true;
        try w.print("[{d},{d},{d},{d},", .{ pc, @backingInt(id), @backingInt(val.toIntern()), @backingInt(func.ty) });
        try accessType(w, ty, zcu);
        try w.writeByte(',');
        try accessType(w, slot, zcu);
        try w.writeByte(']');
    }
    try w.writeByte(']');
}

fn writeInstruction(w: *Writer, air: *const Air, index: Air.Inst.Index, visited: bool, zcu: *Zcu) Writer.Error!void {
    if (!visited) return w.writeAll(switch (air.instructions.get(@backingInt(index)).tag) {
        .call, .call_always_tail, .call_never_inline, .call_never_tail => "[\"opaque_call\"]",
        else => "null",
    });
    const inst = air.instructions.get(@backingInt(index));
    const ip = &zcu.intern_pool;
    try w.writeByte('[');
    // Distinguish unions from ordinary struct projections. A typed
    // receiver alone does not prove its active field at this point.
    const field = switch (inst.tag) {
        .struct_field_ptr_index_0, .struct_field_ptr_index_1, .struct_field_ptr_index_2, .struct_field_ptr_index_3 => inst.data.ty_op.operand,
        .struct_field_ptr => air.extraData(Air.StructField, inst.data.ty_pl.payload).data.struct_operand,
        else => Air.Inst.Ref.none,
    };
    if (field != .none and air.typeOf(field, ip).childType(zcu).zigTypeTag(zcu) == .@"union") {
        return w.writeAll("\"union_field_ptr\"]");
    }
    try json(w, @tagName(inst.tag));
    switch (inst.tag) {
        .field_parent_ptr => {
            const f = air.extraData(Air.FieldParentPtr, inst.data.ty_pl.payload).data;
            try w.writeByte(',');
            try accessRef(w, f.field_ptr, zcu);
            try w.writeByte(',');
            try accessType(w, air.typeOfIndex(index, ip), zcu);
            try w.print(",{d}", .{f.field_index});
        },
        .arg, .alloc, .ret_ptr => {
            try w.writeByte(',');
            try accessType(w, air.typeOfIndex(index, ip), zcu);
            if (inst.tag == .ret_ptr) {
                const slot = air.typeOfIndex(index, ip);
                try w.writeByte(',');
                var remaining: usize = 64;
                try accessLayout(w, slot.childType(zcu), zcu, &remaining, 0);
            }
            if (inst.tag == .arg) try w.print(",{d}", .{inst.data.arg.zir_param_index});
        },
        .call, .call_always_tail, .call_never_tail, .call_never_inline => {
            const call = air.unwrapCall(index);
            try w.writeByte(',');
            if (call.callee.toInterned()) |id| {
                switch (ip.indexToKey(id)) {
                    .func => try w.print("{d}", .{@backingInt(id)}),
                    else => try w.writeAll("null"),
                }
            } else try w.writeAll("null");
            try w.writeAll(",[");
            for (call.args, 0..) |arg, i| {
                if (i != 0) try w.writeByte(',');
                try accessRef(w, arg, zcu);
            }
            try w.writeAll("],");
            try accessRef(w, call.callee, zcu);
        },
        .load,
        .error_cast,
        .get_union_tag,
        .wrap_optional,
        .unwrap_errunion_payload,
        .unwrap_errunion_err,
        .wrap_errunion_payload,
        .wrap_errunion_err,
        .int_cast,
        .int_from_ptr,
        .not,
        .trunc,
        .ctz,
        .clz,
        .byte_swap,
        .bit_reverse,
        .popcount,
        .ptr_cast,
        .bit_cast,
        .optional_payload,
        .optional_payload_ptr_set,
        .optional_payload_ptr,
        .ptr_slice_len_ptr,
        .ptr_slice_ptr_ptr,
        .slice_len,
        .slice_ptr,
        .array_to_slice,
        .struct_field_ptr_index_0,
        .struct_field_ptr_index_1,
        .struct_field_ptr_index_2,
        .struct_field_ptr_index_3,
        => {
            try w.writeByte(',');
            try accessRef(w, inst.data.ty_op.operand, zcu);
            try w.writeByte(',');
            try accessType(w, air.typeOfIndex(index, ip), zcu);
        },
        .aggregate_init => {
            const ty = air.typeOfIndex(index, ip);
            const n: usize = @intCast(ty.arrayLen(zcu));
            const elems: []const Air.Inst.Ref = @ptrCast(air.extra.items[inst.data.ty_pl.payload..][0..n]);
            try w.writeAll(",[");
            for (elems, 0..) |elem, i| {
                if (i != 0) try w.writeByte(',');
                try accessRef(w, elem, zcu);
            }
            try w.writeAll("],");
            try accessType(w, ty, zcu);
            try w.writeAll(",[");
            var comma = false;
            for (elems, 0..) |elem, i| {
                if (accessEmpty(elem, zcu)) |view| {
                    if (comma) try w.writeByte(',');
                    try w.print("[{d},{d},{d},{d}]", .{ i, view[0], view[1], view[2] });
                    comma = true;
                }
            }
            try w.writeAll("],[");
            comma = false;
            for (elems, 0..) |elem, i| {
                if (elem == .none) continue;
                const id = elem.toInterned() orelse continue;
                const key = ip.indexToKey(id);
                if (key != .opt or key.opt.val != .none) continue;
                if (comma) try w.writeByte(',');
                try w.print("[{d},{d}]", .{ i, @backingInt(air.typeOf(elem, ip).toIntern()) });
                comma = true;
            }
            try w.writeByte(']');
        },
        .union_init => {
            const u = air.extraData(Air.UnionInit, inst.data.ty_pl.payload).data;
            try w.writeByte(',');
            try accessRef(w, u.init, zcu);
            try w.print(",{d}", .{u.field_index});
        },
        .agg_field_val => {
            const f = air.extraData(Air.StructField, inst.data.ty_pl.payload).data;
            try w.writeByte(',');
            try accessRef(w, f.struct_operand, zcu);
            try w.print(",{d},{}", .{ f.field_index, air.typeOf(f.struct_operand, ip).zigTypeTag(zcu) == .@"struct" });
        },
        .slice_elem_val => {
            const op = inst.data.bin_op;
            try w.writeByte(',');
            try accessRef(w, op.lhs, zcu);
            try w.writeByte(',');
            try accessRef(w, op.rhs, zcu);
            try w.writeByte(',');
            try json(w, accessTable(op.lhs, zcu));
            try w.writeByte(',');
            try accessMax(w, air, op.rhs, zcu);
        },
        .array_elem_val => {
            const op = inst.data.bin_op;
            try w.writeByte(',');
            try accessRef(w, op.lhs, zcu);
            try w.writeByte(',');
            try accessRef(w, op.rhs, zcu);
            try w.print(",{d},", .{air.typeOf(op.lhs, ip).arrayLen(zcu)});
            try accessMax(w, air, op.rhs, zcu);
        },
        .struct_field_ptr => {
            const f = air.extraData(Air.StructField, inst.data.ty_pl.payload).data;
            try w.writeByte(',');
            try accessRef(w, f.struct_operand, zcu);
            try w.writeByte(',');
            try accessType(w, air.typeOfIndex(index, ip), zcu);
            try w.print(",{d}", .{f.field_index});
        },
        .add_with_overflow, .sub_with_overflow, .mul_with_overflow, .shl_with_overflow => {
            const bin = air.extraData(Air.Bin, inst.data.ty_pl.payload).data;
            try w.writeByte(',');
            try accessRef(w, bin.lhs, zcu);
            try w.writeByte(',');
            try accessRef(w, bin.rhs, zcu);
            try w.writeByte(',');
            try accessType(w, air.typeOf(bin.lhs, ip), zcu);
        },
        .tag_name => try accessNames(w, air, index, inst.data.un_op, zcu),
        .ret, .ret_safe => {
            const operand = inst.data.un_op;
            try w.writeByte(',');
            try accessRef(w, operand, zcu);
            if (operand.toInterned()) |id| {
                if (id != .none) switch (ip.indexToKey(id)) {
                    .ptr => if (accessLiteral(id, zcu)) |literal| {
                        try w.writeByte(',');
                        try json(w, literal);
                    },
                    .error_union => |eu| switch (eu.val) {
                        .err_name => |name| {
                            try w.writeByte(',');
                            try json(w, name.toSlice(ip));
                        },
                        else => {},
                    },
                    else => {},
                };
            }
        },
        .ret_load, .is_non_null, .is_null, .is_err, .is_non_err => {
            try w.writeByte(',');
            try accessRef(w, inst.data.un_op, zcu);
        },
        .store,
        .store_safe,
        .memcpy,
        .memmove,
        .memset,
        .memset_safe,
        .cmp_eq,
        .cmp_neq,
        .cmp_lt,
        .cmp_lte,
        .cmp_gt,
        .cmp_gte,
        .div_trunc,
        .div_floor,
        .rem,
        .mod,
        .ptr_elem_val,
        .add,
        .add_wrap,
        .sub_wrap,
        .mul,
        .mul_wrap,
        .bit_and,
        .bit_or,
        .xor,
        .shl,
        .shr,
        .max,
        .sub,
        .min,
        => {
            try w.writeByte(',');
            try accessRef(w, inst.data.bin_op.lhs, zcu);
            try w.writeByte(',');
            try accessRef(w, inst.data.bin_op.rhs, zcu);
        },
        .slice_elem_ptr, .ptr_elem_ptr, .ptr_add, .ptr_sub, .slice => {
            const bin = air.extraData(Air.Bin, inst.data.ty_pl.payload).data;
            try w.writeByte(',');
            try accessRef(w, bin.lhs, zcu);
            try w.writeByte(',');
            try accessRef(w, bin.rhs, zcu);
            try w.writeByte(',');
            try accessType(w, air.typeOfIndex(index, ip), zcu);
            if (inst.tag == .ptr_elem_ptr or inst.tag == .ptr_add) {
                try w.writeByte(',');
                const base = air.typeOf(bin.lhs, ip);
                if (base.zigTypeTag(zcu) == .pointer and base.ptrInfo(zcu).flags.size == .one and base.childType(zcu).zigTypeTag(zcu) == .array) {
                    try w.print("{d}", .{base.childType(zcu).arrayLen(zcu)});
                } else try w.writeAll("null");
                // Zig's analyzePtrArithmetic has resolved the pointee layout.
                // Preserve the stride even if the arithmetic offset is zero.
                if (inst.tag == .ptr_add) {
                    const elem = base.childType(zcu);
                    try w.writeByte(',');
                    switch (elem.zigTypeTag(zcu)) {
                        .@"opaque" => try w.writeAll("null"),
                        else => try w.print("{d}", .{elem.abiSize(zcu)}),
                    }
                }
                if (inst.tag == .ptr_elem_ptr) {
                    try w.writeByte(',');
                    try accessMax(w, air, bin.rhs, zcu);
                }
            }
        },
        .loop, .block => {
            try w.writeByte(',');
            try writeIndices(w, air.unwrapBlock(index).body);
        },
        .br => {
            try w.print(",{d},", .{@backingInt(inst.data.br.block_inst)});
            try accessRef(w, inst.data.br.operand, zcu);
        },
        .repeat => try w.print(",{d}", .{@backingInt(inst.data.repeat.loop_inst)}),
        .cond_br => {
            const branch = air.unwrapCondBr(index);
            try w.writeByte(',');
            try accessRef(w, branch.condition, zcu);
            try w.writeByte(',');
            try writeIndices(w, branch.then_body);
            try w.writeByte(',');
            try writeIndices(w, branch.else_body);
        },
        .@"try", .try_cold => {
            try w.writeByte(',');
            try writeIndices(w, air.unwrapTry(index).else_body);
            try w.writeByte(',');
            try accessRef(w, air.unwrapTry(index).error_union, zcu);
        },
        .switch_br => {
            var cases = air.unwrapSwitch(index).iterateCases();
            while (cases.next()) |arm| {
                try w.writeByte(',');
                try writeIndices(w, arm.body);
            }
            try w.writeByte(',');
            try writeIndices(w, cases.elseBody());
        },
        else => {},
    }
    try w.writeByte(']');
}

// A slice stored inside a by-value struct is a pointer and a length.
// Only establish the representation. No access to its elements follows.
const Descriptor = struct { ptr: InternPool.Index, len: InternPool.Index, count: u64 };

fn accessDescriptor(id: InternPool.Index, zcu: *Zcu) ?Descriptor {
    const ip = &zcu.intern_pool;
    const s = switch (ip.indexToKey(id)) {
        .slice => |v| v,
        else => return null,
    };
    const ty = Type.fromInterned(s.ty);
    const info = ty.ptrInfo(zcu);
    if (info.flags.size != .slice or !info.flags.is_const or info.flags.is_allowzero or
        info.flags.is_volatile or info.flags.address_space != .generic or info.flags.vector_index != .none or
        info.packed_offset.host_size != 0 or info.packed_offset.bit_offset != 0 or
        info.flags.alignment.toByteUnits() != null or ty.sentinel(zcu) != null) return null;
    if (s.ptr == .none or s.len == .none or ip.indexToKey(s.len) != .int or ip.typeOf(s.len) != .usize_type) return null;
    const p = switch (ip.indexToKey(s.ptr)) {
        .ptr => |v| v,
        else => return null,
    };
    const ptr_ty = Type.fromInterned(p.ty);
    if (ptr_ty.zigTypeTag(zcu) != .pointer or ptr_ty.childType(zcu).toIntern() != info.child) return null;
    const n = Value.fromInterned(s.len).getUnsignedInt(zcu) orelse return null;
    switch (p.base_addr) {
        .uav, .nav => {},
        .int => if (p.byte_offset == 0) return null,
        else => return null,
    }
    return .{ .ptr = s.ptr, .len = s.len, .count = n };
}

fn accessStructArguments(w: *Writer, air: *const Air, visited: std.bit_set.Dynamic, zcu: *Zcu) Writer.Error!void {
    const ip = &zcu.intern_pool;
    try w.writeByte('[');
    var first = true;
    for (air.instructions.items(.tag), 0..) |tag, pc| {
        if (!visited.isSet(pc) or tag != .call) continue;
        const call = air.unwrapCall(@fromBackingInt(@intCast(pc)));
        operands: for (call.args, 0..) |arg, pos| {
            const id = arg.toInterned() orelse continue;
            if (id == .none) continue;
            const agg = switch (ip.indexToKey(id)) {
                .aggregate => |v| v,
                else => continue,
            };
            if (ip.indexToKey(agg.ty) != .struct_type or agg.storage == .bytes) continue;
            const info = ip.loadStructType(agg.ty);
            if (!info.want_layout or info.layout == .@"packed" or info.field_is_comptime_bits.len != 0) continue;
            const fields = info.field_types.get(ip);
            if (agg.storage == .elems and agg.storage.elems.len != fields.len) continue;
            // Keep the existing accessRef encoding for all calls. This
            // witness is needed only when a descriptor makes it opaque.
            var saw_descriptor = false;
            for (fields, 0..) |ty, i| {
                const v = if (agg.storage == .elems) agg.storage.elems[i] else agg.storage.repeated_elem;
                if (v == .none or ip.typeOf(v) != ty) continue :operands;
                if (ip.indexToKey(v) == .slice) {
                    _ = accessDescriptor(v, zcu) orelse continue :operands;
                    saw_descriptor = true;
                } else if (!accessDefined(.fromInterned(v), zcu, 1)) continue :operands;
            }
            if (!saw_descriptor) continue;
            if (!first) try w.writeByte(',');
            first = false;
            try w.print("[{d},{d},{d},{d},[", .{ pc, pos, @backingInt(id), @backingInt(agg.ty) });
            // The declaration and the observed fields are independent.
            for (fields, 0..) |ty, i| {
                if (i != 0) try w.writeByte(',');
                const field = Type.fromInterned(ty);
                const slice = field.zigTypeTag(zcu) == .pointer and field.ptrInfo(zcu).flags.size == .slice;
                try w.print("[{d},{d},{d}]", .{ i, @backingInt(ty), @as(u8, @intFromBool(slice)) });
            }
            try w.writeAll("],[");
            for (fields, 0..) |_, i| {
                if (i != 0) try w.writeByte(',');
                const v = if (agg.storage == .elems) agg.storage.elems[i] else agg.storage.repeated_elem;
                try w.print("[{d},{d},{d}", .{ i, @backingInt(ip.typeOf(v)), @backingInt(v) });
                if (accessDescriptor(v, zcu)) |s| {
                    try w.print(",{d},{d},{d}", .{ @backingInt(s.ptr), @backingInt(s.len), s.count });
                }
                try w.writeByte(']');
            }
            try w.writeAll("]]");
        }
    }
    try w.writeByte(']');
}
