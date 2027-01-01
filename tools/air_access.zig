// Inserted into the pinned Zean exporter by air_focus.access().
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
    return w.writeAll(switch (value.typeOf(zcu).zigTypeTag(zcu)) {
        .int, .bool, .void, .@"enum", .float => "-3",
        else => "-1",
    });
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
        .arg, .alloc, .ret_ptr => {
            try w.writeByte(',');
            try accessType(w, air.typeOfIndex(index, ip), zcu);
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
        .struct_field_ptr => {
            const f = air.extraData(Air.StructField, inst.data.ty_pl.payload).data;
            try w.writeByte(',');
            try accessRef(w, f.struct_operand, zcu);
            try w.writeByte(',');
            try accessType(w, air.typeOfIndex(index, ip), zcu);
            try w.print(",{d}", .{f.field_index});
        },
        .ret, .ret_safe, .ret_load, .is_non_null, .is_null => {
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
        .slice_elem_val,
        .ptr_elem_val,
        .add,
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
