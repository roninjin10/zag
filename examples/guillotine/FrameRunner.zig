//! Stage beside Guillotine's unchanged src/core/verified_*.zig files.
//! This runs one fresh non-JIT frame. A host opcode yields Status.host_op
//! to the caller. There is no host execution or resumption in this example.
const std = @import("std");
const evm = @import("verified_evm.zig");
const mem_ops = @import("verified_evm_mem.zig");

pub const Result = struct {
    status: u8,
    gas_left: u64,
    stack_height: u64,
    memory_len: u64,
    output_size: u64,
    /// First min(output_size, 32) bytes of RETURN or REVERT as a big-endian integer.
    output_prefix: u256,
};

/// Inputs must be readable for the call and may overlap each other. The
/// allocator must supply fresh storage for each live nonempty allocation.
/// No pointer into the frame escapes, including on allocation failure.
pub fn run(
    allocator: std.mem.Allocator,
    code: []const u8,
    calldata: []const u8,
    returndata: []const u8,
    gas: u64,
    mem_cap: usize,
) error{ FrameTooLarge, OutOfMemory }!Result {
    if (code.len > 0xffffff or mem_cap > 0xffffff) return error.FrameTooLarge;
    if (calldata.len > 0xffffffff or returndata.len > 0xffffffff) return error.FrameTooLarge;

    const program = try allocator.dupe(u8, code);
    defer allocator.free(program);
    const input = try allocator.dupe(u8, calldata);
    defer allocator.free(input);
    const prior = try allocator.dupe(u8, returndata);
    defer allocator.free(prior);
    const mem = try allocator.alloc(u8, mem_cap);
    defer allocator.free(mem);
    @memset(mem, 0);
    const valid_jd = try allocator.alloc(u8, program.len);
    defer allocator.free(valid_jd);
    @memset(valid_jd, 0);
    evm.markJumpDests(program.ptr, program.len, valid_jd.ptr);

    var regs: [10]u64 = @splat(0);
    regs[evm.reg_gas] = gas;
    regs[evm.reg_mem_cap] = mem.len;
    regs[evm.reg_code_len] = program.len;
    regs[evm.reg_calldata_len] = input.len;
    regs[evm.reg_returndata_len] = prior.len;
    var stack: [1024]u256 = @splat(0);

    // evmRun calls evmStep until the frame halts or yields.
    const status = evm.evmRun(&regs, &stack, mem.ptr, program.ptr, valid_jd.ptr, input.ptr, prior.ptr);
    const size = regs[evm.reg_out_size];
    return .{
        .status = status,
        .gas_left = regs[evm.reg_gas],
        .stack_height = regs[evm.reg_sp],
        .memory_len = regs[evm.reg_mem_len],
        .output_size = size,
        .output_prefix = mem_ops.loadBeWord(mem.ptr, mem.len, regs[evm.reg_out_offset], @min(size, 32)),
    };
}

test "padded calldata, returndata and overlapping MCOPY produce the returned bytes" {
    const code = [_]u8{
        0x60, 0x04, 0x5f, 0x5f, 0x37, // CALLDATACOPY(0, 0, 4) -> abc\x00
        0x60, 0x02, 0x5f, 0x60, 0x04, 0x3e, // RETURNDATACOPY(4, 0, 2)
        0x60, 0x06, 0x5f, 0x60, 0x02, 0x5e, // MCOPY(2, 0, 6)
        0x60, 0x21, 0x60, 0x05, 0x53, // MSTORE8(5, '!')
        0x60, 0x06, 0x60, 0x02, 0xf3, // RETURN(2, 6)
    };
    const result = try run(std.testing.allocator, &code, "abc", "XY", 100, 32);
    try std.testing.expectEqual(evm.Status.ret, result.status);
    try std.testing.expectEqual(41, result.gas_left);
    try std.testing.expectEqual(0, result.stack_height);
    try std.testing.expectEqual(32, result.memory_len);
    try std.testing.expectEqual(6, result.output_size);
    try std.testing.expectEqual(0x616263215859, result.output_prefix); // abc!XY
}

test "jump with a live stack word, store and return a full word" {
    const code = [_]u8{
        0x60, 0x15, 0x80, 0x01, // PUSH1 21, DUP1, ADD
        0x60, 0x08, 0x56, 0x00, // JUMP past STOP to byte 8
        0x5b, 0x5f, 0x52, // JUMPDEST, MSTORE(0, 42)
        0x60, 0x20, 0x5f, 0xf3, // RETURN(0, 32)
    };
    const result = try run(std.testing.allocator, &code, "", "", 100, 32);
    try std.testing.expectEqual(evm.Status.ret, result.status);
    try std.testing.expectEqual(32, result.output_size);
    try std.testing.expectEqual(42, result.output_prefix);
}

test "an empty frame stops with no gas or storage" {
    const result = try run(std.testing.allocator, "", "", "", 0, 0);
    try std.testing.expectEqual(evm.Status.stop, result.status);
    try std.testing.expectEqual(0, result.output_size);
    try std.testing.expectEqual(0, result.memory_len);
}

test "allocation errors propagate and all earlier buffers are freed" {
    const Scenario = struct {
        fn exercise(allocator: std.mem.Allocator) !void {
            const shared = "\x00";
            const result = try run(allocator, shared, shared, shared, 100, 32);
            try std.testing.expectEqual(evm.Status.stop, result.status);
        }
    };
    try std.testing.checkAllAllocationFailures(std.testing.allocator, Scenario.exercise, .{});
}
