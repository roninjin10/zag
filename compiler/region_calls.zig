//! Emit byte ranges from Zig's own syntax tree. Never import, evaluate or
//! execute the inspected files. Keep all source text out of the protocol.
const std = @import("std");
const Ast = std.zig.Ast;
const Node = Ast.Node.Index;
const Writer = std.Io.Writer;

fn end(tree: Ast, token: Ast.TokenIndex) usize {
    return tree.tokenStart(token) + tree.tokenSlice(token).len;
}

fn call(out: *Writer, tree: Ast, node: Node, expr: Node, builtin: bool) !void {
    var target = expr;
    var kind: []const u8 = if (builtin) "@call" else @tagName(tree.nodeTag(expr));
    // The outlined wrapper is a syntactic pattern. The caller still relies
    // on the ABI and assembly preserving the supplied handler.
    if (builtin) {
        var buf: [1]Node = undefined;
        if (tree.fullCall(&buf, expr)) |wrapper| {
            const func = wrapper.ast.fn_expr;
            if (tree.nodeTag(func) == .identifier and
                std.mem.eql(u8, tree.getNodeSource(func), "outlined") and
                wrapper.ast.params.len == 1 and
                tree.nodeTag(wrapper.ast.params[0]) == .address_of)
            {
                target = tree.nodeData(wrapper.ast.params[0]).node;
                kind = "@call.outlined";
            }
        }
    }
    const named = switch (tree.nodeTag(target)) {
        .identifier, .field_access, .enum_literal => true,
        else => false,
    };
    const token = tree.lastToken(target);
    try out.print("C {d} {d} {d} {d} {s}\n", .{
        tree.tokenStart(tree.firstToken(node)),
        end(tree, tree.lastToken(node)),
        if (named) tree.tokenStart(token) else 0,
        if (named) end(tree, token) else 0,
        kind,
    });
}

fn inspect(out: *Writer, tree: Ast) !void {
    for (0..tree.nodes.len) |i| {
        const node: Node = @fromBackingInt(@intCast(i));
        const tag = tree.nodeTag(node);
        const token = tree.nodeMainToken(node);
        var scratch: [1]Node = undefined;
        var args: [2]Node = undefined;
        if (tag == .fn_decl or tag == .test_decl) {
            const name = if (tag == .fn_decl)
                tree.fullFnProto(&scratch, node).?.name_token orelse return error.UnnamedFunction
            else
                tree.nodeData(node).opt_token_and_node[0].unwrap() orelse token;
            try out.print("{s} {d} {d} {d} {d}\n", .{
                if (tag == .fn_decl) "D" else "T",
                tree.tokenStart(token),
                end(tree, tree.lastToken(node)),
                tree.tokenStart(name),
                end(tree, name),
            });
        } else if (tree.fullCall(&scratch, node)) |c| {
            try call(out, tree, node, c.ast.fn_expr, false);
        } else if (tree.builtinCallParams(&args, node)) |params| {
            if (std.mem.eql(u8, tree.tokenSlice(token), "@call")) {
                if (params.len != 3) return error.InvalidBuiltinCall;
                try call(out, tree, node, params[1], true);
            }
        }
    }
}

pub fn main(init: std.process.Init) !void {
    const io = init.io;
    const gpa = init.arena.allocator();
    const argv = try init.minimal.args.toSlice(gpa);
    if (argv.len != 2) return error.ExpectedFileList;
    const files = try std.Io.Dir.cwd().readFileAlloc(io, argv[1], gpa, .limited(16 << 20));
    var paths = std.mem.tokenizeScalar(u8, files, 0);
    var buf: [65536]u8 = undefined;
    var stream = std.Io.File.stdout().writerStreaming(io, &buf);
    const out = &stream.interface;
    var count: usize = 0;
    while (paths.next()) |path| : (count += 1) {
        var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
        defer arena.deinit();
        const allocator = arena.allocator();
        const code = try std.Io.Dir.cwd().readFileAllocOptions(io, path, allocator, .limited(64 << 20), .@"1", 0);
        const tree = try Ast.parse(allocator, code, .{});
        if (tree.errors.len != 0) {
            std.log.err("Zig parser rejected {s}", .{path});
            return error.Syntax;
        }
        try out.print("F {d} {d}\n", .{ count, code.len });
        try inspect(out, tree);
    }
    try out.print("Z {d}\n", .{count});
    try out.flush();
}
