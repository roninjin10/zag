//! External build entry used only in a private archive. Ask upstream to
//! configure its modules. Stop before linking foreign code and native objects.
const std = @import("std");
pub fn build(b: *std.Build) void {
    @import("build.zig").build(b);
    for ([_][]const u8{ "shared", "evmc" }) |key| {
        const target = b.top_level_steps.get(key).?;
        const artifact = target.step.dependencies.items[0].cast(std.Build.Step.InstallArtifact).?.artifact;
        for (artifact.root_module.getGraph().modules) |m| {
            // Keep import maps, generated Zig translations, flags and build options.
            m.link_objects = .empty;
            m.include_dirs = m.include_dirs.clone(b.graph.arena) catch @panic("oom");
            var i: usize = 0;
            while (i < m.include_dirs.items.len) {
                if (m.include_dirs.items[i] == .other_step) {
                    _ = m.include_dirs.orderedRemove(i);
                } else i += 1;
            }
        }
        const check = b.addLibrary(.{
            .name = artifact.name,
            .root_module = artifact.root_module,
            .linkage = .dynamic,
            .use_llvm = true,
        });
        check.rdynamic = true;
        b.step(b.fmt("capture-{s}", .{key}), "check native module graph").dependOn(&check.step);
    }
}
