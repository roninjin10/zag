"""Apply pinned Zean instrumentation and optional Zag export modes to an extracted source tree."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ZEAN = "68f76f88e57704c54c64f8885fbe44f27fe4019f"
HASHES = {
    "src/patch_data.zig": "4961f32becaca4d189ad88f3db02104a8a2dcca7946745dd70298391afd64db3",
    "lean/zig_air/SemanticExport.zig": "72a041454ed19ea9666e8ba1d5a3ae963dd4c00cc105bbc0ce5d9dd20073df88",
    "lean/zig_air/SemanticValidity.zig": "230bd81c68548cf1531b5a02d218d535d3281ff1029dcf3bf26181d596c574ac",
}


def apply(source, zean):
    if os.environ.get("ZAG_AIR_VIA") and not os.environ.get("ZAG_AIR_FOCUS"):
        sys.exit("ZAG_AIR_VIA requires ZAG_AIR_FOCUS")
    if subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=zean).decode().strip() != ZEAN:
        sys.exit("expected Zean " + ZEAN)
    for name, checksum in HASHES.items():
        if hashlib.sha256((zean / name).read_bytes()).hexdigest() != checksum:
            sys.exit("unexpected Zean file: " + name)
    edits = {}
    data = (zean / "src/patch_data.zig").read_text()
    for line in data.splitlines():
        if ".file =" not in line:
            continue
        m = re.fullmatch(r'    \.\{ \.file = (".*"), \.before = (".*"), \.after = (".*") \},', line)
        if not m:
            sys.exit("unrecognized patch data")
        name, old, new = map(json.loads, m.groups())
        target = source / name
        original = edits.setdefault(target, target.read_text())
        if original.count(old) != 1:
            sys.exit("missing or ambiguous anchor in " + name)
        edits[target] = original.replace(old, new)
    if len(edits) != 5:
        sys.exit("incomplete Zean patch")

    # Use the host SDK libc++ stub as in Zean's macOS toolchain builder.
    sdk = subprocess.check_output(["xcrun", "--show-sdk-path"]).decode().strip()
    stub = Path(sdk) / "usr/lib/libc++.tbd"
    build = source / "build.zig"
    before = build.read_text()
    anchor = (".driverkit, .ios, .maccatalyst, .macos, .tvos, .visionos, .watchos => {\n"
              "                mod.link_libcpp = true;")
    if before.count(anchor) != 1 or not stub.exists():
        sys.exit("unexpected build script or SDK")
    replacement = "mod.addObjectFile(.{ .cwd_relative = " + json.dumps(str(stub)) + " });"
    edits[build] = before.replace(anchor, anchor.replace("mod.link_libcpp = true;", replacement))
    for path, body in edits.items():
        path.write_text(body)
    for name in ["SemanticExport.zig", "SemanticValidity.zig"]:
        shutil.copyfile(zean / "lean/zig_air" / name, source / "src" / name)
    if os.environ.get("ZAG_AIR_ACCESS") == "1":
        if os.environ.get("ZAG_AIR_FOCUS") or os.environ.get("ZAG_AIR_COMPACT") == "1":
            sys.exit("use access projection alone")
        from air_focus import access
        exporter = source / "src" / "SemanticExport.zig"
        exporter.write_text(access(exporter.read_text()))
        # The compiler has analyzed argument types by the time it emits
        # AIR but a named constant's initializer can be a later work item.
        compilation = source / "src/Compilation.zig"
        body = compilation.read_text()
        for anchor, suffix in [
            ("semantic_export_dir: ?[]const u8,", '''
zag_methods: std.ArrayList(@import("SemanticExport.zig").PendingMethods) = .empty,
zag_methods_mutex: std.Io.Mutex = .init,'''),
            ("pub fn destroy(comp: *Compilation) void {", '''
    for (comp.zag_methods.items) |record| comp.gpa.free(record.operands);
    comp.zag_methods.deinit(comp.gpa);'''),
            ("            try pt.processExports();", '''
            if (comp.semantic_export_dir != null) {
                @import("SemanticExport.zig").finishMethods(zcu) catch |err| {
                    comp.lockAndSetMiscFailure(.semantic_export, "constant resolution failed: {s}", .{@errorName(err)});
                    return;
                };
            }'''),
        ]:
            if body.count(anchor) != 1:
                sys.exit("unexpected constant resolution anchor in Compilation.zig")
            body = body.replace(anchor, anchor + suffix)
        compilation.write_text(body)
        print("Building the access projection exporter")
    elif selection := os.environ.get("ZAG_AIR_FOCUS"):
        if os.environ.get("ZAG_AIR_COMPACT") == "1":
            sys.exit("select either inventory or focused proof capture")
        from air_focus import focus
        exporter = source / "src" / "SemanticExport.zig"
        exporter.write_text(focus(exporter.read_text(), selection,
                                  callers=os.environ.get("ZAG_AIR_CALLERS") == "1",
                                  via=os.environ.get("ZAG_AIR_VIA")))
    elif os.environ.get("ZAG_AIR_COMPACT") == "1":
        from air_focus import compact
        exporter = source / "src" / "SemanticExport.zig"
        exporter.write_text(compact(exporter.read_text()))
        print("Building the inventory-only exporter")
    print("Applied Zean " + ZEAN + " and selected SDK libc++")


if __name__ == "__main__":
    apply(Path(sys.argv[1]), Path(sys.argv[2]))
