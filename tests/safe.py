"""End-to-end Safe Zig admission, kernel replay, native ABI and failure cleanup."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from check import ROOT, ZAG, command
from compiler.capture import Unsupported
from compiler.safe_source import admit
from compiler.safe_correspondence import validate

DEMO = ROOT / "examples/safe"
RUNTIME = ROOT / "lib/safe.zig"

# The ABI harness supplies counting allocation functions only to this test
# executable. A failed grow must release exactly the unchanged old allocation.
HARNESS = r"""
#include <assert.h>
#include <string.h>
#include <stdint.h>
#include <stdio.h>
#include <malloc/malloc.h>
typedef struct { uint64_t status, value; } Result;
extern Result zag_checksum(uint64_t);
extern Result zag_lookup(uint64_t,uint64_t);
static int active, requests, releases, fail_at;
static void *blocks[4];
void *calloc(size_t n, size_t size) {
    if (active && ++requests == fail_at) return NULL;
    void *p = malloc_zone_calloc(malloc_default_zone(), n, size);
    if (active) {
        assert(requests < 4 && !blocks[requests] && p);
        blocks[requests] = p;
    }
    return p;
}
void free(void *p) {
    if (!p) return;
    if (active) {
        int i = 1;
        while (i <= requests && p != blocks[i]) ++i;
        assert(i <= requests);
        if (fail_at == 2 && i == 1)
            assert(memcmp(p, "\1\2\3\4", 4) == 0);
        blocks[i] = NULL;
        ++releases;
    }
    malloc_zone_free(malloc_zone_from_ptr(p), p);
}
static void start(int fail) {
    fail_at = fail; requests = releases = 0; active = 1;
}
static void finish(int n, int freed) {
    active = 0;
    assert(requests == n && releases == freed);
    for (int i = 0; i < 4; ++i) assert(!blocks[i]);
}
int main(void) {
    start(0);
    Result x = zag_checksum(4);
    finish(2,2);
    assert(x.status == 0 && x.value == 20);
    for (int i = 1; i <= 2; i++) {
        start(i);
        x = zag_checksum(4);
        finish(i,i-1);
        assert(x.status == 1 && x.value == 0);
    }
    start(0);
    x = zag_lookup(4,4);
    finish(1,1);
    assert(x.status == 2 && x.value == 0);
    for (unsigned long n = 0; n < 1024; ++n) {
        unsigned long expected = 0;
        for (unsigned long i = 1; i <= n; ++i) expected += (i & 255);
        x = zag_checksum(n);
        assert(!x.status && x.value == expected + (expected & 255));
    }
    puts("native success, bounds, allocation failure and cleanup passed");
}
"""


class SourceAgreement(unittest.TestCase):
    """Independent of kernel acceptance and of the source elaborator's decisions."""

    def setUp(self):
        self.source = DEMO / "main.zig"
        self.original = self.source.read_bytes()
        self.runtime = RUNTIME.read_bytes()
        self.entries, self.signatures, self.files = admit(self.source,self.runtime)
        validate(self.original,self.files,self.runtime,self.entries,self.signatures)

    def reject(self, entries, original=None, files=None):
        with self.assertRaisesRegex(Unsupported, "source correspondence"):
            validate(original or self.original,files or self.files,self.runtime,entries,self.signatures)

    def test_alternate_program_is_still_safe_but_not_this_source(self):
        # Same signature, same admission result, different indexing and bounds.
        for old,new in [(b"fill(image, 1)",b"fill(image, 10)"),
                        (b"frame, n, frame.len",b"frame, 0, frame.len"),
                        (b"frame, frame.len",b"frame, n"),
                        (b"image, index",b"image, n"),
                        (b"n +% 1",b"n +% 2")]:
            with self.subTest(old=old):
                other = self.original.replace(old,new)
                entries, signatures, files = admit(self.source,self.runtime,other)
                validate(other,files,self.runtime,entries,signatures)
                self.reject(entries)

    def test_cleanup_and_import_agreement(self):
        self.reject(self.entries, self.original.replace(b"defer safe.free(frame);",b""))
        self.reject(self.entries, self.original.replace(b"safe.take(&image)",b"safe.take(&frame)"))
        self.reject({"lookup":self.entries["lookup"]})
        self.reject(self.entries, files={**self.files,"Entry.zig":b""})
        for path,old,new in [("pixels.zig", b"i < bytes.len", b"i <= bytes.len"),
                             ("pixels.zig", b"bytes, 0, n", b"bytes, 1, n"),
                             ("pixels.zig", b"if (x != 0)", b"if (x == 0)"),
                             ("bytes.zig", b"total +%=", b"total -%=")]:
            with self.subTest(path=path,old=old):
                files = {**self.files,path:self.files[path].replace(old,new)}
                self.reject(self.entries,files=files)

    def test_no_omitted_transition(self):
        def omissions(c):
            if c[0] == "skip":
                return
            yield c[0], ("skip",)
            for pos in {"seq":(1,2),"branch":(2,3),"atom":()}.get(c[0],(len(c)-1,)):
                for tag,child in omissions(c[pos]):
                    yield tag, c[:pos] + (child,) + c[pos+1:]
        kinds = set()
        for kind, body in omissions(self.entries["checksum"]):
            kinds.add(kind)
            self.reject({**self.entries,"checksum":body})
        self.assertEqual(kinds,{"localBuf","move","loan","seq","branch","loop","atom"})

    def test_launcher_stream_is_bound(self):
        source = DEMO / "bytes.zig"
        entries, signatures, files = admit(source,self.runtime)
        body = entries["sum"]
        validate(source.read_bytes(),files,self.runtime,entries,signatures)
        with self.assertRaisesRegex(Unsupported,"proof commands differ"):
            validate(source.read_bytes(),files,self.runtime,{"sum":body[-1][-1][-1]},signatures)


class Safe(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="safe test ")
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.app = self.root / "src"
        shutil.copytree(DEMO,self.app)
        self.source = self.app / "main.zig"
        self.target, self.log = self.root / "program", self.root / "receipt"
        self.check = [ZAG,"check",self.source,"--safe"]
        self.build = [ZAG,"build",self.source,"--safe","-o",self.target,"--record",self.log]

    def test_native_abi(self):
        x = json.loads(command(*self.check,"--emit-object",self.target,"--json","--record",self.log))
        self.assertEqual(x["status"],"accepted")
        receipt = json.loads(self.log.read_text())
        self.assertEqual(x["receipt"],receipt)
        self.assertEqual(set(receipt["entries"]),{"checksum","lookup"})
        for name in receipt["entries"]:
            self.assertIn("Zag.Safe.Safe Zag.Subject."+name, receipt["goals"])
        self.assertEqual(receipt["source"],hashlib.sha256(self.source.read_bytes()).hexdigest())
        self.assertIn("compiler/safe_correspondence.py", receipt["trusted"])
        self.assertEqual(set(receipt["zig_inputs"]),{"safe.zig","pixels.zig","bytes.zig"})
        self.assertEqual(receipt["object"],hashlib.sha256(self.target.read_bytes()).hexdigest())
        obj = self.root / "object.o"
        self.target.rename(obj)
        command(*self.build[:-2],"-c","--against",self.log)
        self.assertEqual(self.target.read_bytes(),obj.read_bytes())
        harness = self.root/"test.c"
        harness.write_text(HARNESS)
        exe = self.root/"test"
        command("cc",harness,obj,"-o",exe)
        self.assertIn("cleanup passed",command(exe))

    def test_program(self):
        args = [*self.build,"--entry","checksum"]
        result = command(*args)
        self.assertIn("kernel replay accepted",result)
        self.assertEqual(command(self.target,"4"),"20\n")
        self.assertEqual(command(self.target,"0"),"0\n")
        command(self.target,"18446744073709551615",fails="OutOfMemory")
        self.assertEqual(subprocess.run([self.target,"18446744073709551616"]).returncode,64)
        old = self.target.read_bytes()
        command(*args,fails="already exists")
        self.assertEqual(old,self.target.read_bytes())

    def test_failure_injection(self):
        args = [ZAG,"run",self.source,"--safe","--arg","4"]
        for request in ("1","2"):
            output = command(*args,"--entry","checksum","--fail-at",request,fails="OutOfMemory")
            self.assertIn("kernel replay accepted",output)
        self.assertTrue(command(*args,"--entry","lookup","--arg","2").endswith("3\n"))
        command(*args,"--entry","lookup","--arg","4",fails="Bounds")

    def test_propagate_second_failure(self):
        proof = ROOT / "examples/safety-proofs"
        self.source.write_bytes((proof/"Resize.zig").read_bytes())
        policy = ("--policy", proof/"ResizeFailure.zag")
        out = command(*self.build,*policy)
        self.assertIn("kernel replay accepted 2",out)
        self.assertEqual(command(self.target,"300","64"),"44\n")
        command(self.target,"300","0",fails="Bounds")
        command(ZAG,"run",self.source,"--safe",*policy,"--arg","300","--arg","64",
                "--fail-at","2",fails="OutOfMemory")
        self.target.unlink()
        self.log.unlink()
        # A checked early Bounds exit is safe, but breaks this recovery contract.
        self.source.write_text(self.source.read_text().replace("write(bytes, 0", "write(bytes, 1"))
        command(*self.check)
        self.reject("safety proof not established",*policy)

    def test_ordinary_zig(self):
        self.source.write_text("""pub fn twice(x: u64) u64 { return plus(x, x); }
fn plus(x: u64, y: u64) u64 { return x +% y; }
""")
        command(*self.build)
        self.assertEqual(command(self.target,str(2**64-1)),str(2**64-2)+"\n")

    def test_byte_entry(self):
        plain = self.app/"bytes.zig"
        data = json.loads(command(ZAG,"reflect",plain,"--safe"))
        self.assertIn("inputByte",str(data["sum"]))
        self.assertIn("kernel replay accepted 1",command(ZAG,"build",plain,"--safe","-o",self.target))
        for s in ("", "abc", "Zag λ"):
            self.assertEqual(command(self.target,s),f"{sum(s.encode())}\n")
        command(ZAG,"run",plain,"--safe","--text","abc","--fail-at","1",fails="OutOfMemory")
        command(ZAG,"run",plain,"--safe","--arg","5",fails="--text")
        command(ZAG,"check",plain,"--safe","--emit-object",self.log,fails="no raw pointer ABI")
        self.assertFalse(self.log.exists())

    def test_mutable_input(self):
        self.source.write_text("""const safe = @import("safe.zig");
pub fn edit(data: []u8) safe.Error!u64 {
    try safe.write(data, 0, 255);
    return try safe.read(data, 0);
}
""")
        command(*self.build)
        self.assertEqual(command(self.target,"x"),"255\n")
        command(self.target,"",fails="Bounds")

    def test_nested(self):
        self.source.write_text("""const safe = @import("safe.zig");
pub fn rounds(n: u64) safe.Error!u64 {
    const result = try safe.alloc(1);
    defer safe.free(result);
    var i: u64 = 0;
    while (i < n) {
        var data = try safe.alloc(i);
        defer safe.free(data);
        data = try safe.resize(data, 1);
        const before = try safe.read(data, 0);
        if (i < 5) { try safe.write(result, 0, before +% i); }
        else { try safe.write(result, 0, 10); }
        i +%= 1;
    }
    return try safe.read(result, 0);
}
""")
        command(*self.build)
        for n,v in [(0,0),(5,4),(6,10)]:
            self.assertEqual(command(self.target,str(n)),f"{v}\n")

    def test_rejected_surface(self):
        raw = self.source.read_text()
        cases = [
            (raw.replace("defer safe.free(image);",""),"immediately follow"),
            (raw.replace("image, n +% 1","image, n + 1"),"unsupported Safe Zig token"),
            (raw.replace("try safe.alloc(n)","safe.alloc(n)"),"requires explicit try"),
            (raw.replace("safe.write(last", "safe.write(frame"),"suspended binding frame"),
            (raw.replace("pixels.prefix(frame, frame.len)","pixels.prefix(image, frame.len)"),"moved"),
            (raw.replace("image = try safe.resize","image = try safe.alloc"),"argument count"),
            (raw.replace("return try pixels.sum(data);","return data;"),"escape"),
            (raw.replace("pub fn lookup(n: u64","pub fn lookup(n: []u8"),"scalar"),
            (raw.replace("try pixels.sum(data)","data[0]"),"expected"),
            (raw + "\nextern fn external() u64;\n","expected"),
            (raw + "\ncomptime {}\n","expected"),
            (raw + "\nfn unreachableCode() u64 { return 0; }\n","unreachable"),
            ("pub fn f() u64 { return f(); }","recursive"),
            ("pub fn f() u64 { return 0;","closing brace"),
            ("pub fn f() u64 { return @intFromPtr(1); }","expected"),
            ("pub fn f() u64 { return 18446744073709551616; }","exceeds u64"),
            ('const std = @import("std");',"local Zig"),
            ('const std = @import("../other.zig");',"local Zig"),
        ]
        for src, reason in cases:
            with self.subTest(reason=reason):
                with self.assertRaisesRegex(Unsupported,reason):
                    admit(self.source,RUNTIME.read_bytes(),src.encode())

    def test_authority(self):
        template = """const safe = @import("safe.zig");
fn both(a: []u8, b: []const u8) safe.Error!void {
    const x = try safe.read(b, 0);
    try safe.write(a, 0, x);
}
pub fn entry() safe.Error!u64 {
    const x = try safe.alloc(1);
    defer safe.free(x);
    BODY
    return 0;
}
"""
        for body, error in [
            ("try both(x, x);","distinct buffers"),
            ("const y = try safe.view(x,0,1); try safe.write(y,0,0);","shared borrow"),
            ("const y = try safe.view(x,0,1); try safe.write(x,0,0);","suspended"),
            ("const y = x;","escape"),
            ("safe.free(x);","unsupported operation"),
            ("{ const y = safe.take(&x); defer safe.free(y); }","this block"),
            ("const y = try safe.window(x,0,1); y = try safe.resize(y,2);","immutable"),
        ]:
            with self.subTest(body=body):
                self.source.write_text(template.replace("BODY",body))
                self.reject(error)

    def reject(self, reason, *args):
        command(*self.build,*args,fails=reason)
        self.assertFalse(self.target.exists() or self.log.exists())

    def test_every_entry_mandatory(self):
        self.source.write_text(self.source.read_text().replace("return try safe.read(image, index);",
                                                              "return image[index];"))
        self.reject("expected","--entry","checksum")
        command(*self.check,"--function","checksum",fails="all public roots")

    def test_stale(self):
        command(*self.check,"--record",self.log)
        leaf = self.app / "bytes.zig"
        leaf.write_text(leaf.read_text().replace("var total: u64 = 0","var total: u64 = 1"))
        command(*self.check,"--against",self.log,fails="stale receipt")
        self.log.unlink()
        with subprocess.Popen([*self.build,"--entry","checksum"],stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT,text=True) as child:
            self.assertIn("all entries",child.stdout.readline())
            leaf.write_text(leaf.read_text()+"\n// changed\n")
            reason = child.communicate(timeout=120)[0]
            self.assertNotEqual(child.returncode,0)
            self.assertIn("stale",reason)
            self.assertFalse(self.target.exists() or self.log.exists())

    def test_untrusted_runtime(self):
        (self.app/"safe.zig").write_text("// local replacement\n")
        self.reject("match the installed runtime")

    def test_native_translation_is_mandatory(self):
        p = self.app/"bytes.zig"
        p.write_text("// zig fmt: off\n" + p.read_text())
        self.reject("bytes.zig disables Zig AST rendering","--entry","checksum")

    def test_analysis(self):
        data = json.loads(command(ZAG,"reflect",self.source,"--safe"))
        self.assertEqual(set(data),{"checksum","lookup"})
        self.assertEqual(data["checksum"][0],"localBuf")
        self.assertIn("move",str(data))
        self.assertIn("loop",str(data))
        self.assertIn("loan",str(data))
        command(ZAG,"run",self.source,"--entry","checksum",fails="use --safe")


if __name__ == "__main__":
    unittest.main(verbosity=2)
