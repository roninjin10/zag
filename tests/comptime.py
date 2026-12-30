"""End-to-end checks for the author-facing proof language."""
import ctypes
import hashlib
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from check import ROOT, ZAG, command


class Comptime(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)
        self.src = self.dir / "demo.zag"
        self.obj = self.dir / "accepted.o"
        self.receipt = self.dir / "receipt.json"
        self.src.write_bytes((ROOT / "examples/start.zag").read_bytes())

    def gate(self, n, *args):
        report = command(ZAG, "check", self.src, "--emit-object", self.obj,
                         "--record", self.receipt, *args)
        self.assertIn(f"kernel replay accepted {n}", report)
        self.assertEqual(json.loads(self.receipt.read_text())["object"],
                         hashlib.sha256(self.obj.read_bytes()).hexdigest())
        plain = self.dir / "ordinary.o"
        command(ZAG, "build", self.src, "-c", "-o", plain)
        self.assertEqual(self.obj.read_bytes(), plain.read_bytes())

    def reject(self, message, *args):
        out = self.dir / "blocked.o"
        command(ZAG, "check", self.src, "--emit-object", out, *args, fails=message)
        self.assertFalse(out.exists())

    def test_first_use(self):
        self.assertEqual(command(ZAG, "run", self.src), "Hello, Zag!\n")
        self.gate(1)
        command("cc", self.obj, "-o", self.dir / "hello")
        self.assertEqual(command(self.dir / "hello"), "Hello, Zag!\n")
        command(ZAG, "check", self.src, "--against", self.receipt)
        self.assertIn(".op = .add", command(ZAG, "reflect", self.src))
        original = self.src.read_text()
        self.src.write_text(original.replace("+%", "-%"))
        self.reject("stale receipt", "--against", self.receipt)
        self.reject("demo.zag:")
        self.src.write_text(original.replace("+%", "^"))
        self.reject("unsupported instruction")
        self.src.write_text(original.replace("z.refl", 'z.Proof{.ir = "[\\"sorry\\"]"}'))
        self.reject("unknown or incomplete proof step")
        self.src.write_text(original.replace("z.refl", "z.seq(.{})"))
        self.reject("empty proof")
        self.src.write_text(original.replace("z.refl", "z.unknown"))
        self.reject("demo.zag:")
        self.src.write_text(original.replace("z.refl", "z.intro(.{\"x\"})"))
        self.reject("proof not established")
        ordinary = self.dir / "still.o"
        command(ZAG, "build", self.src, "-c", "-o", ordinary)
        self.assertEqual(self.obj.read_bytes(), ordinary.read_bytes())

    def test_external_policy(self):
        shutil.copytree(ROOT / "tests/policy", self.dir, dirs_exist_ok=True)
        self.src = self.dir / "touch.zag"
        self.gate(2)
        policy = self.dir / "Fee.zag"
        old = policy.read_text()
        policy.write_text(old.replace('z.use("double", .{rate})', "z.refl"))
        self.reject("price: proof not established")
        policy.write_text(old)
        self.src.write_text(self.src.read_text().replace("42", "41"))
        self.reject("price: proof not established")

    def test_author_guide(self):
        tutorial = (ROOT / "docs/authoring.md").read_text().split("```zig\n")[1].split("```")[0]
        model = self.dir / "Cost.zag"
        model.write_text(tutorial)
        examples = ROOT / "examples/guillotine"
        self.src.write_text((examples / "relay.zag").read_text().replace("Handshake.zag", "Cost.zag"))
        shutil.copy(examples / "ByteLoop.zag", self.dir)
        self.gate(1)
        model.write_text(tutorial.replace("add(z.num(3))", "add(z.num(4))"))
        self.reject("advance did not restore the invariant")
        model.write_text(model.read_text().replace("mul(z.num(5))", "mul(z.num(6))"))
        self.assertIn("kernel replay accepted 1", command(ZAG, "check", self.src))
        self.reject("stale receipt", "--against", self.receipt)

    def test_state_dependent_guards(self):
        shutil.copytree(ROOT / "examples/guillotine", self.dir, dirs_exist_ok=True)
        self.src = self.dir / "relay.zag"
        self.gate(1)
        model = self.dir / "Handshake.zag"
        original = model.read_text()
        model.write_text(original.replace("s.pending.eq(full)", "s.pending.eq(idle)"))
        self.reject("Check read.allow, write.allow")
        model.write_text(original.replace("next = s.next.add(z.num(1))", "next = s.next.add(z.num(2))"))
        self.reject("advance did not restore")
        model.write_text(original.replace("next = z.num(0)", "next = z.num(1)"))
        self.reject("base did not establish")
        model.write_text(original)
        self.src.write_text(self.src.read_text().replace("= src[i];", "= src[i] +% 1;"))
        self.reject("Handshake.zag via ByteLoop.zag")

    def test_observations(self):
        shutil.copytree(ROOT / "examples", self.dir, dirs_exist_ok=True)
        for filename, count in [("hello", 3), ("arena", 3), ("gas", 2)]:
            self.src = self.dir / (filename + ".zag")
            command(ZAG, "run", self.src)
            report = command(ZAG, "check", self.src)
            self.assertIn(f"kernel replay accepted {count}", report)
            if filename == "hello":
                self.assertIn("outside kernel replay", report)
        self.src.write_text(self.src.read_text().replace(".byte = one", ".byte = zero"))
        self.reject("failedFrames: proof not established")
        self.src = self.dir / "arena.zag"
        self.src.write_text(self.src.read_text().replace("right.finishes(A.finish(seed, z.num(1)))",
                                                        "right.finishes(A.finish(seed, z.num(0)))"))
        self.reject("temporaryGap: proof not established")

    def test_contracts(self):
        shutil.copytree(ROOT / "examples/guillotine", self.dir, dirs_exist_ok=True)
        self.src = self.dir / "ops.zag"
        excerpt = b"".join(self.src.read_bytes().splitlines(keepends=True)[:11])
        self.assertEqual(hashlib.sha256(excerpt).hexdigest(),
                         "37f71cdcadc797b9e78b977d64f63d9832b96f3980f8e397c2b0983611320b65")
        self.gate(3)
        dylib = self.dir / "ops.dylib"
        command("cc", "-dynamiclib", self.obj, "-o", dylib)
        ops = ctypes.CDLL(str(dylib))
        ops.words.argtypes = [ctypes.c_uint32]
        ops.words.restype = ctypes.c_uint64
        for n in (0, 1, 31, 32, 33, 2**32 - 1):
            self.assertEqual(ops.words(n), (n + 31) // 32)
        ops.moveBytes.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_size_t]
        ops.moveBytes.restype = None
        src = bytes(range(256))
        for n in (0, 1, 7, 127, 256):
            dst = ctypes.create_string_buffer(b"A" * 257, 257)
            ops.moveBytes(dst, src, n)
            self.assertEqual(dst.raw, src[:n] + b"A" * (257 - n))

        policy = self.dir / "Meter.zag"
        old = policy.read_text()
        policy.write_text(old.replace("reads.add(z.num(1))", "reads.add(z.num(2))"))
        self.reject("stale receipt", "--against", self.receipt)
        self.reject("traffic: proof not established")
        policy.write_text(old)
        code = self.src.read_text()
        self.src.write_text(code.replace("= src[i];", "= src[i] +% 1;"))
        self.reject("copyAndFrame: proof not established")
        self.src.write_text(code.replace("31) >>", "30) >>"))
        self.reject("ceiling: proof not established")
        self.src.write_text(code)
        frame = self.dir / "Frame.zag"
        frame.write_text(frame.read_text().replace("j.lt(i)", "j.le(i)"))
        self.reject("copyAndFrame: proof not established")


if __name__ == "__main__":
    unittest.main(verbosity=2)
