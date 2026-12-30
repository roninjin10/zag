"""End-to-end checks for the author-facing proof language."""
import ctypes
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

from check import ROOT, ZAG, command
from compiler.watch import snapshot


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

    def test_generic_library(self):
        shutil.copytree(ROOT / "examples/guillotine", self.dir, dirs_exist_ok=True)
        self.src = self.dir / "costs.zag"
        self.gate(2)
        policy = self.dir / "Tariff.zag"
        policy.write_text(policy.read_text().replace("add(z.num(read_rate))", "add(z.num(0))"))
        log = command(ZAG, "check", self.src, fails="fivePerByte: proof not established")
        self.assertIn("Tariff.zag via zag/ByteLoop.zag", log)
        self.assertNotIn("writesOnly: proof not established", log)

    def test_nested_edit_during_replay(self):
        nested = self.dir / "pricing"
        nested.mkdir()
        shutil.copytree(ROOT / "tests/policy", self.dir, dirs_exist_ok=True)
        self.src = self.dir / "touch.zag"
        self.src.write_text(self.src.read_text().replace("Fee.zag", "pricing/Public.zag"))
        model = nested / "Fee.zag"
        (self.dir / "Fee.zag").rename(model)
        (nested / "Public.zag").write_text(
            'const Fee = @import("Fee.zag");\npub const lemma = Fee.lemma;\npub const verify = Fee.verify;\n')
        no_legacy = re.compile("(?!)")
        generation = snapshot(self.src, no_legacy)
        with subprocess.Popen([ZAG, "check", self.src, "--emit-object", self.obj],
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True) as child:
            self.assertIn("Zig 0.17.1", child.stdout.readline())
            model.write_text(model.read_text() + "\n// changed policy revision\n")
            self.assertNotEqual(generation, snapshot(self.src, no_legacy))
            output, _ = child.communicate(timeout=90)
            self.assertNotEqual(child.returncode, 0)
            self.assertIn("input changed", output)
            self.assertNotIn("kernel replay accepted", output)
            self.assertFalse(self.obj.exists())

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
        self.reject("Handshake.zag via zag/ByteLoop.zag")

    def test_observations(self):
        shutil.copytree(ROOT / "examples", self.dir, dirs_exist_ok=True)
        for filename, count in [("hello", 3), ("arena", 3), ("gas", 2)]:
            self.src = self.dir / (filename + ".zag")
            command(ZAG, "run", self.src)
            report = command(ZAG, "check", self.src)
            self.assertIn(f"kernel replay accepted {count}", report)
            if filename == "hello":
                self.assertIn("No proof of hardware execution", report)
        self.src.write_text(self.src.read_text().replace(".byte = one", ".byte = zero"))
        self.reject("failedFrames: proof not established")
        self.src = self.dir / "arena.zag"
        self.src.write_text(self.src.read_text().replace("right.finishes(A.finish(seed, z.num(1)))",
                                                        "right.finishes(A.finish(seed, z.num(0)))"))
        self.reject("temporaryGap: proof not established")

    def test_relational_proof(self):
        # Two independent captures. Keep one fixed while changing the other.
        base = ROOT / "examples/guillotine"
        shutil.copy(ROOT / "lib/ByteLoop.zag", self.dir)
        runtime = (base / "relay.zag").read_text().split("proof comptime")[0]
        other = runtime.replace("relay(", "second(")
        policy = """proof comptime (relay, second) {
    return &.{@import("ByteLoop.zag").agreement(code.relay, code.second)};
}
"""
        self.src.write_text(runtime + other + policy)
        self.gate(1)
        self.src.write_text(runtime + other.replace("= src[i];", "= src[i] +% 1;") + policy)
        self.reject("allHandlers: proof not established")
        self.src.write_text(runtime + other + policy)
        lib = self.dir / "ByteLoop.zag"
        lib.write_text(lib.read_text().replace('z.nat("value"), z.executeBoth', 'zero, z.executeBoth'))
        self.reject("loop step could not reach")

    def test_symbolic_decoder(self):
        for src in ("hello.zag", "Leaf.zag", "Decode.zag", "guillotine"):
            path = ROOT / "examples" / src
            if path.is_dir():
                shutil.copytree(path, self.dir / src)
            else:
                shutil.copy(path, self.dir)
        self.src = self.dir / "hello.zag"
        # Keep exact text equality and the hardware object intact. The wrong
        # symbolic ADD operation must sink the claim during kernel checking.
        model = self.dir / "Decode.zag"
        model.write_text(model.read_text().replace("add.choose(x.add(y)", "add.choose(x.mul(y)"))
        self.reject("addition: proof not established")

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
