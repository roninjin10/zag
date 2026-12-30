"""Check each policy with just its own two Zag source files."""
import json
import shutil
import tempfile
import unittest
from pathlib import Path

from check import ROOT, ZAG, command

EXAMPLES = ROOT / "examples" / "policies"


class Policies(unittest.TestCase):
    def sources(self, entry, model):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        work = Path(tmp.name)
        src, lib = work / (entry + ".zag"), work / (model + ".zag")
        for path in (src, lib):
            shutil.copyfile(EXAMPLES / path.name, path)
        return src, lib

    def test_replay_and_erasure(self):
        for entry, model, claims, output in [
            ("copy", "Meter", ["Exact"], "Hello, Zag!"),
            ("rollback", "Arena", ["SameReturn", "AlwaysLive", "Dangling"], "Same final arena."),
            ("batch", "Gas", ["Committed", "Separated"], "Out of gas in both."),
        ]:
            with self.subTest(entry=entry):
                src, lib = self.sources(entry, model)
                obj = src.with_suffix(".o")
                receipt = src.with_suffix(".json")
                log = command(ZAG, "check", src, "--emit-object", obj, "--record", receipt)
                self.assertIn(f"kernel replay accepted {len(claims)}", log)
                for claim in claims:
                    self.assertIn(": " + claim, log)
                self.assertEqual(list(json.loads(receipt.read_text())["libraries"]), [lib.name])
                self.assertNotIn("Proof.lean", log)
                self.assertIn("z.Code", command(ZAG, "reflect", src))

                exe = src.with_suffix("")
                command("cc", obj, "-o", exe)
                result = command(exe)
                self.assertIn(output, result)
                # Neither the runtime nor the object may depend on a proof module.
                lib.unlink()
                self.assertEqual(command(ZAG, "run", src), result)
                plain = src.with_suffix(".plain.o")
                command(ZAG, "build", src, "-c", "-o", plain)
                self.assertEqual(plain.read_bytes(), obj.read_bytes())

    def reject(self, src, changed, old, new, claim):
        original = changed.read_text()
        self.assertEqual(original.count(old), 1)
        changed.write_text(original.replace(old, new))
        obj = src.with_suffix(".o")
        log = command(ZAG, "check", src, "--emit-object", obj, fails=claim + ": proof not established")
        self.assertIn(src.name + ":", log)
        self.assertFalse(obj.exists())

    def test_wrong_meter(self):
        src, lib = self.sources("copy", "Meter")
        self.reject(src, lib, "s.reads.add(one)", "s.reads.add(z.num(2))", "Exact")

    def test_cleanup_order(self):
        src, _ = self.sources("rollback", "Arena")
        self.reject(src, src, "a[1] = old;\n    a[0] = mark;",
                    "a[0] = mark;\n    a[1] = old;", "AlwaysLive")

    def test_successful_frame(self):
        src, _ = self.sources("batch", "Gas")
        self.reject(src, src, "frame[0] +%= 2;", "frame[0] +%= 3;", "Committed")

    def test_discarded_frame(self):
        src, lib = self.sources("batch", "Gas")
        self.reject(src, lib, "failed, .{ .byte = n(1) }", "failed, .{ .byte = n(0) }", "Separated")


if __name__ == "__main__":
    unittest.main(verbosity=2)
