"""A two-file Zig library, observed values, access policy and frame proof."""
import json
from pathlib import Path
import tempfile
import unittest

from check import ZAG, command


class Pixel(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        command(ZAG, "init", self.root, "--example", "pixel")
        self.src = self.root / "swap.zag"
        self.rotation = self.root / "rotate.zag"
        self.policy = self.root / "Pixel.zag"
        self.leaf = self.root / "src/channels.zig"
        self.original = self.leaf.read_text()
        self.model = self.policy.read_text()

    def test_runtime_mutation_and_restoration(self):
        receipt, app = self.root / "swap.json", self.root / "app"
        command(ZAG, "build", self.src, "--checked", "--record", receipt, "-o", app)
        record = json.loads(receipt.read_text())
        self.assertEqual(record["forwarding"], {"swapRB": ["src.channels.rgbaToBgra"]})
        self.assertEqual(set(record["zig_inputs"]), {"pixel.zig", "src/channels.zig"})
        self.assertEqual(command(app), "Grey pixel preserved.\n")
        read, write = "    const red = p[0];\n", "    p[0] = p[2];\n"
        self.leaf.write_text(self.original.replace(read + write, write + read))
        self.assertEqual(command(ZAG, "run", self.src), command(app))
        broken, ticket = self.root / "broken", self.root / "broken.json"
        msg = command(ZAG, "build", self.src, "--checked", "-o", broken, "--record", ticket,
                      fails="SwapResult: proof not established")
        self.assertIn("each selected value", msg)
        self.assertNotIn("SwapAccess: proof not established", msg)
        self.assertFalse(broken.exists())
        self.assertFalse(ticket.exists())
        batch = json.loads(command(ZAG, "check", self.src, self.rotation, "--json", fails="SwapResult"))
        self.assertEqual([x["status"] for x in batch["checks"]], ["failed", "accepted"])
        self.assertIn("MoveAlphaLast", batch["checks"][1]["claims"][0])
        self.leaf.write_text(self.original)
        command(ZAG, "check", self.src, "--against", receipt)
        # A rotation that increments alpha is also rejected.
        self.leaf.write_text(self.original.replace("p[3] = alpha;", "p[3] = alpha +% 1;"))
        command(ZAG, "check", self.rotation, fails="MoveAlphaLast: proof not established")
        self.leaf.write_text(self.original)
        self.assertIn("kernel replay accepted 1", command(ZAG, "check", self.rotation))

    def test_access_and_observations(self):
        redundant = self.original.replace("p[2] = red;", "p[2] = red;\n    p[3] = p[3];")
        self.leaf.write_text(redundant)
        receipt = self.root / "channels.json"
        command(ZAG, "check", self.src, "--record", receipt)
        strict = self.model.replace(".access = .pixel", ".access = .red_blue")
        self.policy.write_text(strict)
        command(ZAG, "check", self.src, "--against", receipt, fails="stale receipt")
        msg = command(ZAG, "check", self.src, fails="SwapAccess: proof not established")
        self.assertIn("read.allow, write.allow", msg)
        self.leaf.write_text(self.original)
        exe, plain = self.root / "strict", self.root / "plain"
        command(ZAG, "build", self.src, "--checked", "-o", exe)
        self.policy.write_text(self.model)
        command(ZAG, "build", self.src, "-o", plain)
        self.assertEqual(exe.read_bytes(), plain.read_bytes())
        self.leaf.write_text(redundant)
        self.policy.write_text(self.model.replace("Observation = .channels", "Observation = .whole_heap"))
        msg = command(ZAG, "check", self.src, fails="pointwise proof")
        self.assertIn("observeVoid", msg)
        self.policy.write_text(self.model.replace("Observation = .channels", "Observation = .every_cell"))
        self.assertIn("kernel replay accepted 2", command(ZAG, "check", self.src))
        self.leaf.write_text(redundant.replace("p[3] = p[3];", "p[3] = p[2];"))
        command(ZAG, "check", self.src, fails="SwapResult: proof not established")
        self.leaf.write_text(self.original)
        self.assertIn("kernel replay accepted 2", command(ZAG, "check", self.src))

    def test_invalid_permutation(self):
        self.src.write_text(self.src.read_text().replace("2, 1, 0, 3", "2, 1, 2, 3"))
        command(ZAG, "check", self.src, fails="expected a permutation")


if __name__ == "__main__":
    unittest.main(verbosity=2)
