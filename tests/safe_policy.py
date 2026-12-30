"""The Zag proof generator consumes normalized commands, independently of the reader."""
from pathlib import Path
import shutil
import tempfile
import unittest

from check import ROOT
from compiler.safe_policy import Lower, generate

POLICY = ROOT / "examples/safety-proofs/FirstFailure.zag"
SIZE = ("reg", 1)
OWNER = (2, 2)
ZERO = ("val", 0)


class SafetyLibrary(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()

    def derive(self, body, policy=None):
        return generate(shutil.which("zig"), self.root, {"sum": body}, 90, policy)

    def test_typed_application(self):
        store = ("atom", ("store", (2, 3), ZERO, SIZE))
        loan = ("loan", OWNER, 3, True, ZERO, SIZE, store)
        program = ("localBuf", OWNER, SIZE, ("seq", loan, ("atom", ("grow", OWNER, SIZE))))
        proofs, files = self.derive(program, POLICY)
        self.assertEqual(set(files), {ROOT / "lib/Safety.zag", ROOT / "lib/Derive.zag", POLICY})
        self.assertEqual(files[POLICY], POLICY.read_bytes())
        self.assertEqual(len(proofs), 1)
        self.assertIn("Zag.Subject.sum", proofs[0])
        self.assertIn("induction fuel", proofs[0])
        self.assertIn("Code.oom", proofs[0])

    def test_additional_policy_has_a_domain(self):
        with self.assertRaisesRegex(ValueError, "must allocate first"):
            self.derive(("skip",), POLICY)

    def test_reborrow_suspends_parent(self):
        body = ("loan", OWNER, 3, True, ZERO, SIZE, ("atom", ("load", 4, OWNER, ZERO)))
        with self.assertRaisesRegex(ValueError, "suspended or moved"):
            self.derive(("localBuf", OWNER, SIZE, body))

    def test_read_only_loan(self):
        body = ("loan", OWNER, 3, False, ZERO, SIZE, ("atom", ("store", (2, 3), ZERO, SIZE)))
        with self.assertRaisesRegex(ValueError, "insufficient authority"):
            self.derive(("localBuf", OWNER, SIZE, body))

    def test_transfer(self):
        body = ("move", OWNER, 4, ("atom", ("grow", (2, 4), SIZE)))
        proofs, _ = self.derive(("localBuf", OWNER, SIZE, body))
        self.assertIn("Zag.Subject.sum", proofs[0])

    def test_lowering_only_accepts_structured_proofs(self):
        lower = Lower("Zag.Subject.sum")
        with self.assertRaises(ValueError):
            lower.proof(["exact", ["a + b"]])
        with self.assertRaises(ValueError):
            lower.proof(["unknown", []])
        self.assertEqual(lower.term(["subject"]), "Zag.Subject.sum")


if __name__ == "__main__":
    unittest.main(verbosity=2)
