"""The Zag proof generator consumes normalized commands, independently of the reader."""
from pathlib import Path
import json
import shutil
import tempfile
import unittest

from check import ROOT, ZAG, command
from compiler.safe import make_proof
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
        self.assertEqual(set(files), {ROOT / "lib/Safety.zag", ROOT / "lib/Derive.zag",
                                      ROOT / "lib/Semantics.zag", ROOT / "lib/Source.zag", POLICY})
        self.assertEqual(files[POLICY], POLICY.read_bytes())
        self.assertEqual(len(proofs.bodies), 1)
        self.assertIn("Zag.Subject.sum", proofs.bodies[0])
        self.assertIn("induction fuel", proofs.shared)
        self.assertIn("Code.oom", proofs.auxiliary)
        self.assertIn("preserved", proofs.extra[0][0])

    def test_replay_both_properties(self):
        sample = ROOT / "examples/safe/main.zig"
        args = (sample, "--safe", "--policy", POLICY)
        backend = command(ZAG, "reflect", *args, "--backend")
        self.assertEqual(backend.count("induction fuel"), 1)
        self.assertIn("theorem Live.change", backend)
        self.assertEqual([x for x in backend.splitlines() if x.startswith("import ")], ["import Init"])
        self.assertIn("def slice ", backend)
        self.assertIn("have small := i.isLt", backend)
        self.assertIn("def run ", backend)
        self.assertIn("def Safe ", backend)
        self.assertIn("def Zag.Input.checksum : Source := (Source.allocDefer", backend)
        self.assertIn("Source.forBytes", backend)
        self.assertIn("have agrees : (Zag.Subject.checksum = (expand Zag.Input.checksum))", backend)
        plain = command(ZAG, "reflect", sample, "--safe", "--backend")
        self.assertEqual(backend.split("namespace Zag.Extra")[0].strip(), plain.strip())
        receipt = json.loads(command(ZAG, "check", *args, "--json"))["receipt"]
        self.assertEqual(receipt["goals"], [
            f"{pred} Zag.Subject.{fn}" for pred, fn in (
                ("Zag.Safe.Safe", "checksum"), ("Zag.Safe.Safe", "lookup"),
                ("Zag.Policy.checksum", "checksum"), ("Zag.Policy.lookup", "lookup"))
        ])
        self.assertIn("external/FirstFailure.zag", receipt["libraries"])
        self.assertIn("zag/Semantics.zag", receipt["libraries"])
        self.assertIn("zag/Source.zag", receipt["libraries"])
        self.assertEqual(set(receipt["resolved"]), {"checksum", "lookup"})
        self.assertEqual([x for x in receipt["trusted"] if x.endswith(".lean")], ["lib/Replay.lean"])

    def test_expansion_proof_binds_the_exact_entry(self):
        # Both scalar returns are well typed. The kernel must still require
        # that the independent operation tree specifies the same literal.
        subject = {"sum": ("atom", ("set", 0, ("val", 3)))}
        other = {"sum": ("atom", ("set", 0, ("val", 4)))}
        proofs, _ = self.derive(subject["sum"])
        script = self.root / "Expansion.lean"
        script.write_bytes(make_proof(subject, subject, proofs)[0])
        command("lean", "-j1", "-DwarningAsError=true", script)
        script.write_bytes(make_proof(subject, other, proofs)[0])
        command("lean", "-j1", "-DwarningAsError=true", script, fails="rfl")

    def test_policy_can_define_a_new_model(self):
        # An application library can use the same type and equation
        # constructors as the mandatory semantics, including in a new proof.
        policy = ROOT / "examples/safety-proofs/Audit.zag"
        sample = ROOT / "examples/safe/bytes.zig"
        backend = command(ZAG, "reflect", sample, "--safe", "--backend")
        self.assertIn("def Zag.Input.sum : Source := (Source.byteEntry", backend)
        receipt = json.loads(command(ZAG, "check", sample, "--safe", "--policy", policy, "--json"))["receipt"]
        self.assertEqual(len(receipt["goals"]), 2)
        self.assertTrue(receipt["goals"][0].startswith("Zag.Safe.Safe "))
        self.assertTrue(receipt["goals"][1].startswith("Zag.Policy."))

    def test_unproved_claim_blocks_publication(self):
        app = ROOT / "examples/safe/main.zig"
        policy, helper = self.root / "Policy.zag", self.root / "Failure.zag"
        helper.write_text(POLICY.read_text().replace("Code.oom", "Code.ok"))
        policy.write_text('const f = @import("Failure.zag"); pub const prove = f.prove; pub const theory = f.theory;\n')
        out = self.root / "checked.o"
        receipt = self.root / "receipt"
        command(ZAG, "build", app, "--safe", "--policy", policy, "-c", "-o", out,
                "--record", receipt, fails="safety proof not established")
        self.assertFalse(out.exists() or receipt.exists())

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
        self.assertIn("Zag.Subject.sum", proofs.bodies[0])

    def test_lowering_only_accepts_structured_proofs(self):
        lower = Lower("Zag.Subject.sum")
        with self.assertRaises(ValueError):
            lower.proof(["exact", ["a + b"]])
        with self.assertRaises(ValueError):
            lower.proof(["unknown", []])
        self.assertEqual(lower.term(["subject"]), "Zag.Subject.sum")


if __name__ == "__main__":
    unittest.main(verbosity=2)
