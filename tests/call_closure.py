"""Regression tests for the conditional, graph-independent walk rules."""
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler import call_closure as closure
from compiler.comptime import plan_section


def candidate():
    return closure.expected() + [
        ["theorem", f"Zag.checked{i}", key, ["assumption", []]]
        for i, key in enumerate(closure.CLAIMS)]


class CallClosure(unittest.TestCase):
    def test_kernel_replay(self):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            # Never read or replace the enclosing checker's proof module.
            (work / "Proof.olean").write_bytes(b"other proof")
            result = closure.verify(work, 60)
            self.assertEqual((work / "Proof.olean").read_bytes(), b"other proof")
        self.assertEqual(result["claims"], ["CallClosure", "CapabilityTransfer", "InitializedReads"])
        self.assertEqual(result["replay"], "kernel replay accepted 3")
        self.assertRegex(result["theory"], r"^[a-f0-9]{64}$")
        self.assertEqual(result, json.loads(json.dumps(result)))

    def test_missing_or_substituted_claim(self):
        plan = candidate()
        for other in (plan[:-1], plan + plan[-1:], plan[:-1] + [plan[-2]], plan[:2] + plan[2:][::-1]):
            with self.assertRaisesRegex(ValueError, "call closure"):
                closure.script(other)

    def test_both_conclusions_are_required_at_every_prefix(self):
        for i, key in enumerate(closure.CLAIMS):
            for conjunct in (0, 1):
                with self.subTest(key=key, conjunct=conjunct):
                    plan = candidate()
                    goal = plan[i][-1]
                    while goal[0] in ("all", "implies"):
                        goal = goal[1][1]
                    self.assertEqual(goal[0], "both")
                    goal[1][conjunct] = "True"
                    with self.assertRaisesRegex(ValueError, "changed call closure proposition"):
                        closure.script(plan)

    def test_terminal_body_cannot_be_excluded(self):
        plan = json.dumps(candidate())
        self.assertEqual(plan.count('"LE.le"'), 3)
        with self.assertRaisesRegex(ValueError, "changed call closure proposition"):
            closure.script(json.loads(plan.replace('"LE.le"', '"LT.lt"')))

    def test_wrong_induction_is_rejected(self):
        def reuse_caller(term):
            # The caller's capabilities alone cannot justify the callee's.
            match term:
                case ["app", ["transfer", *_]]:
                    return "prev.2"
                case list():
                    return list(map(reuse_caller, term))
                case _:
                    return term

        def omit_transfer(obj):
            plan = plan_section(obj)
            plan[-2][-1] = reuse_caller(plan[-2][-1])
            return plan

        with tempfile.TemporaryDirectory() as tmp, patch.object(closure, "plan_section", omit_transfer):
            with self.assertRaisesRegex(ValueError, "call closure lean failed"):
                closure.verify(Path(tmp), 60)


if __name__ == "__main__":
    unittest.main()
