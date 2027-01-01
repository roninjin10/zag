"""Projection-level caller obligations, separate from the enclosing body's safety."""
from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest

from air_contracts import NATIVE, U64, replay
from air_graph import FILES, U8, identity, inst, lit, record, ref
from compiler.air_arguments import project
from compiler.air_graph import _CONFIG
from compiler.air_proof import Proof
from compiler.capture import Unsupported


class Incoming(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name).resolve()
        (self.work/"root.zig").write_bytes(FILES["root.zig"])
        self.callee = record("root.consume", 4, [], [])
        self.callee["signature"]["parameters"] = [U64]
        self.record = dict(
            **identity("root.dispatch"), schema="zag.air-caller.v1", configuration=deepcopy(_CONFIG),
            capturePoint="after-sema-before-legalize", body=[0, 4],
            instructions=[
                dict(index=0, tag="load", opaque=True, type=U8),
                inst(1, "sub", U8, lhs=ref(0), rhs=lit(95)),
                inst(2, "int_cast", U64, operand=ref(1)),
                inst(3, "call", U8, arguments=[ref(2)],
                     callee=dict(kind="function", identity=identity("root.consume"))),
                inst(4, "switch_br", operand=ref(0), elseBody=[],
                     cases=[dict(ranges=[[lit(96), lit(127)]], body=[1, 2, 3])]),
            ])
        self.contract = dict(either=["p0 <= 32", "p0 == 255"])

    def prove(self):
        (self.work/"8.caller").write_text(json.dumps(self.record))
        proof = Proof()
        evidence = project(proof, self.work, self.work, {("root.zig", "consume"): self.contract},
                           {"root.consume": self.callee})
        return proof, evidence

    def test_dominating_range(self):
        p, e = self.prove()
        self.assertEqual(len(e["sites"]), 1)
        self.assertEqual(e["sites"][0]["scalarGoals"], [0])
        if NATIVE:
            replay(self.work, p)
            self.record["instructions"][4]["cases"][0]["ranges"][0][1] = lit(128)
            with self.assertRaisesRegex(ValueError, "incoming scalar alternative"):
                replay(self.work, self.prove()[0])

    def test_unrelated_load_is_independent(self):
        self.record["instructions"].append(dict(index=5, tag="load", opaque=True, type=U8))
        self.record["body"].insert(1, 5)
        self.record["instructions"][1]["lhs"] = ref(5)
        p, _ = self.prove()
        if NATIVE:
            with self.assertRaisesRegex(ValueError, "incoming scalar alternative"):
                replay(self.work, p)

    def test_omitted_call(self):
        self.record["instructions"][4]["cases"][0]["body"].pop()
        with self.assertRaisesRegex(Unsupported, "incomplete caller projection walk"):
            self.prove()

    def test_build_id_selects_its_actual_callee(self):
        self.record.update(schema="zag.air-caller.v2", name="root.dispatch#8")
        target = self.record["instructions"][3]["callee"]["identity"]
        target["name"] += "#13"
        self.callee.update(name=target["name"], schema="zag.air-focus.v2")
        (self.work/"8.caller").write_bytes(json.dumps(self.record).encode())
        p = Proof()
        targets = {"root.consume#13": self.callee}
        contracts = {("root.zig", "consume"): self.contract}
        e = project(p, self.work, self.work, contracts, targets)
        self.assertEqual(e["sites"][0]["callee"], "root.consume#13")
        target["name"] = "root.consume#14"
        (self.work/"8.caller").write_bytes(json.dumps(self.record).encode())
        with self.assertRaisesRegex(Unsupported, "unselected caller target"):
            project(Proof(), self.work, self.work, contracts, targets)

    def test_defined_add_must_dominate_the_call(self):
        self.record["instructions"] = [
            dict(index=0, tag="arg", type=U64, opaque=True),
            inst(1, "add", U64, lhs=ref(0), rhs=dict(lit(1), type=U64)),
            inst(2, "call", U8, arguments=[ref(0)],
                 callee=dict(kind="function", identity=identity("root.consume"))),
        ]
        self.contract = {"requires": ["p0 < 18446744073709551615"]}
        self.record["body"] = [0, 1, 2]
        p, _ = self.prove()
        if NATIVE:
            replay(self.work, p)
            self.record["body"] = [0, 2, 1]
            with self.assertRaisesRegex(ValueError, "incoming scalar requirement"):
                replay(self.work, self.prove()[0])

    def test_absent_caller(self):
        with self.assertRaisesRegex(Unsupported, "no incoming caller"):
            project(Proof(), self.work, self.work, {}, {})

    def test_target_and_source_bindings(self):
        caller = self.record["instructions"][3]
        caller["callee"]["identity"]["sourceSha256"] = "0" * 64
        with self.assertRaisesRegex(Unsupported, "caller target mismatch"):
            self.prove()
        self.record["sourceSha256"] = "1" * 64
        with self.assertRaisesRegex(Unsupported, "caller source mismatch"):
            self.prove()

    def test_reject_unbound_pointer_extent(self):
        self.contract = dict(requires=["p0 < n0"])
        with self.assertRaisesRegex(Unsupported, "unbound contract"):
            self.prove()


if __name__ == "__main__":
    unittest.main()
