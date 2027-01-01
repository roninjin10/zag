"""Proof rules for slice-based transfers. CI also replays intentionally false goals."""
from pathlib import Path
import tempfile
import unittest

from air_contracts import NATIVE, U64, pointer, replay
from air_graph import FILES, U8, inst, lit, record, ref
from compiler.air import digest
from compiler.air_check import encoded
from compiler.air_graph import load
from compiler.air_proof import Proof
from compiler.capture import Unsupported


def view(const):
    return dict(pointer("slice", const), layout=dict(kind="abi", bytes=16, alignment=8))


class BufferTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        self.r = record("root.copy", 1, list(range(7)), [
            inst(0, "arg", view(False), zirParameterIndex=0),
            inst(1, "arg", view(True), zirParameterIndex=1),
            inst(2, "slice_len", U64, operand=ref(0)),
            inst(3, "slice_len", U64, operand=ref(1)),
            inst(4, "slice_ptr", pointer("many", True), operand=ref(1)),
            inst(5, "memcpy", dict(kind="void"), lhs=ref(0), rhs=ref(4),
                 copyLengths=dict(destination=ref(2), source=ref(3))),
            inst(6, "ret", operand=lit(1)),
        ])
        self.r["signature"]["parameters"] = [view(False), view(True)]
        self.r["sourceValidity"]["copyLengthsAnchored"] = True
        self.spec = {"requires": ["n0 == n1"], "initial": {"0": "0"}, "initialized": {"0": "n0"}}

    def check(self):
        name = self.r["name"]
        (self.work/(digest(name.encode()) + ".json")).write_bytes(encoded(self.r))
        p = Proof(check_arithmetic=True)
        p.graph(load(self.work, FILES, [name]), {name: self.spec})
        return p

    def test_unsigned_arithmetic_requires_a_range_proof(self):
        self.r = record("root.square", 2, [0, 1, 2], [
            inst(0, "arg", U8, zirParameterIndex=0),
            inst(1, "mul", U8, lhs=ref(0), rhs=ref(0)),
            inst(2, "ret", operand=ref(1)),
        ])
        self.spec = {"requires": ["p0 < 16"]}
        result = self.check()
        self.assertEqual({s["kind"] for s in result.sites},
                         {"multiplication left", "multiplication right"})
        if NATIVE:
            replay(self.work, result)
            self.spec = {}
            with self.assertRaisesRegex(ValueError, "multiplication"):
                replay(self.work, self.check())

    def test_unsigned_square_comparison_needs_input_order(self):
        self.r = record("root.difference", 3, list(range(6)), [
            inst(0, "arg", U8, zirParameterIndex=0),
            inst(1, "arg", U8, zirParameterIndex=1),
            inst(2, "mul", U8, lhs=ref(0), rhs=ref(0)),
            inst(3, "mul", U8, lhs=ref(1), rhs=ref(1)),
            inst(4, "sub", U8, lhs=ref(3), rhs=ref(2)),
            inst(5, "ret", operand=ref(4)),
        ])
        self.r["signature"]["parameters"] = [U8, U8]
        self.spec = {"requires": ["p0 < 16", "p1 < 16", "p0 <= p1"]}
        p = self.check()
        self.assertEqual(2, sum(s["kind"] == "subtraction" for s in p.sites))
        if NATIVE:
            replay(self.work, p)
            self.spec["requires"].pop()
            with self.assertRaisesRegex(ValueError, "subtraction"):
                replay(self.work, self.check())

    def test_copy_establishes_initialized_prefix(self):
        p = self.check()
        kinds = {x["kind"] for x in p.sites}
        self.assertTrue({"copy lengths", "copy initialized source", "initialized return p0"} <= kinds)
        if NATIVE:
            replay(self.work, p)
            self.spec["initial"]["1"] = "n1 - 1"
            with self.assertRaisesRegex(ValueError, "copy initialized source"):
                replay(self.work, self.check())

    def test_copy_lengths_must_belong_to_operands(self):
        self.r["instructions"][5]["copyLengths"]["source"] = ref(2)
        with self.assertRaisesRegex(Unsupported, "does not belong"):
            self.check()
        self.r["sourceValidity"]["copyLengthsAnchored"] = False
        with self.assertRaisesRegex(Unsupported, "unanchored copy"):
            self.check()

    @unittest.skipUnless(NATIVE, "requires pinned Zig and Lean")
    def test_mismatched_extents(self):
        self.spec = {}
        with self.assertRaisesRegex(ValueError, "copy lengths"):
            replay(self.work, self.check())

    def test_move_and_copy_have_distinct_separation_obligations(self):
        self.r["instructions"][3] = inst(3, "slice_len", U64, operand=ref(0))
        self.r["instructions"][4] = inst(4, "slice_ptr", pointer("many"), operand=ref(0))
        self.spec = {}
        copy = self.check()
        self.assertTrue(any(x["kind"] == "copy disjoint" for x in copy.sites))
        self.r["instructions"][5]["tag"] = "memmove"
        move = self.check()
        self.assertFalse(any(x["kind"] == "copy disjoint" for x in move.sites))
        if NATIVE:
            with self.assertRaisesRegex(ValueError, "copy disjoint"):
                replay(self.work, copy)
            replay(self.work, move)


if __name__ == "__main__":
    unittest.main()
