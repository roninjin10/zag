"""Replay the native EVMC records and check the obligations cannot be dropped."""
import gzip
import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler.air import digest
from compiler.air_check import encoded
from compiler.air_native import verify, check, read_policy
from compiler.capture import Unsupported

DATA = ROOT / "examples/guillotine"


class Native(unittest.TestCase):
    def setUp(self):
        raw = gzip.decompress((DATA/"evmc-air.json.gz").read_bytes())
        self.records = json.loads(raw)
        self.assertEqual(encoded(self.records), raw)
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name).resolve()
        self.air = self.work / "air"
        self.air.mkdir()
        self.policy = (DATA/"Native.zag").read_bytes()
        self.sample = next(r for name, r in self.records.items() if name.endswith(".readWordFromSlice"))
        for r in self.records.values():
            self.save(r)

    def save(self, r):
        (self.air/(digest(r["name"].encode()) + ".json")).write_bytes(encoded(r))

    def test_production_instantiations(self):
        d = verify(SRC, self.air, self.work, self.policy, 240)
        self.assertFalse(d["complete"])
        self.assertEqual(set(d["records"]), set(self.records))
        self.assertEqual(len(d["records"]), 61)
        self.assertEqual(d["replay"], "kernel replay accepted 61")
        for symbol in ("pushValueSlow", "readWordFromSlice"):
            names = {n for n in self.records if n.endswith("." + symbol)}
            self.assertEqual(len(names), 30)
            for kind in ("copy lengths", "copy initialized source", "copy source p0"):
                self.assertEqual(names, {s["method"] for s in d["sites"] if s["kind"] == kind and s["method"] in names})
        print("Native EVMC fixture · 61 selected compiled bodies ·", d["replay"])

    def test_missing_initialization(self):
        # The initial store is the only reason the whole local buffer can be read.
        self.sample["body"].remove(6)
        self.sample["instructions"][6] = dict(index=6, tag="store", payloadVisited=False,
                                             unsupportedPayload=True, reason="outside-decoded-body-closure")
        self.save(self.sample)
        with self.assertRaisesRegex(Unsupported, "uninitialized byte array|local load without initialization"):
            check(SRC, self.air, read_policy(self.work, self.policy, 120))

    def test_descriptor_and_array_shape(self):
        contracts = read_policy(self.work, self.policy, 120)
        self.sample["instructions"][6]["rhs"]["data"].pop()
        self.save(self.sample)
        with self.assertRaisesRegex(Unsupported, "invalid AIR byte literal"):
            check(SRC, self.air, contracts)
        self.sample["instructions"][6]["rhs"]["data"].append(0)
        self.sample["instructions"][8]["operand"]["index"] = 5
        self.save(self.sample)
        with self.assertRaisesRegex(Unsupported, "ill-typed AIR ptr_slice_len_ptr"):
            check(SRC, self.air, contracts)

    def test_unknown_native_entry(self):
        contracts = read_policy(self.work, self.policy, 120)
        contracts["missing.zig", "unknown"] = {}
        with self.assertRaisesRegex(Unsupported, "unmatched native"):
            check(SRC, self.air, contracts)


if __name__ == "__main__":
    SRC = Path(sys.argv.pop(1)).resolve(strict=True) / "src"
    unittest.main()
