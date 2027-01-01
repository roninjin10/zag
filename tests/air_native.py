"""Replay the native EVMC records and check the obligations cannot be dropped."""
import gzip
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler.air import digest
from compiler.air_check import encoded
from compiler.air_native import check, read_policy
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
        out = self.work / "replay"
        subprocess.run([sys.executable, ROOT/"tools/guillotine_air.py", SRC.parent, out, "--target", "evmc",
                        "--policy", DATA/"Native.zag", "--replay", DATA, "--prove-arguments"],
                       check=True, timeout=300)
        d = json.loads((out/"evmc-proof.json").read_bytes())
        self.assertEqual(d["capture"], "offline")
        self.assertEqual(len(d["incoming"]["projections"]), 166)
        self.assertFalse(d["complete"])
        self.assertEqual(set(d["records"]), set(self.records))
        self.assertEqual(len(d["records"]), 61)
        self.assertEqual(d["replay"], "kernel replay accepted 70")
        calls = d["incoming"]["sites"]
        self.assertEqual(len(calls), 272)
        self.assertEqual(len({(s["callerId"], s["instruction"]) for s in calls}), 272)
        self.assertEqual(sum(bool(s["scalarGoals"]) for s in calls), 150)
        self.assertEqual(sum(bool(s["unprovedRegions"]) for s in calls), 180)
        for site in calls:
            symbol = site["callee"].rsplit(".", 1)[-1]
            self.assertEqual(site["unprovedRegions"], [] if symbol == "bitmapLen" else [0])
            self.assertEqual(bool(site["scalarGoals"]), symbol == "pushValueSlow")
            for goal in site["scalarGoals"]:
                self.assertTrue(0 <= goal < len(d["goals"]))
        for symbol in ("pushValueSlow", "readWordFromSlice"):
            names = {n for n in self.records if n.endswith("." + symbol)}
            self.assertEqual(len(names), 30)
            for kind in ("copy lengths", "copy initialized source", "copy source p0"):
                self.assertEqual(names, {s["method"] for s in d["sites"] if s["kind"] == kind and s["method"] in names})
        print("Native EVMC fixture · 61 bodies · 150 scalar requirements · 180 open region inputs ·", d["replay"])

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

    def test_build_ids_preserve_colliding_display_names(self):
        for p in self.air.iterdir():
            p.unlink()
        for index, r in enumerate(self.records.values()):
            r["schema"] = "zag.air-focus.v2"
            r["name"] += f"#{index}"
            self.save(r)
        name = self.sample["name"].rpartition("#")[0]
        self.sample["name"] = name + "#100"
        self.save(self.sample)
        contracts = read_policy(self.work, self.policy, 120)
        _, evidence = check(SRC, self.air, contracts)
        self.assertEqual(len(evidence["records"]), 62)
        self.assertEqual(2, sum(n.startswith(name + "#") for n in evidence["records"]))
        self.sample["name"] = name + "Alias#100"
        self.save(self.sample)
        with self.assertRaisesRegex(Unsupported, "duplicate native function index"):
            check(SRC, self.air, contracts)

    def test_unknown_native_entry(self):
        contracts = read_policy(self.work, self.policy, 120)
        contracts["missing.zig", "unknown"] = {}
        with self.assertRaisesRegex(Unsupported, "unmatched native"):
            check(SRC, self.air, contracts)


if __name__ == "__main__":
    SRC = Path(sys.argv.pop(1)).resolve(strict=True) / "src"
    unittest.main()
