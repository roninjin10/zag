"""Replay the native library records and check the obligations cannot be dropped."""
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
        self.sample = next(r for name, r in self.records.items() if name.rpartition("#")[0].endswith(".readWordFromSlice"))
        for r in self.records.values():
            self.save(r)

    def save(self, r):
        (self.air/(digest(r["name"].encode()) + ".json")).write_bytes(encoded(r))

    def check_frames(self, sites, expected):
        matched = []
        for site in sites:
            for r in site["regionTransfers"]:
                frame = r["frame"]
                if frame["status"] == "open":
                    self.assertIn(frame["tag"], {"call", "loop"})
                    continue
                self.assertEqual(frame["status"], "conditional")
                self.assertIn(".staticJumpiAfter#", site["caller"])
                self.assertTrue(frame["localWrites"])
                self.assertTrue(frame["scalarCalls"])
                self.assertTrue(frame["resultWrites"])
                self.assertEqual(len(frame["either"]), 2)
                self.assertEqual(len(frame["goals"]), 2)
                self.assertIn(r["argument"], site["unprovedRegions"])
                matched.append(site)
        self.assertEqual(len(matched), expected)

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
        self.assertEqual(len(d["records"]), 76)
        self.assertEqual(d["replay"], "kernel replay accepted 80")
        calls = d["incoming"]["sites"]
        self.assertEqual(len(calls), 357)
        self.check_frames(calls, 15)
        self.assertEqual(len({(s["callerId"], s["instruction"]) for s in calls}), 357)
        self.assertEqual(sum(bool(s["scalarGoals"]) for s in calls), 150)
        self.assertEqual(sum(bool(s["unprovedRegions"]) for s in calls), 180)
        self.assertEqual(sum(len(s["regionTransfers"]) for s in calls), 150)
        self.assertEqual(sum(len(s["regionAlternatives"]) for s in calls), 30)
        for site in calls:
            symbol = site["callee"].rpartition("#")[0].rsplit(".", 1)[-1]
            self.assertEqual(site["unprovedRegions"], [] if symbol in ("bitmapLen", "fusablePushSize") else [0])
            self.assertEqual(bool(site["scalarGoals"]), symbol == "pushValueSlow")
            for goal in site["scalarGoals"]:
                self.assertTrue(0 <= goal < len(d["goals"]))
        for symbol in ("pushValueSlow", "readWordFromSlice"):
            names = {n for n in self.records if n.rpartition("#")[0].endswith("." + symbol)}
            self.assertEqual(len(names), 30)
            for kind in ("copy lengths", "copy initialized source", "copy source p0"):
                self.assertEqual(names, {s["method"] for s in d["sites"] if s["kind"] == kind and s["method"] in names})
        print("Native EVMC fixture · 76 bodies · 150 scalar requirements · 180 open region inputs ·", d["replay"])

    def test_shared_caller_paths_remain_conditional(self):
        out = self.work / "shared"
        result = subprocess.run([sys.executable, ROOT/"tools/guillotine_air.py", SRC.parent, out,
                                 "--target", "shared", "--policy", DATA/"Shared.zag", "--replay", DATA,
                                 "--prove-arguments", "--require-complete"],
                                capture_output=True, text=True, timeout=300)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("whole-project proof required", result.stderr)
        d = json.loads((out/"shared-proof.json").read_bytes())
        self.assertFalse(d["complete"])
        self.assertEqual(d["capture"], "offline")
        self.assertEqual(len(d["records"]), 58)
        self.assertEqual(d["replay"], "kernel replay accepted 93")
        inc = d["incoming"]
        sites = inc["sites"]
        self.assertEqual(len(inc["projections"]), 200)
        self.assertEqual(len(sites), 755)
        self.check_frames(sites, 8)
        self.assertEqual(len({(s["callerId"], s["instruction"]) for s in sites}), len(sites))
        self.assertEqual(sum(bool(s["scalarGoals"]) for s in sites), 393)
        self.assertEqual(sum(bool(s["unprovedRegions"]) for s in sites), 429)
        self.assertEqual(sum(bool(s["opaqueArguments"]) for s in sites), 4)
        self.assertEqual(len(inc["forwarding"]), 2)
        for name, edges in inc["forwarding"].items():
            self.assertEqual(len(edges["incoming"]), 2)
            self.assertEqual(len(edges["outgoing"]), 1)
            for i in edges["incoming"]:
                self.assertEqual(sites[i]["callee"], name)
                self.assertTrue(sites[i]["scalarGoals"])
            for i in edges["outgoing"]:
                self.assertEqual(sites[i]["caller"], name)
                self.assertTrue(sites[i]["scalarGoals"])
        refs = {(s["callerId"], s["instruction"]): s["callee"] for s in sites}
        uses = [(s["callerId"], i) for s in sites for i in s["resultSources"]]
        self.assertTrue(uses)
        self.assertTrue(all(".fusablePushSize#" in refs[k] for k in uses))
        regions = [r for s in sites for r in s["regionTransfers"]]
        self.assertEqual(len(regions), 387)
        self.assertEqual(sum("0 + p2 <= n0" in r["requires"] for r in regions), 24)
        alternatives = [r for s in sites for r in s["regionAlternatives"]]
        self.assertEqual(len(alternatives), 40)
        for row in alternatives:
            self.assertEqual(row["emptyArm"], "else")
            self.assertIsInstance(row["openResult"], int)
            producer = row["returnedBy"]["identity"]
            self.assertIn(".readFrameData#", producer["name"])
            self.assertEqual(inc["sources"][producer["sourceFile"]], producer["sourceSha256"])
        for s in sites:
            if s["regionTransfers"] or s["regionAlternatives"]:
                self.assertEqual(s["unprovedRegions"], [0])
        print("Shared · 755 incoming · 393 numerical checks · 429 open slice inputs ·", d["replay"])

    def test_native_driver_on_raw_air(self):
        receipt = self.work / "body-receipt.json"
        cmd = [sys.executable, ROOT/"zag", "check-native", SRC, "--policy", DATA/"Native.zag",
               "--air", self.air, "--json"]
        result = subprocess.run([*cmd, "--record", receipt], check=True, capture_output=True, timeout=300)
        self.assertEqual(result.stdout, receipt.read_bytes())
        d = json.loads(result.stdout)
        self.assertFalse(d["complete"])
        self.assertNotIn("incoming", d)
        self.assertEqual(len(d["records"]), 76)
        self.assertEqual(d["replay"], "kernel replay accepted 65")
        refused = subprocess.run([*cmd, "--prove-arguments"], capture_output=True, timeout=300)
        self.assertNotEqual(refused.returncode, 0)
        self.assertIn("no incoming caller projections", json.loads(refused.stdout)["error"])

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
            r["name"] = r["name"].rpartition("#")[0] + f"#{index}"
            self.save(r)
        name = self.sample["name"].rpartition("#")[0]
        self.sample["name"] = name + "#100"
        self.save(self.sample)
        contracts = read_policy(self.work, self.policy, 120)
        _, evidence = check(SRC, self.air, contracts)
        self.assertEqual(len(evidence["records"]), 77)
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
