"""AIR inventory joins are conservative, including for unsupported callees."""
import gzip
import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler.air import digest
from compiler.air_scope import compare_incoming, inventory
from compiler.air_graph import load
from compiler.capture import Unsupported
from tools.guillotine_air import export_names, recipe


class Scope(unittest.TestCase):
    def setUp(self):
        self.records = json.loads(gzip.decompress((ROOT/"examples/guillotine/air-v3.json.gz").read_bytes()))
        self.records = {name: r for name, r in self.records.items()
                        if name.startswith(("verified_", "evm_step."))}
        self.hashes = {r["sourceFile"]: r["sourceSha256"] for r in self.records.values()}
        self.roots = ["evm_step.evm_step", "evm_step.evm_run"]
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)

    def read(self):
        for n, r in self.records.items():
            p = Path(self.tmp.name)/(digest(n.encode()) + ".json")
            p.write_text(json.dumps(r))
        return inventory(self.tmp.name, self.roots, self.hashes)

    def test_all_edges(self):
        data = self.read()
        self.assertFalse(data["proof"] or data["complete"])
        self.assertEqual(len(data["directClosure"]), 28)
        self.assertEqual(data["counts"]["directClosure"]["directSites"], 72)
        self.assertEqual(data["counts"]["directClosure"]["unresolvedSites"], 0)

    def test_scope_exporter_cannot_supply_proof(self):
        root = self.records[self.roots[0]]
        root["schema"] = "zag.air-inventory.v2"
        with self.assertRaisesRegex(Unsupported, "mixed AIR schemas"):
            self.read()

        with self.assertRaisesRegex(Unsupported, "wrong AIR schema"):
            load(Path(self.tmp.name), {}, self.roots)

    def test_compiler_ids_separate_identical_display_names(self):
        ids = {n: f"{n}#{i}" for i, n in enumerate(self.records)}
        for row in self.records.values():
            row["schema"] = "zag.air-inventory.v2"
            row["name"] = ids[row["name"]]
            for i in row["instructions"]:
                if "callee" in i:
                    target = i["callee"]["identity"]
                    target["name"] = ids[target["name"]]
        self.records = {r["name"]: r for r in self.records.values()}
        name = "verified_evm.evmStep"
        copy = self.records[ids[name]].copy()
        copy["name"] = name + "#10000"
        self.records[copy["name"]] = copy
        report = self.read()
        self.assertIn(ids[name], report["directClosure"])
        self.assertNotIn(copy["name"], report["directClosure"])
        self.assertFalse(report["proof"])
        self.roots.append(name)
        with self.assertRaisesRegex(Unsupported, "ambiguous export"):
            self.read()

    def test_direct_population_match_counts_multiplicity_and_positions(self):
        c = self.records[self.roots[0]]["configuration"]
        k = digest(json.dumps(c, sort_keys=True).encode())
        row = dict(source="example.zig", sourceHash="abc", sourceBound=True, configuration=k, calls=[])
        proof = dict(format="zag/air-native/1", capture="offline", target="shared",
                     configurations={"example.read#9": c}, records={"example.read#9": "body"},
                     sources={"example.zig": "abc"},
                     incoming=dict(sources={}, forwarding={}, sites=[
                         dict(caller="example.use#3", callee="example.read#9", instruction=4),
                         dict(caller="example.use#7", callee="example.read#9", instruction=4),
                     ]))
        scope = dict(format="zag/air-scope/1", schema="zag.air-inventory.v2", target="shared",
                     revision="example", configurations={k: c}, records={
                         "example.read#1": row,
                         "example.use#2": dict(row, calls=[[4, "example.read#1"]]),
                         "example.use#6": dict(row, calls=[[4, "example.read#1"]]),
                     })
        self.assertEqual(compare_incoming(scope, proof)["directSites"], 2)
        changed = proof["incoming"]["sites"].pop()
        with self.assertRaisesRegex(Unsupported, "population mismatch"):
            compare_incoming(scope, proof)
        proof["incoming"]["sites"].append(dict(changed, instruction=5))
        with self.assertRaisesRegex(Unsupported, "population mismatch"):
            compare_incoming(scope, proof)
        scope["records"]["example.read#2"] = row
        with self.assertRaisesRegex(Unsupported, "population changed"):
            compare_incoming(scope, proof)

    def test_indirect(self):
        ins = self.records["evm_step.evm_step"]["instructions"]
        call = next(i for i in ins if i["tag"] == "call")
        call["callee"] = {"kind": "instruction", "index": 1}
        data = self.read()
        self.assertEqual(data["counts"]["entries"]["unresolvedSites"], 1)
        self.assertEqual(data["counts"]["entries"]["directSites"], 1)

    def test_missing_callee(self):
        del self.records["verified_evm.evmStep"]
        data = self.read()
        self.assertEqual(data["counts"]["directClosure"]["unresolvedSites"], 2)

    def test_stale_body(self):
        self.records["verified_evm.evmStep"]["sourceSha256"] = "0" * 64
        with self.assertRaisesRegex(Unsupported, "conflicting direct target"):
            self.read()

    def test_missing_root(self):
        del self.records[self.roots[0]]
        with self.assertRaisesRegex(Unsupported, "missing source-bound export"):
            self.read()

    def test_native_recipe(self):
        log = ("info(verbose): /zig build-lib -fno-emit-bin -Mroot=src/evmc_c_api.zig "
               "--name guillotine_evmc --listen=-\n")
        self.assertNotIn("--listen=-", recipe(log, "evmc"))
        for bad in (log * 2, log.replace("-fno-emit-bin", "-femit-bin=x"),
                    log.replace("src/evmc", "src/not_evmc")):
            with self.assertRaises(Unsupported):
                recipe(bad, "evmc")


if __name__ == "__main__":
    if len(sys.argv) == 2:
        project = Path(sys.argv.pop())
        assert len(export_names(project, "shared")) == 74
        assert len(export_names(project, "evmc")) == 3
    unittest.main()
