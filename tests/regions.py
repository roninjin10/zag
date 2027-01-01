"""Cross-profile admission, replay and scope checks for the pinned checkout."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler import regions as r


class Regions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = r.snapshot(project)
        cls.profiles, cls.vcs, cls.sites = r.capture(cls.files)

    def test_scope(self):
        coverage = r.inventory(self.files, self.profiles, self.sites)
        self.assertEqual(set(coverage), set(self.files))
        methods = [(f, d) for f, ds in coverage.items() for d in ds]
        ids = set(range(len(self.vcs)))
        self.assertEqual(ids, {i for _, d in methods for i in d['goals']})
        self.assertEqual(ids, {i for site in self.sites for i in site['goals']})
        self.assertTrue(any(d["mode"] == "uncovered" for _, d in methods))
        for site in self.sites:
            self.assertGreater(site["line"], 0)
            self.assertLessEqual(site["line"], self.files[site["file"]].count(b"\n") + 1)
        copies = [d for f, d in methods if f == r.HANDLER and d["name"] == "mstore"]
        self.assertEqual(1, sum(bool(d["goals"]) for d in copies))

    def test_comptime_handler_identity(self):
        entries = r.inventory(self.files, self.profiles, self.sites)[r.STACKOPS]
        funcs = [row for row in entries if row["name"].endswith(".pushHandler")]
        self.assertEqual(len(funcs), 2)
        self.assertNotEqual(funcs[0]["line"], funcs[1]["line"])
        self.assertNotEqual(funcs[0]["goals"], funcs[1]["goals"])
        profile = self.profiles["stackops"]
        lines = dict(profile["declaration_lines"])
        lines[funcs[1]["name"]] = funcs[0]["line"]
        wrong = dict(self.profiles, stackops=dict(profile, declaration_lines=lines))
        with self.assertRaisesRegex(ValueError, "ambiguous region declaration"):
            r.inventory(self.files, wrong, self.sites)

    def test_required_statements(self):
        a = r.Obligation.make(["n < cap"], "n + 1 <= cap")
        self.assertEqual(a, r.Obligation.make(["i < length"], "i + 1 <= length"))
        self.assertNotEqual(a, r.Obligation.make(["i <= length"], "i + 1 <= length"))
        self.assertNotEqual(a, r.Obligation.make(["i < length"], "i + 1 < length"))
        claims = [[key, []] for key in r.TRACE]
        with self.assertRaisesRegex(ValueError, "region policy changed"):
            r.script([a], (([], claims), [(r.expected(self.vcs[0]), [])]))
        with self.assertRaisesRegex(ValueError, "trace"):
            r.script([a], (([], claims[:-1]), []))
        with self.assertRaisesRegex(ValueError, "missing arithmetic"):
            r.script([a], (([], claims), []))

    def test_same_name_cannot_weaken_the_trace(self):
        model = r.required_trace_model()
        r.validate_trace(model)
        for i in range(1, len(model)):
            with self.subTest(key=model[i][1]):
                candidate = r.required_trace_model()
                candidate[i][-1] = "True"
                with self.assertRaisesRegex(ValueError, "trace policy"):
                    r.validate_trace(candidate)

    def test_explain_keeps_all_required_goals(self):
        spec = "src/core/verified_evm_mem.zig:153"
        detail = r.location(self.files, spec)
        reports, vcs, sites = r.capture(self.files, explain=detail)
        self.assertEqual((reports, vcs, sites), (self.profiles, self.vcs, self.sites))
        self.assertIn("src_off + i", detail["source"])
        self.assertEqual({p["method"] for p in detail["paths"]}, {"memmoveBytes"})
        self.assertTrue({"read mem", "initialized read mem", "write mem"} <=
                        {p["kind"] for p in detail["paths"]})
        for item in detail["paths"]:
            self.assertEqual(vcs[item["goal"]], r.Obligation.make(item["assumptions"], item["conclusion"]))
        for bad in ("a", "src/other.zig:1", spec + "123", spec[:-3] + "0"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                r.location(self.files, bad)

    def test_cli_scope(self):
        def cli(*args):
            p = subprocess.run([ROOT / "zag", "check-regions", project, "--json", "--plan", *args],
                               capture_output=True, check=False, text=True)
            return p.returncode, json.loads(p.stdout)
        status, plan = cli()
        self.assertEqual((0, "plan"), (status, plan["status"]))
        report = plan["report"]
        self.assertNotIn("replay", report)
        self.assertFalse(report["whole_project"])
        self.assertIn("src/evm_c_api.zig", report["other_src_zig_files"])
        self.assertEqual(report["zig_inputs"], {k: r.digest(v) for k, v in self.files.items()})
        status, explained = cli("--explain", "src/core/verified_evm_mem.zig:153")
        self.assertEqual(0, status)
        self.assertEqual(report, explained["report"])
        self.assertTrue(explained["explanation"]["paths"])
        self.assertNotEqual(0, cli("--explain", "src/core/verified_evm_mem.zig:1")[0])
        status, fail = cli("--require-complete")
        self.assertNotEqual(status, 0)
        self.assertIn("whole-project proof unavailable", fail["error"])
        with tempfile.TemporaryDirectory() as d:
            receipt = Path(d) / "receipt.json"
            self.assertNotEqual(0, cli("--record", receipt)[0])
            self.assertFalse(receipt.exists())

    @unittest.skipUnless(os.environ.get("ZAG_NATIVE_TESTS") == "1", "requires production Zig and Lean")
    def test_kernel(self):
        # Fast smoke replay isolates the trace proofs from the full batch.
        libs = {n: (ROOT / "lib" / n).read_bytes() for n in ("Derive.zag", "Regions.zag", "RegionTrace.zag", "Replay.lean")}

        def check(goal):
            with tempfile.TemporaryDirectory() as d:
                return r.verify(Path(d), {}, [r.Obligation.make([], goal)], shutil.which, libs, 90,
                                (ROOT / ".zigversion").read_text().strip(),
                                (ROOT / "lean-toolchain").read_text().strip(),
                                [dict(file="sample", line=1, method="sample", kind="test", goals=[0])])

        self.assertEqual(check("0 < 1")[1], "kernel replay accepted 5")
        with self.assertRaisesRegex(ValueError, "region proof not established: sample:1"):
            check("n < n")


if __name__ == "__main__":
    project = Path(sys.argv.pop(1))
    unittest.main(verbosity=2)
