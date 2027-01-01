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
from compiler import region_report, regions as r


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

    def test_stack_caller_coverage(self):
        from collections import Counter
        for name, path in (("handlers", r.HANDLER), ("fusion", r.FUSION), ("stackops", r.STACKOPS)):
            tokens = r.tokenize(self.files[path])
            calls = Counter((line, method) for (method, line), (punct, _) in zip(tokens, tokens[1:])
                            if method.endswith("_unsafe") and punct == "(")
            edges = self.profiles[name]["caller_contracts"]
            bound = Counter((e["line"], e["callee"].split(".")[-1])
                            for e in edges if e["callee"].endswith("_unsafe"))
            self.assertEqual(calls, bound, name)
            for edge in edges:
                callee = edge["callee"]
                if callee.startswith("StackView."):
                    self.assertIn(callee, self.profiles["view"]["methods"])
                elif callee.startswith("Stack."):
                    self.assertIn(callee.split(".")[-1], self.profiles["stack"]["methods"])

    def test_local_calls_have_real_return_evidence(self):
        frame = self.profiles["frame"]
        for name in ("local_arrays", "local_steps", "local_frame"):
            for edge in self.profiles[name]["caller_contracts"]:
                self.assertTrue(edge["goals"])
                if edge["callee"] in r.frame_regions.STEP_SPACE:
                    for kind in ("step pc advance", "step stack footprint"):
                        facts = {n for path in frame["return_paths"][edge["callee"]]
                                 for n in path["evidence"][kind]}
                        self.assertTrue(facts)
                        self.assertEqual(set(edge["return_evidence"][kind]), facts)
        self.assertEqual(sum(len(self.profiles[p]["caller_contracts"]) for p in
                             ("frame", "local_frame", "local_steps", "local_arrays")), 91)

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

    def test_block_prefix_statement(self):
        model = r.required_trace_model()
        self.assertEqual([d[1] for d in model[-4:]], ["volume", "demand", "growth", "StackPrefixes"])
        self.assertEqual(r.TRACE[-1], "StackPrefixes")
        # A block requiring two items and then returning both has zero
        # net effect. Its demand must include the transient pop.
        demand, peak = model[-3:-1]
        demand[-1] = peak[-1]
        with self.assertRaisesRegex(ValueError, "trace policy"):
            r.validate_trace(model)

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

    def test_receipt_preflight(self):
        current = dict(format="zag.regions.2", zig_inputs={"a.zig":"a"}, libraries={"b.zag":"b"},
                       checker={"c.py":"c"}, whole_project=False, obligations=[("gt", 1, 0)])
        receipt = json.loads(json.dumps(dict(current, zig="Z", lean="L", replay="kernel replay accepted 1")))
        r.receipt_preflight(receipt, current, "Z", "L")
        for key, changed, label in (("zig_inputs", {}, "a.zig"), ("libraries", {"b.zag":"x"}, "b.zag"),
                                    ("checker", {"c.py":"x"}, "c.py"), ("zig", "x", "pins"),
                                    ("whole_project", 0, "whole_project"), ("obligations", [], "obligations")):
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, label):
                r.receipt_preflight(dict(receipt, **{key: changed}), current, "Z", "L")

    def test_report_excerpts(self):
        src = b"omit this line\nconst line = \"</script><example>\";"
        key = ("test.zig", "foo", 2, "index")
        goal = r.Obligation.make(["n <= 18446744073709551615"], "n < 18446744073709551616")
        report = dict(sites=[dict(file=key[0], method=key[1], line=key[2], kind=key[3], goals=[0])],
                      profiles={}, obligations=[vars(goal)])
        page = region_report.render(report, {"test.zig":src}, {key:[(0, "test", (), "x")]})
        self.assertNotIn(b"omit this line", page)
        self.assertNotIn(b"</script><example>", page)
        self.assertIn(b'"18446744073709551615"', page)
        self.assertIn(b'"18446744073709551616"', page)

    def test_offline_plan(self):
        with tempfile.TemporaryDirectory() as tmp:
            output = Path(tmp) / "plan.html"
            cmd = [ROOT / "zag", "check-regions", project, "--plan", "--html", output, "--json",
                   "--explain", "src/core/verified_evm_mem.zig:153"]
            payload = json.loads(subprocess.check_output(cmd))
            original = output.read_text()
            report = json.loads(original.split('id="report">')[1].split("</script>")[0])
            self.assertNotIn("replay", report)
            self.assertEqual(report["focus"], ["src/core/verified_evm_mem.zig", 153])
            self.assertEqual(len(report["sites"]), len(report["paths"]))
            self.assertEqual(payload["report"]["sites"], self.sites)
            self.assertEqual(payload["report"]["obligations"], json.loads(json.dumps([vars(v) for v in self.vcs])))
            for site, paths in zip(report["sites"], report["paths"]):
                self.assertEqual(set(site[4]), {p[0] for p in paths})
            self.assertIn("dst_off + i", report["source"]["src/core/verified_evm_mem.zig:153"])
            self.assertIn("already exists", subprocess.run(cmd, capture_output=True, text=True).stdout)
            self.assertEqual(output.read_text(), original)
            for args in (["--html", output, "--record", output], ["--timeout", "inf"], ["--timeout", "nan"]):
                err = subprocess.run(cmd[:3] + args, capture_output=True, text=True)
                self.assertNotEqual(err.returncode, 0)
                self.assertTrue("separate paths" in err.stderr or "finite and positive" in err.stderr)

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
        self.assertIn("src/evm_c_api.zig", report["zig_inputs"])
        self.assertIn("src/evmc_c_api.zig", report["zig_inputs"])
        self.assertIn("src/evmc_types.zig", report["other_src_zig_files"])
        self.assertTrue({"evmc", "cache", "borrow_entry"} <= report["profiles"].keys())
        self.assertTrue(report["scope"]["blockers"])
        self.assertIn("foreign", report["scope"]["open_premises"])
        self.assertTrue(report["profiles"]["frame"]["caller_contracts"])
        self.assertEqual(report["zig_inputs"], {k: r.digest(v) for k, v in self.files.items()})
        status, explained = cli("--explain", "src/core/verified_evm_mem.zig:153")
        self.assertEqual(0, status)
        self.assertEqual(report, explained["report"])
        self.assertTrue(explained["explanation"]["paths"])
        self.assertNotEqual(0, cli("--explain", "src/core/verified_evm_mem.zig:1")[0])
        status, fail = cli("--require-complete")
        self.assertNotEqual(status, 0)
        self.assertIn("whole-project proof unavailable", fail["error"])
        self.assertIn("external callers", fail["error"])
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

        self.assertEqual(check("0 < 1")[1], f"kernel replay accepted {1 + len(r.TRACE)}")
        with self.assertRaisesRegex(ValueError, "region proof not established: sample:1"):
            check("n < n")


if __name__ == "__main__":
    project = Path(sys.argv.pop(1))
    unittest.main(verbosity=2)
