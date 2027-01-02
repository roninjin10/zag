"""Regression and rejection checks for the pinned external ABI manifest."""
from collections import Counter
from copy import deepcopy
from pathlib import Path
import json
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler import (access_capture, access_issuer, access_parent, access_project,
                      air_access, air_host as host, call_closure)
from compiler.air import digest
from compiler.air_check import encoded
from compiler.capture import Unsupported

POLICY = ROOT / "examples/guillotine/Host.zag"


class Host(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = host._sources(PROJECT)
        cls.policy = POLICY.read_bytes()
        cls.data = host.verify(PROJECT, cls.policy, 90)

    def setUp(self):
        self.units = {key: deepcopy(self.data[key]) for key in ("revision", "requires", "entries")}
        self.entries = self.units["entries"]
        self.by_name = {e["name"]: e for e in self.entries}

    def test_only_explicit_host_assumptions(self):
        self.assertEqual(self.data["status"], "explicit assumptions only")
        self.assertIs(self.data["proof"], False)
        self.assertIs(self.data["complete"], False)
        self.assertEqual(self.data["policy"], digest(self.policy))
        self.assertEqual(self.data["manifest"], digest(encoded(self.units)))
        self.assertEqual(self.data["revision"], "2cf86f4ffcdb82a450870753c1ccde5cf079e673")
        self.assertEqual(self.data["zig"], "0.17.1")
        self.assertEqual(len(self.files), 9)
        self.assertEqual(self.data["sources"], {k: digest(v) for k, v in self.files.items()})
        self.assertEqual(len(self.by_name), 77)
        self.assertEqual(Counter(e["file"] for e in self.entries), {
            "src/evm_c_api.zig": 67, "src/evm_c_api_chains.zig": 7, "src/evmc_c_api.zig": 3,
        })
        modes = Counter(mode for e in self.entries if e["pointers"] for mode, _ in e["pointers"].values())
        self.assertEqual(modes, dict(read=74, write=17, borrow=42, callback=23, release=31))

    def test_unchanged_by_value_chain_specs(self):
        _, b, _, bound = air_access.read_graph(PROJECT, ROOT / "tests/shared-arguments/air")
        self.assertEqual(set(b), bound)
        self.assertEqual(len(bound), 24)
        d = air_access.report(b, bound, {})
        self.assertEqual(d["conditionalBodies"], [245746])
        rows = d["structArguments"]
        self.assertEqual(len(rows), 177)
        self.assertEqual(d["missingStructArguments"], [])
        accepted = [w for w in rows if "claim" in w]
        self.assertEqual(len(accepted), 23)
        self.assertEqual({w["caller"] for w in accepted}, bound - {245746})
        groups = call_closure.bindings(d, b)
        for w in accepted:
            k, at = w["caller"], w["at"]
            self.assertEqual((at, w["position"], w["target"], w["formal"], w["status"]),
                             (8 if k == 247048 else 10, 0, 245746, 236656, "prefix"))
            fields = w["evidence"]["fields"]
            self.assertEqual(len(fields), 32)
            self.assertEqual([i for i, _, view in fields if view], [0, 2, 5, 20, 21, 22])
            self.assertEqual(d["records"][k]["prefix"]["calls"], [[at, 245746]])
            self.assertEqual(groups[w["claim"]][0], "structArgument")
        self.assertEqual(d["records"][255967]["open"], (60, "unproved by-value argument 1"))
        with tempfile.TemporaryDirectory() as folder:
            replay = call_closure.verify(Path(folder), 120, groups)
        self.assertEqual(replay["replay"], "kernel replay accepted 27")

    def test_unchanged_typed_context_routes(self):
        _, b, _, bound = air_access.read_graph(PROJECT, ROOT / "tests/shared-context/air")
        self.assertEqual(set(b), bound)
        d = air_access.report(b, bound, {})
        targets = {434950: 5, 490798: 5, 1302214: 4, 1839611: 6, 2190243: 5}
        self.assertEqual(d["conditionalBodies"], sorted(targets))
        self.assertEqual(set(d["contextRequirements"]), bound)
        self.assertEqual(Counter(x["target"] for x in d["contextCalls"]), targets)
        groups = call_closure.bindings(d, b)
        for site in d["contextCalls"]:
            k, pc, dst = site["caller"], site["at"], site["target"]
            self.assertEqual(site["status"], "prefix")
            self.assertEqual(d["contextRequirements"][k]["via"], dst)
            self.assertEqual(d["contextRequirements"][dst]["returnAt"], 2)
            self.assertTrue(site["evidence"]["forwarded"])
            self.assertEqual(d["records"][k]["prefix"]["transfers"], [[pc, 0, 0, "read"]])
            ty = b[dst].result_type
            self.assertEqual(site["returned"], dict(root=0, type=ty, path=("context",)))
            self.assertEqual(groups[site["claim"]], ("typedContext", (ty[0], 753), (ty[0], 753)))
        self.assertEqual(d["records"][434931]["open"], (15, "indirect or foreign call"))
        with tempfile.TemporaryDirectory() as folder:
            replay = call_closure.verify(Path(folder), 120, groups)
        self.assertEqual(replay["replay"], "kernel replay accepted 53")
        for edit in (lambda x: x["contextCalls"][0]["returned"].update(root=1),
                     lambda x: x["contextRequirements"][434931].update(via=490798),
                     lambda x: x["records"][434931]["prefix"]["instantiations"][3].update(root=1),
                     lambda x: x["records"][434950]["result"].update(path=())):
            copy = deepcopy(d)
            edit(copy)
            with self.assertRaises(Unsupported):
                call_closure.bindings(copy, b)

    def test_evmc_returns_and_selection(self):
        _, b, _, bound = air_access.read_graph(PROJECT, ROOT / "tests/evmc-pool/air")
        self.assertEqual(set(b) - bound, {135, 8860, 238115, 238122, 238140})
        d = air_access.report(b, bound, {})
        self.assertEqual(d["conditionalBodies"], [8860, 38372])
        self.assertEqual(set(d["contextRequirements"]), {6547, 514645, 514647})
        self.assertEqual(d["contextRequirements"][6547]["position"], 7)
        self.assertEqual(d["contextRequirements"][6547]["at"], 11)
        self.assertEqual(d["contextRequirements"][514645]["object"], (4580, "one", 3781, False, False, True))
        self.assertEqual(d["contextCalls"], [])
        self.assertEqual([(m["caller"], m["at"], m["position"], m["callee"], m["field"], m["target"],
                           m["parameter"], m["dispatch"]) for m in d["methodArguments"]],
                         [(6547, 141, 2, 238365, i, target, "exact", "open")
                          for i, target in enumerate((514645, 514647))])
        self.assertEqual(list(d["projectionWrappers"]), [514645])
        self.assertEqual(d["projectionWrappers"][514645]["call"], 7)
        self.assertEqual(d["projectionOthers"], [])
        self.assertEqual(list(d["projectionResults"]), [454067])
        result = d["projectionResults"][454067]
        self.assertEqual(result["errors"], [(23, 24), (32, 33), (44, 45)])
        slot = result["selection"]
        self.assertEqual([slot[k] for k in ("index", "array", "address", "chosen", "slot", "advance", "flag",
                                           "cleared", "comparedTo")], [63, 64, 65, 66, 69, 74, 77, 83, 16777216])
        self.assertEqual(slot["slot"], result["storage"])
        self.assertEqual(list(d["receiverUpdates"]), [38305])
        update = d["receiverUpdates"][38305]
        self.assertEqual((update["store"], update["publish"], update["guard"]), (166, 172, 178))
        self.assertEqual([(v["at"], v["value"]) for v in update["writes"]], [(175, False), (178, True)])
        self.assertEqual(update["projection"], result["layout"])
        self.assertEqual(update["location"][3:6], (4120, 4192, 40))
        groups = call_closure.bindings(d, b)
        self.assertEqual(groups["NestedResult454067Advance"], ("selectSlot", 1, 2**64-1))
        with tempfile.TemporaryDirectory() as folder:
            replay = call_closure.verify(Path(folder), 120, groups)
        self.assertEqual(replay["replay"], "kernel replay accepted 27")
        for pc, pos, bad in [(65, 1, 63), (65, 2, 64), (66, 1, 64), (73, 2, -6), (74, 2, 72), (83, 2, -5)]:
            r = access_issuer.capture(b[454067])
            r["instructions"][pc][pos] = bad
            with self.subTest(pc=pc, pos=pos), self.assertRaises(access_issuer.Different):
                access_issuer.select(r, result, {(77, 1): True})
        for flags in ({}, {(77, 1): False}):
            with self.assertRaises(access_issuer.Different):
                access_issuer.select(access_issuer.capture(b[454067]), result, flags)
        slot["advance"] = 0
        with self.assertRaisesRegex(Unsupported, "changed enclosing producer inventory"):
            call_closure.bindings(d, b)

    def test_capacity_helper_contracts(self):
        _, b, _, bound = air_access.read_graph(PROJECT, ROOT / "tests/evmc-pool/air")
        d = air_access.report(b, bound, {})
        self.assertEqual(list(d["capacityPaths"]), [454067])
        path = d["capacityPaths"][454067]
        self.assertEqual(path["requires"], dict(ensure=(16, 238155), create=(30, 238120),
                                               initialize=(36, 38355), destroy=(43, 238208)))
        self.assertEqual(path["errors"], [24, 33, 45])
        self.assertEqual((path["used"], path["length"], path["full"], path["reused"],
                          path["grown"], path["join"]), (7, 12, 15, 56, 55, 58))
        self.assertEqual((path["consumedBy"], path["publishedBy"], path["allocation"]), (34, 34, 34))
        push, reserve = path["append"], path["reserve"]
        cell = push["cell"]
        self.assertEqual((push["target"], cell["target"], cell["guard"]["target"]), (238122, 238140, 135))
        self.assertEqual((cell["increment"], cell["store"], cell["index"], cell["address"]), (19, 20, 27, 29))
        self.assertIs(cell["initialized"], False)
        self.assertEqual((reserve["target"], reserve["sum"]["target"], reserve["sum"]["failure"]),
                         (238115, 8860, 16))
        groups = call_closure.bindings(d, b)
        self.assertEqual(groups["Growth454067Cleanup"], ("growthCleanup", (34, 34), 34))
        for part, rule in (("", "growthJoin"), ("Append", "appendOne"), ("Read", "growthRead"),
                           ("Request", "capacityRequest")):
            self.assertEqual(groups["Growth454067"+part], (rule, 1, 2**64-1))
        for change in (lambda x: x["requires"].clear(), lambda x: x["append"]["cell"].update(initialized=True),
                       lambda x: x["errors"].pop(), lambda x: x["reserve"]["sum"].update(total=17)):
            changed = deepcopy(d)
            change(changed["capacityPaths"][454067])
            with self.assertRaisesRegex(Unsupported, "changed growth path"):
                call_closure.bindings(changed, b)
        for rule in (("growthCleanup", (35, 34), 34), ("growthCleanup", (34, 35), 34),
                     ("growthJoin", 0, 2**64-1), ("appendOne", 2, 2**64-1),
                     ("growthRead", 0, 2**64-1), ("growthRead", 2, 2**64-1)):
            with self.subTest(rule=rule), tempfile.TemporaryDirectory() as folder:
                with self.assertRaisesRegex(ValueError, "call closure lean failed"):
                    call_closure.verify(Path(folder), 120, {"BadGrowth": rule})

    def test_require_each_growth_step(self):
        src = ROOT / "tests/evmc-pool/air"
        raw = {int(r["name"].split("#")[-1]): (line, r) for line, r in access_capture.directory_records(src)}
        # Recompute from changed AIR, without the complete fixture's summaries.
        cases = [(135, 5, 1, 0), (8860, 4, 0, "sub_with_overflow"), (8860, 15, 0, "cmp_eq"),
                 (8860, 20, 1, 0), (238115, 11, 2, [10, 10]), (238115, 16, 2, [6, 1, 2]),
                 (238122, 7, 1, 2), (238122, 7, 2, 0), (238140, 13, 0, "cmp_lte"),
                 (238140, 19, 2, -6), (238140, 27, 2, -4), (238140, 29, 2, 26),
                 (454067, 15, 0, "cmp_neq"), (454067, 21, 2, [17, 20, -6]),
                 (454067, 43, 2, [40, 0]), (454067, 47, 2, 34), (454067, 54, 2, [17, 34])]
        for k in (135, 8860, 238115, 238122, 238140):
            cases.extend([(k, "missing", None, None), (k, "opaque", None, None)])
        for key, pc, position, value in cases:
            with self.subTest(key=key, pc=pc), tempfile.TemporaryDirectory() as directory:
                folder = Path(directory)
                for k, (line, r) in raw.items():
                    if key == k:
                        if pc == "missing":
                            continue
                        r = deepcopy(r)
                        if pc == "opaque":
                            r["instructions"].append(["opaque_call"])
                        else:
                            r["instructions"][pc][position] = value
                        line = encoded(r)
                    (folder/(digest(r["name"].encode())+".json")).write_bytes(line)
                _, b, _, bound = air_access.read_graph(PROJECT, folder)
                d = air_access.report(b, bound, {})
                self.assertNotIn("capacityPaths", d)
                self.assertIn("open", d["records"][454067])

    def test_evmc_route_at_both_levels(self):
        # Unmodified get_u256_evm, Reservation.commit and Reservation.of
        # from the same production capture. No export policy grants here.
        _, b, _, bound = air_access.read_graph(PROJECT, ROOT / "tests/evmc-guard/air")
        self.assertEqual(bound, {134767, 38302, 38372})
        d = air_access.report(b, bound, {})
        self.assertEqual(d["conditionalBodies"], [38372])
        self.assertEqual(list(d["forwardedParents"]), [38302])
        self.assertEqual(d["forwardedParents"][38302]["at"], 15)
        self.assertEqual(d["forwardedParents"][38302]["target"], 38372)
        self.assertEqual(d["otherParentRoutes"], [])
        self.assertEqual([(s["caller"], s["at"], s["target"], s["inverse"], s["argument"])
                          for s in d["guardedParents"]],
                         [(134767, 143, 38302, 38372, 142), (134767, 194, 38372, 38372, 193)])
        self.assertTrue(all(s["obligation"] == "open receiver invariant" for s in d["guardedParents"]))
        read = d["guardedParents"][1]["read"]
        self.assertEqual(read["load"], 200)
        self.assertEqual(read["layout"], (6503, 15, 2, 32, 40, 8, 8, 8))
        groups = call_closure.bindings(d, b)
        label = "Guard2625Field3Link5Parent6503Field0"
        self.assertEqual(groups[label+"Apart"], ("fieldPair", (16, 24, 29, 30), 32))
        self.assertEqual(groups[label+"Read2Apart"], ("fieldPair", (0, 24, 32, 40), 40))
        with tempfile.TemporaryDirectory() as folder:
            result = call_closure.verify(Path(folder), 120, groups)
        self.assertEqual(result["replay"], "kernel replay accepted 9")

    def test_evmc_parent_contracts_and_optional_guard(self):
        # Same seven bodies recaptured with layout facts. Older projections
        # in evmc-methods must keep the inverse opaque.
        base = ROOT / "tests/evmc-parent"
        header = json.loads((base/"header.json").read_bytes())
        _, b, _, bound = air_access.read_graph(PROJECT, base/"air")
        entries = air_access.bind(PROJECT, header, b, bound, self.data, "evmc")
        d = air_access.report(b, bound, entries)
        self.assertEqual(d["conditionalBodies"], [1594])
        self.assertEqual(d["openParents"], [])
        required = d["parentRequirements"]
        self.assertEqual(set(required), {1540, 1591, 1598, 740497})
        desc = (1461, 1414, 0, 0, 96, 56, 8, 8)
        self.assertTrue(all(m["layout"] == desc for m in required.values()))
        self.assertEqual(required[740497]["guard"], dict(test=9, branch=14, block=8, value=10, exit=11, nullReturn=13))
        self.assertEqual([(s["factory"], s["projection"], s["slot"], s["target"], s["at"], s["dispatch"])
                          for s in d["parentFactories"]],
                         [(1420, 38, 3, 1540, 1, "open"), (1420, 38, 4, 1591, 7, "open"),
                          (1420, 38, 6, 1598, 3, "open")])
        self.assertTrue(all("open" in d["records"][k] for k in required))
        goals = call_closure.bindings(d, b, entries)
        for s in d["parentFactories"]:
            self.assertIn(s["installation"], goals)
            self.assertEqual(goals[s["claim"]], ("embedding", desc, desc))
        self.assertIn("ParentPresent740497", goals)
        self.assertIn("ParentJoin740497", goals)
        with tempfile.TemporaryDirectory() as home:
            replay = call_closure.verify(Path(home), 120, goals)
        self.assertEqual(replay["replay"], "kernel replay accepted 22")
        for pc, idx, value in ((9, 1, 4), (10, 1, 4), (11, 2, 0), (13, 0, "br"),
                               (14, 1, 19), (35, 1, 8)):
            r = access_parent.capture(b[740497])
            r["instructions"][pc][idx] = value
            self.assertIsNone(access_parent.receiver(r, access_parent.layouts(r)))
        d["parentFactories"][0]["dispatch"] = "proved"
        with self.assertRaisesRegex(ValueError, "changed enclosing object evidence"):
            call_closure.bindings(d, b, entries)

    def test_compiled_evmc_method_inventory(self):
        # Seven original records from one capture. This subset deliberately
        # has missing callees. None of them receive host assumptions.
        base = ROOT / "tests/evmc-methods"
        header = json.loads((base/"header.json").read_bytes())
        _, bodies, _, bound = air_access.read_graph(PROJECT, base/"air")
        entries = air_access.bind(PROJECT, header, bodies, bound, self.data, "evmc")
        self.assertEqual((len(entries), len(bodies), len(bound)), (3, 7, 7))
        d = air_access.report(bodies, bound, entries)
        self.assertEqual(d["conditionalBodies"], [1594])
        self.assertTrue(all("open body" == e["status"] for e in d["entries"].values()))
        d["evmcMethods"] = m = access_project.evmc_methods(self.data, d, bodies)
        self.assertEqual((m["factory"], m["alias"], m["aliasForwards"]), (1420, 740490, True))
        self.assertEqual((m["allocation"], m["receiverLifetime"], m["releaseCallbacks"]), ("open",)*3)
        self.assertEqual(m["hostManifest"], self.data["manifest"])
        expected = {"destroy": (3, 20, 1540), "execute": (4, 22, 1591),
                    "get_capabilities": (5, 24, 1594), "set_option": (6, 26, 1598)}
        self.assertEqual({k: (v["slot"], v["store"], v["id"]) for k, v in m["methods"].items()}, expected)
        for name, item in m["methods"].items():
            self.assertEqual(item["permissions"], {})
            self.assertEqual(item["dispatch"], "open")
            self.assertIs(item["optional"], name == "set_option")
            if name == "get_capabilities":
                self.assertEqual((item["value"], item["bodyProof"]), (1, "Receiver1594"))
            else:
                self.assertEqual(item["bodyOpen"][1], "field_parent_ptr")
        d["projectInventory"] = q = access_project.inventory(PROJECT, host.REVISION, bodies, d)
        self.assertEqual((q["tracked"], q["withBodies"], q["withoutBodies"]), (3601, 1, 3600))
        self.assertEqual(q["files"]["src/evmc_c_api.zig"]["bodies"], sorted(bodies))
        self.assertEqual(q["byTree"]["src"]["files"], 545)
        self.assertEqual(q["additionalStarts"], [1540, 1591, 1594, 1598])
        self.assertEqual(q["incoming"]["counts"], dict(body=0, prefix=0, open=1))
        self.assertEqual(q["incoming"]["withoutKnownCallers"], 6)
        self.assertEqual(q["incoming"]["targets"][1420], dict(body=[], prefix=[], open=[(740490, 0)]))
        self.assertEqual(q["possibleClosure"], dict(bodies=7, admitted=1, projectBodies=7,
                         resolvedSites=1, admittedSites=0, prefixSites=0, openSites=1, unresolvedSites=20))
        scope = (PROJECT, self.data, "evmc")
        groups = call_closure.bindings(d, bodies, entries, project_scope=scope)
        self.assertEqual(groups["Receiver1594"], ("receiver", (1417, 1417, 7, 5), 1))
        self.assertTrue(all(v["installation"] in groups for v in m["methods"].values()))
        with tempfile.TemporaryDirectory() as tmp:
            replay = call_closure.verify(Path(tmp), 120, groups)
        self.assertEqual(replay["replay"], "kernel replay accepted 13")
        with self.assertRaisesRegex(Unsupported, "original source"):
            call_closure.bindings(d, bodies, entries)
        for change in (lambda x: x["projectInventory"]["files"].pop("src/evmc_c_api.zig"),
                       lambda x: x["projectInventory"]["additionalStarts"].clear(),
                       lambda x: x["projectInventory"]["incoming"]["targets"][1420]["open"].clear(),
                       lambda x: x["projectInventory"]["possibleClosure"].update(openSites=0),
                       lambda x: x["evmcMethods"]["methods"]["execute"].update(dispatch="proved"),
                       lambda x: x["evmcMethods"]["methods"]["get_capabilities"].update(value=0),
                       lambda x: x["evmcMethods"].update(receiverLifetime="proved")):
            other = deepcopy(d)
            change(other)
            with self.assertRaises(Unsupported):
                call_closure.bindings(other, bodies, entries, project_scope=scope)

    def test_closed_schema_and_entry_set(self):
        for change, reason in [
            (lambda u: u.update(revision="main"), "revision"),
            (lambda u: u.update(proof=True), "revision"),
            (lambda u: u["entries"].pop(), "missing host"),
            (lambda u: u["entries"].append(u["entries"][0]), "duplicate host"),
            (lambda u: u["entries"][0].update(name="other"), "unknown"),
            (lambda u: u["entries"][0].pop("requires"), "fields"),
            (lambda u: u["entries"][0].update(internal=True), "fields"),
            (lambda u: u["entries"][0].update(file="src/evmc_c_api.zig"), "signature"),
            (lambda u: u["entries"][0].update(signature="exportfnguillotine_init()u8"), "signature"),
            (lambda u: u.update(requires=[]), "requirements"),
            (lambda u: u["requires"].append(u["requires"][0]), "duplicate"),
            (lambda u: u["entries"][0].update(requires=[" "]), "requirements"),
            (lambda u: u["entries"][0].update(requires=["Always valid."]), "pinned manifest"),
            (lambda u: u["requires"].pop(), "pinned manifest"),
        ]:
            with self.subTest(reason=reason):
                units = deepcopy(self.units)
                change(units)
                with self.assertRaisesRegex(Unsupported, reason):
                    host._validate(units, self.files)

    def test_permissions_and_extents(self):
        for symbol, path, replacement in [
            ("guillotine_set_storage", "key", ["write", "1"]),
            ("guillotine_get_storage", "value_out", ["read", "1"]),
            ("guillotine_evm_destroy", "handle", ["borrow", "1"]),
            ("guillotine_evm_create_with_host_v2", "vtable.has_storage", None),
            ("guillotine_evmc_execute_with_code_hash", "host.call", ["callback", "0"]),
            ("guillotine_execute_block_parallel", "txs[].params.input", ["read", "tx_count"]),
            ("guillotine_free_state_dump", "dump.accounts[].storage_keys", ["release", "1"]),
            ("guillotine_free_result", "result.error_message", ["release", "result.output_len"]),
            ("evm_bytecode_free_analysis", "analysis", ["release", "1"]),
            ("evm_bytecode_pretty_print", "buffer", ["write", "data_len"]),
            ("evm_bytecode_pretty_print", "data", ["any", "data_len"]),
            ("evm_bytecode_pretty_print", "buffer_len", ["borrow", "1"]),
        ]:
            with self.subTest(symbol=symbol, path=path):
                entry = self.by_name[symbol]
                original = entry["pointers"]
                entry["pointers"] = original.copy()
                if replacement is None:
                    del entry["pointers"][path]
                else:
                    entry["pointers"][path] = replacement
                with self.assertRaisesRegex(Unsupported, "permissions or extents"):
                    host._validate(self.units, self.files)
                entry["pointers"] = original

    def test_read_source_declarations_independently(self):
        for name, before, after, reason in [
            ("evm_c_api.zig", b"guillotine_init() void", b"guillotine_init() u8", "signature"),
            ("evmc_types.zig", b"get_storage: *const fn", b"other: *const fn", "permissions"),
            ("evm_c_api_block.zig", b"access_list_len: usize", b"access_list_len: bool", "element count"),
        ]:
            with self.subTest(name=name), self.assertRaisesRegex(Unsupported, reason):
                host._validate(self.units, {**self.files, name: self.files[name].replace(before, after)})

    def test_all_source_pins_and_checkout(self):
        with tempfile.TemporaryDirectory() as tmp:
            project = Path(tmp).resolve()
            for name, raw in self.files.items():
                path = project / "src" / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(raw)
            self.assertEqual(host._sources(project), self.files)
            with self.assertRaisesRegex(Unsupported, "checkout"):
                host.verify(project, self.policy, 90)
            for name, raw in self.files.items():
                path = project / "src" / name
                path.write_bytes(raw + b"\n")
                with self.subTest(name=name), self.assertRaisesRegex(Unsupported, "source mismatch"):
                    host._sources(project)
                path.write_bytes(raw)
            path.unlink()
            path.symlink_to(PROJECT / "src" / name)
            with self.assertRaisesRegex(Unsupported, "ordinary host source"):
                host._sources(project)

    def test_compiled_policy_must_match(self):
        changed = self.policy.replace(b"Use the pinned LP64 C layouts", b"Assume all layouts")
        self.assertNotEqual(changed, self.policy)
        with self.assertRaisesRegex(Unsupported, "pinned manifest"):
            host.verify(PROJECT, changed, 90)
        with self.assertRaisesRegex(Unsupported, "compilation failed"):
            host.verify(PROJECT, b'pub const units = .{ .entries = .{}, .entries = .{} };', 90)
        with self.assertRaisesRegex(Unsupported, "expected Zig"):
            host._compile(self.policy, b"", "wrong-version", 90)


if __name__ == "__main__":
    PROJECT = Path(sys.argv.pop(1)).resolve(strict=True)
    unittest.main()
