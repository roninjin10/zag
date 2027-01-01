"""Projection-level caller obligations, separate from the enclosing body's safety."""
from copy import deepcopy
from dataclasses import replace
import json
from pathlib import Path
import tempfile
import unittest

from air_contracts import NATIVE, U64, pointer, replay
from air_graph import FILES, U8, identity, inst, lit, record, ref
from compiler.air_arguments import Projection, present_facts, project
from compiler.air_frame import prefixes, scalar_leaf
from compiler.air_graph import _CONFIG
from compiler.air_regions import alternatives, descriptor_input
from compiler.air_proof import Contract, Proof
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

    def test_caller_region_keeps_its_entry_obligations(self):
        view, ptr = pointer("slice", True), pointer("many", True)
        view["layout"]["bytes"] = 16
        self.callee["signature"]["parameters"] = [view]
        self.contract = {}
        self.record["instructions"] = [
            dict(index=0, tag="arg", type=view, zirParameterIndex=1, opaque=True),
            dict(index=1, tag="arg", type=U64, zirParameterIndex=2, opaque=True),
            inst(2, "slice_ptr", ptr, operand=ref(0)),
            inst(3, "ptr_add", ptr, lhs=ref(2), rhs=dict(lit(4), type=U64)),
            inst(4, "slice", view, lhs=ref(3), rhs=ref(1)),
            inst(5, "call", U8, arguments=[ref(4)],
                 callee=dict(kind="function", identity=identity("root.consume"))),
        ]
        self.record["body"] = list(range(6))
        p, data = self.prove()
        site, = data["sites"]
        region, = site["regionTransfers"]
        self.assertEqual(site["unprovedRegions"], [0])
        self.assertEqual(region["sourceParameter"], 1)
        self.assertEqual(region["requires"][-1], "4 + p1 <= n0")
        self.assertEqual(len(region["goals"]), 3)
        self.assertEqual(site["scalarGoals"], [])
        self.assertEqual(data["frameReview"]["8"]["call"], [5])
        if NATIVE:
            replay(self.work, p)
        self.record["instructions"][5]["arguments"] = [ref(0)]
        _, data = self.prove()
        direct, = data["sites"][0]["regionTransfers"]
        self.assertEqual((direct["offset"], direct["length"]), ("0", "n0"))
        self.record["instructions"][0]["tag"] = "load"
        _, data = self.prove()
        self.assertEqual(data["sites"][0]["regionTransfers"], [])
        self.assertEqual(data["sites"][0]["unprovedRegions"], [0])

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

    def test_prefix_preserves_input_under_either_return_area_ordering(self):
        view = pointer("slice", True)
        view["layout"]["bytes"] = 16
        self.callee["signature"]["parameters"] = [view]
        self.contract = {}
        table = self.record["instructions"] = [
            dict(index=0, tag="arg", type=view, zirParameterIndex=0, opaque=True),
            dict(index=1, tag="alloc", opaque=True),
            dict(index=2, tag="store", destination=1, opaque=True),
            dict(index=3, tag="ret_ptr", opaque=True),
            dict(index=4, tag="optional_payload_ptr_set", destination=3, opaque=True),
            inst(5, "call", U8, arguments=[ref(0)],
                 callee=dict(kind="function", identity=identity("root.consume"))),
            dict(index=6, tag="store", opaque=True),
        ]
        self.record["body"] = list(range(len(table)))

        def result():
            proof, data = self.prove()
            site, = data["sites"]
            self.assertEqual(site["unprovedRegions"], [0])
            transfer, = site["regionTransfers"]
            return proof, transfer["frame"]

        proof, f = result()
        self.assertEqual(f["status"], "conditional")
        self.assertEqual(f["localWrites"], [2])
        self.assertEqual(f["resultWrites"], [4])
        self.assertEqual(f["either"], ["out + out_bytes <= base0", "base0 + n0 <= out"])
        self.assertEqual(len(f["goals"]), 2)
        if NATIVE:
            replay(self.work, proof)
            # Omit the ordering in both goals while keeping the address bounds.
            # The equal-base case must no longer have a proof.
            for index in f["goals"]:
                bad = Proof()
                goal = list(proof.goals)[index]
                bad.goals[replace(goal, assumptions=goal.assumptions[:-1])] = 0
                site = next(s for s in proof.sites if index in s["goals"])
                bad.sites.append(dict(site, goals=[0]))
                with self.assertRaisesRegex(ValueError, "incoming return storage separation"):
                    replay(self.work, bad)
        table[4].pop("destination")
        self.assertEqual(result()[1]["barrier"], 4)
        table[4]["destination"] = 0
        self.assertEqual(result()[1]["barrier"], 4)
        table[4]["destination"] = 1
        self.assertEqual(result()[1]["localWrites"], [2, 4])
        self.assertFalse(result()[1]["either"])
        self.record["body"][-2:] = [6, 5]
        self.assertEqual(result()[1]["barrier"], 6)

    def test_prefix_joins_and_loop_backedges(self):
        table = [
            inst(0, "block", body=[1]),
            inst(1, "cond_br", thenBody=[2], elseBody=[3]),
            dict(index=2, tag="assembly", opaque=True),
            inst(3, "call", callee=dict(identity=identity("leaf#1"))),
            inst(4, "call", callee=dict(identity=identity("leaf#1"))),
        ]
        data = dict(instructions=table, body=[0, 4])
        f = prefixes(data, {"leaf#1"})
        self.assertIsNone(f[3].blocker)
        self.assertEqual(f[4].blocker, 2)
        table[2]["tag"] = "new_unmodeled_op"
        self.assertEqual(prefixes(data, {"leaf#1"})[4].blocker, 2)
        table[2]["tag"] = "load"
        self.assertEqual(prefixes(data, {"leaf#1"})[4].pure, (3,))
        self.assertEqual(prefixes(data, set())[4].blocker, 3)
        table[0]["tag"] = "loop"
        self.assertEqual(prefixes(data, {"leaf#1"})[3].blocker, 0)

    def test_switch_prefixes_keep_branches_independent(self):
        table = [
            inst(0, "switch_br", cases=[dict(body=[1]), dict(body=[2])], elseBody=[3]),
            dict(index=1, tag="call", opaque=True),
            inst(2, "call", callee=dict(identity=identity("leaf#1"))),
            inst(3, "call", callee=dict(identity=identity("leaf#1"))),
            inst(4, "call", callee=dict(identity=identity("leaf#1"))),
        ]
        data = dict(instructions=table, body=[0, 4])
        f = prefixes(data, {"leaf#1"})
        self.assertIsNone(f[2].blocker)
        self.assertIsNone(f[3].blocker)
        self.assertEqual(f[4].blocker, 1)

    def test_scalar_leaf_effect_summary_is_closed(self):
        r = dict(schema="zag.air-focus.v2", instructions=[inst(0, "arg"), inst(1, "ret")])
        self.assertTrue(scalar_leaf(r))
        for tag in ("call", "store", "load", "assembly", "ret_ptr", "new_unmodeled_op"):
            self.assertFalse(scalar_leaf(dict(r, instructions=[inst(2, tag)])))
        self.assertFalse(scalar_leaf(dict(r, schema="zag.air-focus.v1")))


    def test_spill_requires_a_single_reaching_store(self):
        view, slot = pointer("slice", True), pointer("one")
        view["layout"]["bytes"] = 16
        slot.update(child=view, pointeeLayout=view["layout"])
        nodes = [
            dict(index=0, tag="arg", type=view, zirParameterIndex=0, opaque=True),
            dict(index=1, tag="alloc", type=slot, opaque=True),
            dict(index=2, tag="store", destination=1, storedValue=0, opaque=True),
            dict(index=3, tag="ptr_cast", type=dict(slot, flags=dict(slot["flags"], isConst=True)),
                 operand=ref(1), opaque=True),
            inst(4, "block", dict(kind="bool"), body=[5]),
            inst(5, "cond_br", condition=ref(8), thenBody=[6], elseBody=[]),
            dict(index=6, tag="load", type=view, operand=ref(3), opaque=True),
            dict(index=7, tag="store", destination=1, storedValue=0, opaque=True),
            dict(index=8, tag="cmp_lte"),
        ]
        record = dict(instructions=nodes, body=[0, 1, 2, 3, 8, 4])
        self.assertEqual(descriptor_input(record, nodes[6]), nodes[0])
        nodes[5]["thenBody"].insert(0, 7)
        for effect in ("store", "call", "loop", "assembly"):
            nodes[7]["tag"] = effect
            self.assertIsNone(descriptor_input(record, nodes[6]))
        nodes[5]["thenBody"].remove(7)
        nodes[2]["destination"] = 3
        self.assertIsNone(descriptor_input(record, nodes[6]))

    def test_empty_alternative_requires_the_constant_object(self):
        view = pointer("slice", True)
        view["layout"]["bytes"] = 16
        layout = dict(kind="abi", bytes=0, alignment=1)
        array = dict(kind="array", length=0, child=U8, layout=layout, sentinel=None)
        ptr = dict(pointer("one", True), child=array, pointeeLayout=layout)
        obj = dict(kind="unnamedConstant", byteOffset=0, objectType=array, pointerType=ptr)
        empty = dict(kind="emptySlice", type=view, length=0, origin=obj)
        nodes = [
            inst(0, "block", view, body=[1]),
            inst(1, "cond_br", condition=ref(5), thenBody=[2, 3], elseBody=[4]),
            dict(index=2, tag="call", opaque=True),
            inst(3, "br", target=0, operand=ref(2)),
            inst(4, "br", target=0, operand=empty),
            inst(5, "cmp_eq", dict(kind="bool"), lhs=lit(1), rhs=lit(1)),
        ]
        self.callee["signature"]["parameters"] = [view]
        p = Proof()
        p.rec, p.name, p.idx = self.record, "caller", 9
        c = Contract(self.callee, {})
        row, = alternatives(p, Projection(nodes), [ref(0)], c)
        self.assertEqual((row["emptyArm"], row["openResult"]), ("else", 2))
        self.assertEqual(row["goals"], [0])
        for field, bad in (("byteOffset", 1), ("kind", "unknown")):
            empty["origin"] = dict(obj, **{field: bad})
            with self.assertRaisesRegex(Unsupported, "bad empty slice origin"):
                alternatives(p, Projection(nodes), [ref(0)], c)
        empty["origin"] = obj
        empty["length"] = 1
        with self.assertRaisesRegex(Unsupported, "bad empty slice origin"):
            alternatives(p, Projection(nodes), [ref(0)], c)

    def test_only_unconditional_optional_producer(self):
        self.callee["signature"]["returnType"] = dict(
            kind="optionalScalar", child=U8, layout=dict(kind="abi", bytes=2, alignment=1))
        rule = {"when": [[["result < 256"], ["result <= 32"]]]}
        self.assertEqual(present_facts(Contract(self.callee, rule)), ("result <= 32",))
        for key, value in (("requires", ["p0 <= 32"]), ("either", ["p0 <= 32", "p0 == 64"])):
            self.assertFalse(present_facts(Contract(self.callee, {**rule, key: value})))
        self.assertFalse(present_facts(Contract(self.callee, {"when": [[["result < 32"], ["result <= 31"]]]})))

    def test_short_circuit_needs_a_unique_feasible_arm(self):
        boolean = dict(kind="bool")
        nodes = [
            dict(index=0, tag="load", opaque=True, type=U8),
            inst(1, "cmp_gte", boolean, lhs=ref(0), rhs=lit(96)),
            inst(2, "block", boolean, body=[6]),
            inst(3, "cmp_lte", boolean, lhs=ref(0), rhs=lit(127)),
            inst(4, "br", target=2, operand=ref(3)),
            inst(5, "br", target=2, operand=dict(lit(0), type=boolean)),
            inst(6, "cond_br", condition=ref(1), thenBody=[3, 4], elseBody=[5]),
        ]
        p = Projection(nodes)
        p.condition(ref(2), True, set())
        self.assertIn("v0 <= 127", p.facts)
        self.assertIn("v0 >= 96", p.facts)
        nodes[5]["operand"]["value"] = 1
        p = Projection(nodes)
        p.condition(ref(2), True, set())
        self.assertFalse(p.facts)

    def test_forwarding_checks_each_path(self):
        self.record.update(schema="zag.air-caller.v2", name="root.dispatch#8")
        call = self.record["instructions"][3]
        call["callee"]["identity"]["name"] = "root.pass#9"
        self.callee.update(name="root.consume#13", schema="zag.air-focus.v2")
        wrapper = dict(self.record, name="root.pass#9", body=[0, 1], instructions=[
            dict(index=0, tag="arg", opaque=True, type=U64, zirParameterIndex=0),
            inst(1, "call", U8, arguments=[ref(0)],
                 callee=dict(kind="function", identity=identity("root.consume#13"))),
        ])

        def compose():
            p = Proof()
            (self.work/"9.caller").write_text(json.dumps(wrapper))
            e = project(p, self.work, self.work, {("root.zig", "consume"): self.contract},
                        {self.callee["name"]: self.callee},
                        wrappers={("root.zig", "pass"): dict(forward=["u64"], requires=["p0 <= 32"])})
            return p, e

        with self.assertRaisesRegex(Unsupported, "missing forwarding call path"):
            compose()
        (self.work/"8.caller").write_text(json.dumps(self.record))
        p, e = compose()
        link = e["forwarding"]["root.pass#9"]
        self.assertEqual(link["incoming"], [0])
        self.assertEqual(link["outgoing"], [1])
        if NATIVE:
            replay(self.work, p)
        bad = deepcopy(self.record)
        bad["name"] = "root.another#7"
        bad["instructions"][4]["cases"][0]["ranges"][0][1] = lit(128)
        (self.work/"7.caller").write_text(json.dumps(bad))
        if NATIVE:
            with self.assertRaisesRegex(ValueError, "incoming scalar requirement"):
                replay(self.work, compose()[0])
        wrapper["instructions"][0]["zirParameterIndex"] = 1
        with self.assertRaisesRegex(Unsupported, "argument identity mismatch"):
            compose()

    def test_nested_forwarding_requires_acyclic_entry_proofs(self):
        self.record.update(schema="zag.air-caller.v2", name="root.dispatch#8")
        self.record["instructions"][3]["callee"]["identity"]["name"] = "root.outer#9"
        self.callee.update(name="root.consume#13", schema="zag.air-focus.v2")
        rules = {("root.zig", n): dict(forward=["u64"], requires=[pred])
                 for n, pred in (("outer", "p0 <= 32"), ("inner", "p0 < 33"))}
        (self.work/"8.caller").write_text(json.dumps(self.record))

        def link(index, caller, target):
            wrapper = dict(self.record, name=caller, body=[0, 1], instructions=[
                dict(index=0, tag="arg", opaque=True, type=U64, zirParameterIndex=0),
                inst(1, "call", U8, arguments=[ref(0)], callee=dict(kind="function", identity=identity(target))),
            ])
            (self.work/f"{index}.caller").write_text(json.dumps(wrapper))

        def compose():
            p = Proof()
            result = project(p, self.work, self.work, {("root.zig", "consume"): self.contract},
                             {self.callee["name"]: self.callee}, wrappers=rules)
            return p, result

        link(9, "root.outer#9", "root.inner#10")
        link(10, "root.inner#10", "root.consume#13")
        p, e = compose()
        self.assertEqual(e["forwardingOrder"], ["root.outer#9", "root.inner#10"])
        self.assertEqual(len(e["sites"]), 3)
        if NATIVE:
            replay(self.work, p)
            rules["root.zig", "inner"]["requires"] = ["p0 < 32"]
            with self.assertRaisesRegex(ValueError, "incoming scalar requirement"):
                replay(self.work, compose()[0])
        link(10, "root.inner#10", "root.outer#9")
        with self.assertRaisesRegex(Unsupported, "cyclic forwarding"):
            compose()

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
