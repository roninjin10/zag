"""Replay compiler-produced accesses and exercise inference boundaries."""
import gzip
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler import access_capture, access_graph, air_access, call_closure
from compiler.access_body import analyze, Body, Edge, Origin, READ, WRITE, STORE, UPDATE, merge

EXAMPLE = ROOT / "tests/access-example"
INT = [7, "int"]
PTR = [13, "one", 7, False, False, True]
SPAN = [16, "slice", 7, True, False, True]


def snippet(params, code, seq=None):
    return analyze(dict(name="test#3", sourceFile="root.zig", sourceSha256="a"*64,
                        parameters=params, result=INT, varargs=False, instructions=code,
                        body=seq if seq is not None else list(range(len(code)))), "test")


def graph():
    return air_access.read_graph(EXAMPLE, EXAMPLE/"air")[1]


def named(bodies):
    return {v.name.split("#")[0].split(".")[-1]: k for k, v in bodies.items()}


class Access(unittest.TestCase):
    def test_native_argument_flow(self):
        bodies = graph()
        ids = named(bodies)
        self.assertEqual(len(ids), 14)
        active, rejected = access_graph.solve(bodies)
        self.assertEqual(set(rejected), {ids["initial"]})
        for name in ("compose", "extra", "read", "fixed", "within", "select"):
            self.assertEqual(active[ids[name]], {0: READ}, name)
        for name in ("default", "fill", "assign"):
            self.assertEqual(active[ids[name]], {0: STORE}, name)
        self.assertEqual(active[ids["forward"]], {})
        self.assertEqual(bodies[ids["fixed"]].bounds[0][1:], ("array", 2, 4))
        self.assertEqual(bodies[ids["select"]].bounds[0][1], "guard")
        self.assertEqual(bodies[ids["forward"]].calls[0].actual[0].root, -2)

    def test_unknown_callee_invalidates_all_callers(self):
        bodies = graph()
        ids = named(bodies)
        bodies.pop(ids["read"])
        active, rejected = access_graph.solve(bodies)
        for key in ("compose", "extra", "fixed", "forward"):
            self.assertIn(ids[key], rejected)
        self.assertIn(ids["default"], active)

    def test_calls_before_an_open_suffix(self):
        bodies = graph()
        ids = named(bodies)
        data = air_access.report(bodies, set(bodies), {})
        key = ids["initial"]
        row = data["records"][key]
        self.assertIn("open", row)
        self.assertNotIn("requires", row)
        self.assertEqual(row["prefix"]["requires"], {0: READ})
        self.assertEqual(len(row["prefix"]["calls"]), 2)
        self.assertEqual(len(row["prefix"]["transfers"]), 1)
        self.assertNotIn(key, data["conditionalBodies"])
        self.assertEqual(sum(name.startswith("Prefix") for name in call_closure.bindings(data)), 1)

    def test_prefix_never_crosses_an_unknown_effect_loop_or_open_callee(self):
        leaf = snippet([], [["ret", -4]])
        call = ["call", 3, [], -1]
        for code, seq in (([["unknown"], call], [0, 1]),
                          ([["loop", [1]], call], [0]),
                          ([["call", 8, [], -1], call], [0, 1]),
                          ([["call", 1, [], -1], call], [0, 1])):
            body = snippet([], code + [["unknown"]], seq + [len(code)])
            data = air_access.report({1: body, 3: leaf}, {1, 3}, {})
            self.assertNotIn("prefix", data["records"][1])

    def test_returns_rename_projection_without_granting_storage(self):
        bodies = graph()
        ids = named(bodies)
        projected = bodies[ids["project"]].post
        self.assertEqual((projected.root, projected.path), (0, (1,)))
        self.assertEqual(bodies[ids["relay"]].post, "scalar")
        active, _ = access_graph.solve(bodies)
        for k in ("roundtrip", "relay"):
            self.assertEqual(active[ids[k]], {0: READ})
        bodies[ids["project"]].stop(0, "no summary")
        active, _ = access_graph.solve(bodies)
        self.assertNotIn(ids["relay"], active)
        self.assertNotIn(ids["initial"], access_graph.prefixes(bodies, active))

    def test_no_return_postcondition_from_undefined_private_or_inconsistent_answers(self):
        def post(code, params, seq):
            return analyze(dict(name="f#1", sourceFile="x", sourceSha256="a"*64, parameters=params,
                                result=PTR, varargs=False, instructions=code, body=seq), "test").post
        self.assertIsNone(snippet([], [["ret", -2]]).post)
        self.assertIsNone(post([["alloc", PTR], ["ret", 0]], [], [0, 1]))
        self.assertIsNone(post([["arg", PTR, 0], ["arg", PTR, 1], ["ret", 0], ["ret", 1],
                                ["cond_br", -3, [2], [3]]], [PTR, PTR], [0, 1, 4]))
        self.assertIsNone(snippet([], [["call", 3, [], -1], ["ret", 0]]).post)


    def test_cycles_and_audit(self):
        def func(k, dst, extra):
            ty = tuple(PTR)
            return Body(f"f#{k}", "", "", "", (ty,), calls=[Edge(2, dst, (Origin(0, ty),))], local=extra)
        bodies = {1: func(1, 2, {}), 2: func(2, 1, {0: READ})}
        active, rejected = access_graph.solve(bodies)
        self.assertEqual((active, rejected), ({1: {0: READ}, 2: {0: READ}}, {}))
        active[1].clear()
        with self.assertRaisesRegex(ValueError, "transferred"):
            access_graph.audit(bodies, active)
        bodies[2].stop(4, "unmodelled")
        self.assertEqual(access_graph.solve(bodies)[0], {})

    def test_scalar_formals_are_obligations_too(self):
        callee = snippet([INT], [["arg", INT, 0], ["alloc", PTR], ["store", 1, 0], ["load", 1, INT]])
        for k in (-1, -2):
            caller = snippet([], [["call", 3, [k], -1]])
            self.assertEqual(access_graph.solve({1: caller, 3: callee})[1][1], (0, "unproved by-value argument 0"))
        direct = snippet([], [["call", 3, [-5], -1]])
        self.assertEqual(access_graph.solve({1: direct, 3: callee})[1], {})

    def test_writer_alias_and_nonpreserving_effects(self):
        pair = (tuple(PTR),)*2
        callee = Body("c", "", "", "", pair, local={0: READ, 1: STORE})
        caller = Body("b", "", "", "", pair, calls=[Edge(2, 1, (Origin(0, pair[0]),)*2)])
        self.assertIn("aliased", access_graph.solve({1: callee, 2: caller})[1][2][1])
        self.assertEqual(merge(READ, STORE), UPDATE)
        self.assertEqual(merge(STORE, WRITE), WRITE)
        for other in (READ, UPDATE):
            self.assertIsNone(merge(other, WRITE))
            self.assertIsNone(merge(WRITE, other))

    def test_forced_tail_opaque_and_foreign_calls(self):
        for op, target in [("call_always_tail", 3), ("call", None)]:
            self.assertIsNotNone(snippet([], [[op, target, [], -1]]).barrier)
        b = snippet([], [["ret", -3], ["opaque_call"]], [0])
        self.assertIsNotNone(b.barrier)
        self.assertEqual(air_access.report({3: b}, {3}, {})["counts"]["all"]["unresolvedSites"], 1)

    def test_block_cannot_extend_private_lifetime(self):
        body = snippet([], [["block", [1, 2]], ["alloc", PTR], ["br", 0, 1], ["store", 0, -4]], [0, 3])
        self.assertEqual(body.barrier, (0, "escaping block slot"))

    def test_exact_arguments_and_stack_liveness(self):
        b = snippet([INT, PTR], [["arg", PTR, 4], ["load", 0, INT]])
        self.assertEqual(b.local, {1: READ})
        self.assertIsNotNone(snippet([PTR, PTR], [["arg", PTR, 0]]).barrier)
        for code in ([["alloc", PTR], ["load", 0, INT]],
                     [["alloc", PTR], ["store", 0, -2]],
                     [["arg", PTR, 1], ["ptr_cast", 0, [90, "one", 9, False, False, True]]],
                     [["arg", SPAN, 0], ["ptr_cast", 0, PTR]],
                     [["arg", PTR, 0], ["union_field_ptr"]]):
            self.assertIsNotNone(snippet([] if code[0][0] == "alloc" else [code[0][1]], code).barrier)

    def test_stack_subobjects_and_branch_join(self):
        t = [55, "one", 56, False, False, True]
        nodes = [["alloc", t], ["struct_field_ptr_index_0", 0, PTR], ["store", 1, -3],
                 ["struct_field_ptr_index_1", 0, PTR], ["load", 3, INT]]
        self.assertIsNotNone(snippet([], nodes).barrier)
        nodes[3][0] = "struct_field_ptr_index_0"
        self.assertIsNone(snippet([], nodes).barrier)
        nodes.append(["cond_br", -3, [2], []])
        self.assertIsNotNone(snippet([], nodes, [0, 1, 5, 3, 4]).barrier)

    def test_no_null_or_guard_forgiveness(self):
        ty = [11, "one", 7, False, True, True]
        arg = ["arg", ty, 0]
        self.assertIsNotNone(snippet([ty], [arg, ["optional_payload", 0, PTR]]).barrier)
        nodes = [["arg", SPAN, 0], ["arg", INT, 1], ["slice_len", 0, INT], ["cmp_lt", 1, 2],
                 ["slice_elem_val", 0, 1], ["cond_br", 3, [4], []]]
        main = [0, 1, 2, 3, 5]
        self.assertIsNone(snippet([SPAN, INT], nodes, main).barrier)
        nodes[3][0] = "cmp_lte"
        self.assertIsNotNone(snippet([SPAN, INT], nodes, main).barrier)
        nodes[3][0] = "cmp_lt"
        nodes[4][2] = -4
        self.assertIsNotNone(snippet([SPAN, INT], nodes, main).barrier)

    def test_early_return_keeps_only_guarded_continuations(self):
        code = [["arg", SPAN, 0], ["arg", INT, 1], ["block", [3, 4, 7]],
                ["slice_len", 0, INT], ["cmp_gte", 1, 3], ["ret", -4],
                ["br", 2, -3], ["cond_br", 4, [5], [6]], ["slice_elem_val", 0, 1]]
        main = [0, 1, 2, 8]
        self.assertIsNone(snippet([SPAN, INT], code, main).barrier)
        code[5] = ["br", 2, -3]
        self.assertIsNotNone(snippet([SPAN, INT], code, main).barrier)
        code[5] = ["dbg_stmt"]
        self.assertIsNotNone(snippet([SPAN, INT], code, main).barrier)

    def test_store_required_on_every_continuation(self):
        nodes = [["alloc", PTR], ["block", [6]], ["store", 0, -4], ["br", 1, -3],
                 ["store", 0, -8], ["br", 1, -3], ["cond_br", -3, [2, 3], [4, 5]], ["load", 0, INT]]
        self.assertIsNone(snippet([], nodes, [0, 1, 7]).barrier)
        nodes[4] = ["dbg_stmt"]
        self.assertIsNotNone(snippet([], nodes, [0, 1, 7]).barrier)

    def test_bad_array_index(self):
        for idx in (-1, -2, -3, -8):
            b = snippet([PTR], [["arg", PTR, 0], ["ptr_elem_ptr", 0, idx, PTR, 4]])
            self.assertIsNotNone(b.barrier)

    def test_unbound_sources_and_incomplete_stream(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)
            with self.assertRaisesRegex(ValueError, "no project source"):
                air_access.read_graph(path, EXAMPLE/"air")
            dst = path/"stream.gz"
            n = access_capture.package(EXAMPLE/"air", dst, target="shared",
                                       revision="r", zig="0", adapter="x", roots=["entry"])
            self.assertEqual(n, len(list(access_capture.read(dst, {}))))
            lines = gzip.decompress(dst.read_bytes()).splitlines(keepends=True)
            dst.write_bytes(gzip.compress(b"".join(lines[:1] + lines[2:])))
            with self.assertRaisesRegex(ValueError, "digest or population"):
                list(access_capture.read(dst, {}))

    def test_no_automatic_trust_for_export(self):
        bodies = graph()
        k = named(bodies)["fill"]
        result = air_access.report(bodies, set(bodies), {"fill": (k, {0: WRITE})})
        self.assertEqual(result["entries"]["fill"]["status"], "conditional typed accesses")
        self.assertEqual(result["records"][named(bodies)["assign"]]["requires"], {0: STORE})
        result = air_access.report(bodies, set(bodies), {"fill": (k, {0: READ})})
        self.assertEqual(result["entries"]["fill"]["status"], "missing foreign premise")

    def test_kernel_rejects_index_at_end_of_array(self):
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaisesRegex(ValueError, "lean failed"):
                call_closure.verify(Path(tmp), 120, {"PastEnd": ("array", 4, 4)})

    def test_kernel_rejects_writer_collision(self):
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaisesRegex(ValueError, "lean failed"):
                call_closure.verify(Path(tmp), 120, {"Clash": [(1, "read", "read"), (1, "write", "write")]})

    def test_inventory_rejects_different_site_even_with_the_same_count(self):
        _, bodies, cfg, bound = air_access.read_graph(EXAMPLE, EXAMPLE/"air")
        pin = dict(target="shared", revision="r", adapter="adapter", zig="version")
        root = bodies[named(bodies)["within"]].name
        header = dict(**pin, roots=[root.split("#")[0]])
        nodes = {v.name: dict(source=v.source, sourceHash=v.sha, sourceBound=k in bound,
                              configuration="x", unknownCalls=[], missing=[],
                              calls=[[e.pc, bodies[e.target].name] for e in v.calls])
                 for k, v in bodies.items()}
        scope = dict(**pin, roots=[root], configurations={"x": cfg}, records=nodes,
                     schema="zag.air-inventory.v2", format="zag/air-scope/1")
        result = air_access.compare_population(header, cfg, bodies, bound, scope)
        self.assertEqual(result, dict(bodies=14, directSites=12, unresolvedSites=0))
        nodes[root]["calls"][0][0] += 1
        with self.assertRaisesRegex(ValueError, "population mismatch"):
            air_access.compare_population(header, cfg, bodies, bound, scope)

    def test_concrete_goals_match_foreign_entry_and_call_renamings(self):
        bodies = graph()
        ids = named(bodies)
        data = air_access.report(bodies, set(bodies), {"fill": (ids["fill"], {0: WRITE})})
        goals = call_closure.bindings(data)
        self.assertEqual(goals["Foreign" + str(ids["fill"])], [(0, "write", "store")])
        rec = data["records"][ids["compose"]]
        rec["transfers"][0][3] = WRITE
        with self.assertRaisesRegex(ValueError, "wrong callee permission"):
            call_closure.bindings(data)


    def test_counted_span_transfer_depends_on_exact_actual(self):
        ptr, word = [30, "many", 7, True, False, True], [15, "int"]
        args = [ptr, word, word]
        params = [["arg", t, i] for i, t in enumerate(args)]
        read = snippet(args, params + [["cmp_lt", 2, 1], ["ptr_elem_val", 0, 2],
                                      ["cond_br", 3, [4], []]], [0, 1, 2, 3, 5])
        self.assertEqual(read.local, {0: READ})
        for n in (1, 2, -4):
            caller = snippet(args, params + [["call", 3, [0, n, 2], -1]])
            data = air_access.report({1: caller, 3: read}, {1, 3}, {})
            row = data["records"][1]
            if n == 1:
                self.assertEqual(row["countSubstitutions"], [[3, 0, 1]])
                self.assertEqual(row["extents"], {0: 1})
                self.assertEqual(call_closure.bindings(data)["Count1At3Arg0"], ("count", 1, 1))
            else:
                self.assertIn("count substitution", row["open"][1])
                self.assertNotIn("prefix", row)

    def test_no_implicit_grant_from_unknown_or_short_extent(self):
        ptr, word = [30, "many", 7, True, False, True], [15, "int"]
        for params, index in (([ptr, word, word], 2), ([ptr, INT], 1), ([ptr], -4)):
            args = [["arg", t, i] for i, t in enumerate(params)]
            b = snippet(params, args + [["slice", 0, index, SPAN]])
            self.assertIsNotNone(b.barrier)

    def test_compiled_slice_aggregate_and_word_bound(self):
        src = ROOT/"tests/span-example"
        bodies = air_access.read_graph(src, src/"air")[1]
        ids = named(bodies)
        data = air_access.report(bodies, set(bodies), {})
        self.assertEqual(set(ids), {"relayCount", "independentCount", "readBounded", "lookup",
                                    "asSlice", "select", "range", "width"})
        self.assertEqual(data["counts"]["all"]["open"], 1)
        rejected = data["records"][ids["independentCount"]]
        self.assertIn("count substitution", rejected["open"][1])
        self.assertEqual(data["records"][ids["relayCount"]]["extents"], {0: 1})
        self.assertEqual(data["records"][ids["asSlice"]]["extents"], {0: 1})
        self.assertEqual(bodies[ids["lookup"]].bounds[0][1:], ("bounded", 255, 256))
        self.assertEqual(bodies[ids["range"]].post, "scalar")
        with tempfile.TemporaryDirectory() as tmp:
            proof = call_closure.verify(Path(tmp), 120, call_closure.bindings(data))
            self.assertTrue(any(c.startswith("Count") for c in proof["claims"]))

    def test_kernel_rejects_unrelated_count_and_too_small_array(self):
        for bad in (("count", 1, 2), ("bounded", 255, 255)):
            with tempfile.TemporaryDirectory() as tmp:
                with self.assertRaisesRegex(ValueError, "lean failed"):
                    call_closure.verify(Path(tmp), 120, {"Incorrect": bad})

    def test_partial_aggregate_cannot_supply_a_defined_argument(self):
        for leaf in (-2, -4):
            code = [["aggregate_init", [-8, leaf]], ["call", 8, [0], -1]]
            record = dict(schema="zag.air-access.v3", name="f#1", sourceFile="x", sourceSha256="a"*64,
                          parameters=[], result=INT, varargs=False, instructions=code, body=[0, 1])
            b = analyze(record, "test")
            self.assertEqual(b.barrier is None, leaf == -4)


    def test_cli_never_certifies_whole_program(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/"access.json"
            args = [ROOT/"zag", "check-access", EXAMPLE, "--air", EXAMPLE/"air"]
            result = subprocess.run([*args, "--record", out, "--require-complete"], capture_output=True, text=True)
            self.assertEqual(result.returncode, 1, result.stderr)
            data = json.loads(out.read_bytes())
            self.assertFalse(data["complete"])
            self.assertEqual(data["counts"]["all"]["open"], 1)
            self.assertGreater(data["counts"]["all"]["withPermissionTransfer"], 3)
            c = data["counts"]["all"]
            self.assertEqual((c["prefixDirectSites"], c["prefixTransfers"], c["openDirectSites"]), (2, 1, 0))
            self.assertEqual(len(data["induction"]["claims"]), 3 + c["withPermissionTransfer"] +
                             c["prefixTransfers"] + c["bounds"] + c["prefixBounds"])
            subprocess.run([*args, "--against", out], check=True, stdout=subprocess.PIPE)


if __name__ == "__main__":
    unittest.main()
