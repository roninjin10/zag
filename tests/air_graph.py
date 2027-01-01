"""Closed-graph AIR admission tests. No patched toolchain required."""
import json
from pathlib import Path
import sys
import tempfile
import unittest
from copy import deepcopy

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler.air import digest
from compiler.air_graph import _CONFIG, load
from compiler.capture import Unsupported


U8 = dict(kind="int", bits=8, signedness="unsigned")
END = dict(kind="noreturn")
FILES = {"root.zig": b"synthetic export fixture"}


def ref(idx):
    return dict(kind="instruction", index=idx)


def lit(n):
    return dict(kind="constant", type=U8, value=n)


def inst(idx, tag, ty=END, **payload):
    return dict(index=idx, tag=tag, type=ty, payloadVisited=True, **payload)


def identity(name):
    return dict(name=name, sourceFile="root.zig", sourceSha256=digest(FILES["root.zig"]))


def record(name, node, body, instructions):
    return deepcopy(dict(
        **identity(name), sourceDeclarationNode=node, configuration=_CONFIG,
        schema="oksolc.fresh-air.v3", capturePoint="after-sema-before-legalize",
        sourceOperationTags=[], sourceValidityConditionsPreserved=False,
        sourceValidity=dict(schema="oksolc.source-validity.v1", coverage="runtime-slice-results",
                            complete=False, slices=[]),
        signature=dict(callingConvention={"auto": {}}, genericInstance=False, varArgs=False,
                       noaliasBits=0, parameters=[U8], returnType=U8),
        bodyTraversal="supported-structured-containers-only", body=body, instructions=instructions,
    ))


class AirGraph(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.directory = Path(tmp.name)
        self.root = record("root.run", 1, [0, 1, 2], [
            inst(0, "arg", U8, zirParameterIndex=0),
            inst(1, "call", U8, callee=dict(kind="function", identity=identity("root.f")),
                 arguments=[ref(0)]),
            inst(2, "ret", operand=ref(1)),
        ])
        self.child = record("root.f", 2, [0, 1, 8], [
            inst(0, "arg", U8, zirParameterIndex=0),
            inst(1, "block", U8, body=[2]),
            inst(2, "loop", body=[7]),
            inst(3, "add_wrap", U8, lhs=ref(0), rhs=lit(1)),
            inst(4, "br", target=1, operand=ref(3)),
            inst(5, "repeat", target=2),
            inst(6, "br", target=1, operand=lit(255)),
            inst(7, "switch_br", operand=ref(0), cases=[
                dict(ranges=[[lit(0), lit(0)]], body=[3, 4]),
                dict(ranges=[[lit(1), lit(3)]], body=[5]),
            ], elseBody=[6]),
            inst(8, "ret", operand=ref(1)),
            dict(index=9, tag="br", payloadVisited=False, unsupportedPayload=True,
                 reason="outside-decoded-body-closure"),
        ])
        self.write(self.root)
        self.write(self.child)

    def path(self, name):
        return self.directory / (digest(name.encode()) + ".json")

    def write(self, d):
        self.path(d["name"]).write_text(json.dumps(d))

    def graph(self):
        return load(self.directory, FILES, ["root.run"])

    def test_debug_only_payloads(self):
        self.root["body"][1:1] = [3, 4, 5, 6]
        for i, tag in enumerate(("dbg_stmt", "dbg_var_val", "dbg_var_ptr", "dbg_arg_inline"), 3):
            self.root["instructions"].append(inst(i, tag, dict(kind="void"), debugOnly=True))
        self.write(self.root)
        self.graph()
        self.mutations(self.root, {"instructions.3.type": U8, "instructions.4.debugOnly": 1,
                                   "instructions.5.tag": "store", "instructions.6.tag": "dbg_future"})

    def mutations(self, record, changes):
        for path, value in changes.items():
            with self.subTest(path=path):
                d = deepcopy(record)
                obj = d
                *parents, field = path.split(".")
                for k in parents:
                    obj = obj[int(k) if k.isdecimal() else k]
                obj[field] = value
                self.write(d)
                with self.assertRaises(Unsupported):
                    self.graph()
        self.write(record)

    def test_order_and_scope(self):
        self.path("root.other").write_text("unrelated record")
        graph = self.graph()
        self.assertEqual(list(graph), ["root.f", "root.run"])
        self.assertEqual(graph["root.f"], self.child)
        self.assertEqual(list(load(self.directory, FILES, ["root.f"])), ["root.f"])
        self.assertEqual(load(self.directory, FILES, ["root.run", "root.f"]), graph)
        for roots in ([], ["root.run"] * 2, ["root.other"]):
            with self.assertRaises(Unsupported):
                load(self.directory, FILES, roots)

    def test_identity(self):
        self.mutations(self.child, {
            "schema": "v4", "capturePoint": "before-sema", "sourceSha256": "0" * 64,
            "sourceFile": "other.zig", "sourceDeclarationNode": 1,
            "sourceValidity.schema": "v2", "sourceValidityConditionsPreserved": 1,
            "configuration.cpu": "other", "configuration.isTest": 0,
            "configuration.cpuFeatures": [], "signature.varArgs": True,
            "signature.genericInstance": True, "signature.noaliasBits": 1,
            "signature.callingConvention": {"other": {}},
        })
        path = self.path("root.f")
        path.write_text(json.dumps(self.root))
        with self.assertRaisesRegex(Unsupported, "identity"):
            self.graph()
        path.write_text('{"name":"root.f","name":"root.f"}')
        with self.assertRaisesRegex(Unsupported, "duplicate"):
            self.graph()
        path.rename(self.directory / "wrong-filename.json")
        with self.assertRaisesRegex(Unsupported, "missing AIR"):
            self.graph()

    def test_direct_calls(self):
        self.mutations(self.root, {
            "instructions.1.callee.kind": "indirect",
            "instructions.1.callee.identity.sourceFile": "other.zig",
            "instructions.1.callee.identity.sourceSha256": "",
            "instructions.1.callee.identity.name": "root.run",
            "instructions.1.arguments": [],
            "instructions.1.type": {"kind": "bool"},
            "instructions.2.operand": {"kind": "unit"},
        })
        self.root["instructions"][1]["arguments"] = [dict(lit(1), type={"kind": "bool"})]
        self.write(self.root)
        with self.assertRaisesRegex(Unsupported, "call signature"):
            self.graph()

    def test_dominance_and_closure(self):
        self.mutations(self.child, {
            "body": [0, 8], "instructions.0.zirParameterIndex": False,
            "instructions.0.type": {"kind": "bool"}, "instructions.0.index": 0.0,
            "instructions.3.lhs.index": 1, "instructions.3.rhs.value": 256,
            "instructions.3.tag": "unknown", "instructions.3.payloadVisited": False,
            "instructions.3.unsupportedPayload": True, "instructions.4.target": 2,
            "instructions.4.operand": {"kind": "unit"}, "instructions.5.target": 1,
            "instructions.6.operand": ref(3), "instructions.7.elseBody": [3, 6],
            "instructions.8.operand.index": 3, "instructions.9.reason": "unexpected",
        })

    def test_switch_and_conditional(self):
        self.mutations(self.child, {
            "instructions.7.cases.0.ranges": [[lit(2), lit(1)]],
            "instructions.7.cases.1.ranges": [[lit(0), lit(4)]],
            "instructions.7.cases.1.body": [], "instructions.7.elseBody": [9],
            "instructions.7.cases.0.body": [4, 3],
        })
        table = self.child["instructions"]
        table[7] = inst(7, "cond_br", condition=dict(lit(1), type={"kind": "bool"}),
                        thenBody=[3, 4], elseBody=[6])
        table[5] = dict(table[9], index=5)
        self.write(self.child)
        self.graph()
        table[6]["operand"] = ref(3)
        self.write(self.child)
        with self.assertRaisesRegex(Unsupported, "non-dominating"):
            self.graph()

    def test_pointer_access(self):
        pointer = dict(kind="pointer", child=U8, sentinel=None,
                       layout=dict(kind="abi", bytes=8, alignment=8),
                       pointeeLayout=dict(kind="abi", bytes=1, alignment=1),
                       flags=dict(size="one", alignment=None, isConst=False,
                                  isVolatile=False, allowZero=False, addressSpace="generic",
                                  vectorIndex=None, hostSizeBytes=0, bitOffset=0))
        d = record("root.f", 2, [0, 1, 2, 3, 4], [
            inst(0, "arg", U8, zirParameterIndex=0),
            inst(1, "alloc", pointer, allocationKind="stack"),
            inst(2, "store", {"kind": "void"}, lhs=ref(1), rhs=ref(0)),
            inst(3, "load", U8, operand=ref(1)),
            inst(4, "ret", operand=ref(3)),
        ])
        self.write(d)
        self.graph()
        self.mutations(d, {
            "instructions.1.allocationKind": "other", "instructions.1.type.layout.bytes": 4,
            "instructions.1.type.pointeeLayout.alignment": 8,
            "instructions.1.type.flags.isConst": True, "instructions.1.type.flags.isVolatile": True,
            "instructions.2.rhs": dict(lit(1), type={"kind": "bool"}),
            "instructions.3.operand": ref(0),
        })


if __name__ == "__main__":
    unittest.main()
