"""Test caller attribution independently of the arithmetic engine."""
from pathlib import Path
import os
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler import region_calls as rc
from compiler.capture import Unsupported

RAW = b'fn f() void {\n    obj.put();\n}\n'
FILES = {"a.zig": RAW}
DECLS = {"a.zig": [dict(line=1, name="f", profiles=["local"])]}
EDGE = dict(profile="local", file="a.zig", line=2, caller="f", callee="Map.put")
RECORD = f"F 0 {len(RAW)}\nD 0 {len(RAW)-1} 3 4\nC 18 27 22 25 field_access\nZ 1"


class CallSyntax(unittest.TestCase):
    def test_one_span_for_multiple_implications(self):
        result, = rc.bind(FILES, DECLS, [EDGE, EDGE], RECORD)
        self.assertEqual(result["implications"], [0, 1])
        self.assertEqual(RAW[result["start"]:result["end"]], b"obj.put()")
        self.assertEqual(result["target"], "put")
        self.assertEqual(result["line"], 2)
        self.assertEqual(result["declaration"], 1)

    def test_unmatched_wrong_owner_and_ambiguous(self):
        for edge in (dict(EDGE, line=1), dict(EDGE, caller="g"), dict(EDGE, callee="Map.get"),
                     dict(EDGE, profile="elsewhere")):
            with self.subTest(edge=edge), self.assertRaises(Unsupported):
                rc.bind(FILES, DECLS, [edge], RECORD)
        for stream in (RECORD.replace("Z 1", "C 18 27 22 25 field_access\nZ 1"),
                       RECORD.replace(f"D 0 {len(RAW)-1}", "D 0 13"),
                       RECORD.replace("C 18", "D 14 28 18 21\nC 18")):
            with self.subTest(stream=stream), self.assertRaises(Unsupported):
                rc.bind(FILES, DECLS, [EDGE], stream)

    def test_two_tests_on_one_line(self):
        source = b'test "first" {} test "second.test" { go(); }'
        data = f"F 0 {len(source)}\nT 0 15 5 12\nT 16 44 21 34\nC 37 41 37 39 identifier\nZ 1"
        titles = ['test "first"', 'test "second.test"']
        declarations = {"a.zig": [dict(name=t, line=1, profiles=["local"]) for t in titles]}
        def bind(title):
            return rc.bind({"a.zig": source}, declarations,
                           [dict(EDGE, caller=title, callee="go", line=1)], data)
        self.assertEqual(bind(titles[1])[0]["target"], "go")
        with self.assertRaises(Unsupported):
            bind(titles[0])

    def test_stream_framing(self):
        for stream in ("", RECORD.replace("Z 1", ""), RECORD.replace("F 0", "F 1"),
                       RECORD.replace("C 18", "C 44"), RECORD.replace("22 25", "0 25"),
                       RECORD.replace("Z 1", "Z 0"), RECORD+"\nZ 1"):
            with self.subTest(stream=stream), self.assertRaises(Unsupported):
                list(rc.parse(FILES, stream))

    @unittest.skipUnless(os.environ.get("ZAG_NATIVE_TESTS") == "1", "needs pinned Zig")
    def test_zig_parser_distinguishes_nested_declarations_and_targets(self):
        raw = b'''fn outer() void {
    const Inner = struct {
        fn nested() void {
            @call(.auto, outlined(&action), .{});
        }
    };
    const init = .init(1);
    dispatch(Inner, init);
    @call(.auto, next, .{});
    twice(); twice();
    log("pretend()");
}
'''
        with tempfile.TemporaryDirectory() as temp:
            work = Path(temp)
            (work / "a.zig").write_bytes(raw)
            files = {"a.zig": raw}
            declarations = {"a.zig": [dict(name=n, line=l, profiles=["local"])
                                        for n, l in (("outer", 1), ("nested", 3))]}

            def edge(n, line, caller="outer"):
                return dict(EDGE, caller=caller, line=line, callee=n)

            output = []
            def run(argv, label):
                result = subprocess.run(argv, cwd=work, capture_output=True, check=True, text=True)
                output.append(result.stdout)
                return result.stdout

            edges = [edge("action", 4, "nested"), edge("init", 7), edge("dispatch", 8), edge("next", 9)]
            sites = rc.check(work, files, "zig", run, declarations, edges)
            self.assertEqual([s["form"] for s in sites], ["@call.outlined", "enum_literal", "identifier", "@call"])
            for bad in (edge("action", 4), edge("Inner", 8), edge("pretend", 11), edge("twice", 10)):
                with self.subTest(bad=bad), self.assertRaises(Unsupported):
                    rc.bind(files, declarations, [bad], output[0])


if __name__ == "__main__":
    sys.argv.pop(1)
    unittest.main(verbosity=2)
