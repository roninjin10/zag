"""Checks of interprocedural pointer capture on in-memory IR. No compiler is needed."""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compiler import flow
from compiler.capture import Unsupported
from compiler.flow import Event, paths
from compiler.flow_view import selected_symbol

TARGET = 'target triple = "aarch64-apple-macosx15.0.0-unknown"\n'

# Unoptimized output of Zig 0.17.1, with attributes and layout left as printed.
SAMPLE = """; ModuleID = 'demo'
source_filename = "demo"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "aarch64-apple-macosx15.0.0-unknown"

@builtin.output_mode = private unnamed_addr constant i8 2, align 1

@root = alias void (ptr, ptr, i8), ptr @unit.root

; Function Attrs: nounwind uwtable
define private void @unit.root(ptr nonnull %0, ptr readonly nonnull %1, i8 zeroext %2) unnamed_addr #0 {
3:
  %4 = alloca i8, align 1
  %5 = call fastcc ptr @unit.pass(ptr nonnull %0)
  %6 = call fastcc i8 @unit.inspect(ptr readonly nonnull %1)
  store i8 %6, ptr %4, align 1
  %7 = icmp eq i8 %2, 0
  br i1 %7, label %9, label %10

8:
  call fastcc void @unit.take(ptr nonnull %0)
  ret void

9:
  call fastcc void @unit.put(ptr nonnull %5, ptr readonly nonnull %4)
  br label %8

10:
  store i8 %2, ptr %4, align 1
  call fastcc void @unit.put(ptr nonnull %5, ptr readonly nonnull %4)
  br label %8
}

; Function Attrs: nounwind uwtable
define private fastcc ptr @unit.pass(ptr nonnull %0) unnamed_addr #0 {
1:
  ret ptr %0
}

; Function Attrs: nounwind uwtable
define private fastcc void @unit.take(ptr nonnull %0) unnamed_addr #0 {
1:
  store i8 0, ptr %0, align 1
  ret void
}

; Function Attrs: nounwind uwtable
define private fastcc void @unit.put(ptr nonnull %0, ptr readonly nonnull %1) unnamed_addr #0 {
2:
  %3 = load i8, ptr %1, align 1
  store i8 %3, ptr %0, align 1
  ret void
}

; Function Attrs: nounwind uwtable
define private fastcc i8 @unit.inspect(ptr readonly nonnull %0) unnamed_addr #0 {
1:
  %2 = load i8, ptr %0, align 1
  ret i8 %2
}
"""


def define(head, *lines):
    return f"define private {head} unnamed_addr #0 {{\n" + "\n".join(lines) + "\n}\n"


def run(*functions, symbol="unit.f"):
    return paths(TARGET + "\n".join(functions), symbol)


def rows(path):
    """Drop the function and readonly fields to keep expectations readable."""
    return [(e.tag, e.frame, e.dst, e.src, e.index) for e in path]


def diamonds(count):
    """A chain of joins with 2**count syntactic paths."""
    lines = []
    for at in range(1, 3 * count, 3):
        lines += [f"{at}:", f"br i1 %0, label %{at + 1}, label %{at + 2}",
                  f"{at + 1}:", f"br label %{at + 3}", f"{at + 2}:", f"br label %{at + 3}"]
    return define("fastcc void @unit.f(i1 %0)", *lines, f"{3 * count + 1}:", "ret void")


class Flow(unittest.TestCase):
    def rejects(self, message, *functions, **options):
        with self.assertRaisesRegex(Unsupported, message):
            run(*functions, **options)

    def test_sample_events(self):
        root, copy, inspect = "unit.root", "unit.put", "unit.inspect"
        before = [
            Event("enter", root, 1),
            Event("param", root, 1, dst=1, index=0),
            Event("param", root, 1, dst=2, index=1, readonly=True),
            Event("local", root, 1, dst=3, index=1, width=1),
            Event("enter", "unit.pass", 2),
            Event("param", "unit.pass", 2, dst=4, src=1),
            Event("leave", "unit.pass", 2, dst=5, src=4, index=1),
            Event("enter", inspect, 3),
            Event("param", inspect, 3, dst=6, src=2, readonly=True),
            Event("read", inspect, 3, src=6, width=1),
            Event("leave", inspect, 3, index=1),
            Event("write", root, 1, src=3, width=1)]
        after = [
            Event("enter", copy, 4),
            Event("param", copy, 4, dst=7, src=5, index=0),
            Event("param", copy, 4, dst=8, src=3, index=1, readonly=True),
            Event("read", copy, 4, src=8, width=1),
            Event("write", copy, 4, src=7, width=1),
            Event("leave", copy, 4, index=1),
            Event("enter", "unit.take", 5),
            Event("param", "unit.take", 5, dst=9, src=1),
            Event("write", "unit.take", 5, src=9, width=1),
            Event("leave", "unit.take", 5, index=1),
            Event("leave", root, 1)]
        expected = [before + after, before + [Event("write", root, 1, src=3, width=1)] + after]
        self.assertEqual(paths(SAMPLE, "root"), expected)
        self.assertEqual(paths(SAMPLE, "unit.root"), expected)

    def test_nested_forwarders_keep_every_frame(self):
        found, = run(
            define("fastcc ptr @unit.f(i64 %0, ptr readonly nonnull %1)", "2:",
                   '%3 = call fastcc ptr @"lib.Owner(u8).get"(ptr readonly nonnull %1)',
                   '%4 = call fastcc ptr @"lib.Owner(u8).get"(ptr readonly nonnull %3)',
                   "ret ptr %4"),
            define('fastcc ptr @"lib.Owner(u8).get"(ptr readonly nonnull %0)', "1:",
                   "%2 = call fastcc ptr @lib.inner.same(ptr readonly nonnull %0)", "ret ptr %2"),
            define("fastcc ptr @lib.inner.same(ptr readonly nonnull %0)", "1:", "ret ptr %0"))
        self.assertEqual(rows(found), [
            ("enter", 1, 0, 0, 0), ("param", 1, 1, 0, 1),
            ("enter", 2, 0, 0, 0), ("param", 2, 2, 1, 0),
            ("enter", 3, 0, 0, 0), ("param", 3, 3, 2, 0),
            ("leave", 3, 4, 3, 2), ("leave", 2, 5, 4, 1),
            ("enter", 4, 0, 0, 0), ("param", 4, 6, 5, 0),
            ("enter", 5, 0, 0, 0), ("param", 5, 7, 6, 0),
            ("leave", 5, 8, 7, 4), ("leave", 4, 9, 8, 1),
            ("leave", 1, 0, 9, 0)])
        self.assertEqual({e.fn for e in found if e.frame in (2, 4)}, {"lib.Owner(u8).get"})
        self.assertTrue(all(e.readonly for e in found if e.tag == "param"))

    def test_branches_inside_callees_multiply(self):
        found = run(
            define("fastcc void @unit.f(ptr nonnull %0, i1 %1)", "2:",
                   "call fastcc void @unit.g(ptr nonnull %0, i1 %1)",
                   "call fastcc void @unit.g(ptr nonnull %0, i1 false)", "ret void"),
            define("fastcc void @unit.g(ptr nonnull %0, i1 %1)", "2:",
                   "br i1 %1, label %3, label %4",
                   "3:", "store i8 1, ptr %0, align 1", "ret void",
                   "4:", "%5 = load i8, ptr %0, align 1", "ret void"))
        order = [[e.tag for e in path if e.tag in ("read", "write")] for path in found]
        self.assertEqual(order, [["write", "write"], ["write", "read"],
                                 ["read", "write"], ["read", "read"]])
        for path in found:
            self.assertEqual([e.frame for e in path if e.tag == "enter"], [1, 2, 3])
            handles = [e.dst for e in path if e.dst]
            self.assertEqual(handles, list(range(1, len(handles) + 1)))

    def test_offsets(self):
        found, = run(define(
            "fastcc void @unit.f(ptr nonnull %0)", "1:",
            "%2 = getelementptr inbounds [1 x i8], ptr %0, i64 3",
            "%3 = getelementptr inbounds i8, ptr %2, i64 0",
            "%4 = getelementptr inbounds [4 x i8], ptr %0, i64 2",
            "store i8 -1, ptr %3, align 1", "ret void"))
        self.assertEqual(rows(found)[2:], [
            ("offset", 1, 2, 1, 3), ("offset", 1, 3, 2, 0), ("offset", 1, 4, 1, 8),
            ("write", 1, 0, 3, 0), ("leave", 1, 0, 0, 0)])

    def test_pointer_slot_preserves_the_stored_handle(self):
        found, = run(define(
            "fastcc ptr @unit.f(ptr nonnull %0, i64 %1)", "2:",
            "%3 = alloca ptr, align 8", "%4 = alloca i64, align 8",
            "store ptr %0, ptr %3, align 8", "store i64 %1, ptr %4, align 8",
            "%5 = load ptr, ptr %3, align 8", "%6 = load i64, ptr %4, align 8",
            "store i8 7, ptr %5, align 1", "ret ptr %5"))
        self.assertEqual(rows(found), [
            ("enter", 1, 0, 0, 0), ("param", 1, 1, 0, 0), ("local", 1, 2, 0, 8),
            ("write", 1, 0, 2, 0), ("read", 1, 0, 2, 0), ("write", 1, 0, 1, 0),
            ("leave", 1, 0, 1, 0)])
        self.assertEqual([e.width for e in found if e.tag in ("local", "write", "read")], [8, 8, 8, 1])

    def test_phi_selects_the_taken_edge(self):
        found = run(define(
            "fastcc ptr @unit.f(ptr nonnull %0, ptr nonnull %1, i1 %2)",
            "3:", "br i1 %2, label %4, label %6",
            "4:", "%5 = getelementptr inbounds i8, ptr %0, i64 2", "br label %6",
            "6:", "%7 = phi ptr [ %5, %4 ], [ %1, %3 ]", "%8 = phi i8 [ 1, %4 ], [ 2, %3 ]",
            "store i8 %8, ptr %7, align 1", "ret ptr %7"))
        self.assertEqual([rows(path)[3:] for path in found], [
            [("offset", 1, 3, 1, 2), ("write", 1, 0, 3, 0), ("leave", 1, 0, 3, 0)],
            [("write", 1, 0, 2, 0), ("leave", 1, 0, 2, 0)]])

    def test_definition_may_be_printed_after_its_use(self):
        found, = run(define(
            "fastcc void @unit.f(ptr nonnull %0)",
            "1:", "br label %3",
            "2:", "store i8 0, ptr %4, align 1", "ret void",
            "3:", "%4 = getelementptr inbounds i8, ptr %0, i64 1", "br label %2"))
        self.assertEqual([e.tag for e in found], ["enter", "param", "offset", "write", "leave"])

    def test_scalars(self):
        found, = run(define(
            "zeroext i1 @unit.f(i8 zeroext %0, i32 %1, i64 %2, i1 zeroext %3)", "4:",
            "%5 = zext i8 %0 to i64", "%6 = add nuw i64 %5, %2", "%7 = trunc i64 %6 to i32",
            "%8 = xor i32 %7, %1", "%9 = icmp ult i32 %8, -1", "%10 = and i1 %9, %3",
            "%11 = xor i1 %10, true", "%12 = zext i1 %11 to i8", "%13 = trunc i8 %12 to i1",
            "ret i1 %13"))
        self.assertEqual([e.tag for e in found], ["enter", "leave"])

    def test_locals(self):
        found, = run(
            define("fastcc void @unit.f()", "0:",
                   "%1 = call fastcc ptr @unit.g()", "store i8 0, ptr %1, align 1", "ret void"),
            define("fastcc ptr @unit.g()", "0:", "%1 = alloca [4 x i8], align 1",
                   "%2 = getelementptr inbounds [1 x i8], ptr %1, i64 3",
                   "store i8 1, ptr %2, align 1",
                   "%3 = getelementptr inbounds [1 x i8], ptr %1, i64 3",
                   "%4 = load i8, ptr %3, align 1", "ret ptr %2"))
        # The escaping local is reported, not judged.
        self.assertEqual(rows(found)[2:], [
            ("local", 2, 1, 0, 4), ("offset", 2, 2, 1, 3), ("write", 2, 0, 2, 0),
            ("offset", 2, 3, 1, 3), ("read", 2, 0, 3, 0), ("leave", 2, 4, 2, 1),
            ("write", 1, 0, 4, 0), ("leave", 1, 0, 0, 0)])

    def test_uninitialized_reads(self):
        self.rejects("uninitialized local byte", define(
            "fastcc void @unit.f()", "0:", "%1 = alloca i8, align 1",
            "%2 = load i8, ptr %1, align 1", "ret void"))
        self.rejects("unit.g: .*uninitialized local byte", define(
            "fastcc void @unit.f()", "0:", "%1 = alloca [2 x i8], align 1",
            "store i8 0, ptr %1, align 1", "%2 = getelementptr inbounds i8, ptr %1, i64 1",
            "call fastcc void @unit.g(ptr nonnull %2)", "ret void"),
            define("fastcc void @unit.g(ptr nonnull %0)", "1:",
                   "%2 = load i8, ptr %0, align 1", "ret void"))
        self.rejects("uninitialized slot", define(
            "fastcc void @unit.f(i1 %0, ptr nonnull %1)",
            "2:", "%3 = alloca ptr, align 8", "br i1 %0, label %4, label %5",
            "4:", "store ptr %1, ptr %3, align 8", "br label %5",
            "5:", "%6 = load ptr, ptr %3, align 8", "ret void"))

    def test_path_budget_is_exact(self):
        self.assertEqual(len(run(diamonds(3))), 8)
        with patch.object(flow, "MAX_PATHS", 8):
            self.assertEqual(len(run(diamonds(3))), 8)
        with patch.object(flow, "MAX_PATHS", 7):
            self.rejects("more than 7 paths", diamonds(3))
        self.rejects("more than 1024 paths", diamonds(40))

    def test_step_budget_and_deep_calls(self):
        def chain(depth, calls):
            for i in range(depth):
                line = f"call fastcc void @unit.f{i + 1}()"
                yield define(f"fastcc void @unit.f{i}()", "0:", *[line] * calls, "ret void")
            yield define(f"fastcc void @unit.f{depth}()", "0:", "ret void")
        found, = run(*chain(1500, 1), symbol="unit.f0")
        self.assertEqual(len(found), 2 * 1501)
        with patch.object(flow, "MAX_STEPS", 1000):
            self.rejects("more than 1000 steps", *chain(40, 2), symbol="unit.f0")

    def test_unsupported_instructions(self):
        cases = {
            "store i8 undef, ptr %0, align 1": "unsupported instruction",
            "store volatile i8 0, ptr %0, align 1": "unsupported instruction",
            "store atomic i8 0, ptr %0 seq_cst, align 1": "unsupported instruction",
            "store i8 0, ptr @unit.global, align 1": "unsupported instruction",
            "%4 = load volatile i8, ptr %0, align 1": "unsupported instruction",
            "%4 = load i32, ptr %0, align 2": "unsupported alignment",
            "%4 = load ptr, ptr %0, align 8": "pointer access requires",
            "store ptr %1, ptr %0, align 8": "pointer access requires",
            "store i8 0, ptr %0, align 2": "unsupported alignment",
            "store i8 256, ptr %0, align 1": "constant out of range",
            "store i8 %2, ptr %0, align 1": "expected i8 at %2, found i64",
            "store i8 0, ptr %9, align 1": "expected ptr at %9, found no definition",
            "%4 = getelementptr inbounds [1 x i8], ptr %0, i64 %2": "not a nonnegative constant",
            "%4 = getelementptr inbounds [1 x i8], ptr %0, i64 -1": "not a nonnegative constant",
            "%4 = getelementptr inbounds [8 x i8], ptr %0, i64 4611686018427387904": "out of range",
            "%4 = getelementptr i8, ptr %0, i64 1": "unsupported instruction",
            "%4 = getelementptr inbounds i32, ptr %0, i64 1": "unsupported instruction",
            "%4 = ptrtoint ptr %0 to i64": "unsupported instruction",
            "%4 = icmp eq ptr %0, %1": "unsupported instruction",
            "%4 = udiv i64 %2, %2": "unsupported instruction",
            "%4 = add i24 1, 2": "unsupported instruction",
            "%4 = zext i64 %2 to i8": "bad cast width",
            "%4 = alloca i128, align 16": "unsupported instruction",
            "%4 = alloca [0 x i8], align 1": "empty local",
            "%0 = add i64 %2, 1": "duplicate register %0",
            "call void %0()": "indirect or unsupported call",
            "tail call fastcc void @unit.g(ptr nonnull %0)": "indirect or unsupported call",
            "call fastcc void @unit.g(ptr nonnull %0) #1": "indirect or unsupported call",
            "call void @llvm.memset.p0.i64(ptr nonnull align 1 %0, i8 undef, i64 1, i1 false)":
                "unsupported intrinsic",
            "call fastcc void @unit.g(ptr nonnull @unit.global)": "unsupported argument",
            "call fastcc void @unit.missing(ptr nonnull %0)": "no definition for callee unit.missing",
            "call fastcc void @unit.g(ptr readonly nonnull %0)": "does not match the signature",
            "call void @unit.g(ptr nonnull %0)": "does not match the signature",
            "%4 = call fastcc void @unit.g(ptr nonnull %0)": "result does not match its type",
        }
        callee = define("fastcc void @unit.g(ptr nonnull %0)", "1:", "ret void")
        head = "fastcc void @unit.f(ptr nonnull %0, ptr readonly nonnull %1, i64 %2)"
        for line, message in cases.items():
            with self.subTest(line=line):
                self.rejects(message, define(head, "3:", line, "ret void"), callee)
            with self.subTest(line=line, unreachable=True):
                self.rejects(message, define(head, "3:", "ret void", "99:", line, "ret void"), callee)

    def test_private_slots_cannot_escape(self):
        callee = define("fastcc void @unit.g(ptr nonnull %0)", "1:", "ret void")
        for line in ("call fastcc void @unit.g(ptr nonnull %1)", "store i8 0, ptr %1, align 1",
                     "%2 = getelementptr inbounds i8, ptr %1, i64 1"):
            with self.subTest(line=line):
                self.rejects("expected ptr at %1, found private ptr slot", define(
                    "fastcc void @unit.f()", "0:", "%1 = alloca ptr, align 8", line, "ret void"),
                    callee)
        self.rejects("pointer access requires", define(
            "fastcc void @unit.f()", "0:", "%1 = alloca i64, align 8",
            "%2 = load ptr, ptr %1, align 8", "ret void"))

    def test_unsupported_control_flow(self):
        head = "fastcc void @unit.f(i1 %0, ptr nonnull %1)"
        cases = {
            "unsupported terminator: unreachable": ["2:", "unreachable"],
            "unsupported terminator: ret i8 0": ["2:", "ret i8 0"],
            "expected i1 at %1": ["2:", "br i1 %1, label %3, label %4",
                                  "3:", "ret void", "4:", "ret void"],
            "single target": ["2:", "br i1 %0, label %3, label %3", "3:", "ret void"],
            "unresolved successor 9": ["2:", "br label %9"],
            "unsupported loop: 2 -> 2": ["2:", "br label %2"],
            "unsupported loop": ["2:", "br label %3", "3:", "br i1 %0, label %4, label %5",
                                 "4:", "br label %3", "5:", "ret void"],
            "switch": ["2:", "switch i1 %0, label %3 [", "i1 0, label %4", "]",
                       "3:", "ret void", "4:", "ret void"],
            "outside the entry block": ["2:", "br label %3",
                                        "3:", "%4 = alloca i8, align 1", "ret void"],
            "does not cover the predecessors": [
                "2:", "br i1 %0, label %3, label %4", "3:", "br label %4",
                "4:", "%5 = phi i8 [ 1, %3 ]", "ret void"],
            "unsupported phi": ["2:", "br label %3", "3:", "%4 = phi i8 [ undef, %2 ]", "ret void"],
            "%4 is undefined on a path through block 5": [
                "2:", "br i1 %0, label %3, label %5",
                "3:", "%4 = getelementptr inbounds i8, ptr %1, i64 1", "br label %5",
                "5:", "store i8 0, ptr %4, align 1", "ret void"],
            "duplicate label": ["2:", "ret void", "2:", "ret void"],
            "missing entry label": ["ret void"],
            "empty block": ["2:", "3:", "ret void"],
            "empty body": [],
        }
        for message, lines in cases.items():
            with self.subTest(message=message):
                self.rejects(message, define(head, *lines))

    def test_recursion(self):
        def calls(name, target):
            return define(f"fastcc void @{name}()", "0:", f"call fastcc void @{target}()", "ret void")
        self.rejects("recursive call: unit.f -> unit.f", calls("unit.f", "unit.f"))
        self.rejects("recursive call", calls("unit.f", "unit.g"), calls("unit.g", "unit.f"))

    def test_module_shape(self):
        body = define("fastcc void @unit.f(ptr nonnull %0)", "1:", "ret void")
        alias = "@f = alias void (ptr), ptr @unit.f\n"
        self.assertEqual(run(alias, body, symbol="f"), run(body))
        self.rejects("incompatible alias", alias.replace("(ptr)", "(i8)"), body, symbol="f")
        self.rejects("no matching export or definition", body, symbol="g")
        self.rejects("duplicate definition", body, body)
        self.rejects("unsupported definition", body.replace("private ", ""))
        self.rejects("unsupported definition", body.replace("#0", "#0 align 16"))
        for param in ("ptr %0", "ptr nonnull noalias %0", "i128 %0", "ptr nonnull %1"):
            with self.subTest(param=param):
                self.rejects("unsupported parameter", body.replace("ptr nonnull %0", param))
        with self.assertRaisesRegex(Unsupported, "unexpected target"):
            paths(body, "unit.f")

    def test_single_function_reference(self):
        alias = "@zag_selected = alias ptr, ptr @unit.zag_selected\n"
        ref = ("@unit.zag_selected = private unnamed_addr constant ptr "
               "getelementptr inbounds (i8, ptr @src.module.target, i64 0), align 8\n")
        self.assertEqual(selected_symbol(alias + ref), "src.module.target")
        for changed in [ref, alias, alias * 2 + ref, alias + ref * 2,
                        alias + ref.replace("i64 0", "i64 1")]:
            with self.subTest(reference=changed), self.assertRaises(Unsupported):
                selected_symbol(changed)


if __name__ == "__main__":
    unittest.main(verbosity=2)
