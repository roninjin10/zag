"""Caller and allocation boundary checks against the upstream Zig module."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler import caller_contracts, pad_regions as pad, regions
from compiler.capture import Unsupported
from reservation_regions import evaluate


def read(raw):
    claims = []
    report = pad.analyze(raw, lambda *args: claims.append(args))
    files = {pad.PATH: raw}
    paths = dict.fromkeys(report["methods"], pad.PATH)
    pending = [(m, at, k, i, None) for i, (m, at, k, *_) in enumerate(claims)]
    bound = caller_contracts.bind(files, "pad", paths, pending, report["caller_contracts"])
    return report, claims, bound


class Padding(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = (project / pad.PATH).read_bytes()
        cls.report, cls.claims, cls.edges = read(cls.raw)

    def change(self, old, new):
        self.assertIn(old, self.raw)
        return self.raw.replace(old, new)

    def test_inventory_and_calls(self):
        paths = dict.fromkeys(self.report["methods"], pad.PATH)
        sites = [dict(file=pad.PATH, method=m, goals=[i]) for i, (m, *_) in enumerate(self.claims)]
        inventory = regions.inventory({pad.PATH: self.raw}, {"pad": dict(self.report, sources=paths)}, sites)
        self.assertEqual([d["name"] for d in inventory[pad.PATH]], ["dupe", "alloc", "free", pad.ARENA, pad.PAIR])
        self.assertTrue(all(d["mode"] == "obligations" for d in inventory[pad.PATH]))
        self.assertEqual([e["callee"] for e in self.edges], ["dupe", "dupe", "alloc", "free"])
        for e in self.edges:
            for i in e["goals"]:
                self.assertEqual(self.claims[i][:2], (e["caller"], e["line"]))
        raw = self.change(b"try dupe", b"try\n dupe")
        _, _, edges = read(raw)
        self.assertIn(b"dupe(", raw.splitlines()[edges[0]["line"] - 1])

    def test_request_before_allocator_success(self):
        self.assertEqual(pad.padding(self.raw), 33)
        fits = pad.request("size", 33)
        self.assertTrue(evaluate(fits, dict(size=pad.USIZE - 33)))
        self.assertFalse(evaluate(fits, dict(size=pad.USIZE - 32)))
        requests = [(fs, g) for _, _, k, fs, g in self.claims if k == "allocation size"]
        self.assertEqual(requests, [([f"size <= {pad.USIZE - 33}"], fits)] * 2)
        for e, n in zip(self.edges[:3], [3, 0, 2], strict=True):
            i, = e["goals"]
            self.assertEqual(self.claims[i][3:], ([], pad.request(str(n), 33)))
        _, claims, edges = read(self.change(b"0x7F, 0x01", b"0x7F, 0x01, 0x02, 0x03"))
        self.assertEqual(claims[edges[2]["goals"][0]][-1], pad.request("4", 33))

    def test_all_formulas_at_boundaries(self):
        for m, _, k, facts, goal in self.claims:
            regions.Obligation.make(facts, goal)
            for n in [0, 1, pad.USIZE - 33]:
                if m in (pad.ARENA, pad.PAIR):
                    n = 0 if k.startswith("empty") else 3 if m == pad.ARENA else 2
                env = dict(size=n, src=pad.USIZE - n, offset=32, length=n, extent=n+33,
                           base=pad.USIZE - n - 33, index=n+32 if m in (pad.ARENA, pad.PAIR) else n-1)
                if n == 0 and k == "copy read address":
                    continue  # No source byte exists.
                self.assertTrue(all(evaluate(f, env) for f in facts), (m, k, facts))
                self.assertTrue(evaluate(goal, env), (m, k, goal))

    def test_changed_ranges_produce_failed_goals(self):
        for old, new, kind in [
            (b"usize = 33", b"usize = 32", "PUSH32 data and STOP"),
            (b"usize = 33", b"usize = 0", "sentinel in initialized suffix"),
            (b"@memcpy(padded[0", b"@memcpy(padded[1", "copy equal lengths"),
            (b"code.len..], 0", b"code.len..], 1", "pad byte value"),
            (b"code.len..], 0", b"code.len..], 1", "observed fill"),
            (b"code.len :0", b"code.len :1", "sentinel matches fill"),
            (b"return padded[0", b"return padded[1", "matching length"),
            (b"code.ptr[0 ..", b"code.ptr[1 ..", "free exact allocation"),
            (b"empty.ptr[0]", b"empty.ptr[33]", "empty pad read"),
        ]:
            with self.subTest(kind=kind):
                raw = self.change(old, new)
                _, claims, _ = read(raw)
                n = 0 if kind == "empty pad read" else 2
                env = dict(size=n, length=1 if kind == "matching length" else n,
                           index=n, extent=n + pad.padding(raw), base=1)
                self.assertTrue(any(k == kind and all(evaluate(f, env) for f in facts) and not evaluate(goal, env)
                                    for _, _, k, facts, goal in claims))

    def test_unmodeled_control_flow_and_access_rejected_atomically(self):
        for old, new in [
            (b"try arena.alloc", b"arena.alloc"),
            (b"try allocator.alloc", b"allocator.alloc"),
            (b"code.len + len", b"code.len + 1"),
            (b"@memcpy(padded[0..code.len], code);", b""),
            (b"@memset(padded[code.len..], 0);", b""),
            (b"code.len :0", b"code.len"),
            (b"defer arena.deinit();", b""),
            (b"try dupe", b"dupe"),
            (b"try alloc(std", b"alloc(std"),
            (b"defer free(std.testing.allocator, copy);", b""),
            (b"defer free", b"defer free(std.testing.allocator, copy); defer free"),
            (b"defer free(std.testing.allocator", b"defer free(other"),
            (b"defer free(std.testing.allocator, copy);", b"defer free(std.testing.allocator, code);"),
            (b"copy.len + len", b"copy.len + 34"),
            (b"0x60", b"undefined"),
            (b"test \"alloc", b"test \"other"),
            (b"empty.ptr[0]", b"empty.ptr[0] + 1"),
        ]:
            with self.subTest(old=old, new=new):
                seen = []
                with self.assertRaises(Unsupported):
                    pad.analyze(self.change(old, new), lambda *c: seen.append(c))
                self.assertEqual(seen, [])
        with self.assertRaises(Unsupported):
            read(self.raw + b"fn extra() void {}")


if __name__ == "__main__":
    project = Path(sys.argv.pop(1))
    unittest.main(verbosity=2)
