"""Exercise cache capture, call provenance and failing arithmetic mutations."""
from collections import Counter
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler import cache_regions as cache, caller_contracts, pad_regions, regions
from compiler.capture import Unsupported
from reservation_regions import evaluate


def read(raw, pad):
    claims = []
    report = cache.analyze(raw, lambda *c: claims.append(c), pad)
    paths = dict.fromkeys(report["methods"], cache.PATH)
    pending = [(m, line, k, i, None) for i, (m, line, k, *_) in enumerate(claims)]
    edges = caller_contracts.bind({cache.PATH: raw}, "cache", paths, pending, report["caller_contracts"])
    return dict(report, sources=paths), claims, edges


class Cache(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = (project / cache.PATH).read_bytes()
        cls.pad = (project / pad_regions.PATH).read_bytes()
        cls.report, cls.claims, cls.edges = read(cls.raw, cls.pad)

    def change(self, old, new):
        self.assertIn(old, self.raw)
        return self.raw.replace(old, new)

    def test_methods_and_call_sites(self):
        methods = ["init", "deinit", "fingerprint", "resolve", "resolveInSet", "clearSlot",
                   "ensureSets", "selectWay", "evictForBudget", "insert"]
        sites = [dict(file=cache.PATH, method=m, goals=[i]) for i, (m, *_) in enumerate(self.claims)]
        inv = regions.inventory({cache.PATH: self.raw}, {"cache": self.report}, sites)
        self.assertEqual([d["name"] for d in inv[cache.PATH] if d["mode"] == "obligations"], methods)
        self.assertEqual(Counter(e["callee"] for e in self.edges),
                         dict(clearSlot=3, fingerprint=1, resolveInSet=1, insert=1, selectWay=1, evictForBudget=1))
        for edge in self.edges:
            for i in edge["goals"]:
                self.assertEqual(self.claims[i][:2], (edge["caller"], edge["line"]))
        self.assertTrue(any("loans" in s for s in self.report["external_preconditions"]))

    def test_success_facts_both_paths(self):
        facts = cache.result(self.raw, self.pad)
        self.assertEqual(facts, ["size > 0", "size <= 24576", "length == size", "extent == size + 33",
                                 f"base + extent <= {cache.USIZE}", "fill == 0"])
        for method in ("resolveInSet", "insert"):
            self.assertEqual([g for m, _, k, _, g in self.claims if m == method and k == "padded result " + g],
                             facts)
        changed = cache.result(self.change(b"24_576", b"16_384"), self.pad.replace(b"usize = 33", b"usize = 40"))
        self.assertIn("size <= 16384", changed)
        self.assertIn("extent == size + 40", changed)

    def test_boundary_witnesses(self):
        for m, line, k, facts, goal in self.claims:
            regions.Obligation.make(facts, goal)
            for n in ([129, cache.USIZE // 2] if m == "fingerprint" else [1, 24576]):
                total = 2**20 - n if m == "insert" else 2**20
                env = dict(fill=0, stored_fill=0, size=n, length=n, stored=n, extent=n+33, base=cache.USIZE-n-33,
                           src=cache.USIZE-n, index=n-1, offset=32, span=n-32, row=63, col=3,
                           pos=255, scanned=255, probes=3, hand=3, needed=n, count=cache.USIZE-1,
                           total=0 if m == "deinit" else total, remaining=0, rows=64,
                           others=total-n if m == "clearSlot" else total)
                self.assertTrue(all(evaluate(f, env) for f in facts), (m, line, k, facts))
                self.assertTrue(evaluate(goal, env), (m, line, k, goal))

        # Exercise the wrap and every transition between adjacent sets.
        checks = {"cursor addition", "next cursor", "eviction set", "remainder subtraction", "eviction way"}
        cursor = {k: (fs, g) for _, _, k, fs, g in self.claims if k in checks}
        self.assertEqual(set(cursor), checks)
        for pos in range(256):
            env = dict(pos=pos, row=pos // 4, col=pos % 4)
            for kind, (facts, goal) in cursor.items():
                self.assertTrue(all(evaluate(f, env) for f in facts), (kind, pos))
                self.assertTrue(evaluate(goal, env), (kind, pos))

    def test_source_operands_change_goals(self):
        for old, new, kind, extra in (
            (b"24_576", b"65_536", "slot length fits u16", dict(size=65536)),
            (b"ways: usize = 4", b"ways: usize = 3", "probe way", dict(hand=3)),
            (b"set_idx >= num_sets", b"set_idx > num_sets", "lookup set", dict(row=64)),
            (b"num_sets - 1", b"num_sets - 0", "masked set", dict(row=64)),
            (b"&set.slots, 0..", b"&set.slots, 1..", "empty way", dict(col=3)),
            (b"@memcpy(raw[0", b"@memcpy(raw[1", "copy equal lengths", {}),
            (b"raw[code.len..], 0", b"raw[code.len..], 1", "zero padding", {}),
            (b"raw[code.len..], 0", b"raw[code.len..], 1", "padded result fill == 0",
             dict(fill=1, stored_fill=0, row=0)),
            (b"code.len :0", b"code.len :1", "sentinel value", {}),
            (b"u8 = raw[0", b"u8 = raw[1", "slot logical length", dict(length=1)),
            (b"free(buf.ptr[0", b"free(buf.ptr[1", "free exact allocation", {}),
            (b"> max_bytes) return null", b"< max_bytes) return null", "updated total", dict(total=2**20)),
            (b"code[q2 .. q2 + 32]", b"code[q2 .. q2 + 80]", "window extent",
             dict(size=129, span=97, src=0)),
        ):
            with self.subTest(kind=kind):
                _, claims, _ = read(self.change(old, new), self.pad)
                env = dict(size=2, stored=2, length=2, extent=35, base=0)
                env.update(extra)
                self.assertTrue(any(k == kind and all(evaluate(f, env) for f in fs) and not evaluate(g, env)
                                    for _, _, k, fs, g in claims))
        _, claims, _ = read(self.raw, self.pad.replace(b"usize = 33", b"usize = 32"))
        env = dict(size=1, extent=33, base=0)
        self.assertTrue(any(k == "PUSH32 data and STOP" and all(evaluate(f, env) for f in fs)
                            and not evaluate(g, env) for _, _, k, fs, g in claims))

    def test_unmodeled_paths_rejected_before_emission(self):
        for old, new in (
            (b"evm.Database.code_pad_len", b"1"),
            (b"len: u16", b"len: u8"),
            (b"hand: u2", b"hand: u3"),
            (b"slot.len == code.len", b"slot.len >= code.len"),
            (b".padded = buf", b".padded = code"),
            (b".padded = padded", b".padded = code"),
            (b"self.clearSlot(slot);", b""),
            (b"slot.* = .{};", b""),
            (b"pos % ways", b"pos / ways"),
            (b"buf.len + pad_len", b"buf.len"),
            (b"code.len + pad_len", b"code.len + 1"),
            (b"@memset(raw[code.len..], 0);", b""),
            (b"error.OutOfMemory => return null", b"error.OutOfMemory => unreachable"),
            (b".bytes = copy", b".bytes = code"),
            (b"return copy;", b"self.clearSlot(slot); return copy;"),
            (b"return copy;", b"return raw;"),
        ):
            with self.subTest(old=old):
                raw = self.change(old, new)
                seen = []
                with self.assertRaises(Unsupported):
                    cache.analyze(raw, lambda *c: seen.append(c), self.pad)
                self.assertFalse(seen)
                with self.assertRaises(Unsupported):
                    cache.result(raw, self.pad)


if __name__ == "__main__":
    project = Path(sys.argv.pop(1))
    unittest.main(verbosity=2)
