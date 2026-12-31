"""Guillotine pool source, control-flow and owner-translation regressions."""
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler.capture import Unsupported
from compiler.pool_regions import analyze, POOL


def read(raw):
    vcs = []
    report = analyze(raw, lambda *vc: vcs.append(vc))
    return json.loads(json.dumps(report)), vcs


class PoolRegions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = (project / POOL).read_bytes()
        cls.report, cls.vcs = read(cls.raw)

    def test_source_coverage(self):
        self.assertCountEqual(self.report["methods"], [
            "FrameMemoryPool", "held", "init", "deinit", "destroy", "destroyAt",
            "hasFree", "adopt", "acquire", "release", "trim",
        ])
        self.assertEqual(set(self.report["methods"]), {row[0] for row in self.vcs})
        self.assertTrue(self.report["external_preconditions"])
        self.assertTrue(self.report["limits"])
        lines = self.raw.decode().split("\ntest ", 1)[0].splitlines()
        access_lines = [i for i, line in enumerate(lines, 1)
                        for _ in range(line.partition("//")[0].count("self.buffers.items["))]
        proofs = [line for _, line, kind, _, _ in self.vcs
                  if kind.endswith("_bytes") and kind not in {"deinit_read_bytes", "append_bytes"}]
        self.assertCountEqual(proofs, access_lines)
        self.assertEqual(sum(k == "append_bytes" for _, _, k, _, _ in self.vcs), 2)

    def test_oom_accounts_for_each_resource(self):
        exits = self.report["resource_exits"]
        self.assertEqual({k: v["actions"] for k, v in exits.items() if k.endswith("_oom")}, {
            "acquire_table_oom": {},
            "acquire_slot_oom": {},
            "acquire_map_oom": {"errdefer": ["slot"]},
            "adopt_table_oom": {"unmap": ["reservation"]},
            "adopt_slot_oom": {"unmap": ["reservation"]},
        })
        balances = {kind: goal for _, _, kind, facts, goal in self.vcs if "granted == retired + count" in facts}
        for branch, path in exits.items():
            consumed = [asset for action in path["actions"].values() for asset in action]
            self.assertCountEqual(consumed, path["assets"])
            for asset in ("slot", "reservation"):
                self.assertIn(f"{branch}_{asset}_balance", balances)
        self.assertEqual(balances["acquire_map_oom_slot_balance"], "granted + 1 == retired + 1 + count")
        self.assertEqual(balances["adopt_published_reservation_balance"], "granted + 1 == retired + 0 + count + 1")
        self.assertEqual(balances["destroy_slot_balance"], "granted + 0 == retired + 1 + (count - 1)")

    def test_owner_relations(self):
        # Decode the generated guards selecting the old owner for each new
        # index. Compare to concrete sequential stores for all small pools.
        def owners(method, count, live, at, length):
            branches = [(facts, goal.removesuffix(" < count"))
                        for name, _, kind, facts, goal in self.vcs if name == method and kind == "owner_exists"]
            result = []
            for i in range(length):
                env = {"i": i, "at": at, "last": live - 1, "(count - 1)": count - 1}
                def enabled(fact):
                    if fact.startswith("i == "):
                        return i == env[fact[5:]]
                    if fact.startswith("i != "):
                        return i != env[fact[5:]]
                    return True
                selected = [env[expr] for guards, expr in branches if all(map(enabled, guards))]
                self.assertEqual(len(selected), 1)
                result.extend(selected)
            return result

        for count in range(1, 9):
            for live in range(count + 1):
                for at in range(count):
                    original = list(range(count))
                    if at < live:
                        original[at], original[live-1] = original[live-1], original[at]
                        self.assertEqual(owners("release", count, live, at, count), original)
                    else:
                        original[at] = original[-1]
                        self.assertEqual(owners("destroyAt", count, live, at, count-1), original[:-1])
        for name in ("release", "destroyAt"):
            self.assertTrue(any(m == name and k == "unique_owner" for m, _, k, _, _ in self.vcs))

    def test_lifetime_and_loop_paths(self):
        kinds = {kind: (facts, goal) for _, _, kind, facts, goal in self.vcs}
        self.assertIn("at >= live", kinds["removed_unreachable"][0])
        self.assertIn("owner != at", kinds["search_preserve"][0])
        self.assertIn("cursor > live", kinds["trim_free"][0])
        self.assertEqual(kinds["removed_cursor"][1], "at <= count - 1")
        self.assertIn("held > keep", kinds["decommit_prefix"][0])
        self.assertEqual(kinds["decommit_prefix"][1], "keep < reserve")
        self.assertEqual(kinds["all_destroyed"][1], "i == count")
        self.assertEqual(kinds["not_destroyed"][1], "prior != i")
        lines = self.raw.decode().splitlines()
        calls = {line for _, line, kind, _, _ in self.vcs if kind == "destroy_free"}
        self.assertEqual(calls, {i for i, text in enumerate(lines, 1) if "self.destroyAt(" in text})

    def test_control_and_sizes_come_from_input(self):
        for old, new, method, kind, expected in [
            (b"memory_limit + 1,", b"memory_limit + 2,", "FrameMemoryPool", "reserve_arithmetic",
             "limit + 2 + granule - 1 <= 18446744073709551615"),
            (b"max_retained_buffers = 8;", b"max_retained_buffers = 4;", "adopt", "retain_bound",
             "count + 1 - live <= 4"),
            (b"while (index > self.in_use)", b"while (index != self.in_use)", "trim", "trim_free",
             "cursor != live"),
            (b"index -= 1;", b"index -= 2;", "release", "search_preserve", "at == cursor - 2"),
            (b"self.in_use += 1;", b"self.in_use += 2;", "acquire", "reuse_live_prefix", "live + 2 <= count"),
            (b"self.allocator, 1) catch", b"self.allocator, 2) catch", "adopt", "append", "count + 2 <= room"),
            (b"const last = self.buffers.items.len - 1;", b"const last = self.buffers.items.len - 2;",
             "destroyAt", "exactly_one_removed", "(count - 2) + 1 == count"),
        ]:
            with self.subTest(change=new):
                _, vcs = read(self.raw.replace(old, new))
                self.assertNotEqual(vcs, self.vcs)
                self.assertTrue(any(expected in facts + [goal] for m, _, k, facts, goal in vcs
                                    if m == method and k == kind))

    def test_unknown_effects_rejected_before_emission(self):
        for old, new in [
            (b"errdefer self.allocator.destroy(slot);", b""),
            (b"owned.unmap();", b""),
            (b"slot.reservation.unmap();", b"discard(slot);"),
            (b"self.destroy(slot);", b"self.destroy(slot); observe(slot);"),
            (b"self.buffers.items[last_in_use] = slot;", b""),
            (b"if (&slot.reservation.list != buffer)", b"if (true)"),
            (b"self.buffers.items.len = last;", b"self.buffers.items.len = index;"),
            (b"slot.reservation.list.items.len = 0;", b""),
            (b"Reservation.map(reserve)", b"Reservation.map(0)"),
            (b"slot.reservation.decommit(keep)", b"slot.reservation.decommit(held)"),
            (b"std.ArrayList(*Slot)", b"std.ArrayList(Slot)"),
        ]:
            with self.subTest(change=old):
                seen = []
                with self.assertRaises(Unsupported):
                    analyze(self.raw.replace(old, new), lambda *vc: seen.append(vc))
                self.assertEqual(seen, [])

    def test_comments_and_declarations(self):
        _, vcs = read((b"// slot.reservation.unmap();\n" + self.raw).replace(b"\n", b"\r\n"))
        self.assertEqual(vcs, [(m, line + 1, k, fs, g) for m, line, k, fs, g in self.vcs])
        with self.assertRaises(Unsupported):
            read(self.raw + b"\npub fn unrelated() void {}")


if __name__ == "__main__":
    project = Path(sys.argv.pop(1))
    unittest.main(verbosity=2)
