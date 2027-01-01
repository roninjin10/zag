"""Regression replay of the pinned AIR fixture. Never used for live checks."""
import gzip
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from air_contracts import ROOT, replay
from compiler.air_check import stage, encoded
from compiler.air_graph import load
from compiler.air_proof import Proof
from compiler.comptime import plan_section
from compiler.regions import digest


def main(base, strict):
    data = ROOT / "examples" / "guillotine"
    raw = gzip.decompress((data / "air-v3.json.gz").read_bytes())
    records = json.loads(raw)
    assert encoded(records) == raw
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        shutil.copyfile(data / "Air.zag", work / "policy.zig")
        mode = b"\npub const check_arithmetic = true;\n" if strict else b""
        (work/"plan.zig").write_bytes((ROOT/"lib/Air.zag").read_bytes() + mode)
        subprocess.run(["zig", "build-obj", "plan.zig", "-OReleaseFast", "-fstrip", "-fllvm"],
                       cwd=work, check=True)
        units = plan_section((work / "plan.o").read_bytes())
        air = work / "air"
        air.mkdir()
        for name, record in records.items():
            (air / (digest(name.encode()) + ".json")).write_bytes(encoded(record))
        proof = Proof(check_arithmetic=strict)
        reached = set()
        entries = []
        for i, unit in enumerate(units):
            here = work / str(i)
            here.mkdir()
            files, _, roots = stage(base, here, unit)
            graph = load(air, files, roots)
            assert reached.isdisjoint(graph)
            reached.update(graph)
            entries.extend(roots)
            proof.graph(graph, unit["contracts"] or {})
        assert len(units) == 9 and len(entries) == 55 and len(reached) == 81
        assert reached == records.keys()
        assert len(proof.calls) == 72 and all(proof.calls.values())
        assert len(proof.loops) == 16 and all(min(v) > 0 for v in proof.loops.values())
        assert len(proof.goals) == (2255 if strict else 758)
        if strict:
            for kind in ("addition", "subtraction", "shift", "integer cast", "multiplication left", "division"):
                assert any(s["kind"] == kind for s in proof.sites)
            assert any(s["method"] == "evm_loop_ops.evm_mulmod" and
                       s["kind"].endswith("preservation") for s in proof.sites)
        assert any(s["kind"].startswith("initialized loop %125 preservation") for s in proof.sites)
        assert any(s["kind"] == "conditional return" and s["method"] == "evm_step.evm_run"
                   for s in proof.sites)
        result = replay(work, proof)
        assert result == f"kernel replay accepted {len(proof.goals)}"
        print("Pinned AIR fixture · 55 roots · 81 bodies · 72 calls · 16 loops · " + result)


if __name__ == "__main__":
    for strict in (False, True):
        main(Path(sys.argv[1]).resolve(strict=True), strict)
