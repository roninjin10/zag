"""Wall clock smoke measurements. Every check includes capture and clean replay."""

import argparse
from math import ceil
from pathlib import Path
import platform
import shutil
import statistics
import subprocess
import tempfile
import time

root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser()
parser.add_argument("-n", type=int, default=5)
opts = parser.parse_args()
assert opts.n > 0
print(platform.platform(), platform.machine(), flush=True)
with tempfile.TemporaryDirectory() as d:
    path = Path(d)
    shutil.copytree(root / "examples", path, dirs_exist_ok=True)
    src = path / "start.zag"
    old = src.read_text()
    for label, args in [("build -c", ["build", "-c", "-o", path / "plain.o"]),
                        ("reflect edit", ["reflect"]), ("check", ["check"])]:
        ms = []
        for i in range(opts.n):
            src.write_text(old.replace("Hello, ", f"Edit {i}, ") if label == "reflect edit" else old)
            start = time.monotonic_ns()
            subprocess.run([root / "zag", *args, src], check=True, stdout=subprocess.DEVNULL)
            ms.append(round((time.monotonic_ns() - start) / 1000000))
        print(f"{label:14} n={len(ms)} median={statistics.median(ms)} "
              f"p95={sorted(ms)[ceil(.95*len(ms))-1]} max={max(ms)} ms", flush=True)
