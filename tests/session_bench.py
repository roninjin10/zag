"""Time actual atomic editor saves through watch's terminal status, including polling."""
import argparse
from math import ceil
from pathlib import Path
import platform
import statistics
import tempfile

from session import ROOT, ZAG, Watch


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("-n", type=int, default=7)
    p.add_argument("--driver", type=Path, default=ZAG)
    opts = p.parse_args()
    if opts.n < 1:
        p.error("expected -n >= 1")
    print(platform.platform(), platform.machine(), flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp) / "start.zag"
        original = (ROOT / "examples/start.zag").read_text()
        source.write_text(original)
        watch = Watch(source, driver=opts.driver.resolve())
        try:
            _, ms = watch.result("checked", "kernel replay accepted 1")
            print(f"startup {ms} ms", flush=True)
            for label, before, after, status, marker in [
                ("claim edit", "a.lt(limit)", "a.lt(z.num({}))", "checked", "kernel replay accepted 1"),
                ("proof error", "a.add(b)", "a.mul(b).add(z.num({}))", "failed", "proof not established"),
                ("comptime error", "z.refl", "z.noStep{}", "failed", "comptime evaluation failed"),
                ("runtime edit", "Hello, ", "Edit {}, ", "checked", "kernel replay accepted 1"),
            ]:
                samples = []
                for i in range(opts.n):
                    assert original.count(before) == 1
                    _, elapsed = watch.edit(source, original.replace(before, after.format(i+1)), status, marker)
                    samples.append(elapsed)
                print(f"{label:14} n={opts.n} median={statistics.median(samples)} "
                      f"p95={sorted(samples)[ceil(.95*opts.n)-1]} max={max(samples)} ms", flush=True)
        finally:
            watch.close()


if __name__ == "__main__":
    main()
