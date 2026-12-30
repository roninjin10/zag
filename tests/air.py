"""Additional tests requiring the patched Zig compiler on PATH."""

import json
import os
from pathlib import Path
import shutil
import tempfile
from check import ROOT, ZAG, command
from compiler.air import admit, digest
from compiler.capture import Unsupported


def main(tmp, stock):
    assert "Patched Zig exported AIR" in command(ZAG, "doctor", "--air")
    command(ZAG, "doctor", "--air", env=stock, fails="Stock Zig cannot export AIR")
    src = tmp / "air.zag"
    shutil.copytree(ROOT / "examples/legacy", tmp, dirs_exist_ok=True)
    obj, receipt = tmp / "air.o", tmp / "air.json"
    print(command(ZAG, "check", src, "--emit-object", obj, "--record", receipt))
    assert set(json.loads(receipt.read_text())["air"]) == {"plus", "pipeline", "copy"}
    plain = tmp / "plain.o"
    command(ZAG, "build", src, "-c", "-o", plain, env=stock)
    assert obj.read_bytes() == plain.read_bytes()
    command(ZAG, "check", src, env=stock, fails="semantic-export")
    command("cc", obj, "-o", tmp / "program")
    assert "pipeline passed" in command(tmp / "program")

    raw = src.read_bytes().split(b"proof use")[0]
    unit = tmp / "unit.zig"
    unit.write_bytes(raw)
    capture = tmp / "air"
    capture.mkdir()
    command("zig", "build-obj", unit, "-fllvm", "-OReleaseFast", "-fstrip",
            "-fno-incremental", "-fomit-frame-pointer", "-mcpu", "baseline",
            "-target", "aarch64-macos.15.0...15.0", "--semantic-export=" + str(capture),
            "-femit-bin=" + str(tmp / "fresh.o"))
    assert admit(capture, "plus", raw)[1] == json.loads(receipt.read_text())["air"]["plus"]
    try:
        admit(capture, "plus", raw + b"\n")
    except Unsupported as e:
        assert "source mismatch" in str(e)
    else:
        raise AssertionError("stale AIR record accepted")

    path = capture / (digest(b"unit.copy") + ".json")
    original = json.loads(path.read_text())
    assert admit(capture, "copy", raw)[1] == json.loads(receipt.read_text())["air"]["copy"]
    branch = next(i for i in original["instructions"] if i["tag"] == "cond_br")
    branch["elseBody"] = [next(i["index"] for i in original["instructions"]
                               if i["payloadVisited"] is False)]
    path.write_text(json.dumps(original))
    try:
        admit(capture, "copy", raw)
    except Unsupported as e:
        assert "unavailable AIR payload" in str(e)
    else:
        raise AssertionError("unvisited AIR payload accepted")

    old = src.read_text()
    src.write_text(old.replace("i < n", "i <= n"))
    command(ZAG, "check", src, fails="lean failed")
    src.write_text(old.replace("*% (a -% b)", "*% (a +% b)"))
    command(ZAG, "check", src, fails="lean failed")
    src.write_text(old.replace("*% (a -% b)", "^ (a -% b)"))
    command(ZAG, "check", src, fails="unsupported scalar AIR")
    # The primary version generates symbolic expressions at Zag comptime.
    # Keep the direct scalar and full-handler theorems above as separate checks.
    src = ROOT / "examples/air.zag"
    report = command(ZAG, "check", src, "--emit-object", tmp / "new.o")
    print(report)
    assert "kernel replay accepted 7" in report
    assert "allHandlers" in report
    assert (tmp / "new.o").read_bytes() == plain.read_bytes()
    command(ZAG, "check", src, env=stock, fails="semantic-export")
    fresh = tmp / "primary"
    shutil.copytree(ROOT / "examples", fresh)
    decoder = fresh / "Decode.zag"
    decoder.write_text(decoder.read_text().replace("f.is(i, .sub)", "f.is(i, .mul)"))
    command(ZAG, "check", fresh / "air.zag", "--emit-object", tmp / "bad.o",
            fails="pipeline: proof not established")
    assert not (tmp / "bad.o").exists()
    print("AIR checks passed")


if __name__ == "__main__":
    stock = dict(os.environ, PATH=os.environ["STOCK_ZIG_DIR"] + os.pathsep + os.environ["PATH"])
    with tempfile.TemporaryDirectory() as work:
        main(Path(work), stock)
