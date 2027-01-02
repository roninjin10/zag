"""Stream trusted access records without assembling the entire IR in memory."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import tempfile
import zlib

from .air import digest
from .air_check import encoded
from .air_graph import _object
from .capture import require

VERSIONS = {f"zag.air-access.v{i}": i for i in range(2, 10)}
SCHEMAS = frozenset(VERSIONS)


def version(record):
    return VERSIONS.get(record.get("schema"), 0)


def decode(raw):
    record = json.loads(raw, object_pairs_hook=_object)
    require(isinstance(record, dict) and record.get("schema") in SCHEMAS and
            record.get("capturePoint") == "after-sema-before-legalize", "expected access AIR")
    return record


def directory_records(directory):
    for p in sorted(directory.iterdir()):
        require(p.suffix == ".json" and p.is_file() and not p.is_symlink(), "unexpected access file")
        raw = p.read_bytes()
        rec = decode(raw)
        require(digest(rec["name"].encode()) == p.stem, "wrong access file name")
        require(raw.endswith(b"\n") and raw.count(b"\n") == 1, "invalid access JSON line")
        yield raw, rec


def package(directory, output, *, target, revision, zig, adapter, roots):
    """Only used after the compiler has successfully completed."""
    header = dict(format="zag/access-stream/1", revision=revision, zig=zig,
                  target=target, adapter=adapter, roots=sorted(roots))
    h = hashlib.sha256()
    n = 0
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        data = Path(tmp)/"payload"
        with data.open("wb") as out, gzip.GzipFile(fileobj=out, mode="wb", compresslevel=3, mtime=0) as stream:
            start = encoded(header)
            stream.write(start)
            h.update(start)
            for raw, _ in directory_records(directory):
                stream.write(raw)
                h.update(raw)
                n += 1
            require(n, "empty access capture")
            stream.write(encoded(dict(count=n, sha256=h.hexdigest())))
        os.link(data, output)
    return n


def read(path, header):
    if path.is_dir():
        yield from directory_records(path)
        return
    try:
        with gzip.open(path, "rb") as stream:
            start = stream.readline()
            meta = json.loads(start, object_pairs_hook=_object)
            require(meta["format"] == "zag/access-stream/1" and
                    meta.keys() == {"format", "target", "zig", "revision", "adapter", "roots"},
                    "wrong access snapshot format")
            header.update(meta)
            h = hashlib.sha256(start)
            last = stream.readline()
            count = 0
            for line in stream:
                yield last, decode(last)
                h.update(last)
                last = line
                count += 1
            require(count and last == encoded(dict(count=count, sha256=h.hexdigest())),
                    "access snapshot digest or population mismatch")
    except (EOFError, zlib.error) as exc:
        raise ValueError("invalid or truncated access snapshot") from exc
