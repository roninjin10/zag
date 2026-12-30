# Edit a proof with watch

From a checkout with the [pinned tools](../README.md), copy the starter
so you can edit it freely.

```sh
out=$(mktemp -d)
cp examples/start.zag "$out/demo.zag"
echo "$out/demo.zag"
./zag watch "$out/demo.zag"
```

Open the printed path in your editor. Expect a goal named `wrapping`,
`kernel replay accepted 1` and `checked · session only`. Change
`a.add(b)` in the claim to `a.mul(b)` and save. Expect `pending`, a
diagnostic at the claim explaining why `z.refl` failed, and `failed`.
Restore the addition and save to see the claim checked again. Stop with
Ctrl-C. The scratch directory only contains your example.

The tag identifies the input snapshot. Each save invalidates the previous
result. `captured` means Zig produced the proof input and the named goals
still need checking. A failure, timeout or superseded edit gives no current
proof. Follow the latest tag through to a terminal result. The displayed
milliseconds start when watch detects the edit.

For a [separate Zig tree](projects.md) run
`./zag watch path/to/main.zag --zig-root path/to/project`. Watch follows
local runtime imports, embedded assets, nested proof libraries, installed
Zag policies and legacy `proof use` files. Deleting a dependency invalidates
the result. Saving the missing file triggers another check. Restart watch
after upgrading Zag or replacing toolchains.

## What a session checks

Every comptime edit runs Zig capture and proof generation in a new
workspace. Watch checks the captured file digests against the input graph,
polls for changes during both stages and rechecks the snapshot before
reporting. A superseded capture is cancelled. Superseding an active Lean
request discards that worker, so the next request pays startup again.

One Lean worker holds the fixed Zag model library and a separate Init
kernel environment. Each request elaborates the new subjects, statements
and proofs from the library baseline, with warnings treated as errors.
The worker passes the resulting module data in memory to the same replay
and audit code as [the build gate](../lib/Replay.lean). It replays all local
declarations, including the library, into the Init baseline, checks the
requested theorem types and audits their dependencies. Later requests
inherit no declarations from earlier edits. Legacy proof directives still
use a fresh `zag check` process for every edit.

Session results cover [the selected model claims](evidence.md) only.
Watch cannot publish an object or receipt. For a build or CI, run a
separate fresh check on the saved sources and require a zero exit status.

```sh
./zag check "$out/demo.zag" --emit-object "$out/demo.o" --record "$out/demo.json"
```

## Measure save-to-result latency

```sh
python3 tests/session.py
python3 tests/session_bench.py -n 7
```

The benchmark launches one watcher and waits for an initial successful
replay. It then times atomic saves of the starter through the matching
terminal output, including polling, CLI startup, Zig capture and any Lean
work. Failure rows include the diagnostic and failure marker. The harness
requires the expected replay count or diagnostic on each edit. To measure
a different checkout with the same harness, add
`--driver /path/to/checkout/zag`.

The 29 December 2026 run compared the watcher at
[`a0d8498`](https://github.com/roninjin10/zag/commit/a0d8498eb9199c770f68040af24bbe86bd6eef8b)
with the session changes applied to that same revision. Both runs used
the shared Apple M3 Max on arm64 macOS 27.2.1, Python 3.14.4, Zig 0.17.1,
Lean 4.35.0 and warm system caches. Times are milliseconds. With seven
samples per row the sample p95 is also the maximum.

| Starter edit | Previous median | Previous p95 | Session median | Session p95 |
| --- | ---: | ---: | ---: | ---: |
| Change a quantified bound, replay | 2091 | 2226 | 384 | 412 |
| Assert a false arithmetic result, diagnose | 1221 | 1874 | 324 | 333 |
| Use an unknown Zig proof step, diagnose | 340 | 1407 | 284 | 299 |
| Change the native greeting, replay | 2127 | 2183 | 378 | 387 |

Initial launch through first replay took 2546 ms and 2477 ms respectively
(one sample each). Only subsequent checks benefit from a warm worker.
The Zig error occurs before Lean, so it gains little from the worker.
These measurements miss a 150 ms feedback target. Larger policies and
induction proofs can take longer than a second. These are local watch
measurements. Release builds still perform fresh checks.
