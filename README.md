# Zag

**Zag lets you prove memory safety properties of Zig code at compile time.**
You define which reads and writes are legal, then prove your code obeys
those rules, all in Zag. The proof phase is optional and adds no runtime
overhead.

Take this simplified version of [Guillotine's byte copy](examples/guillotine/ops.zag).
For **every 64-bit length `n`**, the proof establishes three things about
the loop in its [memory model](examples/guillotine/Frame.zag).

- It reads only from `src[0..n]` and writes only to `dst[0..n]`.
- It copies every byte correctly and leaves all other destination bytes unchanged.
- When `n = 0`, it touches neither buffer.

```zig
export fn moveBytes(dst: [*]u8, src: [*]const u8, n: usize) void {
    var i: usize = 0;
    while (i < n) : (i += 1) {
        dst[i] = src[i];
    }
}

proof comptime (moveBytes) {
    return &.{
        @import("zag/ByteLoop").prove(code.moveBytes, @import("Frame.zag"){}),
    };
}
```

[Frame.zag](examples/guillotine/Frame.zag) rejects any access outside the
permitted ranges. [ByteLoop](lib/ByteLoop.zag) proves by induction that
the loop completes under those rules. Zag checks the function's unoptimized
LLVM representation captured from the **same compilation** that produces
the native object.

The caller must supply valid, initialized, non-overlapping buffers of at
least `n` bytes and ensure valid pointer arithmetic. The proof covers the
modeled function. Callers, compiler optimizations and native execution
remain [outside its scope](docs/evidence.md).

## Run the memory safety proof

Use Apple Silicon macOS 15 or newer, Command Line Tools (`cc`), Python 3.12+
and Zig **0.17.1**. Proof checking also needs Lean **4.35.0** as a backend.
The [installation guide](docs/install.md) covers tool selection, offline
installation, upgrades and rollback. Only build trusted projects.

Clone the public repository over HTTPS without signing in to GitHub.
These commands install Zag in a temporary folder and check the full example.

```sh
git clone https://github.com/roninjin10/zag.git
cd zag
out=$(mktemp -d)
python3 tools/install.py --prefix "$out/tools"
export PATH="$out/tools/bin:$PATH"
zag doctor
zag check examples/guillotine/ops.zag
```

Look for `copyAndFrame` and `kernel replay accepted 3`. The other two
claims count reads and writes and verify a separate word-count function.
To check the shorter example above, save it as `copy.zag` beside
`examples/guillotine/Frame.zag` and run `zag check examples/guillotine/copy.zag`.

## See what a test can miss

In the same shell, create a standalone project and run a checked build.

```sh
zag init "$out/counter"
(
  cd "$out/counter" &&
    zag build main.zag --checked -o app &&
    ./app
)
```

Expect `kernel replay accepted 1` and `Two half turns landed on zero.`
In `$out/counter/main.zag`, change `position +% distance` to
`position -% distance`. Run `zag run "$out/counter/main.zag"`. Two half
turns still land on zero, so the example passes. Run
`zag check "$out/counter/main.zag"`. The claim about **every** pair of
inputs now fails. Restore `+%` and check again.

Run `zag guide` for the [offline walkthrough](docs/learn.md), `zag guide authoring` for the proof API or `zag guide projects` to attach a driver to a Zig tree. The installer keeps the guides and all seven example projects with the selected revision. Try `zag init "$out/packet" --example packet` to work with nested Zig imports.

The commands below use the checkout directly. For a quick first look,
`./zag run examples/start.zag` prints `Hello, Zag!` and
`./zag reflect examples/start.zag` shows the captured `.op = .add`.
Runtime builds need no proof tools or network. Reflection runs comptime
without checking the claim.

## Check an existing Zig module

[The packet example](examples/project/main.zag) imports an ordinary Zig
module and proves a cost contract for its public transfer function. Neither
Zig source file imports Zag. The proof uses the bundled `zag/ByteLoop`
library and a [local policy](examples/project/Budget.zag).

```sh
out=$(mktemp -d)
./zag build examples/project/main.zag --checked -o "$out/packet" --record "$out/check.json"
"$out/packet"
./zag check examples/project/main.zag --against "$out/check.json" --json
```

Expect `Packet copied.` and an accepted JSON result. Use `--zig-root DIR`
to resolve runtime imports from an existing project outside the proof folder.
The optional checked build compiles the runtime once, replays the proof,
links that object privately and publishes only to a new path. Ordinary
`build` and `run` erase proofs. See [the project guide](docs/projects.md)
and [an attached driver for unmodified Guillotine source](examples/guillotine/README.md).

## Check a transformation on every pixel

```sh
./zag init "$out/pixels" --example pixel
./zag check "$out/pixels/swap.zag" "$out/pixels/rotate.zag"
```

The [pixel walkthrough](docs/pixel.md) shows how to prove a permutation
on a symbolic heap. Check just four channels or prove the frame at every
address. Tighten the access policy and see why writing alpha back unchanged
can still be rejected. Read it offline with `zag guide pixel`.

## Write a policy

Start with the [Zag author guide](docs/authoring.md). It walks through a new state machine, induction, a failing policy and a repair. The [proof library](lib/proof.zig) is ordinary Zig code. The [standalone policies](examples/policies/README.md) are two-file examples that you can copy into a clean directory.

```sh
./zag check examples/guillotine/ops.zag
./zag check examples/guillotine/relay.zag
./zag check examples/guillotine/costs.zag
./zag check examples/arena.zag
./zag check examples/gas.zag
./zag check examples/hello.zag
```

| Program | What to inspect | Expected replay count |
| --- | --- | ---: |
| [Guillotine excerpts](examples/guillotine/README.md) | Actual inlined copy and word count. Verify every byte, framing, traffic and rounding. | 3 |
| [Relay](examples/guillotine/Handshake.zag) | A write must consume the pending byte at the next index. | 1 |
| [Tariffs](examples/guillotine/costs.zag) | One generic Zag model, two differently priced interpretations of a loop. | 2 |
| [Arena](examples/arena.zag) | Same returned graph, different root liveness between writes. | 3 |
| [Gas](examples/gas.zag) | Batching preserves committed results. One unit of gas distinguishes discarded frames. | 2 |
| [Hello](examples/hello.zag) | Copy contracts and a Zag interpreter for a small AArch64 leaf. | 3 |

Use `./zag watch examples/guillotine/relay.zag` during edits. It follows nested imports, cancels obsolete checks and [keeps a checker session warm](docs/performance.md). Each saved proof gets a new replay. Use a separate checked build to publish an artifact. Stop with Ctrl-C. A failed proof means the claim was not established. It can also mean the procedure needs a lemma.

## Gate a build

```sh
out=$(mktemp -d)
./zag check examples/start.zag --emit-object "$out/hello.o" --record "$out/build.json" &&
  cc "$out/hello.o" -o "$out/hello" && "$out/hello"
./zag check examples/start.zag --against "$out/build.json"
./zag build examples/start.zag -c -o "$out/plain.o"
cmp "$out/hello.o" "$out/plain.o"
```

Expect a greeting, a successful replay and silent `cmp`. Use a fresh path for each output and check the exit status. The object comes directly from capture. A separate proof-only compilation generates proof data and adds no bytes to it. The gate rechecks inputs and publishes the captured object only after kernel replay. Existing files block publication. A receipt detects changes locally and `--against` always replays. Keep the source, receipt and test logs together. Remove only your scratch outputs when done.

In CI, run `./zag check examples/start.zag examples/project/main.zag --json`.
The [project report](docs/projects.md#check-a-project-in-ci) includes each driver
and returns a nonzero status if any claim fails or an input changes.

## Earlier compiler capture

Stock Zag uses Zig's unoptimized LLVM output. The [optional instrumented compiler](docs/compiler.md) also captures post-Sema AIR before legalization. With that compiler on PATH, `./zag check examples/air.zag` replays seven claims. A Zag-authored induction proves the two copy loops agree under every modeled memory handler, including handlers that reject an operation. Two scalar claims compare AIR, LLVM and modeled AArch64 results. [Decode.zag](examples/Decode.zag) constructs symbolic instruction interpreters. The kernel evaluates their operand choices and arithmetic on the actual captured data. See the [proof rules and limits](docs/advanced.md#compare-two-implementations).

## Development and compatibility

```sh
python3 tests/onboard.py
python3 tests/project.py
python3 tests/pixel.py
python3 tests/session.py
python3 tests/comptime.py
python3 tests/policies.py
python3 tests/check.py
python3 tests/bench.py -n 7
```

The [compatibility suite](examples/legacy) preserves the earlier direct backend proofs, including independent formulations of all-handler loop agreement and direct decoding inside replay. These are separate from the Zag-only examples. See [verification](docs/verification.md), [limitations](docs/evidence.md) and the [changelog](CHANGELOG.md). This development checkout has no published release or registry installation. On upgrade, preserve your sources, select the target revision and its pinned tools, and regenerate receipts at fresh paths. Restore the old revision and toolchains to recover. Existing directive syntax remains supported. Avoid mixing the two forms in one file.
