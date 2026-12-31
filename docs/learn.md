# Learn Zag offline

Zag programs run as Zig. After the runtime code, an optional `proof comptime`
block receives typed descriptions of selected functions from the same native
compilation. Write the execution rules, observations, statements and proofs in
Zag. The checker replays the generated proof in a fresh kernel environment.
A checked executable contains only the runtime program.

Use Apple Silicon macOS 15+, Python 3.12+, Apple Command Line Tools, Zig
0.17.1 and Lean 4.35.0. Install these separately before going offline. You
can use stock Zig throughout this guide. Only work with trusted projects.
See [setup and recovery](install.md) or run `zag guide install`.

## Commands to keep nearby

| From the shell | Result |
| --- | --- |
| `zag doctor` | Check tool selection, native execution and a proof |
| `zag init counter` | Create a standalone project in a new or empty directory |
| `zag init --help` | List alternate projects to create |
| `zag run counter/main.zag` | Build and run with proofs erased |
| `zag reflect counter/main.zag` | Print typed blocks for the proof program |
| `zag check counter/main.zag` | Capture the program and replay the claims |
| `zag init ramp --example safe` | Create a [Safe Zag](safe.md) program using fallible allocation and slice borrows |
| `zag run --safe ramp/main.zig --entry checksum --arg 4` | Verify all entries and run the checksum |
| `zag check app.zig --policy ownership` | Check every compiled function export under the [ownership policy](ownership.md) |
| `zag watch counter/main.zag` | Recheck edits, including imports, until Ctrl-C |
| `zag build counter/main.zag --checked -o app` | Publish a fresh executable only after proof replay |
| `zag guide authoring` | Look up expressions, proof steps and diagnostics |
| `zag guide projects --path` | Locate the installed project guide and linked files |

Start in an empty working directory with the installed `zag` on PATH.
Each example below creates its own files. A nonzero exit means the command
failed. Use new paths for output files.

## 1. Distinguish one run from a universal claim

```sh
zag init counter
zag run counter/main.zag
zag check counter/main.zag
```

Expect `Two half turns landed on zero.` and `kernel replay accepted 1`.
Change `position +% distance` to `position -% distance` in the runtime.
The same sample still succeeds, but `WrapsForward` fails because the claim
in [Counter.zag](../templates/starter/Counter.zag) covers every pair of
32-bit inputs. Reflect the program and find `.op = .sub`. Restore `+%`
and check again.

## 2. Attach a proof to ordinary Zig

```sh
zag init packet --example packet
zag build packet/main.zag --checked -o send --record send.json
./send
zag check packet/main.zag --against send.json
```

Expect `Packet copied.` and one checked claim. [The driver](../examples/project/main.zag)
exports `send` as a typed shim. [packet.zig](../examples/project/src/packet.zig)
imports [bytes.zig](../examples/project/src/detail/bytes.zig) and embeds a
message. Neither module needs proof declarations. Inspect `zig_inputs` and
`forwarding` in `send.json`. The driver checks the body reached through the
unchanged arguments. It holds the object privately until the proof succeeds.

[Budget.zag](../examples/project/Budget.zag) defines a symbolic state with
one natural number. Its read charges two units, its write three. The
invariant gives the total after `i` copies. `zag/ByteLoop` inspects the
actual control flow and uses the policy's base case, step and observation.
The result is five units per byte for every unsigned 64-bit length.
This measures the policy's charges, independent of CPU timings.

Increase the write charge in `packet/Budget.zag` from three to four.
`zag build packet/main.zag --checked -o changed` must fail at the
induction step and leave no `changed` file. Change `i.mul(z.num(5))`
to `i.mul(z.num(6))`, rename `fivePerByte` to `sixPerByte` and retry.
The new proof succeeds. Checking against the old receipt should fail as
stale. Read [the project guide](projects.md) for a separate Zig root,
supported imports and checking multiple proof drivers in CI.

## 3. Program the proof

```sh
zag init charges --example fee
zag reflect charges/touch.zag
zag check charges/touch.zag
```

This library example has no `main`. Expect a byte store and two checked
declarations, `double` and `price`. Open [Fee.zag](../examples/fee/Fee.zag).
The model rejects reads. Every write costs the symbolic rate and storing
42 incurs a second charge. The runtime [stores 42](../examples/fee/touch.zag).
The claim quantifies over every natural rate, including zero.

* `lemma()` builds a proof by induction that adding the rate to itself
  equals twice the rate. The successor case uses linear arithmetic.
* `priceProof` walks the reflected entry instructions with an ordinary
  comptime loop. When it sees a byte store it chooses a witness for the
  final amount and constructs a pair of proofs. One executes the captured
  block by reduction. The other applies the previously checked lemma.
* `verify` specifies successful completion with the expected final amount.
  Recognizing a store cannot establish this result by itself. The checker
  must still prove the execution and the charge.

Replace `z.use("double", .{rate})` by `z.refl` in the proof. Expect
`price: proof not established`. Restore the lemma application. Now change
42 to 41 in `touch.zag`. The proof should fail again because the surcharge
no longer applies. Restore 42 and check. Continue with [the authoring
guide](authoring.md) to write your own transition rules and induction.

## 4. Choose what to observe

```sh
zag init traffic --example copy
zag init arena --example rollback
zag init gas --example batch
zag check traffic/copy.zag arena/rollback.zag gas/batch.zag
zag run arena/rollback.zag
```

Expect one, three and two checked claims, then `Same final arena.` at the
start of the message. [Meter](../examples/policies/Meter.zag) counts reads
and writes and derives a live register map for induction. [Arena](../examples/policies/Arena.zag)
tracks generation and root liveness at every logical store. The two rollback
orders restore the same graph. Only one keeps the root live throughout.
[Gas](../examples/policies/Gas.zag) observes equal committed results, then
distinguishes two discarded frames. [Explore the three policies](../examples/policies/README.md).

## 5. Prove an in-place pixel conversion

```sh
zag init pixels --example pixel
zag check pixels/swap.zag pixels/rotate.zag
zag run pixels/swap.zag
```

Expect two claims for the swap, one for the rotation and `Grey pixel preserved.`.
Read [the pixel tutorial](pixel.md) or run `zag guide pixel`. It shows how a
wrong swap can pass this sample, how to forbid an unnecessary access, and how
to prove that every address outside the four channels stays unchanged.

## What a check covers

The checker verifies the requested statements about selected exports under
the supplied model and premises. Inspect that choice before relying on a
claim. A successful replay leaves the driver, decoder, model translation,
toolchains, kernel, operating system, ABI, callers and compiler preservation
as assumptions. The receipt is a local change detector. It is unsigned.
Watch results are session feedback only. Run a separate checked build to
publish an object or executable. A timeout leaves the claim unknown.

Stock capture uses Zig's unoptimized LLVM output for arm64 macOS with
ReleaseFast. The admitted subset includes small unsigned integer arithmetic,
branches, private slots, byte loads and stores and byte offsets. The model
uses logical regions and natural offsets. It omits physical address overflow,
full pointer provenance and general memory validity. Supply the intended
preconditions, including initialized and disjoint regions where required.
The [flow policy](ownership.md) separately handles direct, acyclic calls.
Only the selected bodies must decode. General calls, floating point, atomics,
volatile access, inline assembly, arbitrary generic instantiations and package
build graphs are outside this profile. The proof API supports a fragment of
logic, including natural arithmetic, heaps, quantifiers and induction.

## Private preview notices

The source repository is public.
The following notices concern the offline preview package.

Keep this development preview within its approved audience. No public
distribution license is granted here. The package includes Zag code,
its checker, examples and instructions. Zig, Lean, Python and Apple tools
are separate installations subject to their own terms. The optional patched
compiler, its upstream sources and third-party project examples are excluded.
