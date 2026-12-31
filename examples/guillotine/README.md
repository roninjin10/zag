# Guillotine

Start with [the unmodified-project check](../../docs/regions.md). It runs
directly on the real source tree and needs no wrapper. [FrameRunner.zig](FrameRunner.zig)
is a separate executable test caller for the flat interpreter. [ModuleTests.zig](ModuleTests.zig)
imports the production stack, memory and pool test blocks. The
[workflow](../../.github/workflows/guillotine.yml) stages and runs both in
temporary directories.

The two individual contracts below are smaller worked examples.

## Use an existing checkout

The [attached driver](attached.zag) imports the complete, unmodified source
file. With a checkout of [the pinned revision](https://github.com/evmts/guillotine/tree/2cf86f4ffcdb82a450870753c1ccde5cf079e673)
available, run from Zag's root. Set `GUILLOTINE` to the checkout path.

```sh
out=$(mktemp -d)
./zag build --checked -c examples/guillotine/attached.zag --zig-root "$GUILLOTINE" \
  --record "$out/guillotine.json" -o "$out/ops.o"
./zag build -c examples/guillotine/attached.zag --zig-root "$GUILLOTINE" -o "$out/plain.o"
cmp "$out/ops.o" "$out/plain.o"
```

Expect three accepted claims and silent `cmp`. Compare the digest under
`zig_inputs` against the full file digest below. The driver checks the actual
file in the selected tree. It does not require the git revision to match.
During the integration rehearsal, the full pinned file produced object
SHA-256 `b9efd3dd1f5111b3fe81fcf8abe17f58f2ce59024e6a181e069c5e8b602f562c`.
These checks cover two inlined functions via the exports, leaving the
surrounding application unchanged.

## Standalone example

The first eleven lines of [ops.zag](ops.zag) are verbatim excerpts of
[verified_ops.zig, lines 185–188](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/core/verified_ops.zig#L185-L188)
and [lines 372–378](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/core/verified_ops.zig#L372-L378).
See the accompanying [MIT license](LICENSE). The SHA-256 of the full upstream file is
`a573628e507fa426456520de079da3893e7e4a106ec6caffaf4bf3a391e22fc1`.
The test pins the concatenated excerpt digest. Only the export wrappers and
proofs below these excerpts are Zag additions. Nothing here edits or builds
the upstream project.

From the repository root, run `./zag check examples/guillotine/ops.zag`.
Zag captures the inlined bodies of the two exports in this compilation.

* For every unsigned 32-bit size, `words` produces the ceiling after division by 32.
  The proof also bounds the product by the size and the size plus 31.
* For every unsigned 64-bit length, [Frame.zag](Frame.zag) allows reads
  from a distinct source region and writes to a destination region, only at
  offsets below the length. Source cells denote their low eight bits.
  For **every** destination index the final cell equals that source byte
  inside the prefix and the initial destination cell elsewhere.
* [Meter.zag](Meter.zag) counts one logical read and one logical write per byte,
  including zero of both at length zero. Its read values are zero. It observes
  logical accesses in unoptimized code, not accesses on hardware.

[ByteLoop.zag](../../lib/ByteLoop.zag) uses ordinary comptime branches to recover
the live slots and count blocks along each path. It asks for induction
on the remaining trips, with each policy contributing its own invariant
and proof of preservation. The checker unfolds the captured blocks to
verify the proposed schedule and register facts. Try changing the price
of one read in Meter. The current invariant should fail.

These are execution model results. The caller supplies well-defined inputs,
sufficient space, non-overlap and valid pointer arithmetic. The model has
unbounded logical indices and total initialized memories. This does not
prove caller preconditions, the complete VM or correspondence of the
optimizer or native code.
