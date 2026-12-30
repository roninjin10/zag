# Check buffer bounds without changing a Zig project

Paste the [README prompt](../README.md) into your coding agent. For a
specific check, add a sentence like this one.

> Check `transfer` in `src/packet.zig`. It may read only `src[0..n]` and
> write only `dst[0..n]`. Assume the buffers are disjoint.

The agent writes a temporary proof. Your project needs no Zag files,
dependencies or build changes.

## Instructions for the agent

1. Save the absolute path of the trusted Zig project as `project`. Note
   existing edits. Keep the source local and unchanged.
2. Work from a temporary Zag clone outside the project. Record
   `git rev-parse HEAD` and run `./zag doctor` to check the
   [prerequisites](install.md#prerequisites-and-diagnosis). The doctor's
   sample is independent of the requested proof.
3. List the target functions. For each buffer, state the allowed reads,
   writes and caller obligations. Use the requested contract or documented
   API. If the bounds are unclear, ask. Deriving permissions from whatever
   the function happens to access would make the check meaningless.
4. Import the original module and forward arguments unchanged. Write a
   Zag proof that the function completes under those rules for every input
   in scope. Never substitute a copied function, weaken the contract or
   count a sample run as proof.

## Example for a forward byte copy

Run from the Zag checkout with `project` pointing to the original Zig tree.
To rehearse **only on the [sample](../examples/project/src/packet.zig)**,
use `project="$PWD/examples/project"`.

```sh
work=$(mktemp -d)
cp examples/guillotine/Frame.zag "$work/"
```

Save the following as `$work/Check.zag`. Adapt the import and function name
for a matching byte copy. The runtime import resolves under `--zig-root`.
The [memory rules](../examples/guillotine/Frame.zag) live beside the proof.

```zig
const packet = @import("src/packet.zig");

export fn copy(dst: [*]u8, src: [*]const u8, n: usize) void {
    packet.transfer(dst, src, n);
}

proof comptime (copy) {
    const loop = @import("zag/ByteLoop");
    return &.{loop.prove(code.copy, @import("Frame.zag"){})};
}
```

```sh
./zag check "$work/Check.zag" --zig-root "$project" --json
```

For every 64-bit length `n`, `copyAndFrame` proves that the modeled copy
reads only source offsets below `n`, writes only destination offsets below
`n`, copies each byte and preserves all other destination bytes. Callers
supply valid, initialized, disjoint buffers of sufficient size and valid
pointer arithmetic.

For fixed-size buffers, see the [pixel example](pixel.md). Other contracts
may require [custom rules and proofs](authoring.md). General calls, C imports
and arbitrary package build graphs are outside the [supported subset](projects.md).

## Report each function

- **Proved** requires a zero exit code, JSON `status` of `accepted` and the
  intended claim in `claims`. Match `receipt.zig_inputs` to the SHA-256
  digests of the original imported files. Check the wrapper and
  `receipt.forwarding` where present. Here `copy` forwards to
  `src.detail.bytes.transfer`. An inlined function may have no such entry.
- **Unproved** means the proof failed or timed out. Include the diagnostic.
  A failed proof alone does not establish a program error.
- **Unchecked** covers unsupported code, missing tools, stale inputs and
  unclear contracts. List any skipped targets and the reasons.

Return the exact claims, assumptions, Zag revision, proof source or
reproducible edits, and command. Confirm the project is unchanged and clean
up only your own temporary files. The proof covers [modeled accesses](evidence.md)
in selected functions. Callers, optimized machine code and the rest of the
application remain unchecked.
