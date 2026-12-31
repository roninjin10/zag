# Check memory safety properties without changing a Zig project

Paste the [README prompt](../README.md) into your coding agent. For a
specific check, add a sentence like this one.

> Check `transfer` in `src/packet.zig`. It may read only `src[0..n]` and
> write only `dst[0..n]`. Assume the buffers are disjoint.

The agent runs an existing policy or writes a temporary proof. Your
project needs no Zag files, dependencies or build changes.

## Instructions for the agent

1. Save the absolute path of the trusted Zig project as `project`. Note
   existing edits. Keep the source local and unchanged.
2. Work from a temporary Zag clone outside the project. Record
   `git rev-parse HEAD` and run `./zag doctor` to check the
   [prerequisites](install.md#prerequisites-and-diagnosis). The doctor's
   sample is independent of the requested proof.
3. List the target functions. Record the API's rules for ownership, moves,
   permitted accesses, lifetimes and caller obligations. Ask if a required
   contract is unclear. Deriving permissions from whatever the function
   happens to access would make the check meaningless.
4. Select the checks below that cover the requested properties. For a
   driver, import the original module and forward arguments unchanged.
   Never substitute a copied function, weaken the contract or count a
   sample run as proof.

## Try the mandatory safety check first

For a root that fits [the sequential Safe Zag subset](safe.md), run
`./zag check --safe "$project/main.zig" --json`. This checks every public
root and its helpers. Report exactly which file, entries and policy were
checked. Keep existing code unchanged. If the root is unsupported, say so
and identify narrower claims separately. A successful selected-function
claim cannot stand in for this check.

## Check one function directly

Use `./zag check "$project/file.zig" --function next --json` for a
top-level function with no pointer inputs. This applies the default
ownership policy to that function and the direct calls it reaches.
It works without Zig's `export` keyword. It checks borrowing but
does not guess which calls consume ownership.

For pointer inputs, write a temporary policy outside the project. The
[pixel policy](../examples/pixel/Bounds.zag) requires four initialized,
writable bytes for the first argument. Try this from the Zag checkout.

```sh
./zag check examples/pixel/pixel.zig --function rgbaToBgra \
  --policy examples/pixel/Bounds.zag --json
```

Look for `receipt.selected_function.symbol` equal to `src.channels.rgbaToBgra`.
Zag adds a reference in a temporary copy so Zig emits the function body.
The receipt records the original file digest in `source` and the augmented
digest in `runtime`. This analysis cannot emit an object. It covers one
function with its calls, even when the file exports other functions.
Use the full export check below to gate a build instead.

## Check ownership on a Zig file

Run from the Zag checkout. To rehearse on the sample, set
`project="$PWD/examples/ownership"`. Substitute your actual file name.

```sh
./zag check "$project/app.zig" --policy ownership --json
```

This checks every compiled function export and the direct calls it reaches,
including both sides of branches. The default contract takes no pointer
inputs at export boundaries. For pointer inputs, write an external policy
with the documented lengths, moves and result lifetimes. For example, the
[sample policy](../examples/ownership/Rules.zag) applies to this library.

```sh
./zag check "$project/library.zig" --policy examples/ownership/Rules.zag --json
```

For a custom theorem, use an external driver like
[main.zag](../examples/ownership/main.zag) with `--zig-root "$project"`.
See [ownership contracts and limitations](ownership.md). The flow policy
does not handle loops or dynamic offsets. A separate loop proof can cover
buffer accesses but provides no general ownership guarantee.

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
  intended claim in `claims`. Match `receipt.source` and `receipt.zig_inputs`
  to the SHA-256 digests of the entry and original imported files. For
  ownership, inspect `receipt.flows`, `receipt.libraries` and, when set,
  `receipt.export_policy`. For a driver, check the wrapper and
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
