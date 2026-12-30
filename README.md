# Zag

**Zag extends Zig with compile-time proofs of memory safety.** You define
which bytes a function may read or write, then prove it follows those rules.
The proof lives in a `proof comptime` block and adds no runtime overhead.

<details>
<summary><strong>Copy an agent prompt for a one-off check without migrating to Zag</strong></summary>

Paste this into your coding agent from your Zig project.

```text
Use Zag to prove that my Zig functions read and write only within
their permitted buffer ranges. Check the functions I name, or start
with public functions that have documented bounds.

Clone https://github.com/roninjin10/zag.git into a temporary directory
outside my project and follow docs/one-off.md there. Import my actual
Zig source with --zig-root. Keep my files and build unchanged.

Run the checks once. Report each claim, caller assumptions, evidence
and anything left unchecked. Don't claim whole-program safety.
```

[How the check works and what it covers](docs/one-off.md)

</details>

## Which bytes can this function touch?

This [Zig function](examples/pixel/src/channels.zig) swaps red and blue in
an RGBA pixel. The pointer carries no length.

```zig
pub fn rgbaToBgra(p: [*]u8) void {
    const red = p[0];
    p[0] = p[2];
    p[2] = red;
}
```

The caller supplies four initialized, writable bytes. The [Zag proofs](examples/pixel/swap.zag)
cover **every possible input pixel**.

- `SwapAccess` proves all reads and writes stay within those four bytes.
- `SwapResult` proves red and blue trade places while green and alpha keep their values.

## Try it

Use an Apple Silicon Mac with macOS 15+, Apple Command Line Tools,
Python 3.12+, Zig 0.17.1 and Lean 4.35.0. You write proofs in Zag.
Lean checks them. [Setup instructions](docs/install.md#prerequisites-and-diagnosis)

```sh
git clone https://github.com/roninjin10/zag.git
cd zag
./zag check examples/pixel/swap.zag
```

`kernel replay accepted 2` means both proofs passed.

## Unchanged or untouched?

Writing a byte back unchanged still counts as a write.
[Pixel.zag](examples/pixel/Pixel.zag) defines two rules for the byte offset
`i`. The stricter rule allows only red and blue.

```zig
.pixel => i.lt(n(4)),
.red_blue => i.eq(n(0)).either(i.eq(n(2))),
```

1. Change `.access = .pixel` to `.access = .red_blue` in `Pixel.zag`.
   Run the check again. Both proofs pass.
2. Add `p[3] = p[3];` after `p[2] = red;` in [channels.zig](examples/pixel/src/channels.zig).
   This reads alpha and writes the same value back.
3. Check again. Both proofs fail because the stricter rule forbids
   accessing byte 3. Remove the extra line and check again to see them pass.

Zag checks a [model of the function](docs/evidence.md) built from Zig's
unoptimized LLVM output. The optimizer may remove that extra write.

[Ownership and lifetimes](docs/ownership.md) · [Check existing Zig code](docs/projects.md) · [Write a proof](docs/authoring.md) ·
[Prove a byte copy stays in bounds](examples/guillotine/README.md) ·
[All guides](docs/README.md)
