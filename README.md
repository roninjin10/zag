# Zag

**Zag lets you prove memory safety properties of existing Zig code at compile time.**
Check who can mutate a buffer, whether a returned borrow stays valid,
or which bytes a function can touch. You write the rules and proofs in
Zag. They add no runtime instructions.

The [ownership checker](docs/ownership.md) follows moves and borrows across
direct calls and branches. It covers a subset of Zig. It cannot give an
arbitrary program the guarantees of safe Rust.

<details>
<summary><strong>Copy an agent prompt for a one-off check without migrating to Zag</strong></summary>

Paste this into your coding agent from your Zig project.

```text
Run a one-off Zag memory safety check on my existing Zig code.
Check the functions I name, or start with exported functions.
Cover ownership transfers, conflicting borrows, return lifetimes
and buffer bounds where supported. Use the documented contracts.

Clone https://github.com/roninjin10/zag.git into a temporary directory
outside my project and follow docs/one-off.md there. Use --policy
on the original .zig files or temporary proof drivers with --zig-root.
Keep my files and build unchanged.

Run the checks once. Report each claim, caller assumptions, evidence
and anything left unchecked. Don't claim whole-program safety.
```

[How the check works and what it covers](docs/one-off.md)

</details>

## Try it

Use an Apple Silicon Mac with macOS 15+, Apple Command Line Tools,
Python 3.12+, Zig 0.17.1 and Lean 4.35.0. [Setup instructions](docs/install.md#prerequisites-and-diagnosis)

```sh
git clone https://github.com/roninjin10/zag.git
cd zag
./zag check examples/ownership/app.zig --policy ownership
./zag check examples/pixel/swap.zag
```

The first command after setup checks both exports of an [ordinary Zig
program](examples/ownership/app.zig). The second checks the pixel example
below. Each should print `kernel replay accepted 2`.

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

Writing a byte back unchanged still counts as a write.
[Pixel.zag](examples/pixel/Pixel.zag) defines two rules for the byte offset
`i`. The stricter rule allows only red and blue.

```zig
.pixel => i.lt(n(4)),
.red_blue => i.eq(n(0)).either(i.eq(n(2))),
```

With `.red_blue`, adding `p[3] = p[3];` fails the proof even though the
pixel looks right. [Try the exercise](docs/pixel.md). Lean checks proofs
against a [model](docs/evidence.md) built from Zig's unoptimized LLVM output.

[Ownership and lifetimes](docs/ownership.md) · [Check existing Zig code](docs/projects.md) · [Write a proof](docs/authoring.md) ·
[Prove a byte copy stays in bounds](examples/guillotine/README.md) ·
[All guides](docs/README.md)
