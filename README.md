# Zag

**Prove memory safety properties of Zig code at compile time.** Zag checks
buffer bounds, moves, conflicting borrows and return lifetimes across
direct calls and branches. Write your own rules and proofs in Zag.
They add no runtime instructions.

The [ownership checker](docs/ownership.md) covers a subset of Zig.
It cannot give arbitrary programs the guarantees of safe Rust.

<details>
<summary><strong>Copy an agent prompt for a one-off check without migrating to Zag</strong></summary>

```text
Run a one-off Zag memory safety check on my existing Zig code.
Check the functions I name, or start with exported functions.
Cover ownership transfers, conflicting borrows, return lifetimes
and buffer bounds where supported. Use the documented contracts.

Clone https://github.com/roninjin10/zag.git into a temporary directory
outside my project and follow docs/one-off.md there. Use --function
for individual Zig functions, --policy for contracts, or temporary
proof drivers with --zig-root. Keep my files and build unchanged.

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

Both checks should print `kernel replay accepted 2`. The first checks
both exports of an [ordinary Zig program](examples/ownership/app.zig).
The second proves the pixel example below.

For one function, try `./zag check examples/ownership/app.zig --function compute`.
[Pointer inputs need a contract.](docs/one-off.md#check-one-function-directly)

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

Given four initialized, writable bytes, the [proofs](examples/pixel/swap.zag)
cover **every possible pixel**. All accesses stay in bounds, red and blue
trade places, and green and alpha keep their values.

[Pixel.zag](examples/pixel/Pixel.zag) lets you choose which offsets may be touched.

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
