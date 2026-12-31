# Safe Zag

`--safe` is an opt-in build gate for a closed sequential subset of actual
Zig. Public functions take scalar words or a single byte slice copied
into owned storage by the launcher. They return a word or an explicit
error. No caller has to prove pointer validity or disjointness. The ordinary Zig and optional
proof modes have different guarantees.

## Run a program

From a checkout with [the pinned tools](install.md#prerequisites-and-diagnosis)
run the following commands. Use a new output directory.

```sh
out=$(mktemp -d)
./zag check --safe examples/safe/main.zig
./zag build --safe examples/safe/main.zig --entry checksum -o "$out/sum"
"$out/sum" 4
./zag run --safe examples/safe/main.zig --entry lookup --arg 4 --arg 2
```

Expect two accepted safety claims. The checksum prints `20` and lookup prints
`3`. The launcher choice never narrows verification. A build only publishes
the executable or object after fresh kernel replay and input revalidation.

The [root](../examples/safe/main.zig) allocates a byte buffer, calls a
[helper](../examples/safe/pixels.zig) to fill it, and sums the bytes with
an [ordinary Zig for loop](../examples/safe/bytes.zig). It grows the buffer,
transfers ownership and writes the low byte of the sum through a temporary
mutable slice. A helper returns a shared view, and the final sum runs over
the resulting bytes. A second entry demonstrates dynamic indexing.

You can also run the [plain byte sum](../examples/safe/bytes.zig) directly.

```sh
./zag run --safe examples/safe/bytes.zig --text abc
```

It sums the UTF-8 bytes and prints `294`. The launcher takes one OS
argument, including an empty string but excluding embedded NUL bytes.
It allocates, copies, lends the slice to the function and frees the copy.
The proof covers every input length and byte stream. The OS argument
representation and the adapter that reads it are trusted.

## Recoverable failure

Each of these commands should fail with an explicit result. The first two
exercise the initial allocation and growth respectively. The third attempts
a lookup at the exclusive end of the slice.

```sh
./zag run --safe examples/safe/main.zig --entry checksum --arg 4 --fail-at 1
./zag run --safe examples/safe/main.zig --entry checksum --arg 4 --fail-at 2
./zag run --safe examples/safe/main.zig --entry lookup --arg 4 --arg 4
```

`OutOfMemory` exits with status 1 and `Bounds` with status 2. The test
injection is available only on `run`. On growth, the [runtime](../lib/safe.zig)
allocates zeroed storage before copying the common prefix and freeing the
old allocation. Failure preserves the old allocation for the caller, then
`try` propagates the error through deferred cleanup. This contract concerns
a returned allocation failure. It cannot handle an OS killing a process.

## Admission and evidence

The reader consumes every token, expands nonrecursive calls and produces
a structured [command tree](../compiler/safe_source.py) for each public
entry. Run `./zag reflect --safe examples/safe/main.zig` to see those
trees. Zig compiles the same original files in a private workspace with
a pinned runtime and a generated entry wrapper. Proof inputs and
native inputs are hashed in `--json` and `--record` receipts. An
`--against` check still performs fresh replay.

A [second reader](../compiler/safe_correspondence.py) independently
groups the frozen source by delimiters and follows bindings across the
module graph. It checks both the source bytes and the pinned Zig parser's
rendering (`zig fmt --stdin`) against the proof commands. It checks
each call's evaluated arguments, projected bounds, loan kind, loop guard
and step, ownership transfer, cleanup nesting, return and branch order.
It requires the same entry signatures and exact command trees, including
the text launcher's copy loop. Any mismatch blocks publication. Remove
`// zig fmt: off` in files submitted to this mode. No formatter writes
to the source files.

The second reader also retains a tree of resolved operations for each
public entry. In this tree a byte loop is one operation and an input
adapter is one operation. [Zag](../lib/Source.zag) defines how to expand
both into assignments, tests, indexed memory operations and loans. It
also defines the expansion of each ownership scope and checked primitive.
The kernel checks that the expansion equals the exact command tree used
in the proof. This includes the nesting of cleanup on failure and the
intermediate steps observed at every execution depth. Use `reflect --safe`
with `--backend` to inspect `Zag.Input`, `Zag.Subject` and the equality
`agrees`. Receipts bind both `resolved` and `entries`.

This equality starts after parsing, name resolution and call expansion.
Both readers and Zig's interpretation of the source remain trusted.

The [Zag library](../lib/Safety.zag) constructs a derivation by induction
on execution depth. The mandatory statement for each entry is
`Zag.Safe.Safe` applied to its exact command tree. For every input register
assignment, allocation oracle and finite depth, evaluation cannot reach
the model's authority fault. Each allocation has an independent logical
slot and a total byte value at every index in its extent. Only the active
token for a live slot can access it. A borrowed window replaces that token
and restricts the accessible bytes. A move changes the token. Every access
requires a valid index or returns a checked error. Every outcome, including
error propagation, closes the entry's allocations. A truncated evaluation
unwinds scopes for observation. This does not imply termination or that a
running loop releases its working storage before it finishes.

The [execution model](../lib/Semantics.zag) uses byte alignment, wrapping
64-bit arithmetic and logical slices with writeback. The execution rules,
safety statement and proofs are Zag comptime declarations. Lean elaborates
and checks the generated module. The strict Zig reader, elaboration and
agreement with Zig evaluation, the runtime's implementation of the
primitives, the entry adapter,
allocator, compiler, linker, kernel and host remain trusted. There is no
machine-code refinement proof. Unsupported operations are rejected.
Arbitrary Zig, raw pointers, user foreign calls, pointer-valued entries,
threads, user globals, unchecked indexing, recursion, arbitrary comptime,
package build graphs and unbounded stack use are outside the profile.
The guarantee does not transfer to a different build or to ordinary
Zig callers of the unchecked runtime API.

## Start a project outside the checkout

With the installed command, work in an empty directory.

```sh
zag init ramp --example safe
zag run --safe ramp/main.zig --entry checksum --arg 4
zag check --safe ramp/main.zig --policy ramp/FirstFailure.zag
zag build --safe ramp/main.zig -c -o ramp.o --record ramp.json
zag check --safe ramp/main.zig --against ramp.json
```

The [extra policy](../examples/safety-proofs/FirstFailure.zag) requires
each entry to start by allocating. It proves that failure of the first
request returns OOM with the initial state unchanged at every positive
depth. This replays four claims. Extra policy requirements cannot remove
the mandatory safety claims. See [writing safety proofs](safety-proofs.md)
or run `zag guide safety-proofs` to write your own.

### Prove cleanup when resizing fails

[Resize.zig](../examples/safety-proofs/Resize.zig) writes one byte before
requesting a new size. The [policy](../examples/safety-proofs/ResizeFailure.zag)
requires a successful allocation followed by a failed resize. For every
input word, requested size and observation depth of at least four, the
model must return OOM with one successful request and no live slots.
The proof uses the mandatory theorem for cleanup. The general growth
lemma separately establishes that a failed resize preserves the old
allocation until its deferred release.

```sh
zag check --safe ramp/Resize.zig --policy ramp/ResizeFailure.zag
zag run --safe ramp/Resize.zig --arg 300 --arg 64
zag run --safe ramp/Resize.zig --arg 300 --arg 64 --fail-at 2
```

Expect two replayed claims, the low byte `44`, then `OutOfMemory`.
Change the initial write index from `0` to `1`. The mandatory check
still passes because `Bounds` is a defined result. The additional proof
fails because the function now exits before the resize. Restore the index
to check both obligations again.

Edit `ramp/main.zig`. Replace `safe.write(last, 0, sum)` with
`safe.write(frame, 0, sum)`. The window holds the exclusive loan and the
reader rejects access through the suspended owner. Restore the original
write to pass. Keep `safe.zig` identical to the version shipped with Zag.
If absent, the compiler supplies it in the temporary build. If you upgrade
Zag and it reports a mismatch, compare with a new starter in another
directory before updating the runtime copy and regenerating receipts.

## What you can write

Use ordinary `.zig` modules. The root declares one or more `pub fn`
entries with up to eight `u64` parameters and a `u64` or `safe.Error!u64`
result. A root with exactly one public function may instead take one
`[]u8` or `[]const u8`. This supports executable builds only. Helpers
may take slices and may return `void`.
Use literal local imports under the root directory. Every helper must
be reached. No user entry accepts or returns a raw pointer. A scalar object
exports each root as `zag_NAME`, taking the same scalar arguments and
returning a C struct with two `uint64_t` fields in order, status and value.
Status zero indicates success. On error the value is zero.

- Use scalar assignments, comparisons, `if` with optional `else`,
  `while` with a braced body and one final scalar return. Use
  `+%`, `-%`, `*%`, `^`, `&` or `|` and parenthesize mixed operators.
  Bind calls before using their values in arithmetic.
- Use `for (bytes) |x| { ... }` with `@as(u64, x)` to widen the byte.
  The input is borrowed for the loop. A second access through the
  original name is refused. Separate slice parameters must denote
  different buffers, even for shared reads.
- Define a buffer with `const b = try safe.alloc(n);` immediately followed
  by `defer safe.free(b);`. Use `var` for a buffer that moves or grows.
  New bytes are zeroed. Resize with `b = try safe.resize(b, size);`.
  Transfer in the same block with `const out = safe.take(&b);` and
  `defer safe.free(out);`. The previous binding is consumed.
- `try safe.read(b, i)` returns a word. `try safe.write(b, i, x)`
  writes the low byte. `try safe.view(b, lo, hi)` and
  `try safe.window(b, lo, hi)` borrow the half-open range until the
  end of the block. Only a window permits writes. A helper may return
  a direct projection of its one input slice. Use `try` on every fallible
  call. Bounds failure exits through the same deferred cleanup as OOM.

Run `zag guide safe` for this reference. General Zig syntax outside the
profile may require [a separate proof driver](projects.md), whose claims
have different assumptions.
