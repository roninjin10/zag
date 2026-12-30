# Safe Zag

`--safe` is an opt-in build gate for a closed sequential subset of actual
Zig. Every public function in the supplied root must accept only scalar
words and return a word or an explicit error. No caller supplies memory
or promises that two pointers are disjoint. The ordinary Zig and optional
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
a pinned runtime and a generated scalar ABI wrapper. Proof inputs and
native inputs are hashed in `--json` and `--record` receipts. An
`--against` check still performs fresh replay.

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

The [semantics](../lib/Safe.lean) uses byte alignment, wrapping 64-bit
arithmetic and logical slices with writeback. The kernel checks this
model. The strict Zig reader, elaboration and agreement with Zig evaluation,
the runtime's implementation of the primitives, the scalar ABI adapter,
allocator, compiler, linker, kernel and host remain trusted. There is no
machine-code refinement proof. Unsupported operations are rejected.
Arbitrary Zig, raw pointers, user foreign calls, pointer-valued entries,
threads, user globals, unchecked indexing, recursion, arbitrary comptime,
package build graphs and unbounded stack use are outside the profile.
The guarantee does not transfer to a different build or to ordinary
Zig callers of the unchecked runtime API.
