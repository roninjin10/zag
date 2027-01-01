# Interprocedural verification over resolved Zig AIR

`zag check-air` checks caller contracts, memory accesses, declared writes and
loop invariants over direct calls after semantic analysis. The policy lives
outside the program. No Zig source annotations or replacement functions are
required. This is a conditional result for selected compilation units.

## Check existing modules with check-native

Use `zag check-native` for a focused AIR directory captured from a
project's own Zig build. The source directory is the root for the
exported `sourceFile` paths. Each selected function needs a matching
native contract, including any direct callees. The example below uses
the [native policy](../examples/guillotine/Native.zag) and matching
Guillotine snapshots, so only stock Zig and Lean are needed for replay.

```sh
policy=examples/guillotine
./zag check-native "$GUILLOTINE/src" --policy "$policy/Native.zag" \
  --air "$policy/evmc-air.json.gz" --projections "$policy/evmc-callers.json.gz" \
  --record evmc-proof.json
```

For an independent example put this code in `src/root.zig`. The input
index is widened from 32 bits. The helper accepts a machine-sized index.

```zig
fn readWordFromSlice(input: []const u64, index: usize) u64 {
    const end = index + 1;
    if (end > input.len) return 0;
    return input[index];
}

export fn get(data: [*]const u64, length: usize, index: u32) u64 {
    return readWordFromSlice(data[0..length], index);
}
```

Save this native policy as `Read.zag` in the Zig project. A 64-bit
index below the maximum leaves room to add one.

```zig
pub const units = .{.{
    .file = "root.zig",
    .symbol = "readWordFromSlice",
    .contract = .{ .requires = .{"p1 < 18446744073709551615"} },
}};
```

Build a focused compiler from Zag's root, then run the remaining commands
from the project. Use a new export directory. For a larger project retain
its original module arguments, target, compiler options and generated files.

```sh
export ZAG_ROOT="$PWD"
mkdir -p .zag
ZAG_AIR_CALLERS=1 ZAG_AIR_FOCUS=readWordFromSlice tools/build-air .zag/native-compiler
cd "$PROJECT"
mkdir -p .zag/resolved
"$ZAG_ROOT/.zag/native-compiler/install/bin/zig" build-lib -OReleaseFast -Mroot=src/root.zig \
  -fno-incremental -fno-emit-bin --semantic-export="$PWD/.zag/resolved"
"$ZAG_ROOT/zag" check-native src --policy Read.zag --air .zag/resolved --prove-arguments
```

The caller proves the numerical condition from the 32-bit argument.
The caller still owes evidence that the constructed slice is readable.
See [slice transfers](air-scope.md#track-the-storage-still-required) for
the conditional results on byte slices.
A directory with caller records always checks them. Use `--prove-arguments`
to fail if they are missing. The same command accepts a compressed
`--air` file with a matching `--projections` file, as shown above.

Use `--against` in place of `--record` to recompute and compare with a
receipt. `--json` includes individual premises and proof sites.
`--require-complete` reports the result and exits nonzero for a conditional
proof. These captures are trusted inputs. Use only your own compiler
output or a trusted snapshot.

## Reproduce the Guillotine run

Use the [pinned Apple Silicon toolchain](install.md) in a source checkout of
Zag. The Zig release on PATH builds the policy and proofs. A second compiler
built from the same Zig version with the Zean export patch emits resolved AIR.
Use a fresh directory for the compiler build. The command requires the LLVM
and LLD versions in [tools/build-air](../tools/build-air).

```sh
mkdir -p .zag
tools/build-air .zag/zig-air
export ZAG_AIR_ZIG="$PWD/.zag/zig-air/install/bin/zig"
export GUILLOTINE=/path/to/guillotine
./zag check-air "$GUILLOTINE" --policy examples/guillotine/Air.zag --callers --record air.json
./zag check-air "$GUILLOTINE" --policy examples/guillotine/Air.zag --against air.json
```

The [policy](../examples/guillotine/Air.zag) selects every export of the nine
[upstream verification units](https://github.com/evmts/guillotine/tree/2cf86f4ffcdb82a450870753c1ccde5cf079e673/verify/zean).
It stages each file and its listed imports together by basename in a fresh
directory. The contents are unchanged. This builds the upstream verification
units with their own import layout. Production shared libraries, alternate
builds, host code and other entry points have separate coverage obligations.
See [native module proofs and inventory](air-scope.md) for production targets.

Each of the 55 exports is an independent entry. The graph contains 81 bodies,
72 direct call sites and 16 loops. For example, the run loop calls the
interpreter step, which dispatches memory operations, which call growth and
copy helpers. A successful growth of nonzero size must put the requested end
within the new memory length. The caller can use that result only after
establishing the callee's entry facts.

The caller can supply unused stack and memory capacity without initializing it.
The stack starts with the first `r1` words initialized and EVM memory with the
first `r3` bytes. The run loop preserves those properties at the updated lengths.
On RETURN or REVERT the published output interval must fit inside initialized
memory. The destination in the byte-copy unit and the jump-destination bitmap
can start empty. Both fill loops prove the initialized extent on exit.

`--json` includes every goal, its use sites and root signatures. An AIR site
uses an instruction index within a resolved function. The JSON field
`sites[].line` is that index, not a Zig source line. Sites on multiple paths
can share one universally quantified theorem. Receipts bind source hashes,
resolved bodies, policy, goals and the replayed theory. `--against` recaptures
and replays before comparing the receipt. `--plan` performs capture and
generates goals only. `--require-complete` rejects this conditional scope.

### Replay the regression fixture with stock Zig

Run `python3 tests/air_guillotine.py "$GUILLOTINE"` from the repository root.
CI compiles the same Zag policy, checks the [captured AIR](../examples/guillotine/air-v3.json.gz)
against the pinned source bytes, reconstructs all implications and replays
them. This exercises an earlier compiler capture. Fresh verification of current
code uses `check-air`. To reproduce the fixture, add `--capture new.json.gz` to
a successful live check and compare the decompressed data. The fixture contains
the structured exporter records under [Guillotine’s license](../examples/guillotine/LICENSE).
A receipt binds the exact records that were used.

## Check another program

Suppose an existing `source.zig` contains the following functions.

```zig
noinline fn pick(buf: [*]const u8, index: usize) u8 {
    return buf[index];
}
export fn last(buf: [*]const u8, n: usize) u8 {
    if (n == 0) return 0;
    return pick(buf, n - 1);
}
```

Write `Checks.zag` separately and run `./zag check-air /path/to/source-directory --policy Checks.zag`.

```zig
pub const units = .{.{
    .file = "source.zig",
    .imports = .{},
    .exports = .{"last"},
    .contracts = .{
        .@"source.pick" = .{ .requires = .{"p1 < n0"} },
        .@"source.last" = .{ .sizes = .{ .@"0" = "p1" } },
    },
}};
```

Calls may pass two ranges of the same allocation. When either argument is
writable the caller must prove that the two half-open intervals are disjoint.
An empty interval is disjoint from every other range. Separate read-only views
may overlap. This check uses the actual pointer offsets and instantiated sizes
before applying any result facts. The direct `call`, `call_never_tail` and
`call_never_inline` forms share this rule.

Optional bytes use a logical value of 256 for null. A present byte has
its ordinary value from 0 through 255. This encoding is internal to the
proof and says nothing about the bytes in a nullable object's storage.
The full-body interpreter requires a presence proof for every
`optional_payload`. For example, a function returning `?u8` can promise
that every present result is at most 32.

```zig
.when = .{.{ .{"result < 256"}, .{"result <= 32"} }},
```

This implication is checked at every return, including a null return.
The [native caller checker](air-scope.md#follow-a-return-and-a-wrapper)
can use a verified present-result bound when a later call takes the payload.

A nonescaping call may borrow a local scalar cell. For an output pointer the
callee can require an empty prefix and promise one initialized element.
For a formerly uninitialized local scalar the guarantee must use the literal
`"1"` in the `initialized` map. The caller may read that cell only once the
guarantee has been checked. An explicit Zig `undefined` store is accepted
only on a private scalar allocation and removes its initialization state. A mutable call invalidates the cell’s old scalar value.

The body of `pick` needs an index strictly below the available length.
At the call in `last`, the remaining path has `n != 0`. Substitution produces
the goal `n - 1 < n`. Strengthening the callee requirement to
`p1 + 1 < n0` makes this caller fail. The [integration test](../tests/air_contracts.py)
exercises both outcomes using a separate two-function program.

Contracts are Zag comptime records. Expressions use unsigned natural numbers,
truncated subtraction, multiplication or floor division by constants, and
comparisons. Signed scalar parameters are represented by their unsigned bit patterns.
Indices start at zero.

| Field | Meaning |
| --- | --- |
| `sizes` | Required extent in elements for each many-pointer argument. Scalar parameter i is `pi`. By default a many pointer has an independent extent `ni`, a slice carries its length and a single pointer has extent one. |
| `track`, `slots`, `writes` | Track a fixed-size scalar array by argument index. `ri` is the incoming value of slot i and `oi` its current or outgoing value. Only the listed slots can change. Ordinary buffers have no tracked contents. |
| `initial`, `initialized` | Per-argument initialized prefix required on entry and guaranteed at return, in elements. The entry default is the full extent. Every store preserves the existing prefix. Writing exactly the next element extends it by one. |
| `requires`, `either` | Every required comparison and at least one alternative if alternatives are present. Assumed for an external root, proved at each internal call. |
| `decreases` | Natural number expression over entry values. Required on both sides of a recursive call, including mutual recursion. |
| `ensures`, `when` | Unconditional exit facts and pairs of guard and conclusion lists. `result` denotes the scalar return. Every normal return has to establish these facts. |
| `loops` | Contracts keyed by AIR loop index. `locals` lists scalar stack cells that may change, defaulting to all initialized scalar cells. `writes` lists changing tracked slots. A loop can also specify `initialized` prefixes as induction hypotheses. Each `invariant` over cells `li`, slot values and inputs must hold at entry and every backedge. |

## Byte transfers and arithmetic

For `memcpy` and `memmove` the checker requires a byte-slice destination
and a source lowered from a byte slice. It binds both length instructions to
their original operands, checks equal lengths, proves both ranges fit and
requires an initialized source. For `memcpy`, slices sharing an allocation
also need a disjointness proof. A copy at the end of an initialized prefix
extends it. Bulk writes into tracked scalar registers are unsupported.

Add `--check-arithmetic` to ask for additional goals on unsigned integer
conversions, ordinary addition, subtraction, multiplication, division and
shifts. For a symbolic product of two variables, Zag requires each to fit
half the result width (the right operand gets the extra bit on odd widths).
This sufficient condition can reject valid products. Wrapping arithmetic
still produces an arbitrary value of the result type. The option cannot
recover source conditions that disappeared during lowering. Policies can select additional contracts with
`@hasDecl(@import("root"), "check_arithmetic")`. A receipt records this mode.

For the pinned Guillotine units the stronger run uses the same 55 entries,
81 bodies and 72 internal calls. It checks 2,255 distinct implications. The
default run checks 758. The sets overlap. Reproduce the stronger run with

```sh
./zag check-air "$GUILLOTINE" --policy examples/guillotine/Air.zag --check-arithmetic --record strict.json
```

The stronger policy adds three external entry bounds.

| Entry | Additional input requirement |
| --- | --- |
| `evm_step` and `evm_run` | Initial PC below the maximum u64, leaving room for the increment at stop. |
| `align_up_32` | Input at most 2³² − 32. |
| `memory_gas_cost` | Word count below 2³². |

Dispatch proves the PC is inside the code for internal handlers. A running
step preserves space for the next increment. Loop contracts can use `vi`
for an immutable scalar AIR value already available before loop entry. The
two modular multiplication loops use this or an input parameter to bound
the running operand. The front end recognizes the unsigned remainder
pattern from a checked division, and splits on the order of consecutive
unsigned squares. These inference rules remain part of the trusted front end.

## What a successful replay means

The driver checks the target, record identities, source hashes, scopes,
operand types, direct-call signatures and structured transfers. It visits
callees before callers outside recursive groups. Within a strongly connected
group each call must strictly decrease the entry measure before the caller
can use the callee’s guarantees. For a countdown, both functions can use
`.decreases = "p1"` if the second parameter decreases on each call. This
justifies induction over call depth. Available stack space remains an
assumption, and loops can still diverge.

The checker preserves facts about unchanged locations and
replaces modified ones with arbitrary values constrained by checked contracts.
Local cells must be initialized before a load. Unsupported graph shapes, missing
bodies, indirect calls, unranked recursion, escaping pointers, unmodeled effects or an
unproved goal fail the run. Scalar operations can lose precision when their
results are abstracted to arbitrary typed values.

The trusted front end generates arithmetic implications. [Regions.zag](../lib/Regions.zag)
constructs proofs at comptime. The driver matches every generated statement
to the requested implication before Lean checks the theory and replays every
goal. The kernel checks these implications. The mapping from AIR to implications,
the compiler and the exporter remain trusted.

External callers must establish the entry formulas. Supplied regions must be
live, aligned and accessible for the entire declared extent. Input prefixes
must be initialized, defaulting to the entire extent.
Each mutable argument must be writable and disjoint from every other argument,
with no concurrent interference on any region. Stack storage must be sufficient
and every one-past address must be representable. Scalar operations must have defined Zig
semantics. The export does not retain every source validity condition.
The run does not prove allocator or host correctness, full Zig semantics,
termination, or the safety of the production application. See also the
[complementary source checks](regions.md) for other production code and
initialized-prefix obligations.
