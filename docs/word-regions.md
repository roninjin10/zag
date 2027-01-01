# Checking Guillotine’s memory ranges and cleanup

Zag reads the original [memory.zig](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/memory/memory.zig).
The [reader](../compiler/word_regions.py) recognizes the module declarations,
the configured memory layout, both word helpers and all 45 methods of the
returned memory type. It consumes
each checked signature, expression, call, early return and branch. Numeric
operands and comparisons can change the generated formulas. Unsupported
syntax, an omitted method or an additional unmodeled method stops admission.
All 47 bodies participate in the analysis. The guarantee for each depends
on the effects it performs.

From Zag’s root, point `GUILLOTINE` at a checkout of the linked revision.

```sh
python3 tests/word_regions.py "$GUILLOTINE"
./zag check-regions "$GUILLOTINE" --plan --json
./zag check-regions "$GUILLOTINE" --json
```

The first command exercises source admission and the emitted obligations.
The second inspects the plan. The third requests kernel replay. The
memory reader emits 288 obligations at this revision before the driver
groups identical arithmetic statements.

## Inspect a call

The memory profile records 24 selected [caller contracts](caller-regions.md).
Each points to the line containing the callee name. Its evidence comes
from the caller on that line. Some checks establish requirements before
the call. Others describe the range available **only on success**.

```sh
./zag check-regions "$GUILLOTINE" --plan --explain src/memory/memory.zig:614
./zag check-regions "$GUILLOTINE" --plan --explain src/memory/memory.zig:702
./zag check-regions "$GUILLOTINE" --plan --explain src/memory/memory.zig:703
```

At line 614, both paths through `word_in_bounds` establish the exact
relative bound used by `word_ptr_unchecked`. At line 702, `get_u256_evm`
passes the checked sum `offset + 32` to `ensure_capacity`. The reader
instantiates the flat early return, the already-covered buffer and the
newly extended buffer separately. Each successful path must establish
`checkpoint + offset + 32 <= total` for the resulting list length.
Line 703 uses that bound to check the addition and the actual comparison
in `get_slice_internal`. Changing the requested width to 33 or rejecting
an exact fit would break this implication. The public readers `get_byte` and
`get_u256` can return a slice error. Their read bounds apply only after
the slice check succeeds.

The same rules substitute `offset + data.len` for both data writers and
`dest + length` for the nonempty padded copy. The latter uses
`extendUninit`, which can call `reserveTotal` even when capacity suffices.
Other bindings cover the reserve and inline upgrade arguments, view
construction, fixed-size local arrays and word conversions. The reader
supplies the branch and return equations from recognized bodies. The
kernel checks arithmetic implications under those equations. Tracking
pointer identity across growth and enumerating every use of the memory
API remain outside this profile.

## What the obligations say

The target has a 64-bit `usize`. Write `total` for the list's current
length and `checkpoint` for the start of this view. The caller supplies
`checkpoint <= total <= capacity` and `total <= limit <= 2^32 - 1`.
The checkpoint condition also matters for a zero-length slice at offset
zero. A fully synchronized flat view has length `total - checkpoint`.
A nonempty view starts at the list pointer plus the checkpoint.

| Zig operations | Obligations |
| --- | --- |
| `loadWordBigEndian`, `storeWordBigEndian` | The four eight-byte ranges exactly partition the word. Each limb byte lies within the 32-byte region. |
| `word_in_bounds`, `byte_in_bounds`, both checked and both unchecked pointer methods | Every accepted offset fits `usize`. The entire word or byte is accessible on each flat and buffer-backed path. |
| `view`, `sync`, `resync`, `size`, `size_internal`, `get_slice`, `get_slice_internal`, `get_buffer_ref`, `clear` | View subtraction, start and end additions, slices and the checkpoint cast stay in range. Every view byte fits the returned list. |
| `get_byte`, `get_u256`, `get_u256_evm`, `bytes_to_u256`, `u256_to_bytes` | Successful slice reads and conversion buffers have the required extents. |
| `growWithinCapacityForWordWrite`, `growWithinCapacityZeroed`, `zeroHorizon` | The rounded size covers the request. The fixed and variable gaps and tails fit available storage. |
| `growBuffer`, `extendUninit`, `ensure_capacity`, `reserveTotal`, `upgradeInline` | Existing and newly grown regions cover successful requests. Copies out of inline storage fit their source and each of the pool, mapping and heap destinations. |
| `copyPaddedGrowing`, `set_data`, `set_data_evm` | Source and destination subranges, padding, vector accesses and scalar copies fit their buffers. |
| `set_byte`, `set_byte_evm`, `set_u256`, `set_u256_evm` | After successful growth each byte of the local one-byte or 32-byte array fits the destination. |
| `calculate_memory_cost`, `get_expansion_cost` | The reader checks that neither method accesses a raw buffer. Arithmetic checks cover the linear term, shift count, size projection and rounding order. |

For example, the flat word check tests `offset < flat.len -| 31`.
Saturating subtraction maps to natural-number subtraction. If a view has
fewer than 32 bytes the condition is false for every offset. On the
successful path Zag requires `offset + 32 <= total - checkpoint`. The
buffer-backed branch separately checks the checkpoint addition and the
subtraction after the short-buffer return. The pointer calculation then
requires `checkpoint + offset + 32 <= total`, including for an arbitrary
`u256` offset before truncation.

The growth rules use the success edge of `@addWithOverflow`. Clearing the
low five bits of the sum with 31 gives `((requested + 31) // 32) * 32`.
The source reader uses this identity and the ordering rules for `@min`
and `@max`. The kernel checks the resulting arithmetic. A capacity change
can move the buffer, so later ranges use the current backing. In the SIMD
loop the invariant is `i <= data.len`. The test addition must fit even on
the last evaluation. Only the body and update use the stronger condition
`i + vector_length <= data.len`.

## Ownership and cleanup paths

The reader translates each acquired resource into a duty to release or
transfer it. On an error, Zig runs registered `errdefer` handlers in
reverse order. For each resource the checker asks whether a release still
has a live resource and whether releases plus transfers equal acquisitions.
For the list and its header the order matters. A list release needs a live
header, and header destruction requires the list to have been closed.
The counts come from the actual registrations, explicit calls and mode
flags. The [tests](../tests/word_regions.py) exercise missing and duplicated
handlers, reversed cleanup and changed flags.

| Path | Local result |
| --- | --- |
| `init` | Failed `create` returns before acquisition. After creation, no fallible operation precedes initialization of the empty list. A capacity error closes the list before destroying the header. Success transfers both duties to the returned owner. |
| `init_borrowed`, `init_reserved`, `init_child` | No new release right is created. The child starts at the current list length and borrows the parent’s storage. The compile-time guard excludes flat parents. |
| `init_inline`, `init_inline_pooled` | The initial view is empty, uses the inline buffer and has no release right. |
| `upgradeInline` | Failure to commit a newly acquired pool entry or mapping activates its matching release or unmap handler. Success hands off the backing. A heap upgrade also leaves the memory instance borrowed. |
| `ownsBuffer`, `deinit` | The type and instance flags jointly control cleanup. An owned type may have a borrowed instance. Both borrowed cases return before list access. The owner clears the flag and releases the pair once. A repeat call on the same live header skips cleanup. |

The input contract relates `owns_buffer` to the unique right to release
this particular list and header. Only an owned type may carry the right.
Owned, inline and reserved flags are mutually exclusive. A borrowed
instance can have all three flags clear. The local count checks rely on
that contract and on Zig’s control flow and allocator semantics.

## Where the guarantee ends

These are conditional bounds and local cleanup properties. The translation
from Zig to arithmetic, Zig's interpretation of the source and imported
implementations remain trusted. Compile-time layout, tests, gas-cost
correctness, nonlinear gas arithmetic and the final gas-cost subtraction
are outside the proof.
The following responsibilities stay with callers and the platform.

- Keep the memory header, list and backing live, aligned and correctly
  associated. The full byte extent, including its end address, must fit
  `usize`. Keep flat views synchronized and exclude interfering changes.
  Retire pointers and slices when their backing changes. A released buffer
  must never be used again.
- Pass initialized bytes to reads and grant exclusive access for writes.
  The two standalone limb helpers require a 32-byte region. A direct
  unchecked pointer call requires the corresponding bounds predicate on
  the same unchanged view. Initialize newly exposed bytes left unwritten
  by `extendUninit` or fast word-write growth before any read.
- Use valid allocator, reservation, pool and callback contracts. The flags
  must identify live enclosing objects and contexts. Inline capacity is
  at most 4096 bytes. Successful growth provides the requested extent
  while preserving required bytes. Failure must preserve required ownership.
  The caller must release owned storage with its original allocator and
  arrange cleanup of pool, mapping and heap upgrades through their external
  owners.
- Use a fresh inline backing. Keep all external storage alive for each
  borrow. A child needs a backing compatible with its growth path and the
  imported non-flat child configuration. Exclude conflicting accesses
  while a child, an exposed list or a returned slice is in use.
- Keep input slices valid across growth and disjoint from destinations
  for `@memcpy`. The platform must permit full-vector strides at the
  checked alignment. The bounds do not prove pointer provenance, alignment,
  value correctness, zero initialization, eventual release or alias freedom.
