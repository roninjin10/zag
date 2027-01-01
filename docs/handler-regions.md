# Checking the memory opcode handlers

Zag reads the [production memory handlers](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/instructions/handlers_memory.zig#L1-L573)
from a Guillotine checkout. The [reader](../compiler/handler_regions.py)
consumes both top-level copy helpers and the entire `Handlers` declaration,
including cold paths, error returns and tail calls. It checks the exact
forwarding body of `chargeGas` and generates obligations for the other
16 functions. A separate [local array reader](../compiler/copy_entry.py)
checks both direct calls in the overlap test. The remaining tests are excluded.

The reader substitutes the current stack position into each primitive
requirement after previous pops. At the native `copySmall` call, it
combines the actual checkpoint and both offsets with each of the five
`copyEnds` branches, including failures of earlier branches. Each pair of
head and tail windows must fit the live range and the address space. See
[the second production caller](tier0-regions.md) for the Tier 0 path.

Run from Zag’s root with `GUILLOTINE` pointing to the checkout.

```sh
python3 tests/handler_regions.py "$GUILLOTINE"
./zag check-regions "$GUILLOTINE" --plan --json
./zag check-regions "$GUILLOTINE" --json
```

The tests cover the inline copy sizes from zero through 64 and exercise
the generated arithmetic on stack and address boundaries. The second
command lists the obligations. The last command requests kernel replay.

## Dispatch and stack requirements

A basic block must have validated the incoming stack. At each handler
entry, `height = cap - sp` with the downward-growing [Stack](stack-regions.md)
layout. Capacity fits in 12 bits. The stack has an extra initialized
sentinel at index `cap`. The target uses 32-byte words and 64-bit addresses.

| Opcode | Dispatch must supply | Stack height on normal continuation |
| --- | --- | --- |
| MLOAD | At least one word | Unchanged |
| MSTORE, MSTORE8 | At least two words | Decreases by two |
| MCOPY | At least three words | Decreases by three |
| MSIZE | One free slot | Increases by one |

The reader instantiates the Stack profile’s requirements at each unchecked
call with the current pointer. Native handlers use a separate
[register view](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/preprocessor/handler_abi.zig#L247-L291).
Under its ABI, a pop can reload the sentinel and a push can spill to it.
The two direct MCOPY operands at `sp[1]` and `sp[2]` must both be below
the sentinel. The obligations cover all 32 bytes of each slot. Tail calls
forward the original operands. The profile assumes that dispatch establishes
the initial height and that the ABI implements these operations faithfully.

## Guards, growth and copies

- MLOAD, MSTORE and MSTORE8 use the [memory profile](word-regions.md)
  contracts. An accepted word or byte must fit in the current view.
  Growing handlers use the new view after success or recheck the word
  after allocating. The general handlers first check the machine cast,
  then the overflow flag and configured limit, then narrow to 32 bits.
  The actual access must fit the checked extent.
- Native MCOPY handles zero bytes without constraining the offsets.
  Positive counts must fit the flat length before subtraction. Each
  accepted offset must leave room for the full count. These checks
  apply independently to the inline copy and the larger `@memmove`.
- General MCOPY bounds all three operands before adding the lengths.
  The larger end must cover both ranges and fit a 32-bit growth request.
  After successful growth the code reacquires the list and checks both
  checkpoint-relative ends against its current length. The proof uses
  those final guards before forming the slices.
- Each vector call from `copySmall` must satisfy
  `width <= count <= 2 * width`. The two `copyEnds` windows fit and
  cover the range. The reader requires both loads before either store.
  Source and destination may overlap.

## What remains conditional

The source reader, call summaries, Zig semantics and target layout are
trusted. The frame, cursor, initialized stack suffix, backing storage,
arena and synchronized views must be valid. The top register must represent
the actual top. Hooks and gas calls must preserve live operands, permissions
and pointers. Dispatch, register operations, error handling and callbacks
must obey their own memory contracts.

The memory and stack results apply under their respective caller contracts.
The handlers use their summaries. A successful in-place growth must expose
the requested bytes. The fast full-word store may leave its destination
uninitialized until the immediate overwrite. On failure the backing must
remain valid. The [bounds reader](../compiler/bounds_regions.py) verifies
the `checkMemoryBoundsFast` success contract against the same snapshot.
The width fits the limit and the offset is at most the remaining room.
Copy gas uses the constant 3. Byte-array vector accesses and overlapping
`@memmove` rely on Zig’s specified operation semantics.

The separate [CopyEnds theorem](regions.md#how-proof-and-source-meet)
covers the byte values written by the two vector stores when both windows
are read before either store and the count is between one and two window
widths, inclusive. The full MCOPY opcode and imported `@memmove` have no
end-to-end value proof here. Gas correctness, ownership across dispatch,
the block validator and compiled machine code remain outside the claim.
