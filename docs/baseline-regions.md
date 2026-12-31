# Checking the Tier 0 baseline interpreter

The [baseline reader](../compiler/baseline_regions.py) checks 16 declarations
in the original [baseline_interpreter.zig](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/frame/baseline_interpreter.zig).
It consumes the selected helpers in their declaration scopes, checks their
complete bodies and records the line of each `fn`. At this revision it emits
85 obligations before grouping equivalent arithmetic.

From Zag’s root, point `GUILLOTINE` at the checkout and run the reader tests,
inspect the plan, then request kernel replay.

```sh
python3 tests/baseline_regions.py "$GUILLOTINE"
./zag check-regions "$GUILLOTINE" --plan --json
./zag check-regions "$GUILLOTINE" --json
```

## Scope

| Helpers | Checked ranges and caller requirements |
| --- | --- |
| `JumpDests.bitmapLen`, `init`, `isMarked`, `mark` | Size addition, initial slice, initialization range and byte index for each bit. Supply at least `bitmapLen(code.len)` bytes, initialized for lookup or read-modify-write, with `pc < code.len`. |
| `pushValue`, `calldataLoadWord` | Full 32-byte loads and short copies into zeroed local arrays. PUSH requires a valid opcode position and a size from 1 through 32. |
| `mloadInline`, `mstoreInline` | Existing word access, lossless narrowing after the fast bounds check, expansion end and the word range after successful growth. |
| `mcopyInline`, `calldatacopyInline`, `returndatacopyInline` | Source and destination offsets, length checks, gas arithmetic and both slices. MCOPY allows overlap. External input slices must be disjoint from the destination. |
| `haltInline` | The borrowed output fits the live flat view at the point it is returned. The caller must keep it valid until consumed. |
| `landing`, `finish`, `sloadInline`, `delegateOp` | Spill and retained stack addresses, a caller-supplied word slot, the opcode table index and both positions of the two-item dispatch bridge. |

In the return-data path, the code checks the source offset and remaining
length before the zero-length return. The length cast occurs before the
destination room check. Its obligation uses only the earlier source bound.
The other two copies take the zero-length shortcut before checking offsets.

## Conditions on the result

The model uses 64-bit addresses, 256-bit words, the [stack layout](stack-regions.md)
including its sentinel and the [memory contracts](word-regions.md). Slices
must remain live with initialized readable bytes, writable destinations and
representable bounds. The frame, gas pointer, slot, dispatch bridge and
at least 256 handler entries must be valid across the relevant calls.

The combined proof checks the success condition of `checkMemoryBoundsFast`
in [the bounds reader](../compiler/bounds_regions.py) against Guillotine’s
original `verified_ops.zig`. The requested width fits the configured limit
and the offset is at most the limit minus that width. Both word helpers
use these results before narrowing. A successful in-place growth exposes the
requested range at checkpoint zero. Store growth can leave the target word
uninitialized until the immediate overwrite.

The reader trusts the external call summaries, Zig semantics, database,
gas, dispatch and allocator behavior. The obligations do not cover callers
in the tail-call interpreter, scheduling, promotion, bitmap scanning,
opcode results, or lifetime beyond the stated contracts.
