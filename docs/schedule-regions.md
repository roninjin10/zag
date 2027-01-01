# Producing stack metadata

The [schedule reader](../compiler/schedule_regions.py) follows Guillotine's
[dispatch builder](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/preprocessor/dispatch.zig)
from raw instruction scans to the items read at [block entry](entry-regions.md).
It consumes the selected Zig methods before publishing any obligations.
The reader checks which fields are copied, which calls run before an exit
and which item gets overwritten. The kernel checks arithmetic implications
for those paths. No assertion in the builder supplies a premise.

## First block

Both builders scan from PC zero with zero initial gas.
[`init`](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/preprocessor/dispatch.zig#L827-L984)
uses the original iterator's bytecode through `calculateFirstBlockInfo`.
[`initFromCode`](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/preprocessor/dispatch.zig#L1349-L1491)
calls `Iterator.blockInfoIn` directly. Each passes the same presence flag
to `finishSchedule` that it uses to decide whether to append item zero.

When the item is absent, all three source comparisons have failed.
The [accumulator](accum-regions.md) returns nonnegative requirements,
each capped at 32767. The proof encodes the cap as
`x - (x - 32767)` with natural subtraction. A zero result forces the
original requirement to be zero even when the accumulator could represent
a much larger value. Given a live height `entry <= cap`, the proof derives
both signed prefix bounds for the skipped guard.

- `entry + low >= 2147483648` covers the deepest input.
- `entry + high <= cap + 2147483648` covers the highest growth.

Here `low` and `high` use the accumulator's biased i32 representation.
If the item is present, the reader checks the transfer of both signed
fields. The entry profile checks the guard in `Frame.interpret`.

## Blocks, headers and cursors

| Path | Checked relation |
| --- | --- |
| Raw scan | With `count <= pc < length`, another accumulator step fits the signed budget. A fused scan reads a byte strictly before its end. A plain step, PUSH clamped to the code length, or positive instruction width preserves prefix progress. |
| [BlockBuilder](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/preprocessor/dispatch.zig#L1657-L1702) | Opening a block resets the accumulator. JUMPDEST, BLOCK_BEGIN and folded fall-through headers select the just-appended item. A non-null header below the length at opening stays below every later length. Closing writes both requirements through `JumpDestMetadata.init`. |
| [emitBlock](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/preprocessor/dispatch.zig#L1543-L1653) | The start check protects the initial read. Reservation covers a handler and metadata. The saved header at the old length plus one is writable even if no body items were appended. A caller may still need to append the next block. |
| [finishSchedule](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/preprocessor/dispatch.zig#L1707-L1761) | The implicit STOP precedes the invalid-jump handler and two final STOPs. With either first-block layout, the initial cursor is in range before the invalid handler. Even the last handler and metadata pair in the body has a successor. |
| [Static jumps](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/preprocessor/dispatch.zig#L1830-L1930) | Both static layouts reserve adjacent patch slots. Resolution copies the record at destination plus one and advances the cursor immediately past that record. An unresolved jump uses empty metadata and the invalid handler. |

## Assumptions and limits

The signed step proof requires `255 * length <= 2147483647`, or at most
8,421,504 bytes. The raw builder's successful `codeFitsPc` branch
implies this for PC types with maximum at most 8,421,537. Wider PC types
need the length bound separately. The [bytecode](bytecode-regions.md)
and accumulator profiles supply instruction widths, prefix invariants,
getter semantics and initialized iterator bounds for the same code.

The reader trusts composition of local steps, list growth and append
semantics, correct selection of plain and fused instructions, disjoint
records, faithful jump-table lookup and handler layouts. It does not prove
equivalence of the builders, pointer validity, dynamic gas accounting or
execution of a scheduled block. The report marks methods with additional
unverified operations as partial.

## Reproduce

From Zag's root, set `GUILLOTINE` to the [pinned checkout](regions.md).

```sh
python3 tests/schedule_regions.py "$GUILLOTINE"
./zag check-regions "$GUILLOTINE" --plan --explain src/preprocessor/dispatch.zig:1376
./zag check-regions "$GUILLOTINE" --plan --explain src/preprocessor/dispatch.zig:1927
```

The focused tests use in-memory edits to exercise failure cases, including
a missing one-slot requirement and a metadata copy from the wrong item.
The two plans show the omission and static-copy obligations. Remove
`--plan` for kernel replay.
