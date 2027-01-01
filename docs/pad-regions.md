# Checking Guillotine’s bytecode padding

The [reader](../compiler/pad_regions.py) consumes all three functions and both
tests in [code_pad.zig](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/storage/code_pad.zig).
Set `G` to a checkout at the linked revision. From Zag’s root, run the
reader tests, inspect the deferred release, then request full kernel replay.

```sh
python3 tests/pad_regions.py "$G"
./zag check-regions "$G" --plan --explain src/storage/code_pad.zig:52
./zag check-regions "$G" --json
```

## Why the extra 33 bytes matter

A final `PUSH32` may consume 32 bytes beyond the logical end of code.
Execution then needs one more zero byte for `STOP`. The reader takes the
padding count from `pub const len`. Reducing it to 32 breaks the obligation
`size + 32 < extent` even though the first byte of the pad still exists.

Both constructors add the pad to the input length **before** the allocator
can return an error. A 64-bit caller must supply
`size + pad <= 18446744073709551615`. The reader requires the exact
`try` control flow. Failure exits before either write. Only success gives
the reader a fresh allocation with `extent = size + pad` and a representable
end address.

The copy initializes the prefix from the input. The fill starts at that
prefix’s end and initializes the remaining bytes. Zag checks the copy
lengths, the fill operand, the ranges and the returned slice’s offset,
length and padded end. For `alloc`, the sentinel index must be inside the
filled suffix and its value must match both the fill and the result type.
The plain slice returned by `dupe` borrows arena storage.

## Four local calls

| Source line | Caller obligation |
| --- | --- |
| 41 | The three initialized bytes passed to `dupe` fit with the pad. |
| 44 | The empty literal still requests 33 bytes. On success, `empty.ptr[0]` is inside the fill despite the logical length of zero. |
| 51 | The two initialized bytes passed to `alloc` fit with the pad. |
| 52 | The deferred `free` receives the original result and allocator. Reconstructing the allocation from the logical length gives exactly 35 bytes. |

The reader counts the literal elements and uses the constructors’ actual
slice bounds and fill values. It checks the suffix reads on every loop
iteration. Test expectations never supply assumptions. The arena test
registers cleanup before either allocation, so a failure of the second
call still releases the first allocation when the arena closes. In the
other test, registration follows successful allocation and precedes all
fallible assertions. The reader rejects missing, duplicated or misplaced
cleanup and extra statements.

## Remaining assumptions

For other callers, input bytes must stay live and initialized across
allocation. All live ranges must have representable ends. Allocation must
supply fresh disjoint storage on success and transfer no storage on error.
Keep the arena live through the last use of its copies. Release an owned
result once, unchanged, with the original allocator after the last use.
A zero sentinel alone gives no right to release a slice.

The arithmetic checks rely on the source translation, Zig’s semantics for
slices, pointers, builtins, `try` and `defer`, and the allocator and testing
library contracts. They do not establish pointer provenance or the behavior
of every external caller or database advertising pre-padded code.

The [database and block store checks](code-store-regions.md) instantiate
these size and extent rules in the production callers. They also inspect
the two allocator choices and the ordering of error cleanup.
