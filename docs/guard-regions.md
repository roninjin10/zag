# Stack guards and checked extents

The [reader](../compiler/guard_regions.py) consumes ten complete declarations in
[Guillotine’s verified_ops.zig](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/core/verified_ops.zig).
It matches the result enum, function signatures, casts, control flow and
wrapper calls. Comparisons and return tags drive the arithmetic obligations.

## Block entry

For a stack height `size`, required inputs `minimum`, peak additional
words `growth` and capacity `cap`, the three guards classify each return.

| Tag | Condition |
| --- | --- |
| Underflow | `size < minimum` |
| Overflow | `size >= minimum` and `size + growth > cap` |
| OK | `size >= minimum` and `size + growth <= cap` |

The reference path widens the addition to 64 bits. The fast path checks
that the required interval exists before subtracting from capacity. Both
optimized guards use Zig’s wrapping `u32` subtraction. The reader splits
the difference into two cases. At or above the minimum it is
`size - minimum`. Below the minimum it is `size + 4294967296 - minimum`.
The obligations check both cases against the actual comparison, including
why the wrapped result cannot pass.

The span guard is checked first for arbitrary `u16` spans. To obtain the
capacity guarantee, the caller must use `blockEntrySpan` computed from
the same metadata with capacity below 65,535. Zag checks the zero span
and the inclusive interval length separately, including the narrowing cast.

A successful guard places every input index below the entry height and
bounds every peak up to the declared growth. This depends on accurate
block metadata, a valid initialized stack and a caller that honors the
guard. The [entry reader](entry-regions.md) checks how the metadata
initializer and selected dispatch callers meet these conditions. It assumes
the schedule delivers the correct metadata for each block.

## Other scalar checks

`checkedCapacityAdd` has separate exact and carry paths for the 64-bit
`@addWithOverflow` result. A non-null return must equal the mathematical
sum and fit the limit. A null return requires a sum above the limit.

Both dense jump checks require a successful destination to lie below the
table length. The reference cast to `u32` assumes an unsigned program
counter of at most 32 bits. Compatibility with the fast guard requires
`dense_len <= maxInt(PcType) + 1`. The checks cover indices only. A caller
still needs a live initialized table of the stated length.

Run the reader tests from Zag’s root with the linked Guillotine checkout.

```sh
python3 tests/guard_regions.py "$GUILLOTINE"
```

The source tests inspect the generated paths and rejection of unsupported
changes. The integrated Zag check performs kernel replay separately.
