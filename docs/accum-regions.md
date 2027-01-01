# From block totals to per-instruction stack bounds

Consider `PUSH1, DUP2, SWAP2, POP`. The final height is only one word above
entry. The block still needs **one input and two free slots**. DUP2 reaches
below the pushed word, and the stack peaks before POP. At capacity three,
only entry height one works. The successive heights are 1, 2, 3, 3 and 2.

The [accumulator reader](../compiler/accum_regions.py) checks the ten methods
of [BlockAccumulator](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/core/verified_ops.zig#L21-L99)
and the [iterator's scan, switch and metadata conversion](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/bytecode/bytecode.zig#L319-L389).
It checks the empty accumulator and each update branch, including branches
that keep an earlier extreme.

## Prefix argument

The [stack prefix theorem](../lib/RegionTrace.zag) counts the inputs and
outputs of each instruction. An operand that is only inspected contributes
to both counts. This accounts for the depth of DUP and SWAP without
changing their net effect.

| Switch arm | Inputs | Outputs |
| --- | ---: | ---: |
| Regular, including PUSH0 | Table inputs | Table outputs |
| PUSH1–32 | 0 | 1 |
| DUPn | n | n + 1 |
| SWAPn | n + 1 | n + 1 |

Let `taken` and `given` be the cumulative counts before an instruction.
Both start at zero. The signed effect equals `given - taken`. The two
requirements also start at zero. Their updates use natural subtraction,
which returns zero for a negative difference.

```text
demand' = max(demand, taken + inputs - given)
growth' = max(growth, given + outputs - (taken + inputs))
```

For each update, the reader checks that the new requirement covers the
old value and the new difference. It must also be at most every common
upper bound. These three conditions characterize the maximum exactly.
Zag checks the accumulated effect against the updated counts separately.

A successful [entry check](entry-regions.md) covers both requirements.
Each update retains the bounds for earlier instructions. At any covered
step the arithmetic proves that the incoming height supplies the inputs,
that `height + outputs <= cap + inputs`, and that the next height satisfies
`next + inputs == height + outputs`. In particular, PUSH and DUP have a
free slot. The [operand reader](operand-regions.md) specializes the
conditions to selected handler bindings.

## Representation and scope

The obligations represent a signed field `v` by the natural number
`2^31 + v`. For a prefix of `count` instructions, each extreme has
magnitude at most `255 * count` because regular arities fit in a byte
and DUP and SWAP depths are in 1 through 16. The scan uses the
[positive instruction width](bytecode-regions.md) to bound the count.
The sufficient input limit is `255 * code.len <= 2147483647`, or
8,421,504 bytes. This leaves the minimum safe to negate in signed i32.

The iterator stores nonnegative i16 requirements. If a requirement exceeds
32,767, the getter returns 32,767. With capacity strictly below that value,
a saturated minimum exceeds every valid height and a saturated peak exceeds
all available space. The separate u16 getters use the same argument with
65,535. The checks also split exact and saturated gas arithmetic. Gas
pricing and dynamic charges remain external.

The proof assumes an initialized live stack, correct arities and a
successful guard on the same block and capacity. Actual execution must
follow the accounted prefix and respect its stack effects. Source
interpretation and the connection between Zig steps and the abstract
trace remain trusted. The reader does not follow every dispatch path,
verify schedule transport or certify handler execution.

## Reproduce

Set `G` to the [pinned Guillotine checkout](regions.md) and run from Zag's root.

```sh
python3 tests/accum_regions.py "$G"
./zag check-regions "$G" --plan --explain src/core/verified_ops.zig:55
./zag check-regions "$G"
```

The tests exercise concrete prefix and saturation witnesses and check
that changing an update changes the proof or stops capture. The plan
shows SWAP's minimum update. Only the last command runs kernel replay.
