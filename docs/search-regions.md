# Checking Guillotine’s search and copy loops

Zag reads three ordinary Zig functions from
[verified_ops.zig](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/core/verified_ops.zig#L334-L379).
The caller supplies raw pointers and a count of elements. The checks cover the
element index, the last byte of each access and the arithmetic used to advance
the loop. The binary search can read any initialized table. Sorting affects
the result, but cannot affect the bounds on a read.

| Function | Invariant at the loop head | Strictly decreasing quantity |
| --- | --- | --- |
| `isValidJumpdestBytes` | `pc <= len` | `len - pc` |
| `bsearchJumpTableU32` | `lo <= hi <= len` | `hi - lo` |
| `copyEvmBytes` | `i <= len` | `len - i` |

## What the reader checks

[The reader](../compiler/search_regions.py) selects unique top-level
definitions, consumes the signatures and bodies, and rejects unsupported
statements or calls. These routines have no ordinary callees. Their loop
shapes determine the invariants above. The bounds, expressions, subscripts
and branch conditions come from the supplied code.

The initial values must establish the invariant. Each iteration starts with
fresh natural numbers satisfying that invariant and the actual loop guard.
Each path back to the loop must preserve the invariant and decrease the
quantity in the table. For instance, the scanner’s early return on a
truncated PUSH leaves `step <= len - pc` on the continuation. That fact
justifies both the addition and the next value of `pc`. The ordinary
one-byte advance must be safe independently of the PUSH guards.

Unsigned subtraction requires a proof that the operands are ordered.
Addition must fit the destination width. The binary search’s one-bit right
shift is division by two on natural numbers. The table read requires both
`mid < len` and `pcs_base + mid * 4 + 4 <= 2^64`. Address arithmetic here
uses mathematical integers, including the exclusive upper bound.

## Caller contract and scope

The target has a 64-bit `usize`. Each region must remain live, aligned and
accessible throughout the call. Its byte length must fit in `usize`, and its
exclusive end address must be at most `2^64`. The scanner requires `len`
initialized bytes. The table requires `len` initialized `u32` elements. The
copy requires `len` initialized source bytes and a disjoint writable region
of `len` bytes. A zero count permits no accesses.

The arithmetic proofs depend on those caller obligations and the source
reader’s translation. They leave pointer provenance, caller ownership,
functional results and Zig compiler correctness outside the claim.

## Run the checks

With `GUILLOTINE` pointing to the checkout, run from Zag’s root.

```sh
python3 tests/search_regions.py "$GUILLOTINE"
./zag check-regions "$GUILLOTINE" --plan --json
./zag check-regions "$GUILLOTINE" --json
```

At the linked revision the reader emits 35 obligations before Zag groups
identical arithmetic statements. The Python tests check source locations,
loop facts, sensitivity to changed operands and rejection of unsupported
declarations. The second command displays the plan. Look for the three
functions under `kernels`. The final command requests kernel replay for
the complete set of regions.
