# Fused memory handlers

The [fusion reader](../compiler/fusion_regions.py) checks six native entries,
four growth paths, five general handlers and `charge_memory_expansion` in
[Guillotine’s original Zig source](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/instructions/handlers_memory_synthetic.zig).
For each stack primitive, the reader establishes operand and slot bounds
at the current stack position. That includes `drop_unsafe` with the actual
drop count. Use `--callers` for the source line and goal IDs.

From the Zag root, set `G` to the [pinned checkout](regions.md) and inspect
the store in `add_mstore_grow`.

```sh
python3 tests/fusion_regions.py "$G"
./zag check-regions "$G" --plan --explain src/instructions/handlers_memory_synthetic.zig:287
```

The explanation at line 287 includes the live stack operand at `s.sp[2]`
and separate bounds for two ways to reach the store. In-place growth must
supply the requested word at checkpoint zero. On the allocator path, the
subsequent `word_in_bounds` check establishes room in the new view, which
can have a nonzero checkpoint. A successful allocation supplies no such
premise by itself. Remove `--plan` to request kernel replay of the full
profile.

## Stack and dispatch

| Fused instruction | Dispatch requirement | Successful transfer |
| --- | --- | --- |
| `PUSH_MLOAD_INLINE` | One free slot | Spill the old top and increase height by one. |
| `PUSH_MSTORE_INLINE`, `PUSH_MSTORE8_INLINE` | One operand | Consume one and reload through the sentinel. |
| `DUP2_MSTORE` | Two operands | Use the second item for the offset, retaining it as top. Height decreases by one. |
| `ADD_MSTORE` | Three operands | Store the third item and drop three. The reload may reach the sentinel. |
| `PUSH_MEMORY_OUT_OF_BOUNDS` | Valid entry stack | Flush and exit with unchanged height. |

The [stack layout](stack-regions.md) grows downward. A direct operand
read must lie strictly below the cached top and before the sentinel.
Spills and reloads may use the sentinel. The reader checks outgoing
height and spill addresses, plus the original operands at fallback calls.
The general handlers use the prevalidated entry height and preceding pops.
Tracer assertions supply no premises.

An inline offset uses item 1 and a successor at item 2. Continuing handlers
without metadata use item 1 for the successor. The caller supplies a live,
initialized dispatch window of the appropriate shape. These indices rely
on the dispatch ABI and the scheduler’s choice of opcode.

## Bounds and assumptions

The model uses 64-bit addresses, 256-bit words, a 12-bit stack capacity
and a capped memory limit from 32 through `maxInt(u32)`. The offset after
wrapping addition can be any word. Growth checks either the immediate
limit subtraction or the successful `checkMemoryBoundsFast` contract
before narrowing. The general handlers use the expansion postcondition
only once the call succeeds. The helper establishes that postcondition
even when gas checks are disabled.

The result relies on the [memory contracts](word-regions.md), live frame
and stack, valid allocation and failure states, and hooks that preserve
operands and backing. In-place word writes immediately overwrite the
reserved word. The check covers spatial bounds and stack effects. Opcode
values, gas accounting, allocator lifetime, scheduling and native code
are outside its scope. The reader matches the exact `chargeGas` forwarder
and excludes the test program and test helpers.
