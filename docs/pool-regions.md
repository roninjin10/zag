# Checking Guillotine’s frame memory pool

The [pool reader](../compiler/pool_regions.py) consumes the declarations and
complete method bodies in [frame_memory_pool.zig](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/memory/frame_memory_pool.zig#L29-L245).
It checks the order of stores, calls and error returns. It extracts comparisons,
step sizes, growth requests and retention limits used by the obligations.
An unexpected call, cleanup order, pointer type or statement stops capture.
Assertions supply no premises.

## Slots and borrows

The pool owns a table of pointers to distinct, separately allocated slots.
Each slot owns a separate reservation. Let `count` be the initialized table
length and `live` be `in_use`. At method boundaries the first `live` entries
are lent to frames. The other `count - live` entries are empty and available
for reuse, up to `max_retained_buffers`. A grow can move the pointer table
while preserving the addresses of all slots.

The checks cover each indexed table access in words and bytes. For example,
`release` searches the live prefix backward. On a miss, any matching member
must still be below the new cursor. On a match, two stores swap the matching
slot with the last live slot. The live prefix then shrinks by one. Only the
returned slot becomes free, even when the caller ended a frame out of order.

Zag models a slot’s identity by its **old index**. For each new index it
considers the last applicable store or, if no store matched, the original
entry. For every pair of new indices mapping to the same old owner, the
indices must be equal. This includes the case where both stores target the
same position.

- For `release`, the table initially keeps its length. The returned owner
  must move to the new free boundary. Other borrowed owners stay live and
  previously free entries keep their positions. A subsequent removal must
  target a free slot.
- For `destroyAt`, the new length must be exactly one smaller. All remaining
  owners have valid old indices, none references the removed slot and the
  live prefix stays unchanged. Injectivity and the new length account for
  all survivors.
- `trim` walks only free slots. After removing an entry the next cursor
  must fit the shortened table. A failed decommit leads to destruction,
  followed immediately by the next iteration.
- `deinit` traverses the fixed table once. Each iteration extends a destroyed
  prefix. The table itself is freed after the final slot. Callers must end
  all borrows before teardown.

## Allocation and failure

The reader tracks unpublished resources along each exit and records them
in `resource_exits`. For slots and reservations separately, arithmetic
obligations check the balance `granted = retired + count`. The counters
are mathematical bookkeeping. Receiving an adopted reservation counts
as a grant.

| Path | Cleanup or transfer |
| --- | --- |
| `adopt` declines a reservation or cannot grow the table or allocate a slot | Unmap the incoming reservation once |
| `acquire` cannot grow the table or allocate a slot | No unpublished resource needs cleanup |
| `acquire` allocates a slot but mapping fails | The registered `errdefer` destroys the unpublished slot |
| Successful append | Publish one fully initialized slot and its reservation |
| `destroy` | Unmap the reservation before freeing its slot |

A successful table growth can persist across a later allocation failure.
The table’s length and existing slots remain unchanged on these exits.
A successful `acquire` reuses the first free slot or borrows the newly
appended one. It resets the list length before returning a pointer to
the list. Callers must commit enough space before writing.

## Assumptions and limits

The checks apply to enabled pools with 64-bit addresses and eight-byte
pointers. The page size is a positive power of two dividing a reservation
granule of at most 65,536 bytes. The reader checks the arithmetic needed
to round up the reservation and trim sizes, and the bound on the prefix
passed to `decommit`. Alignment itself follows the library contract.

The caller supplies an exclusive, well-formed pool. Reservations have
the configured size, with lengths and reservation dirty marks within the
committed prefix. Slot dirty and recent marks fit the reservation. Adoption
requires unique ownership, and touched bytes fit the committed capacity.
Borrowers must preserve the descriptor and give up access when returning
the buffer. Pointer equality identifies a current lease under this
contract. A stale pointer to a reused address is outside the model.

The proof depends on the source reader, the correspondence between indices
and distinct objects, and contracts for `ArrayList`, allocator, Reservation,
logging and assertion calls. The separate reservation checks do not verify
OS behavior or compose an end-to-end proof for all external callers.
The pool claim omits initialization of payload bytes, native-code
correspondence and the effectiveness of the page-retention policy.

## Exercise the reader

From Zag’s root with `GUILLOTINE` pointing to the linked checkout, run

```sh
python3 tests/pool_regions.py "$GUILLOTINE"
```

At that revision the reader emits 142 obligations across the type constructor
and ten methods. The tests compare the owner relation to concrete stores for
all pools of up to eight slots, check the five allocation failure paths
and verify source sensitivity. The integrated Zag check submits the
universal arithmetic obligations for kernel replay.
