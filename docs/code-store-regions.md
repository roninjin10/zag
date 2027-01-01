# Following padded bytecode into the database

The [store reader](../compiler/code_store_regions.py) checks the selected
calls in the database, speculative database and multiversion storage.
It uses the same [allocation and release model](pad-regions.md) as the
caller in the [baseline interpreter](tier0-regions.md).

Set `G` to the [pinned checkout](regions.md). Inspect the actual failure
cleanup, rollback and arena calls.

```sh
./zag check-regions "$G" --plan --explain src/storage/database.zig:2000
./zag check-regions "$G" --plan --explain src/storage/database.zig:1095
./zag check-regions "$G" --plan --explain src/block/speculative_db.zig:399
./zag check-regions "$G" --plan --explain src/block/mv_memory.zig:279
python3 tests/code_store_regions.py "$G"
```

Remove `--plan` to ask for kernel replay of the project profile. A token
count checks that the reader has emitted evidence for each direct
`code_pad` call and `freeAllCodeInMap` call in these three files. Other
methods named `alloc`, `dupe` and `free` are unrelated to this count.

## Conditional claims

The request must fit before the call. A successful copy has the length
and backing extent derived from the pad implementation. In particular,
a 32-byte immediate and the following STOP byte fit after the logical
end. The caller's code length is assumed to fit u32 on a 64-bit target.

| Path in the pinned source | What the checker follows |
| --- | --- |
| [Store](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/storage/database.zig#L1982-L2011) | Existing entries return before allocating a padded copy. The fresh allocation uses the pool for base entries and the database allocator for overlay entries. Allocation failure exits. A failed insertion runs the error cleanup on the same slice and handle. After insertion, an open snapshot causes an undo record for the same layer. The successful path returns without another fallible operation. |
| [Rollback](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/storage/database.zig#L1092-L1098) | The code arm removes an entry from the indicated layer. A successful removal uses that layer's allocator and the original padded extent. |
| [Clear](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/storage/database.zig#L536-L540) and [deinitialization](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/storage/database.zig#L634-L655) | The two calls to the iterator pass the overlay map. Each yielded value uses the overlay allocator before clearing or destroying the map. |
| [Borrowed registration](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/storage/database.zig#L1947-L1957) | The reader requires rejection during an active overlay or recording. It checks the address extent conditional on the borrowed padding promise. A Zig sentinel slice type alone only supplies a single sentinel. |
| [Speculative storage](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/block/speculative_db.zig#L390-L403) and [shard persistence](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/block/mv_memory.zig#L276-L283) | An arena supplies the copied code. The reader checks the padded result before publication and the address-designator slice on the applicable branch. |

The reader matches the control flow, data sources, allocator expressions,
error cleanup and value transfers in Zig. The kernel checks the emitted
arithmetic implications, including comparisons of the two allocator tags
derived from the source. Those tags distinguish expressions in this
model. They do not establish runtime identity of arbitrary allocators.

The [borrowed-code checks](evmc-regions.md) follow three upstream
test calls, the database wrapper and the EVMC cache and host adapter.
They check the spatial part of the borrowing requirement at those sites.

## What remains open

A live owned map entry must refer to its original allocation. This is an
entry condition of the release and iteration checks. Insertion checks
supply the corresponding extent for a fresh entry. A whole-history proof
would also have to connect every map change and snapshot operation,
exclude borrowed entries from rollback, and show that readers have
finished at release. Stability of allocators, map iterator behavior, other
undo arms, arena lifetime and synchronization are trusted. The profile
does not prove global uniqueness, absence of leaks or memory safety of
the whole database.
