# Checking native frame stack lifetimes

The [reader](../compiler/depth_regions.py) follows the stack buffer borrowed
by each native frame in Guillotine’s [evm.zig](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/evm.zig).
The EVM call depth and the number of borrowed stacks are separate counters.
A hosted call can start with a nonzero call depth. Each counter must return
to its own entry value.

## Chunk ownership

[FrameStackPool](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/evm.zig#L906-L1055)
uses two native root buffers when installed. Other frames use a pointer
table backed by separately owned chunks. With no roots installed, every
frame uses the table. The pool lends buffers in order and requires returns
in reverse order. The initialized part of the **pointer table** can include
free buffers whose payloads have yet to be initialized.

For the standard configuration each stack contains 1,025 words, including
the sentinel. Alignment to 64 bytes rounds the 32,800-byte payload up to
a 32,832-byte stride. Each eight-entry chunk occupies 262,656 bytes. At heap index
`i`, the pointer table must name row `i / 8` and column `i % 8`.
The obligations check that the two indices reconstruct `i`, the entry
fits in the chunk and its bytes are disjoint from earlier entries in the
same chunk. Distinct chunks are disjoint by the allocation contract.

When extending the table, four operations can return out of memory. These
are growth of the stack table, growth of the chunk table, a request to
the thread-local cache or an aligned allocation. The last two are
alternatives. Each failure precedes transfer of a new chunk, publication
of a stack pointer and the borrow increment. An earlier successful table
growth can change capacity. Existing buffer addresses and table lengths
must remain valid. The arithmetic tracks issued and retired chunks across
these exits.

Trimming keeps the live prefix and rounds the retained stack count up to
whole chunks. Each iteration removes one last chunk, preserves coverage
of every retained stack and hands the removed chunk to the cache or the
allocator. At teardown the pool must have no outstanding borrows. The
reader also checks the initialized prefix and capacity of the
[thread-local chunk cache](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/evm.zig#L233-L253)
on take and return.

## Native borrow scopes

The caller checks cover the contiguous sequence from the depth increment
through the registration of frame cleanup. The source report records the
following sites in `borrow_scopes`.

| Caller | Acquisition | Deferred pool return | Deferred frame cleanup |
| --- | ---: | ---: | ---: |
| `execute_frame` | 5697 | 5701 | 5707 |
| `executeNestedStaticCodeWithProg` | 6222 | 6226 | 6242 |
| `executeNestedMutableCode` in static context | 6491 | 6495 | 6511 |
| `executeNestedMutableCode` in mutable context | 6598 | 6602 | 6618 |

Zig runs deferred statements in reverse order. On a successful frame
initialization, frame cleanup executes before the pool return and the
depth decrement. On initialization failure, the pool return is already
registered. On acquisition failure, the depth decrement is registered
and there is no lease to return. A failure before acquisition never
takes a stack.

The [call-stack helpers](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/evm.zig#L1258-L1285)
use inline storage and a dynamically grown overflow array. The checks
cover the inline and overflow indices, doubling and capping the growth
request, and initializing the newly allocated tail. Allocation failure
returns before publishing the new array.

`runInnerWithRootsImpl` and `callImpl` install two distinct aligned local
arrays and defer restoration of the previous root pointers. The caller
must start with an idle pool and complete all nested borrows before
these locals expire.

## What remains conditional

The inventory identifies each selected `fn` by line. It marks `callImpl`
and the three frame executors as **partial**. The reader rejects other
direct uses of the pool or borrowed-buffer locals in those bodies.
Operations outside the selected sequences must preserve depth and active
borrows, or balance their own nested calls before returning. The frame
initializer must end any partial borrow on failure. No frame or output
may retain a borrowed pointer after cleanup.

The checks assume a 64-bit target, the standard `u256` layout, a valid
exclusive pool, stable allocator choice, distinct allocations and a
thread-exclusive cache. Callers must enter within the configured maximum
depth. The Zig layout and defer rules, source translation, allocator
and array-list contracts, TLS initialization, thread cleanup, native
stack space, and the internal behavior of frame and JIT calls remain
outside the arithmetic proofs.

Run the source-reader tests from Zag’s root with `GUILLOTINE` pointing
to the linked checkout.

```sh
python3 tests/depth_regions.py "$GUILLOTINE"
```

The linked revision yields 124 obligations before deduplication. The
tests check caller scopes, source locations, arithmetic operands, error
exits and rejection of unsupported source changes. Kernel replay runs
in the integrated Zag check.
