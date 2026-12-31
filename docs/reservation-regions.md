# Checking Guillotine’s memory reservations

The [source reader](../compiler/reservation_regions.py) consumes all eight
methods of [Reservation](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/memory/reservation.zig#L29-L167).
It reads the struct, platform predicates, syscall arguments, guards, assignments
and returns in source order. The test helper `procStatusKb` and the tests that
follow the struct are outside the proof. An unsupported statement in a checked
method stops analysis before any obligations are published.

From Zag’s root, point `GUILLOTINE` at the checkout of the linked revision.

```sh
python3 tests/reservation_regions.py "$GUILLOTINE"
./zag check-regions "$GUILLOTINE" --plan --json
./zag check-regions "$GUILLOTINE" --json
```

The first command exercises the reader and checks boundary examples. The plan
shows the source sites and arithmetic. The final command requests kernel
replay. The reader emits 121 obligations before the driver combines equivalent
statements.

## How the ownership calculation works

For one exclusive owner, `issued` counts bytes granted by successful mappings
and `released` counts bytes returned by whole-range unmaps. These are
mathematical counters used only in the proof. The invariant is
`released + reserved == issued`. The writable prefix has length `cap`.
Both the list length and the dirty watermark must fit that prefix, and the
prefix must fit the mapping.

| Method | Checks |
| --- | --- |
| `map` | A successful request covers a nonzero whole number of pages. The initial slice retains the mapping base. Demand commitment starts with zero writable bytes. Failure leaves no new grant. |
| `unmap` | The nonzero branch has an outstanding grant. The released span equals all remaining bytes. The reset descriptor takes the empty branch if unmapped again. |
| `of`, `base`, `committed` | Field offset subtraction recovers the enclosing address under the field contract. Base access requires a live mapping. The reported charge fits the grant. |
| `commit` | Alignment arithmetic fits `usize`. The rounded size fits the reservation. Saturating multiplication and clipping yield a page-aligned growth target. After refusal the retry is smaller and still sufficient. |
| `protectTo` | Both libc and direct Linux calls cover the extension from capacity to the target. Success preserves existing items. Failure keeps the old prefix and outstanding grant. |
| `decommit` | The fixed replacement covers exactly the tail from `keep` to capacity. The clamped list length and dirty watermark fit the retained prefix. Neither replacement nor refusal changes the total grant. |

For example, a successful decommit replaces the interval
`[base + keep, base + cap)` with inaccessible pages. Its length is
`cap - keep`. The proof accounts for the retained prefix, replaced tail and
previously inaccessible suffix through
`released + keep + (cap - keep) + (reserved - cap) == issued`.
Only `unmap` returns the reservation to the OS.

## Assumptions and limits

- The target uses a 64-bit `usize`. This profile covers 4, 16 and 64 KiB
  pages with a 64 KiB granule. The runtime page size is stable,
  `page_size_min` divides it, and `page_size_max` is at most 64 KiB.
- Each live descriptor owns a non-overlapping, page-aligned region whose
  exclusive end fits `usize`. The reserved length is a granule multiple
  and the writable length is a page multiple. Unsupported platforms start
  empty. A list pointer must designate the actual field of a live descriptor.
- The reader trusts Zig’s layout and operation semantics, the documented
  behavior of `ArrayList.initBuffer` and `alignForward`, and the absence of
  mapping effects from diagnostics. Assertions add no safety premises.
- The OS and Zig syscall wrappers must honor the requested extents and
  permissions. Successful anonymous `mmap` supplies fresh storage.
  `MAP_FIXED` replaces exactly the specified tail. `mprotect` changes the
  requested protection. Refusals must preserve ownership and the old usable
  prefix. Whole-range `munmap` must succeed. The proof does not establish
  those platform guarantees or page contents.
- Callers must transfer ownership without duplicating it, prevent interference,
  retire invalidated views, and eventually unmap the reservation. The checks
  establish per-method bounds and ownership accounting under that contract.
  They do not establish that every caller releases its mapping.
