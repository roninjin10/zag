# Following an EVMC bytecode loan

An EVMC host supplies a pointer and a count. A callee that reads a PUSH32
immediate past the last instruction and then reads STOP needs 33 extra
zero bytes. A Zig `[:0]const u8` type guarantees only the first sentinel.
The caller must explain where the other bytes came from and how long
they remain readable.

Use the [pinned checkout](regions.md) and run the following from Zag.

```sh
./zag check-regions "$G" --plan --explain src/evmc_c_api.zig:425
out="$(mktemp -d)"
./zag check-regions "$G" --record "$out/regions.json" --html "$out/regions.html" --callers
```

The first command displays a plan. The second checks all selected profiles
and creates a report. Search the report for the following locations.

| Location | What to inspect |
| --- | --- |
| [Database test](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/storage/database.zig#L5092-L5117) | The test zeroes a stack array and copies only the logical prefix. The reader follows the suffix through the wrapper and all three attempted calls, including the two that expect a refusal. |
| [Entry and validation](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/evmc_c_api.zig#L482-L500) | Two entry points, both fusion selections and 15 revision arms forward the original code pointer and length. Absent pointers require zero length after validation. Present pointers still need a host storage guarantee. |
| [Cache resolution](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/evmc_c_api.zig#L395-L415) | Expand the return evidence at line 411. The driver requires six conclusions from each of two origins for a non-null padded result. |
| [Stateless preparation](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/evmc_c_api.zig#L417-L435) | The non-null cache result reaches the borrowing setter. The null result uses the original code and the copying setter. The latter path still has an explicit u32 input size premise. |
| [VM call and cleanup](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/evmc_c_api.zig#L524-L579) | Only the stateless cached branch has a padding proof at the VM call. The earlier defer resets the database before returning or destroying the scratch object. |

## What the cache establishes

The [cache reader](../compiler/cache_regions.py) reads the ten methods in
`CodeDigestCache`. It checks cacheable lengths, sampled byte ranges, set and
way selection, cursor movement, allocation extents, slot lengths, byte
accounting steps and release sizes. Empty or oversized inputs bypass the
cache. Allocation failure can return no padded slice.

On a fresh insertion the slice starts at the allocation base. The copy
ends at the logical length and the fill covers the suffix. The reader
takes the fill value from the actual `@memset` operand. On a hit, equality
of the slot and input lengths connects the saved allocation to this call.
The hit relies on the invariant that the stored slice and its zero suffix
have been preserved since insertion.

In both cases the returned facts establish a positive size no larger than
24,576 bytes, an unchanged logical length, an allocation of that length
plus the database pad, a representable end address and a zero fill. The
[adapter reader](../compiler/evmc_regions.py) uses those facts at each
selected consumer. The extent comes from the shared database declaration.
Removing one conclusion on either path rejects the proof batch even if
both paths happen to share a normalized arithmetic goal.

## What cleanup guarantees

The [two setters](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/evmc_host_db.zig#L681-L690)
set both dirty flags before their fallible inner calls. Given that the flags
stay set, [reset](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/evmc_host_db.zig#L158-L194)
selects the path that deinitializes the inner database and replaces it.
The syntax reader checks the defer and ordering. The arithmetic proof
checks which branches the setter values select. This applies to ordinary
and error returns after either setter, including failure to allocate.

The database borrows the cache's storage. Resetting the database cannot
itself prove the cache stayed live during execution. The caller still has
to exclude conflicting cache mutation, outstanding references at eviction,
and reentry that would invalidate a loan. Lock semantics, VM and callback
effects, allocator behavior, pointers from the host and map history remain
assumptions. The checker treats hashes as opaque. See the
[store guide](code-store-regions.md) and the [scope gate](regions.md).
