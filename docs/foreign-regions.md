# Byte slices at the C boundary

The [foreign reader](../compiler/foreign_regions.py) follows all four direct
calls to [`inputSlice`](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/evm_c_api.zig#L354-L362)
in Guillotine's `src/evm_c_api.zig`. The claims apply when execution reaches
the call. A handle or parameter check can return earlier.

| Source | Input pair | On nonempty null input | Where the accepted slice goes |
| --- | --- | --- | --- |
| [`guillotine_set_code`](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/evm_c_api.zig#L1491-L1494) | `code`, `code_len` | `false` | The code field passed to `applyEdit` |
| [`run`](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/evm_c_api.zig#L1791-L1812) | `p.input`, `p.input_len` | `null` | `execute` or `chains_api.callArbitrum` after the simulation check |
| [`runTx`](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/evm_c_api.zig#L2015-L2035) | `p.input`, `p.input_len` | `null` | `executeTxOnInstance` on ordinary variants. Chain variants pass the original parameters to `chains_api.run`. |
| [`evm_bytecode_create`](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/evm_c_api.zig#L2572-L2577) | `data`, `data_len` | `null` | `bytecode_c.createHandle` |

## Which inputs need storage?

For length zero the helper returns an empty slice before unwrapping the
pointer. For a null pointer and positive length it calls `setError` and
returns null. Neither path requires storage for the input bytes.

For a non-null pointer and positive length the **host** must supply an
initialized, live readable region starting at that pointer. Let `readable`
be its byte count. The host guarantees `len <= readable` and
`ptr + readable <= 2^64` and keeps the region stable until the last use.
A pointer value alone cannot establish these facts or the allocation's
provenance.

Zag reads the length comparison and the lower endpoint of `p[0..len]`
from the helper body. It specializes those paths to each caller's actual
argument pair. The arithmetic obligations require that the returned span
has the original base and length. For every byte index `i` in that span
they also require that the offset is less than `readable` and the byte
address is at most `2^64 - 1`. The reader checks the failure exits and
the forwarding expressions structurally.

## Records and output storage

Both parameter readers return on null before the first field read.
For non-null pointers the host supplies aligned, live, initialized
[parameter records](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/evm_c_api.zig#L159-L208).
Zag checks the field declarations in order and computes byte offsets
with LP64 C layout, natural alignment and a one-byte `bool`.

| Record | Size in bytes | Input pointer offset | Input length offset | Other checked read |
| --- | ---: | ---: | ---: | --- |
| `CallParams` | 136 | 72 | 80 | `call_type` at 96 |
| `TxParamsFFI` | 232 | 208 | 216 | `tx_type` at 0 |

[`guillotine_execution_options_default`](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/evm_c_api.zig#L912-L926)
returns on null. Otherwise the host supplies a live, aligned, exclusively
writable [`ExecutionOptionsFFI`](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/evm_c_api.zig#L232-L248).
The store must fit the 24-byte record. The record and output contracts
also require that the storage fits in the address space.

All four callers are marked partial. The proof stops at the handoff.
It assumes callees preserve the borrowed storage and does not cover
handle lookup, diagnostics, registry updates, execution, or a chain
implementation's use of the original parameters.

## Inspect a call

From the Zag root, with `GUILLOTINE` set to the [pinned checkout](regions.md),
run

```sh
python3 tests/foreign_regions.py "$GUILLOTINE"
./zag check-regions "$GUILLOTINE" --plan --explain src/evm_c_api.zig:2026
```

The second command shows the transaction input paths and the field reads
that supply their arguments. Omit `--plan` for kernel replay.
