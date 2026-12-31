# Checking Guillotine’s bytecode reads and bitmap initialization

Zag reads 41 declarations from the original
[bytecode.zig](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/bytecode/bytecode.zig)
and the imported
[codeFitsPc](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/core/verified_ops.zig#L538-L559).
The [reader](../compiler/bytecode_regions.py) consumes each selected body
in full. It either translates a change to the recognized operands into
new obligations or rejects an unsupported form. A debug assertion never
supplies a premise.

From the Zag checkout, set `GUILLOTINE` to the checkout of the linked
revision and run

```sh
python3 tests/bytecode_regions.py "$GUILLOTINE"
./zag check-regions "$GUILLOTINE" --plan --json
./zag check-regions "$GUILLOTINE" --json
```

The first command tests source admission. The plan reports 42 selected
declarations under `report.profiles.bytecode.methods` and lists the
remaining methods under `uncovered`. The reader requests 268 arithmetic
obligations before identical claims are grouped. The last command requests
kernel replay.

## Which code bytes can be read

The successful branch of `codeFitsPc` must establish that the program
counter can represent the length plus 33. The proof checks the subtraction
in that guard before using it. The check applies to every supplied length,
including zero. The caller supplies an unsigned program counter of at most
32 bits and a 64-bit `usize`.

Both `raw` and `rawWithoutMetadata` return the same borrowed runtime
slice. In this revision, `initWithTracer` assigns the entire input to that
slice, including any trailing metadata. The checked `get` rejects an index
at or past the length. Direct calls to `get_unsafe` or `getOpcodeUnsafe`
require an in-range PC. `getNextPc` takes a PC at or before the end.

| Access | What Zag checks |
| --- | --- |
| `pushValuePadded`, `pushValueIn` | The first-byte addition, a guarded single byte, full two-, eight- and 32-byte native loads, and bounded shifts. |
| `pushValueSlow` | The wide loop checks every computed source index before reading. The padded path initializes all 32 local bytes, then copies only the available input into that array. |
| `readPushValue`, `readPushValueN` | The end addition fits, the successful range lies inside the code and every loop index fits the cast to the PC type. |
| Jump scanning and block iteration | Each code read, bitmap access, table index and selected PC increment is in range. A final truncated PUSH may skip past the code while remaining representable. |
| `countBitsInRange`, `findNextSetBit` | The byte index and bit shifts fit. The count and bit-index arithmetic use the caller’s bound that eight times the bitmap length fits `usize`. |

Raw-code calls require the same PC headroom. Padded reads allow the opcode
position to equal the code length and require `pc + size` to fit `usize`.
The private slow reader requires `first + size <= 2^64`. The compile-time
PUSH width is 1 through 32 bytes. A block scan starts at or before the end.
Direct pattern and fusion helper calls require an in-range PC, and a
subview’s limit must lie within its code. The JUMPDEST block helper
requires the PC of a JUMPDEST instruction.

## How the bitmap becomes readable

For empty input the builder allocates and writes a single entry. Otherwise
it allocates one entry per byte. Let `upto` be the smaller of the
validation length and the input length. The suffix from `upto` to the
end is cleared before the scan.

At each loop head the initialized regions are the prefix `[0, i)` and
the suffix `[upto, length)`. The counter invariant is
`jumpdest_count <= opcode_count <= i <= upto`. The ordinary branch writes
entry `i` and advances one position. A PUSH writes its own entry and
fills exactly the available immediate positions. For any newly covered
slot other than the opcode, the obligations require the fill guard to be
true and the slot to lie inside the fill. The scan must advance without
passing `upto`. On exit the prefix meets the initialized suffix. These
checks justify bitmap reads on successfully built objects under the
reader’s loop induction rule.

## Caller obligations and limits

- Keep the borrowed input, iterator and header live. Exclude mutation or
  invalidation during analysis, callbacks, iteration and outstanding
  slice use. Build on a fresh header. The allocator must provide the
  requested live extent on success. An exclusive owner releases the
  bitmap once through the original allocator after the final borrow.
  `deinit` invalidates the header.
- All byte and table extents must be representable, correctly aligned
  and initialized before reads. The opcode tables contain at least 256
  entries. The imported PUSH1 and PUSH32 values are 96 and 127.
- Trace callbacks, imported operations and unselected helpers must
  preserve the live regions. The fusion selector must respect its input
  slice. In the iterator, a fused PUSH needs a matching opcode and width.
  A variable-length fusion needs a positive length within the remaining
  code.
- The source translation, induction rules, Zig semantics and external
  contracts remain trusted. The unselected bodies include `fusionAt` and
  `pretty_print`. Opcode semantics, gas accounting, fusion correctness,
  metadata interpretation, allocator internals and caller lifetimes are
  outside these proofs.
