# From a bytecode slice to Tier 0

Use the [pinned Guillotine checkout](regions.md) as `G`. Inspect the last
call before the first instruction read, then the fast copy in the handler.

```sh
./zag check-regions "$G" --plan --explain src/frame/baseline_interpreter.zig:916
./zag check-regions "$G" --plan --explain src/frame/tco_tier0.zig:2598
./zag check-regions "$G" --plan --explain src/instructions/handlers_memory.zig:1287
python3 tests/tier0_regions.py "$G"
```

For kernel checking, replace `--plan` with `--callers`. The plan only lists
the implications.

## Getting to the first byte

The [entry reader](../compiler/tier0_entry.py) consumes the bodies of
`ensureSentinel`, `executeColdWithSchedule`, `executePureTier0` and
`executeWithSchedule`. Its claims cover selected arguments and addresses.
The three execution routines remain partial in the inventory.

* If nonempty code lacks padding, the caller must fit the request
  `code.len + code_pad.len`. The profile assumes code length fits u32.
  The [padding proof](pad-regions.md) checks the return length and the
  suffix initialized by the copy. The caller uses the returned slice.
  Allocation failure exits before dispatch.
* A nonempty slice supplied with the sentinel flag already set needs the
  full pad from its provider. The flag alone cannot establish that fact.
* `Tco.run` exits on empty code. `TcoBlock.runBlock` reads an instruction
  before its first length test. The reader checks the last assignment to
  the program counter on three paths. It can come from a pending exit,
  a first or resumed visit, or the last ready block. Each path must
  establish `pc < code_len`. A tracer assertion supplies no facts.
* The [Tier 0 reader](../compiler/tier0_regions.py) checks the first byte,
  a possible advance past JUMPDEST, the initial top reload and the table
  subscript. An empty stack still requires an initialized sentinel.

## Two production callers of the same copy

For MCOPY, the opcode byte is `0x5e`. The [opcode reader](operand-regions.md)
extracts the input count. The baseline table copies this count without a
PUSH, DUP or SWAP override. The successful underflow test therefore needs
to establish space for three words using the actual pointer subtraction.
Changing the metadata to two or zero in a test removes the needed bound.
No assumption that the stack already has three operands is used on the
fast entry.

On the flat path, the reader checks the additions before the range tests
and the offset conversions before the self-copy skip. It then applies
the [ordinary memory handler's](handler-regions.md) selector to these
specific arguments. For each selected width, both vectors for each
operand must fit. The other production caller uses a subtraction-based
guard. They share the selector and vector requirements.

The slow tail call carries the checked stack to `opMcopySlow`, which
passes two materialized stack words and the cached top to
`Baseline.mcopyInline`. The zero-length, fast-success and slow-success
continuations all reload after consuming three words and advance to a
readable byte, possibly the first byte of the pad. The local overlap test
uses a separate analysis of the initialized array, loops and offsets.

## Remaining obligations

The translation to arithmetic is trusted. These checks assume a 64-bit
address space, live stack and code ranges, valid flat memory, the declared
ABI, and preservation by external helpers. The proof covers the selected
calls in their respective execution contexts. It does not establish
indirect table contents, all reachable opcodes, the initial provider's
ownership, schedule correctness, promotion, delegation or native code.
