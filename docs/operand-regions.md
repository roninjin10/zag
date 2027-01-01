# From opcode bytes to stack requirements

The [operand reader](../compiler/operand_regions.py) checks whether a block
accepted by Guillotine's stack validator provides the operands and spare
slots needed by the [stack](stackops-regions.md) and
[memory](handler-regions.md) instruction handlers. It checks the height
on successful continuation as well. The pinned input has 71 such bindings.

From a Zag checkout, set `G` to the root of the
[unchanged Guillotine checkout](regions.md). Run the source tests, inspect
the regular opcode path, then request kernel replay.

```sh
python3 tests/operand_regions.py "$G"
./zag check-regions "$G" --plan --explain src/bytecode/bytecode.zig:378
./zag check-regions "$G" --json
```

## How a byte selects a handler

The reader resolves the numeric values of `Opcode` and `UnifiedOpcode` in
[opcode.zig](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/opcodes/opcode.zig).
It expands the literal, enum-indexed and loop assignments in
[`OPCODE_INFO`](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/opcodes/opcode_data.zig#L23-L175)
and the direct bindings and factory loops in
[`getOpcodeHandlers`](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/frame/frame_handlers.zig#L75-L234).
Every covered byte needs an explicit row and the corresponding native
binding. Duplicate writes and unsupported initializer statements stop
capture. The profile records the byte, table row, binding line, factory
argument and accumulator call in `operand_bindings`.

[`Iterator.accumulate`](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/bytecode/bytecode.zig#L371-L380)
uses `stepRegular` for POP, PUSH0 and all five memory instructions. It reads
the actual input and output counts from the table. The other three switch
arms call dedicated steps. For example, DUP16 has table counts 0 and 1,
which describe its net effect. Its required depth of 16 comes from the
argument to `stepDup`. Zag checks that the position computed by the switch
equals the width supplied to the corresponding factory.

| Instruction | Required height | Free slots | Change on continuation |
| --- | ---: | ---: | ---: |
| POP | 1 | 0 | −1 |
| MLOAD | 1 | 0 | 0 |
| MSTORE, MSTORE8 | 2 | 0 | −2 |
| MCOPY | 3 | 0 | −3 |
| MSIZE, PUSH0, PUSH1–32 | 0 | 1 | +1 |
| DUP1–16 | n | 1 | +1 |
| SWAP1–16 | n + 1 | 0 | 0 |

## What the caller proves

For a step with effective counts `inputs` and `outputs`, the
[accumulator](../compiler/accum_regions.py) supplies three implications
from the accepted prefix bounds.

- `height >= inputs`
- `height + outputs <= cap + inputs`
- `next + inputs == height + outputs`

Zag checks the exact minimum and net change independently of block
acceptance. This catches an excessive input count even if it excludes all
calls at a particular height. For accepted steps, it checks initialized
operands, room for each push, and the resulting height and stack pointer.
With `height = cap - sp`, MCOPY requires both `sp + 1` and `sp + 2`
strictly below the sentinel at `cap`. MLOAD replaces its operand in place
and works even at full capacity.

The result depends on the prefix bounds applying to the executed step,
the configured fork enabling the instruction and dispatch selecting the
default binding. Custom overrides and fused operations are outside this
profile. The proof assumes live stack storage, an initialized sentinel,
valid cursor metadata and preservation of the stack by hooks. Source
recognition, table expansion and the correspondence between the analyzed
prefix and execution remain trusted. The tests exercise boundary heights
and changes to source operands. Only kernel replay checks the universal
arithmetic statements.
