# Checking the stack opcode handlers

The [stack opcode reader](../compiler/stackops_regions.py) consumes the production
`Handlers` struct in Guillotine’s
[handlers_stack.zig](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/instructions/handlers_stack.zig#L12-L159).
At this revision it emits 98 obligations across ten functions before
grouping equivalent arithmetic. Each nested function carries its factory
name and its own declaration line. This distinguishes the two functions
named `pushHandler`. The caller report binds the six stack primitive calls
and the shared factory argument to their respective goals.

From the Zag root, set `GUILLOTINE` to the Guillotine checkout. Run the
reader tests, inspect the arithmetic plan and request kernel replay.

```sh
python3 tests/stackops_regions.py "$GUILLOTINE"
./zag check-regions "$GUILLOTINE" --plan --json
./zag check-regions "$GUILLOTINE" --json
```

The tests check all 256 possible input bytes against each public factory
guard. They also evaluate the obligations at boundary heights and addresses
for every supported width. Kernel replay checks the universal statements.

## Stack transitions

At entry the basic block validator must establish the following height
requirements. The [stack](stack-regions.md) grows downward, with
`height = cap - sp`. The pointer is measured in 32-byte words.
One initialized sentinel follows the `cap` operand slots.

| Operation | Required height | Stack access | Height on continuation |
| --- | --- | --- | --- |
| POP | At least one | Reload at `sp + 1`, possibly the sentinel | Decreases by one |
| PUSH0 and PUSH1–32 | Below capacity | Spill at `sp`, possibly the sentinel | Increases by one |
| DUP1–16 | At least `n` and below capacity | Use the cached top for DUP1, otherwise read `sp + (n - 1)`. Spill at `sp`. | Increases by one |
| SWAP1–16 | At least `n + 1` | Read and write `sp + n` | Unchanged |

The reader instantiates the stack operation requirements at each call.
It also checks the [register ABI](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/preprocessor/handler_abi.zig#L247-L310)
accesses, including all 32 bytes of each slot and possible hook spills
at entry and continuation. Materialized DUP and SWAP operands must lie
strictly below the sentinel.

## Factory and metadata bounds

The public factories reject zero and cap PUSH at 32 bytes and DUP and
SWAP at 16 positions. The obligations check both that accepted values
fit and that all supported values pass. The reader uses the imported
`UnifiedOpcode` bases of 96, 128 and 144 to check opcode arithmetic.

For PUSH, the [dispatch contract](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/preprocessor/dispatch.zig#L59-L95)
gives `limbs = (n + 7) / 8` with integer division. This must yield one
through four limbs at the call to `pushLimbsHandler`. That private
factory chooses a representative PUSH width. Its obligations check that
the width selects the same number of metadata items as the original PUSH.

Both handlers read slot one, then read `1 + limb` for each remaining
limb. Each read must fall after the handler and within the initialized
metadata. Each 64-bit contribution must fit the 256-bit result after
shifting. Address calculations assume 8-byte untraced items and 16-byte
traced items.

## Conditions on the result

The model assumes 64-bit addresses, 12-bit capacity, live aligned stack
storage, a valid cached top, an initialized schedule prefix and a valid
continuation. Hooks must preserve the live frame, operands and schedule.
The imported ABI, block validator, opcode bases, dispatch layout and
limb-count function are caller contracts. These checks leave opcode
values, gas, tail-call execution, test helpers and machine code outside
the claim.
