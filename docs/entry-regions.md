# From block guards to dispatch

The [entry reader](../compiler/entry_regions.py) checks how Guillotine
prepares stack bounds, reads the live stack height and handles the result
of each [block guard](guard-regions.md). It follows the successful branch
through to the call that passes the stack to the next handler.

| Source | Checked path |
| --- | --- |
| [JumpDestMetadata.init](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/preprocessor/dispatch_metadata.zig#L22-L57) | Clamp both signed bounds at zero. Store the minimum and the span computed with the same bounds and frame capacity. |
| [Handlers.checkBlock and enterBlock](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/instructions/handlers_jump.zig#L94-L150) | Read the item after the handler. Check the current register-stack height against its span. Both stack failures halt. Only success reaches `N.next`. |
| [Static jumps](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/instructions/handlers_jump.zig#L166-L241) | Track the same view through the untraced taken jump and through the checked fall-through call. |
| [Frame.interpret](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/frame/frame.zig#L477-L567) | When first-block metadata is present, clamp its signed bounds and apply the fast guard to the frame stack. Check the cursor and entry reload in both schedule layouts. |

## What the successor receives

In the [downward-growing stack](stack-regions.md), the [cached view](view-regions.md)
and the frame report the same height for the same pointer index `sp`.
Height is `cap - sp`, with a sentinel at `cap`. At each checked dispatch,
Zag asks the kernel to establish both `sp + minimum <= cap` and
`growth <= sp`. Thus any required input at depth `i < minimum` has index
`sp + i < cap`, and a peak of at most `growth` fits the available slots.
These are the two entry bounds used by the [stack prefix theorem](regions.md).

The reader obtains success paths directly from the guard code. It splits
wrapping subtraction into direct and wrapped cases and checks each against
the comparison in the source. The span calculation includes a separate
case for blocks with no legal entry height. The first-block fast guard
computes its limit directly. Tracer assertions supply no premises.

For example, if `cap = 4`, `minimum = 2` and `growth = 2`, the stored span is
one. Only height two succeeds. Smaller heights wrap below the minimum and
larger heights leave too few free slots. The tests also change the source
comparison and confirm that a height with insufficient room then reaches
an unsatisfied dispatch obligation.

## What stays conditional

The model needs a live initialized stack, valid schedule items and tags,
and hooks and gas accounting that preserve the stack and schedule.
Metadata must describe the block being entered. In particular a jump
record must arrive unchanged from the checked initializer or the empty
default for the same frame capacity. The reader does not follow metadata
through schedule construction or prove the successor's execution.

A schedule without first-block metadata skips the fast guard. In that
case the entry reader checks the handler location and reload address only.
The traced arm of `takeStaticJump` can transfer to an invalid-jump handler
without a block check, so the report marks that method partial.

## Inspect the obligations

From Zag's root, set `GUILLOTINE` to the [pinned checkout](regions.md) and run

```sh
python3 tests/entry_regions.py "$GUILLOTINE"
./zag check-regions "$GUILLOTINE" --plan --explain src/instructions/handlers_jump.zig:148
./zag check-regions "$GUILLOTINE" --plan --explain src/frame/frame.zig:564
```

The second and third commands show the paths at dispatch. Remove `--plan`
to run the full kernel check.
