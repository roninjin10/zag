# Checking the register-cached stack

The [view reader](../compiler/view_regions.py) reads Guillotine’s
[handler_abi.zig](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/preprocessor/handler_abi.zig#L134-L447).
At the linked revision it checks 21 declarations, including all ten
`StackView` methods, and links 12 internal calls to their arithmetic
obligations. Each declaration is tied to its own `fn` line, including the
handler inside `wrap`.

From Zag’s root, point `GUILLOTINE` at that checkout and run the reader
tests, inspect the plan and request kernel replay.

```sh
python3 tests/view_regions.py "$GUILLOTINE"
./zag check-regions "$GUILLOTINE" --plan --explain src/preprocessor/handler_abi.zig:301
./zag check-regions "$GUILLOTINE" --plan --callers
./zag check-regions "$GUILLOTINE" --json
```

The tests exercise each obligation with at least one reachable example.
Only kernel replay checks the universally quantified arithmetic.

## Which slots can a handler read?

The [stack](stack-regions.md) grows downward in 32-byte words. Its capacity
`cap` fits in 12 bits. The buffer has one extra word at index `cap`, the
sentinel. The index `sp` lies between zero and `cap` inclusive. Height is
`cap - sp`. The exclusive byte end of the entire buffer can reach 2⁶⁴.

For example, at height two in a four-item stack, `sp = 2`. The top is in
registers. Slot two can be stale, slot three contains the second item and
slot four is the initialized sentinel. A pop advances to slot three before
reloading it. A second pop reloads slot four, leaving an empty stack. The
next push can spill to slot four before moving back to slot three.

| Operation | Caller supplies | Checked effect |
| --- | --- | --- |
| `init`, `size` | Valid pointer and frame | Retain the pointer and recover the height by byte subtraction and division. |
| `push_unsafe` | One free slot | Spill at the current index, then move back one word. |
| `pop_unsafe`, `drop_unsafe` | At least one item for pop, or a positive count at most the height for drop | Advance by the consumed count, then reload the resulting slot through the sentinel. |
| `peek_unsafe`, `set_top_unsafe` | Nonempty stack | Access only the live register top. |
| `binary_op_unsafe` | At least two items | Read the second word below the sentinel, then advance by one. |
| `dup_n_unsafe` | One free slot and `1 <= n <= height` | Use the register for DUP1. Deeper copies read `sp + (n - 1)` before the push. |
| `swap_n_unsafe` | `1 <= n < height` | Read and write `sp + n`, strictly between the cached top and the sentinel. |

For every pointer change the obligations check all 32 bytes of the
resulting slot, the new height and the initialized words after the new
top. Each such word must come from the old initialized suffix or the
spill just performed. The [memory handlers](handler-regions.md) and
[stack handlers](stackops-regions.md) check the corresponding caller
requirements at their call sites.

## Following a call through the stack

In the [DUP implementation](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/preprocessor/handler_abi.zig#L299-L302),
the call to `push_unsafe` needs one free slot. The reader takes the spill
offset and pointer decrement from the push body and checks both again
under DUP's entry conditions. The old top must be one slot after the new
top. Every other word after the new top must already have been initialized.

The receipt groups the following checks by call in
`profiles.view.caller_contracts`. Each group names the line containing
the callee, even when the statement spans multiple lines.

| Caller | Callee | What the reader checks |
| --- | --- | --- |
| `StackView.dup_n_unsafe` | `StackView.push_unsafe` | Available space, spill, pointer subtraction, outgoing height and initialized suffix |
| `StackView.push_unsafe`, `StackView.swap_n_unsafe`, `Native.flush`, `wrap.handler` | `spill` | The destination fits a whole word and the writes cover it. SWAP targets a live item strictly between the cached top and the sentinel. |
| `Native.before`, `Native.next`, `Native.jump`, `Native.exit` | `Native.flush` | On paths that call flush, the published frame includes the current slot and the entire initialized suffix. |
| `enter`, `wrap.handler` | `toLimbs` | The indexed argument is the current frame word, using the fresh pointer on success after a step. |
| `Native.inlineOperand` | `fromLimbs` | The four array reads fit and the copy loop visits each supplied limb at its expected position. |

The last two rows cover argument evaluation. Calls passing only scalar
register values to the conversion helpers have no separate storage check.

## Crossing the frame boundary

`Native.flush` and the handler inside `wrap` write the cached top to its
slot before exposing the stack to a frame user. Every other word in the
resulting initialized interval comes from the previous suffix. After a
successful step, the adapter reloads from the pointer returned in the
frame. The step must supply a valid stack with the current slot initialized,
as must the caller of `enter`. Assertions supply no proof premises.

For example, with `sp = 1` and `cap = 3`, a spill to `s.sp[1]` would land
inside the buffer but leave slot one stale. The tests make this change
in memory and check that all four calls to `flush` lose the initialization
guarantee. They also move the first volatile store forward one limb. The
check for the first byte then fails at the direct spill calls and through
both DUP and flush. The reader matches both AArch64 assembly lines exactly
and models each as a 16-byte store.

The model assumes live aligned storage with exclusive writes, defined
register inputs, valid schedule entries with the expected tags and a
validated incoming height. Hooks and binary callbacks must preserve the
live state. The source translation, Zig semantics, assembly effects and
external call contracts are trusted. The claims leave the block validator,
dispatch implementation, value semantics, allocation lifetimes and
machine code outside the proof.
