# Which bytes may a pixel swap touch?

A grey pixel stays grey if you exchange red and blue. It also stays grey if
you accidentally overwrite both with blue. Start in a fresh directory with
the installed Zag on PATH. Stock Zig is sufficient.

```sh
zag init pixels --example pixel
cd pixels
zag build swap.zag --checked -o grey --record swap.json
./grey
zag check swap.zag rotate.zag
```

Expect `Grey pixel preserved.`, two accepted claims for the swap and one
for the rotation. Both [drivers](../examples/pixel/swap.zag) import a
[Zig module](../examples/pixel/pixel.zig) that re-exports [ordinary Zig
functions](../examples/pixel/src/channels.zig). The [rotation driver](../examples/pixel/rotate.zag)
has no main function. Use `zag check` for it. Inspect `zag reflect swap.zag`
and the `forwarding` and `zig_inputs` fields of the receipt.

## Follow one byte

The swap changes RGBA to BGRA. The rotation changes ARGB to RGBA.
[Pixel.zag](../examples/pixel/Pixel.zag) supplies the execution rules for
both. A symbolic heap maps each natural address to a natural value.
The checker quantifies over every initial heap. The example uses logical
region zero. A read returns the current value and a write updates that
address. Each request must satisfy `valid` or execution faults.

The expected value for each destination comes from the **original** heap.
For example, `.{ 2, 1, 0, 3 }` puts the original blue at index zero and
the original red at index two. An ordinary comptime loop validates the
permutation and constructs the expected heap. The two claims have different jobs.

* `SwapAccess` uses `observeVoid(.{})`. The empty record forgets every
  output value. The run must still return normally. A denied request,
  a fault or running out of fuel cannot satisfy this claim.
* `SwapResult` uses `observeVoid(channels(z.after(State).bytes))` and
  compares the four returned channels with the expected four. All other
  addresses are omitted from this observation.

The procedure introduces the arbitrary initial memory with `z.intro` and
uses `z.refl` to check both sides by reduction. The order of execution comes
from the captured program. The permutation describes the intended result.

## Try a bad swap

In `src/channels.zig`, move `const red = p[0];` just **below** `p[0] = p[2];`.
Run `zag run swap.zag`. The grey example still passes. For a pixel
`[200, 21, 33, 88]`, however, this version gives `[33, 21, 33, 88]`.
The correct result is `[33, 21, 200, 88]`.

Run `zag build swap.zag --checked -o broken --record broken.json`.
Expect a nonzero exit, a failure at `SwapResult` and no new files.
The accesses are allowed. Their result is wrong. Run `zag check swap.zag
rotate.zag` to see that the rotation still passes. Restore the original
order and run `zag check swap.zag --against swap.json`.

## Change the access policy

Immediately after `p[2] = red;` add `p[3] = p[3];` to the swap.
This loads and stores alpha without changing its value.

1. Run `zag check swap.zag`. Both claims pass with the default policy.
   `zag reflect swap.zag` shows the extra logical operations.
2. In `Pixel.zag`, change `pub const swap = Pixel{ .access = .pixel };`
   to `pub const swap = Pixel{ .access = .red_blue };`. Check again.
   This model allows only indices zero and two. Expect `SwapAccess`
   to fail. `SwapResult` also requires a successful return.
3. Remove the extra assignment, leaving the stricter model in place.
   The fresh check succeeds. The old receipt is stale because the model
   changed. Use new output paths for new builds.

These are requests in the captured block. Optimization may remove the
actual access. A discarded expression may vanish even before capture.

## When the whole heap resists reduction

Restore the permissive `.pixel` access rule and add the redundant alpha
assignment again. Edit only the value of `swap_view` in `Pixel.zag` and
run `zag check swap.zag` after each edit.

| Observation | Result with the redundant assignment |
| --- | --- |
| `.channels` | Passes. Successful return and four values agree. |
| `.whole_heap` | The direct `z.refl` proof fails. An extra functional update remains on one side. |
| `.every_cell` | Passes. The claim quantifies over every address and compares one observed value at a time. |

Failure of the direct proof alone leaves the theorem undecided. If the
frame matters, keep every address in scope. The pointwise version builds a
proof at comptime with `z.natCases`. It splits off addresses 0, 1, 2 and 3
and leaves an arbitrary natural `k` in the final case `k + 4`. This last
case covers every other address. It proves preservation outside the pixel
without enumerating a finite memory. Changing the extra assignment to
`p[3] = p[2];` now fails at `SwapResult`. Remove it to restore the proof.

## Scope

The model uses one block of fuel and assumes an initialized, writable
four-byte pixel for native calls. Arbitrary natural heap values generalize
the byte data for these pure moves. No arithmetic or conversion of those
values is modeled. A caller must supply a valid pointer and representable
offsets. These results concern selected captured functions, with the
compiler, ABI and machine behavior left as assumptions. See [the API](authoring.md)
and [the model boundary](learn.md#what-a-check-covers).
