# Three proof policies written in Zag

Each example needs two files. One contains ordinary Zig and a final
`proof comptime` block. The other is a Zag library that defines the world,
the meaning of reads and writes, the propositions and the proof procedures.
Copy a pair to an empty directory to experiment with it.

From the checkout or extracted archive root with the [starter prerequisites](../../docs/install.md), run

```sh
./zag check examples/policies/copy.zag
./zag check examples/policies/rollback.zag
./zag check examples/policies/batch.zag
```

Expect one, three and two accepted claims respectively. Use `./zag run`
instead of `./zag check` to execute the original Zig at native speed.
The proof block and its imports are erased before the runtime build.

| Runtime and claims | Policy, propositions and tactics | What the observation keeps |
| --- | --- | --- |
| [copy.zag](copy.zag) | [Meter.zag](Meter.zag) | The number of logical byte reads and writes |
| [rollback.zag](rollback.zag) | [Arena.zag](Arena.zag) | The returned graph, or liveness after each logical store |
| [batch.zag](batch.zag) | [Gas.zag](Gas.zag) | The committed result, or the discarded frame as well |

## The authoring API

```zig
proof comptime (copy) {
    const Meter = @import("Meter.zag");
    return &.{
        z.claim(@src(), "Exact", Meter.exact(code.copy), Meter.countTraffic(code.copy)),
    };
}
```

`code.copy` is a reflected `z.Code` for the named export. Run
`./zag reflect examples/policies/copy.zag` to see its blocks and operands.
`Meter.exact` returns a symbolic proposition. `Meter.countTraffic` builds
a proof. Each is an ordinary comptime function. The checker verifies the
proof against the proposition and the captured subject. `@src()` places
the claim's diagnostic in the calling Zag file.

In a library, import `@import("zag")` as `z`. Define a struct with a
`State` type and `read` and `write` functions. Pass it to
`z.run(code, model, fuel, arguments, initial_state)`. The resulting term
describes a run under the chosen model. A rejected access faults.
`finishes`, `returns` and `ensures` all require a normal return, so a
fault or exhausted fuel cannot satisfy these claims.

### Meter

For every length below 2⁶⁴, the copy loop completes with exactly that
many reads and writes. At iteration `i` the invariant is
`reads == i and writes == i`. The tactic inspects the entry block for
stack slots. It proposes their bindings and supplies the base, step and
exit proofs to `z.loop`. The schedule of three blocks per iteration and
four more for entry and exit is specific to this lowering. The meter
supplies zero on every read and ignores the data written. This claim
alone says nothing about the copied bytes or the number of CPU loads.

### Arena

For every initial generation, both orders return the same two-slot
graph after reuse. The returned-graph proposition existentially hides
one field, the recorded liveness violation. The other two propositions
inspect that field. Restoring the old root first keeps it live.
Rewinding first leaves a dangling root for one logical store.

### Gas

For every `u32` gas budget and `u8` starting byte, both programs must
return the same specified committed result. The proof splits the
budget into zero, one and at least two. On success, the remaining gas
and the entire updated byte are visible. On failure the return code is
visible and the byte is hidden. With gas one and starting byte zero,
the second claim exposes the two discarded bytes, one and zero.

## Try changing the meaning

In a scratch copy of `Meter.zag`, replace `s.reads.add(one)` with
`s.reads.add(z.num(2))`. Checking `copy.zag` should fail at `Exact`.
The native program still prints `Hello, Zag!`. With a full source checkout, run
`python3 tests/policies.py` from its root to test all three pairs, including incorrect
observations, object equality and execution without the proof modules.

The proofs cover selected functions under the stated execution models.
They do not establish source validity, caller obligations or preservation
by the optimizing backend. See [scope and assumptions](../../docs/learn.md#what-a-check-covers).
