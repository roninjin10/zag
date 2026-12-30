# Check ownership across calls

Zag can follow a pointer through a call, a returned borrow, a branch and a
move. The [ownership rules](../lib/Ownership.zag) are a Zag library. They
check selected compiled paths under a contract. **This is a subset of
ownership and lifetime checking. A successful check does not give arbitrary
Zig code the safety guarantees of safe Rust.**

From a checkout with the [pinned tools](install.md#prerequisites-and-diagnosis) run

```sh
./zag check examples/ownership/main.zag
./zag reflect examples/ownership/main.zag
```

Expect two paths through five functions and one accepted theorem. In
[operations.zig](../examples/ownership/src/operations.zig), `update` borrows
the destination through `lend`. Both branches use the returned pointer.
After its last use, `finish` takes ownership of the original destination.
The [driver](../examples/ownership/main.zag) states the contract.

```zig
proof comptime (@flow(update)) {
    const Ownership = @import("zag/Ownership");
    return &.{Ownership.prove(code.flow_update, .{
        .regions = &.{
            .{ .index = 0, .bytes = 1, .owned = true },
            .{ .index = 1, .bytes = 1 },
        },
        .moves = &.{
            .{ .function = "src.operations.update", .index = 0 },
            .{ .function = "src.operations.finish", .index = 0 },
        },
    })};
}
```

Try adding `transfer(dst, src);` after `finish(dst);` and check again.
The report identifies an exclusive access after a move. Move that extra
call immediately after `const loan = lend(dst);`. The original destination
is still lent out when the new call needs it. Remove the extra call and
both paths pass again.

## Contracts

- Declare every entry pointer in `regions` with a nonzero extent in bytes.
  Indices count all parameters from zero. The caller guarantees initialized,
  disjoint, live regions with valid pointer arithmetic and the stated access
  rights. The proof does not establish these premises for outside callers.
- A captured `readonly` pointer gives a shared loan. Other pointers default
  to exclusive loans. Multiple readers can coexist. An exclusive loan
  suspends the previous writer. Loans cover a whole region, so disjoint
  fields of the same region can be conservatively rejected.
- Set `owned = true` when the caller transfers ownership. List consuming
  callee parameters in `moves` using symbols from `zag reflect`. This is a
  logical transfer, with no implicit deallocation. Passing an owner to a
  consuming parameter invalidates its old authority, even for aliases
  derived by pointer arithmetic. A callee may return ownership.
- For a pointer result, `.returns = 0` ties the result to entry parameter
  zero on every path. A callee cannot return a borrow of its own stack
  local. Returned loans stay live through their last modeled use, including
  derived offsets. A nested result conservatively extends all argument loans.

## Change the rules

`./zag check examples/ownership/publish.zag` uses the same Zig program
with [a different policy](../examples/ownership/Freeze.zag). It requires
`finish` to return on every path and forbids subsequent writes. No compiler
change is needed.

`@flow(name)` exposes a `z.Flow` with function names and paths.
`z.walk(flow, policy)` builds a checked fold over every path. Each starts
from `policy.initial()`. At each event the library's `step` returns a state
and a fault code. Zero continues. A final `finish` checks the terminal
state. Use nonzero fault codes below 1000 and `z.walkProof` with an enum
to name them. The kernel checks reduction to zero on the captured data.
The diagnostic evaluation is separate from the proof.

The events are frame entry, parameter binding, local allocation, pointer
offset, read, write, return, loan end and result resumption. Frame and
handle identifiers are fresh within a path. Zero means absent. Inspect
`receipt.flows` in `--json` for functions and path counts. A function in
this list was traversed under this entry's inputs. It has no independent
contract unless you check it as an entry too.

## Limits

The trusted [decoder](../compiler/flow.py) follows direct calls and both
sides of each branch in unoptimized Zig 0.17.1 LLVM output. Scalar conditions
are abstracted away. This includes infeasible paths and can reject correct
programs. It handles pointer spills, pointer phi nodes, constant offsets
and byte traffic. The ownership library accepts single-byte stack locals.
Loops, recursion, indirect calls, allocator APIs, dynamic offsets and
concurrency are outside this profile. The [byte loop proof](../examples/guillotine/README.md)
handles a different fragment. Capture stops at 1024 paths or 262144 steps.

The decoder and [loan end calculation](../compiler/flow_view.py) are
trusted. The kernel checks the generated policy over those paths. This
does not prove the extraction, source-level validity, absence of undefined
arithmetic, pointer provenance, or optimized machine behavior. Inlining can
remove call boundaries. An absent named move target is rejected. Review
[the evidence boundary](evidence.md) before relying on any claim.
