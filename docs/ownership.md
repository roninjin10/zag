# Check ownership across calls

Zag can follow a pointer through a call, a returned borrow, a branch and a
move. The [ownership rules](../lib/Ownership.zag) are a Zag library. They
check selected compiled paths under a contract. **This is a subset of
ownership and lifetime checking. A successful check does not give arbitrary
Zig code the safety guarantees of safe Rust.**

## Check an ordinary Zig program

From the Zag checkout with the [pinned tools](install.md#prerequisites-and-diagnosis) run

```sh
out=$(mktemp -d)
./zag check examples/ownership/app.zig --policy ownership
./zag build examples/ownership/app.zig --policy ownership --checked -o "$out/app"
"$out/app"
./zag check examples/ownership/library.zig --policy examples/ownership/Rules.zag
```

With an installed copy, run `zag init loans --example ownership` in a
working directory. Substitute `zag` for `./zag` and `loans` for
`examples/ownership` in the commands.

Each check should accept two claims. The program exits silently with
status zero. The checker applies the selected policy to every ordinary
function export in this compilation, including exports never called by
`main`. It refuses missing exports, unknown public linkage and unsupported
code. Ordinary `pub fn` declarations are checked only when reached through
these exports. Zig build scripts and other compilation units are out of scope.

The built-in `ownership` policy requires entries without pointer inputs.
[app.zig](../examples/ownership/app.zig) has scalar inputs and uses local
storage. It checks borrowing but declares no consuming parameters.
Move semantics require an explicit contract. To check a library that takes pointers, supply your own
[Rules.zag](../examples/ownership/Rules.zag) outside the application.
The module's `entry(flow)` returns one claim per export. The sample
declares the two contracts and rejects any new export until you add its
contract. You can write a different policy with the same interface.
Review the policy itself before relying on the result.

Use `--json` to inspect the policy, roots, path counts, functions and file
digests in the receipt. With `build --checked` the executable is linked
from the captured object after fresh replay. Use a new output path each time.

## Check a function without exporting it

For top-level functions taking no pointers, run
`zag check path/to/file.zig --function name`. For pointer inputs,
choose a contract. With installed Zag, try this from an empty directory.

```sh
zag init pixels --example pixel
zag check pixels/pixel.zig --function rgbaToBgra --policy pixels/Bounds.zag
```

The [contract](../examples/pixel/Bounds.zag) declares one four-byte
region. The function is re-exported from a nested module. Expect
`src.channels.rgbaToBgra` and one accepted claim. This claim checks
ownership and bounds. The [pixel proofs](pixel.md) also verify the result.

`--function` works with `check` and `reflect`. It makes Zig retain
the chosen function by appending a data reference to a scratch copy.
The checker follows the reference in the emitted IR. This can change
compile-time reflection or reachability. The receipt identifies this
separate compilation with `selected_function`. Other entries stay
unchecked. The temporary object cannot be published.

## Write a proof driver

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
  disjoint, naturally aligned, live regions with valid pointer arithmetic and
  the stated access rights. The proof does not establish these premises for
  outside callers.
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

## Check integer storage and move a local

Run `./zag check examples/ownership/words.zag` for two more claims.

- In [entry](../examples/ownership/words.zag), `change` takes ownership
  of a local `u32`, borrows a `u16` and returns ownership of the updated
  word. `widen` borrows that result to fill a `u64`. Try changing
  `return total;` to `return total +% x;`. The check rejects reading
  through the old name after a move. Use `result.*` to access the word
  through its new owner. Moving a local never extends its stack lifetime.
- In `second`, the contract `.{ .index = 0, .bytes = 8, .element = u32 }`
  describes two words. The check requires the offset and load to fit
  whole elements. Change the element to `u8` with the same byte count
  and the four-byte load fails. Change the size to four bytes with
  `u32` elements and the second word falls outside the region.

The default element is `u8`. The policy accepts 8-, 16-, 32- and 64-bit
integers. It checks the memory access width, offsets and explicit alignment
requirements. Signed and unsigned integers of the same width are
indistinguishable here. Zig types erased during lowering, pointer casts
that produce no observable access and integer overflow are outside this proof.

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
`e.width` for the byte width of a local, read or write. On a pointer
parameter this field gives the explicit IR alignment, or zero if omitted.
Offsets and local sizes in `e.index` count bytes. Inspect
`receipt.flows` in `--json` for functions and path counts. A function in
this list was traversed under this entry's inputs. It has no independent
contract unless you check it as an entry too.

## Limits

The trusted [decoder](../compiler/flow.py) follows direct calls and both
sides of each branch in unoptimized Zig 0.17.1 LLVM output. Scalar conditions
are abstracted away. This includes infeasible paths and can reject correct
programs. It handles pointer spills, pointer phi nodes, constant offsets
and naturally aligned integer traffic. The ownership library accepts
single-integer stack locals. Pointer spills cannot escape.
Loops, recursion, indirect calls, allocator APIs, dynamic offsets and
concurrency are outside this profile. The [byte loop proof](../examples/policies/README.md)
handles a different fragment. Capture stops at 1024 paths or 262144 steps.

The decoder and [loan end calculation](../compiler/flow_view.py) are
trusted. The kernel checks the generated policy over those paths. This
does not prove the extraction, source-level validity, absence of undefined
arithmetic, pointer provenance, or optimized machine behavior. Inlining can
remove call boundaries. An absent named move target is rejected. Review
[the evidence boundary](learn.md#what-a-check-covers) before relying on any claim.
