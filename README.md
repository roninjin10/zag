# Zag

**Prove memory safety for a subset of Zig.** In [Safe Zag](docs/safe.md),
a build must prove that every public entry respects buffer ownership,
bounds and lifetimes for all inputs and allocation outcomes. This includes
loops and calls across files. Out-of-bounds requests and allocation failures
return explicit errors.

Zag libraries construct the [execution model and safety statement](lib/Semantics.zag)
and [proofs](lib/Safety.zag) at comptime. Lean checks the resulting declarations
and independently replays the proofs.
Proofs are erased. Runtime bounds checks remain. The guarantee depends on
the [source reader, runtime and compiler](docs/safe.md#admission-and-evidence).
It does not extend to arbitrary Zig.

## Try it

Use an Apple Silicon Mac with macOS 15+, Apple Command Line Tools,
Python 3.12+, Zig 0.17.1 and Lean 4.35.0. [Setup instructions](docs/install.md#prerequisites-and-diagnosis)

```sh
git clone https://github.com/roninjin10/zag.git
cd zag
./zag run --safe examples/safe/main.zig --entry checksum --arg 4
```

Zag verifies both [entries](examples/safe/main.zig), then runs the checksum.
It fills a buffer with `1 2 3 4`, grows it to append `10` and prints `20`.
Add `--fail-at 2` to make growth fail. Expect `OutOfMemory` and exit code 1.

## Check existing Zig without migrating

For [Guillotine](docs/regions.md), point Zag at an unchanged checkout.
It reads production code including raw pointers, stack and memory pools,
the interpreter dispatch loop and overlapping copies.

```sh
./zag check-regions "$GUILLOTINE" --plan
./zag check-regions "$GUILLOTINE" --callers --record regions.json --html regions.html
```

The first command shows coverage. The second proves the generated claims
under the [documented assumptions](docs/regions.md#one-interpreter-frame).
It also checks [caller requirements](docs/caller-regions.md) at selected real calls.
Open `regions.html` offline to search by function, inspect Zig source lines
and compare each path with the proof goals. Coverage is partial. Add `--require-complete` to reject it in CI.

Review the [external host requirements](docs/host-abi.md) with
`./zag check-host "$GUILLOTINE" --policy examples/guillotine/Host.zag --json`.
The manifest binds permissions, extents and callback obligations to the
77 C and EVMC exports. It grants no assumptions to internal callers.

Use [`zag check-access`](docs/air-access.md) to infer memory permissions
through a resolved library call graph. It checks the permission transfer
at each admitted call, including recursive calls. It can also [check calls
on separate branches](docs/air-access.md#check-calls-on-separate-branches)
when some paths remain open. Open bodies, unproved
calls and external assumptions are listed separately in the receipt.
These results cover a subset of typed accesses. For an example of a
separate arithmetic guarantee, [trace an allocation request](docs/air-access.md#trace-an-allocation-request)
through checked multiplication, overflow and null recovery. You can also
[follow a result to its caller](docs/air-access.md#follow-an-allocation-result-to-the-caller)
through `try`, `catch` and forwarding functions. The [slice copy example](docs/air-access.md#check-the-source-of-a-slice-copy)
connects a source argument to an allocation, a copy and its returned view.
[Check a fallible copy](docs/air-access.md#check-records-across-a-fallible-copy)
to see how Zag traces the error to a handler and checks which result
fields change while keeping allocator obligations open.
[Prove a table search](docs/air-access.md#prove-a-table-search-and-follow-both-kinds-of-caller)
to follow a byte through Zig’s enum lookup, check a membership flag
and prove that scanning a returned static string reaches a zero in bounds.
[Track a struct through wrappers](docs/air-access.md#track-a-struct-through-wrappers)
to see why copying an iterator preserves its index while access through its
pointer requires a separate proof.
[Follow a stored function](docs/air-access.md#follow-a-stored-function-to-a-call)
from a table write to a checked call, or [look up known callers](docs/air-access.md#look-up-every-known-caller)
by target and AIR instruction. The project inventory also lists tracked
Zig files that have no matching compiler output in that build.
[Check an enclosing object](docs/air-access.md#check-an-enclosing-object-at-the-call-site)
to see which callers can supply the parent permission required by
`@fieldParentPtr`. [Trace a guarded pointer](docs/air-access.md#trace-a-guarded-pointer)
through a second function and see which receiver invariant still needs
a proof. [Follow a pool allocation](docs/air-access.md#follow-the-origin-of-an-enclosing-pointer)
through its success and error returns, and inspect the callbacks passed
in a named constant table. [Check the pool index](docs/air-access.md#check-both-paths-to-an-indexed-read)
after reuse or growth, including the caller store that initializes a new cell.
[Trace a typed object through `*anyopaque`](docs/air-access.md#trace-a-typed-object-through-anyopaque)
to see what each caller has to establish before an adapter can recover a pointer.
[Check a constant struct](docs/air-access.md#check-a-constant-struct-at-a-call)
at every direct call to Guillotine’s transaction gas limit validator.

For resolved interprocedural checks, [check-air](docs/air.md) compiles
Guillotine’s nine upstream verification units unchanged. It checks the
direct caller contracts and loop invariants in [Air.zag](examples/guillotine/Air.zag)
against Zig AIR. This requires the patched Zig compiler and leaves entry
contracts to the external callers. Add `--check-arithmetic` to replay 2,255
obligations under the [additional entry bounds](docs/air.md#byte-transfers-and-arithmetic).
Use [`zag check-native`](docs/air.md#check-existing-modules-with-check-native)
for focused compiler output from your own Zig build. The
[native module checker](docs/air-scope.md) also checks selected production
bodies in the actual library module graphs. Its [offline replay](docs/air-scope.md#check-numerical-requirements-at-incoming-calls)
checks 150 numerical caller requirements and identifies 180 open slice inputs.
The [shared-library proof](docs/air-scope.md#follow-a-return-and-a-wrapper)
checks 393 numerical requirements, including paths through a wrapper and
a function returning an optional byte. Its 429 incoming slice inputs
still require storage evidence. Both modes report partial coverage.

Try a [plain Zig function](examples/safe/bytes.zig) that takes a byte
slice. `./zag run --safe examples/safe/bytes.zig --text abc` prints `294`.

<details>
<summary><strong>Copy a one-off prompt for your coding agent</strong></summary>

```text
Check memory safety in my existing Zig project. Clone
https://github.com/roninjin10/zag.git into a temporary directory outside
my project. Follow docs/one-off.md. Keep my files and build unchanged.

Try --safe for supported roots. If it doesn't apply, say why. Use
--function for individual functions, --policy for documented contracts,
or a temporary proof driver with --zig-root. Cover moves, borrowing,
return lifetimes and bounds where supported.

Report each proved claim, caller assumptions, evidence, unsupported
code and failed proofs separately. Don't claim whole-program safety.
```

</details>

For a narrower check, [select one function](docs/one-off.md#check-one-function-directly)
or [apply a policy to compiled exports](docs/ownership.md).
You can also write your own [semantics and proofs](docs/authoring.md).
The [pixel example](docs/pixel.md) shows why writing back an unchanged
byte can still violate an access rule.

[All guides](docs/README.md) · [Verification boundary](docs/evidence.md)
