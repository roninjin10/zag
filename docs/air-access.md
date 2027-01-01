# Interprocedural typed accesses on resolved Zig

Run this from an Apple Silicon checkout of Zag with the [pinned tools](install.md).

```sh
./zag check-access tests/access-example --air tests/access-example/air \
  --record /tmp/access.json
```

The fixture contains ten compiled functions from [ordinary Zig](../tests/access-example/src/root.zig).
The `within` export lends a four-element array to `select`. The callee
accesses an element only on the branch where the unsigned index is below
the length of that slice. `forward` lends its own initialized stack slot.
`compose` passes its argument through `extra`, which projects a field before
calling `read`. Neither the manifest nor the checker names these functions.
To reproduce the underlying capture, build the compiler below and run it
from `tests/access-example/src`.

```sh
mkdir /tmp/example-air
"$ZIG_AIR" build-obj root.zig -OReleaseFast -fllvm -fno-incremental \
  --semantic-export=/tmp/example-air
```

## Both Guillotine library compilations

Use a clean [Guillotine checkout](https://github.com/evmts/guillotine/tree/2cf86f4ffcdb82a450870753c1ccde5cf079e673)
at `2cf86f4ffcdb82a450870753c1ccde5cf079e673` for `$GUILLOTINE`.
Run the following from Zag. Use fresh output paths. The capture driver
archives the Git revision, runs the [module adapter](../tools/guillotine_modules.zig)
in a temporary directory and requires the compiler to finish successfully.
It never rewrites the upstream Zig sources.

```sh
mkdir -p .zag
ZAG_AIR_ACCESS=1 tools/build-air .zag/access-compiler
export ZIG_AIR="$PWD/.zag/access-compiler/install/bin/zig"
python3 tools/guillotine_air.py "$GUILLOTINE" .zag/production-access \
  --access --zig-air "$ZIG_AIR"
for t in evmc shared; do
  ./zag check-access "$GUILLOTINE" --target "$t" \
    --host-policy examples/guillotine/Host.zag \
    --air ".zag/production-access/$t-access.jsonl.gz" \
    --record ".zag/$t-access.json"
done
```

* Replace `--record` with `--against` and the same receipt to rerun all
  checks, including kernel replay, and demand byte equality.
* Add `--against-scope <inventory.json>` for a second check against the
  [indexed inventory](air-scope.md) of that target. Generate it independently
  on the same target configuration. Zag compares the multiset of source
  identities, display names, resolved destinations, instruction positions
  and unresolved sites for every body. Specialization numbers are local
  to a build. Matching counts alone are insufficient. No inventory fact
  discharges an access.
* `--require-complete` returns a failure after writing the receipt. No
  current access run certifies a whole program. Successful replay without
  this option means that the stated **conditional** checks ran successfully.
* Treat supplied AIR, Zig inputs and policies as trusted build artifacts.
  The gzip stream has a digest and record count for detecting accidental
  corruption. Neither these nor a source hash authenticates a compiler.

## Reading a receipt

`counts.all` includes dependencies. `source` filters to records whose
named source bytes match a file under the checkout's `src/`. `entries`
counts exports from [Host.zag](../examples/guillotine/Host.zag).
`directClosure` follows all observed direct calls transitively from them,
including calls through open bodies. It omits unknown indirect destinations.
The two builds can compile the same declarations. Adding their totals
does not count distinct Zig functions.

Each row under `records` contains a build-local identity and every observed
call position and destination. `open` is a first barrier, such as an
unmodelled operation, missing target or open callee. An admitted row lists
its conditional requirements, local access sites, supported index bounds
and permission transfers. Transfers are ordered as call position, callee
formal, caller root and requested effect. Nonnegative roots are zero-based
formals. A negative root `-1-pc` denotes the private slot at instruction
`pc`. A body without any memory operations or calls can be admitted.
Inspect `withLocalAccesses` and `withPermissionTransfer` separately.

## What is checked

The projection captures structured AIR after semantic analysis, before
legalization. It preserves build-local type and function indices, ordinary
pointer flags, selected operands, exact nonnegative integer literals,
static array limits and nested control flow. Unvisited call tags remain
opaque. An unknown effect blocks the enclosing body. A typed access needs
a live ordinary object with adequate extent and alignment. Optional pointer
payloads need a non-null branch. Array element pointers need a constant
index below the static length. A slice access needs a dominating strict
bound on the same slice and index. The analysis follows private spills
and checks initialization by subobject. A branch-local initialization
cannot justify a later read on a different path. A block cannot supply
a private address allocated only inside it. Slots are assumed distinct
and live in their region, including nested ordinary calls.

| Mode | Entry requirement | Effect permitted |
| --- | --- | --- |
| read | initialized readable storage | no write |
| preserving-store | exclusive writable storage | write defined values |
| write | exclusive writable storage | contents may become unspecified |
| update | exclusive initialized storage | read and write defined values |

Optional permissions apply when present. A slice permission covers
the entire indicated span. By-value inputs to a starting body must be
defined, including their active fields. For internal calls, the checker
requires evidence of a defined operand for every formal. Examples include
a forwarded input, initialized load, defined scalar constant, or address of
a private slot. Undefined operands and opaque results cannot justify it.
`definedActuals` counts these operands on admitted calls. A defined pointer
value alone grants no permission to dereference it.

Pointer requirements propagate from callee formals to actual arguments
and their caller roots until stable. Distinct roots must be separated
where either writes. Two arguments derived from a single root can share
only read access. An initialized private slot can supply a read during
an ordinary call. A forced tail call may discard its frame and stays open.
Rejection propagates back through callers. A separate traversal checks the
inferred invariant, including cycles, before replay.

[CallClosure.zag](../lib/CallClosure.zag) proves closure and preservation
along every finite call prefix by induction. For each admitted call with
nonempty requirements it also builds a specific entailment. The theorem
quantifies over an arbitrary permission relation, projects the requested
capabilities, and demands distinct root keys for conflicting arguments.
The same logic checks available single-object permissions on admitted
foreign starts. `TransferXAtYToZ` identifies the caller, instruction and
callee. `ForeignX` identifies an export. The backend checks the generated
statements against independently reconstructed propositions and replays
the proofs in the kernel. The trusted structural checker supplies the
mapping of IR instructions to facts, including private-slot initialization.
The kernel does not interpret raw Zig or prove this mapping.

## Remaining obligations

[Host assumptions](host-abi.md) apply only to external starts. A call
inside Zig to the same exported function goes through normal inference.
Host contracts describe the foreign environment. They cannot establish
the validity of an internal receiver, allocation, cache entry, callback
target, lifetime or deallocation.

The proof is conditional on defined register computations, valid by-value
inputs, valid active fields, alignment, sufficient fresh stack space,
separation and absence of outside interference. Trust includes the build,
compiler types, projection, SSA dominance, control structure, Python checker
and ABI lowering. The result covers the listed explicit typed accesses.
It gives no general guarantee about contents on return, pointer escape,
allocator or OOM behavior, threads, indirect targets, foreign code, machine
instructions, other build options or code omitted by Zig's lazy analysis.
These matters remain open even if a graph has no rejected bodies.
