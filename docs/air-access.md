# Interprocedural typed accesses on resolved Zig

Run this from an Apple Silicon checkout of Zag with the [pinned tools](install.md).

```sh
./zag check-access tests/access-example --air tests/access-example/air \
  --record /tmp/access.json
```

The fixture contains fourteen compiled functions from [ordinary Zig](../tests/access-example/src/root.zig).
The `within` export lends a four-element array to `select`. The callee
accesses an element only on the branch where the unsigned index is below
the length of that slice. `forward` lends its own initialized stack slot.
`compose` passes its argument through `extra`, which projects a field before
calling `read`. `roundtrip` obtains a field address from `project` and passes
it on to `read`. `initial` performs those two calls, then uses a separate
many-item pointer with no established length. Its first two calls are
checked, while the body stays open. Thirteen bodies are admitted, ten
calls occur in those bodies and two more are covered in `initial`.
Neither the manifest nor the checker names these functions.
To reproduce the underlying capture, build the compiler below and run it
from `tests/access-example/src`.

```sh
mkdir /tmp/example-air
"$ZIG_AIR" build-obj root.zig -OReleaseFast -fllvm -fno-incremental \
  --semantic-export=/tmp/example-air
```

## Check a pointer and its element count

```sh
./zag check-access tests/span-example --air tests/span-example/air \
  --record /tmp/spans.json
```

This [second example](../tests/span-example/src/root.zig) compares two
callers with the same pointer type. `relayCount` passes `bytes` and its
`n` to a checked reader. `independentCount` passes `bytes` and a different
`usize`. The receipt leaves the second caller open because it has no
evidence that the second count fits. The example also contains a guarded
optional pointer converted to a slice, a struct passed by value, and a
256-element table indexed by a widened `u8`. Seven bodies are admitted
and one remains open. Repeat the fixture capture command in
`tests/span-example/src` with `-fstrip` and a fresh output directory
to regenerate this projection.

The V3 exporter retains the operands of aggregate constructors, selected
scalar operations and the unsigned upper limit on array subscripts, including
through value-preserving integer casts. It distinguishes defined constants
recursively, with unknown pointer, union and packed representations left
opaque. V4 adds overflow operands, error payload sources, try inputs and
constant error returns. V5 records the element stride on pointer addition
and the layout of aggregate result slots. V6 retains immutable scalar array
storage and operands of division and remainder. V7 adds struct constructor
types, constant empty views, union tag and error-cast operands. V8 adds
immutable slice operands at calls. V9 supplies local record layouts and
empty optional fields in direct constructors. V10 identifies static text,
exhaustive enum names, Boolean values and null exits. V11 records function
types, calling conventions and typed function stores. V12 preserves the
operand and ordinal of `field_parent_ptr`, the compiler's byte layouts
for forward and inverse projections and the actual pointer alignments.
V13 adds indexed Boolean operands and resolved members of immutable
table arguments. V14 records by-value struct constants that include
slice descriptors. V2 through V13 fixtures remain readable. Rebuild the
patched compiler for new captures. Mixing projection
versions in one graph is rejected.

## Read a constant table through a checked index

```sh
./zag check-access tests/table-example --air tests/table-example/air \
  --record /tmp/tables.json
```

The [table fixture](../tests/table-example/src/root.zig) admits eight of
eighteen bodies. Among them, the compiler's specialization of
`std.enums.fromInt` scans an array of enum values. The exported
`recognized` calls it. An additional access in `prefix` is covered up
to the first call. In `suffix` an earlier unproved read prevents that.
Rebuild the access compiler below and run the fixture capture command
with `-fstrip` and fresh caches in `tests/table-example/src` to obtain V6.

* `staticTables` gives the compiler's pointer and element identifiers,
  view length, capacity, element stride and backing bytes for a load.
  The [exporter](../tools/air_access.zig) checks for immutable, fully
  initialized integer, boolean or enum arrays at zero offset with the
  same element type as the view. The bound on storage is 65,536 elements.
  A const view of a mutable object, an offset or a single undefined
  element leaves the read open. A `Table` claim proves the view fits
  and every in-range element ends inside the backing storage.
* `guardCeilings` identifies an unsigned word, its inclusive upper
  bound, dominating comparison, strictness and literal upper limit.
  Each `Upper` claim checks that the selected comparison implies the
  supplied ceiling for every input. The checker follows unsigned
  word identities, inverts the condition on the other arm and keeps
  a fact at a forward join only if every continuing branch supplies it.
  A comparison of a different argument cannot bound the index.
* `reducedIndices` gives the result word, operation, numerator, divisor,
  upper bound on the numerator and optional comparison. For `byBucket`,
  `i < 28` implies `i / 7 ≤ 3`. For `roundRobin`, `i % 3 ≤ 2` holds
  for every machine word. A `Reduce` claim checks the positive divisor
  and universal arithmetic implication. Each `Element` claim checks the
  resulting bound against the length. Increasing the first guard by one
  or the second divisor to five leaves the corresponding access open.

The compiler and structural checker supply storage identity, definedness,
SSA operand selection and control flow. The [Zag proofs](../lib/CallClosure.zag)
check the resulting arithmetic. Only accesses inside admitted bodies and
covered prefixes contribute claims. A table read creates no writable
permission for any caller.

## Infer a minimum length across calls

```sh
./zag check-access tests/minimum-example --air tests/minimum-example/air \
  --record /tmp/minimum.json
```

In the [ten-function example](../tests/minimum-example/src/root.zig),
`head` reads element 0 and `pairEnd` reads element 1. Neither function
takes a count. A call to `pair` needs at least two initialized elements
because it calls both functions. The additional read of element 4 in
`outer` raises its own requirement to five. `checkedPair` discharges the
two-element minimum using its count. The index in `unknown`, the
one-element guard in `counted` and the unrelated comparison in `unrelated`
leave those three callers open. Use the fresh capture command below
from `tests/minimum-example/src` to regenerate the V5 records.

For a many-item pointer without a following `usize`, the V5 analysis can
infer a required minimum from a literal subscript. Even taking an element
address demands initialized storage. A preserving write therefore needs
exclusive initialized storage. The checker propagates the largest demanded
element end back through unchanged pointer arguments until stable, including
recursive argument permutations. It verifies each local and transferred
minimum again after convergence. An open caller's prefix uses only events
and calls in that prefix.

In a receipt, `minimumElements` maps each such formal to its required
length. `minimumAccesses` gives the instruction, formal and one-past end.
A caller with an explicit count instead needs a dominating lower bound on
its own count. Each `minimumGuards` row records the call, callee argument,
caller count position, lower bound and comparison instruction. Zag checks
the extent inequalities with `Minimum` and `Guard` claims in the kernel.
The structural checker supplies pointer origins and guard dominance.
A plain host read or write permission never discharges an uncounted
minimum. It remains a caller obligation.

## Prove a particular call through nested assertions

```sh
./zag check-access tests/scalar-example --air tests/scalar-example/air \
  --record /tmp/scalars.json
```

In the [scalar example](../tests/scalar-example/src/root.zig), `demand`
asks a predicate to check that its argument has just one set bit. The
predicate asserts that its argument is nonzero before subtracting one.
The outer function asserts that the predicate returned true. For 8 the
first test succeeds and `8 & (8 - 1)` is zero. The two assertion failure
branches are excluded. For 0 the first assertion remains open. For 3 the
predicate safely returns false, leaving the outer assertion open. A call
with an arbitrary parameter has no literal evidence. None of these
invocations makes the function universally admissible.

Of 18 compiled bodies, five are admitted. Of six specialized invocations,
four are in admitted callers and one occurs before a barrier. In `before`,
the same literal 8 occurs **after** an unsupported index. The arithmetic
still holds if the call is reached with defined arguments. That call does
not count toward prefix or complete-body coverage. The example also checks
standard-library alignment helpers. Use the fresh capture command below
in `tests/scalar-example/src` to regenerate the records.

V5 can specialize small scalar functions by build-local target, call
position and exact unsigned arguments. A missing body, recursive path,
unproved branch, reached `unreachable`, or unsupported effect prevents
specialization. The [structural interpreter](../compiler/access_scalar.py)
accepts only a finite set of scalar instructions and follows nested ordinary
direct calls, with at most 12 frames, 256 executed instructions and 48
calculation steps. It must rule out at least one assertion failure.
Defined register computation, including additions, casts and dynamic
arguments, remains a premise. Opaque results cannot decide branches.
No conclusion about pointer access, overflow of an unrelated calculation
or the numerical value returned to the caller follows.

For each `scalarInvocations` entry the receipt lists the original inputs,
nested calls, branch choices and exact arithmetic. A null input denotes
an unknown value. Each step records the function, instruction, operation,
two operands, result and two one-based source step numbers. Zero denotes an
immediate. Branch rows identify the function, instruction, condition,
chosen truth value and corresponding choice step. The `claim` field names
the checked `ScalarPath` theorem. Identical numerical traces share a
theorem. Every site retains its own binding to the original instructions.

[CallClosure.zag](../lib/CallClosure.zag) checks concrete comparisons,
masks, subtraction without underflow, Boolean inversion, and operand and
choice equalities across calls and returns by kernel reduction. The
structural checker maps AIR to these calculations and re-evaluates the
paths during audit. Replay with `--against` rebuilds those bindings.
The kernel has no independent semantics for the raw AIR instruction stream.

## Check a counted loan on every normal exit

```sh
./zag check-access tests/loan-example --air tests/loan-example/air \
  --record /tmp/loans.json
```

In [the Zig example](../tests/loan-example/src/root.zig), `inspect` borrows
an object through an optional result. A `defer` releases it. Zig emits three
separate cleanup calls, including a return inside a loop. The checker finds
all three and verifies the exact object passed at every site. The examples
`missing`, `twice` and `unrelated` leave seven direct calls to the same two
functions outside the proof. A call into `inspect` still needs its other
memory obligations checked. Regenerate the V5 records using the command
below in `tests/loan-example/src`.

The [structural checker](../compiler/access_loan.py) identifies a unit
increment on a field of an object returned as an optional pointer. It
matches a unit decrement on the same field of the same receiver type in
another function. It uses the actual direct call identities and complete
instruction sequences for the updates. The top-level caller block tests
the optional result. Its null arm returns immediately. Its other arm
forwards the payload as the value of that block.

Starting at the successful continuation, every normal return must immediately
follow an ordinary direct call of the same cleanup function with that block
value as its only argument. There may be no other direct call to either
endpoint in the caller. Branches must target an enclosing block, and a
repeat must target an enclosing loop. Neither can enter a sequence between
the call and return. Every arm is inspected. `unreach` is listed separately
and stays open. Unsupported control flow prevents a pairing.

The Zag theorem `LoanBalance` proves by induction that the number of
pending releases plus the number spent is one at every finite prefix.
Provided the initial counter has room for the increment, at zero pending
releases there is exactly one decrement and the two unit changes cancel.
The structural checker assigns one pending release after the payload
branch, preserves it on ordinary edges and consumes it at the matched
cleanup. It establishes that all normal exits have zero pending releases.
The kernel checks the recurrence theorem and the equality of the field
numbers and all cleanup arguments for each matched caller. Translating
the control flow to these premises remains trusted.

Inspect `countedLoans`, `counterOperations` and `otherCounterCalls`.
Each exit triple lists the cleanup call, return and actual SSA argument.
The unmatched count covers direct calls to endpoints with at least one
proved pairing. Functions with no matched caller remain in the ordinary
inventory. The claim concerns direct operations by one caller activation.
It provides no permission to dereference an object. Concurrent or nested
changes to the real counter, overflow, deallocation, registry behavior,
unreachable branches and whether the called functions are themselves
safe remain separate obligations.

## Trace an allocation request

```sh
./zag check-access tests/request-example --air tests/request-example/air \
  --record /tmp/requests.json
```

The [fixture](../tests/request-example/src/root.zig) allocates bytes and
three-word records using Zig's ordinary allocator. The receipt lists
two paths under `byteRequests` with factors 1 and 24. The two allocator
callbacks remain unresolved. With an empty output directory and fresh
caches, regenerate the nine records from `tests/request-example/src`.

```sh
work=$(mktemp -d)
mkdir "$work/air"
"$ZIG_AIR" build-obj root.zig -OReleaseFast -fllvm -fno-incremental -fstrip \
  --semantic-export="$work/air" --cache-dir "$work/local" \
  --global-cache-dir "$work/global" -femit-bin="$work/test.o"
```

The [structural checker](../compiler/access_request.py) follows two
direct edges from a caller. The first goes to a checked multiplier.
The second, reached on success, passes the exact product to a byte
allocator. Inside that allocator, the checker follows the same pair of
receiver and table fields through private spills to an indirect call.
It checks the zero guard, null guard, error returns and the length and
origin of the subsequent undefined fill. It requires the entire
structured control flow in each of the three bodies. Compiler IDs bind
the edges. A function with a familiar name cannot supply a summary.

[CallClosure.zag](../lib/CallClosure.zag) defines the arithmetic and
path semantics at comptime. For every count and every possible function
mapping byte requests to non-null replies, the kernel checks these cases.

| Mathematical product of factor and count | Request and recovery |
|---|---|
| At least 2⁶⁴ | Return `OutOfMemory` before dispatch |
| Zero | Return without dispatch, result value unspecified |
| Positive and below 2⁶⁴, null reply | Dispatch that exact size and return `OutOfMemory` |
| Positive and below 2⁶⁴, non-null reply | The undefined fill uses exactly that many bytes |

For a representable product, every element end through the last element
fits the requested extent at that factor. The kernel checks the general
rule and its specialization at each literal factor. The trusted checker
relates the path codes to AIR and verifies call positions, error names
and lack of dispatch on the zero and overflow branches. An amount of zero
alone would not distinguish no call from a zero-byte call.

These are local facts on defined execution with ordinary callback returns.
Only paths listed in `requestedSlices` have additional layout evidence.
An undefined fill does not establish initialization. The result does not
establish the validity of the allocator, the callback, the returned pointer
or its alignment, extent, lifetime or eventual release. No request proof
adds a heap permission or marks a calling body as complete.

## Check the slice and the returned fields

```sh
./zag check-access tests/layout-example --air tests/layout-example/air \
  --record /tmp/layout.json
```

The [layout fixture](../tests/layout-example/src/root.zig) uses the same
allocator with a V5 capture. To regenerate its records, run the command
above for a fresh capture from `tests/layout-example/src` with fresh caches.

For each `requestedSlices` entry, follow `target` to the checked multiplier
under `byteRequests`. The caller passes its count unchanged, forwards the
error out of the slice-building block, and on success uses offset zero and
the original count. Each `Layout` claim requires the byte factor to equal
the element stride at the actual pointer arithmetic instruction. The
kernel also checks the request contract at this stride. The computed
slice length is justified relative to the requested size. The allocator
still has to supply the storage, and casts, alignment, initialization,
subsequent ABI conversions and lifetime still need evidence.

The fixture also returns a structure with a nested three-word record.
The [result checker](../compiler/access_result.py) accepts a straight-line
sequence of field projections and defined stores into a fresh hidden
result slot ending with a load of the complete result. Layout comes from
the compiler. It is bounded to five levels and 64 fields. Anything beyond
that budget requires a store of the entire corresponding value. Overlapping
siblings, repeated stores, field reads before return, skipped leaves or an
unknown source leave this rule inapplicable.

Each `construction` lists required field paths and store positions, offsets,
sizes and paths. On these inputs a Zag `Initialize` claim checks that every
required path has a store to it or an ancestor. A `Field` claim checks
each distinct store end for any base where the result slot fits. The
checker establishes which instructions produce these paths, the order of
stores, the definedness of their operands and the absence of intervening
effects. The ABI must provide fresh storage with the declared layout and
field alignment. A caller can forward the resulting value as a defined
aggregate. A pointer within it still needs an independent origin and
permission before use. Padding has no initialization guarantee.

## Follow a struct returned by value into the caller

```sh
./zag check-access tests/value-example --air tests/value-example/air \
  --record /tmp/values.json
```

Rebuild the access compiler below and use the fixture capture command with
`-fstrip` and fresh caches in [the source directory](../tests/value-example/src)
to obtain V7. In the example, `cold` constructs an outcome with empty
bytes and logs. `remaining` stores that result in a fresh local slot and
lends the slot to `read`. The loan needs a defined representation of
the result. It supplies no permission to access the logs or bytes.

The checker follows a direct structure constructor of up to 64 fields
at **every normal return**. Each operand must already be defined or
have evidence of an empty constant slice for that exact field. The
exporter records a concrete pointer and element type for each of these
ordinary, non-sentinel, read-only views. Its length must be zero.
The compiler supplies field order, types, defined constants and SSA
identity. The structural checker binds those facts to the return and
call sites. No field assignment may use an unrelated empty constant.

The checker separately enumerates the normal exits in the instruction
table under `normalExits` and compares them with the structured walk.
Each `directReturns` item identifies the return, constructor, type,
arity, ordinary operands and empty views. A `Direct` proof checks that
the covered positions form exactly the range of field indices and that
all reported empty lengths are zero. A missing or repeated field fails
that equality. The `record` summary participates in the same fixed point
as scalar and in-place results. A single path with an undefined field in
`broken` prevents a summary, so `missing` cannot use one. A defined
result has no implied padding, ownership or pointee-liveness guarantee.

For each covered store of the direct call result, `directStores` records
the store, producing call, destination root and destination type.
A `Copy` proof for each pair of type IDs checks their equality and
transfers any representation invariant indexed by that type. Caller
permission and local initialization checks still apply separately.
`directUses` counts checked calls and `directCopies` counts the covered
stores. In an open function the prefix ends at its last admitted call.
A store after that call has no prefix proof. Reading from the empty
view in `noAuthority` remains open. The guarded version in `guardedView`
also stays open. In `noPointeePermission` the raw pointer field lacks
a verified origin for the read. The fixture contains three direct
constructors, six checked calls to them and three covered result stores.

## Track a struct through wrappers

```sh
./zag check-access tests/return-example --air tests/return-example/air \
  --record /tmp/returns.json
```

In the [example](../tests/return-example/src/root.zig), `seed` fills
both logical fields of a fresh hidden return slot. The first field
contains a pointer. The second holds an index. `first` and `relay`
return the result unchanged. Both exits of `selected` return one of
these values. Zag can now justify storing that result on the stack
and passing it to the reader at `position`. The read through the
pointer in `noPointee` remains open. The undefined arm of `incomplete`
prevents its caller `partial` from assuming initialization.

The V10 analysis starts with no assumed forwarded results. A summary
requires a defined direct constructor or an exact typed call result at
every normal exit. The checker reconciles the exits with the full AIR
instruction table and checks that the forwarding chain ends in
constructors. A cycle cannot supply its own initialization. The current
selection rule accepts up to 64 exits. Longer chains of wrappers can
have any finite depth. A prefix can use a summary but cannot export one.

The receipt lists `forwardedResults` with return, call and target IDs
and any direct constructors. `forwardedStores` records the destination
operand, root, path and element type for each covered copy. Replay
reconstructs the complete call inventory, admitted bodies and prefixes,
including those selected by control flow. It checks the consumer's
store against the captured instructions. It still trusts Zig's operand
typing, structure, field layout and SSA dominance.

`FieldPreservation` in [CallClosure.zag](../lib/CallClosure.zag)
quantifies over a sequence of types, logical field values, active fields
and a validity predicate. Given valid initial fields and equality of the
types and active values at each step, induction preserves each original
field and its validity at every position. The structural checker supplies
the correspondence to AIR. The kernel also checks each selection, type
equality and direct construction. Padding, pointee lifetime, external
ownership and termination remain separate obligations.

The example checks thirteen of fifteen bodies, five wrappers, eight call
sites including prefixes and four stores. It replays 25 kernel claims.
Use the fixture capture command with `-fstrip` and fresh caches in
`tests/return-example/src` to regenerate the inputs.

## Carry defined values through optional and error paths

```sh
./zag check-access tests/join-example --air tests/join-example/air \
  --record /tmp/choices.json
```

[The source](../tests/join-example/src/root.zig) contains both fallback
and early-return forms of `orelse`, plus a `try` call whose caller uses
`catch`. Use the fixture capture command with `-fstrip` and fresh caches
in its source directory to regenerate the V7 projection. Nine of thirteen
bodies pass the conditional checks. Four callees supply tagged results.
Six calls use those results, including calls in prefixes.

A `tagged` result requires a defined optional or error union at every
normal return. A named error constant can discharge an error return.
The checker compares the return operands with a separate enumeration of
the AIR table. Summaries start empty. A recursive chain cannot assume
its own result. The caller can inspect the tag and use the active
payload. This supplies no addresses or pointee permissions.

* For an `arm` in `selections`, the checker matches the tested SSA
  instruction with the one being unwrapped. A constant class can
  establish definedness but cannot serve as a unique test identity.
  The `Arm` proof checks the implication for both possible tag values,
  accounting for inverted conditions. A `try` supplies an error to its
  failure arm and a payload only when that arm cannot fall through.
* For a `join`, the checker enumerates every incoming break to the
  block and matches each to a defined operand at that branch. Every
  continuing branch needs a witness. An early return contributes no
  break. These forward joins stop at loops. The limit for a join or
  a tagged return summary is 64 incoming edges.
* For each distinct number of alternatives, a `Select` theorem proves
  that a selected index in range delivers a value satisfying any
  predicate established for each supported input. The structural checker
  supplies the mapping to predecessor ordinals, the defined inputs,
  reachability and the subject of each dominating test.

In `partial` one branch supplies an undefined operand. In `opaqueLoad`
the optional pointer has a defined representation and no verified read
permission. Both bodies stay open. Only `early` has a checked call
prefix before its unsupported index. The index in `later` precedes both
calls. No suffix or loop receives credit for a prefix.

## Initialize a private output in a callee

```sh
./zag check-access tests/slot-example --air tests/slot-example/air \
  --record /tmp/slots.json
```

In [the fixture](../tests/slot-example/src/root.zig), `supplied`
starts with an undefined local and calls `fill` before passing the slot
to a reader. `together` uses a struct and a different output argument
position. The fixture admits eight of fourteen bodies. There are four
checked output calls, two of them in prefixes. Recreate the V7 records
with the capture command above, fresh caches and `-fstrip`.

An undefined store immediately after its own allocation records a
`freshSlots` declaration. It supplies no read permission. Before the
first loop, a direct call immediately following that declaration can
receive exclusive access to the whole slot. It must take the exact
pointer once. Both the caller and callee must agree on its type.
The callee must be a straight-line leaf returning void. Its sole
memory event must be one defined store directly to the specified
formal. A store to a field, a conditional store or a skipped call
cannot satisfy this rule. Later undefined writes remain open.

Each `outputSlots` entry links its call, formal, private root, pointer
type and store to the callee's `wholeStore`. The permission transfer
uses a preserving store. A Zag `Output` theorem checks slot and type
identity. For every prior initialization state, updating this slot
makes it ready and leaves every other slot unchanged. The structural
checker supplies the store, exclusive freshness, order, lexical lifetime
and later uses. A successful output call gives no permission to read
through pointers contained in the result.

## Prove a complete array fill by induction

```sh
./zag check-access tests/fill-example --air tests/fill-example/air \
  --record /tmp/fills.json
```

The [fixture](../tests/fill-example/src/root.zig) returns arrays of bytes
or words in a struct. The caller stores the returned struct and reads an
element. Three constructors and their three callers pass the conditional
checks. The short fill, the loop with a skipped element and both callers
stay open. Use the V7 compiler and the fixture capture command above with
`-fstrip` and fresh caches to regenerate the records.

The [structural checker](../compiler/access_fill.py) matches a fresh,
uninitialized array and a separate zero-initialized `usize` counter.
The loop runs while the counter is strictly below the array length.
The successful arm stores exactly once at that index before incrementing
the counter by one. The other arm exits to the whole-array load.
The returned struct has one runtime field containing that exact array.
The body can contain up to 256 projected instructions. The scalar
expression can branch inside the computation of the stored value. A
branch out of the expression, a call, another memory effect or a missing
operand prevents this proof.

Each `arrayFill` entry links the array, counter, loop, comparison, store,
increment, exit, load and result copy. The `Fill` theorem proves by
induction that after any number of completed iterations up to the bound,
every earlier element is initialized. The base case requires no readable
element. The step assumes the current element becomes initialized and
earlier elements keep their state. The checker supplies those premises
from the isolated store. The theorem checks the bound equals the element
count and the element count times the stride equals the field size.
Separate element, field and result claims check indexing and the final
copy. Defined scalar evaluation, the compiler's unsigned integer layout
and the exact correspondence between AIR and the loop steps remain
premises. This rule covers neither arbitrary loop bodies nor padding.

## Follow an allocation result to the caller

```sh
./zag check-access tests/allocation-example --air tests/allocation-example/air \
  --record /tmp/allocations.json
```

The [fixture](../tests/allocation-example/src/root.zig) has four checked
result branches, one forwarding function and two immediate fills. A fifth
call stays open. Its error path stores through another pointer, an effect
that needs a separate proof. Regenerate the fixture with the V7 compiler
in its source directory using the first example's capture command with
`-fstrip` and fresh caches.

Start at a `requestedSlices` result, which binds the count passed into
the checked multiplication to the slice constructed at offset zero.
The [caller analysis](../compiler/access_allocation.py) follows direct
calls to that exact target and records the receiver and count operands.
The count can be a literal or an SSA value. The implication begins at
a defined return with those arguments defined. Their computation and earlier
effects are independent obligations. V7 also tracks the unsigned word type
through same-type arithmetic. A new value needs its own bounds even when
one operand already has a bound.

* A `try` must propagate that call's error through an immediate return,
  with at most one error-set conversion before wrapping it. Its ordinary
  successor carries that call's payload.
* A `catch` must test that result and return immediately on error. The
  other arm alone supplies the payload to the surrounding block. No
  claim is made about the status chosen by the caller's return.
* A recorded fill must use the successful slice as both the length
  operand and the destination. A local spill may precede the fill.
* A forwarding function must pass its allocator and count through its
  only call, propagate failure and return the same payload on success.
  It may fill that slice first. Summaries grow from the checked layouts.
  An ungrounded cycle cannot supply its own premise.

Each `allocationUses` record gets a kernel claim for every possible
assignment of result tags to instruction numbers and every count.
It checks that the test and the selected result agree with the original
call on both outcomes. For every valid index on success, the byte end at
the slice stride fits the count multiplied by the allocator's byte factor.
The structural checker supplies the control flow, SSA binding and links
through `allocationWrappers`. All remaining direct sites to those targets
appear in `otherAllocationCalls`, even when all of them remain open.

A tag and a logical byte bound give no permission to access the storage.
The final ABI conversion, the relationship of the observed tag to the
allocator's response, allocation validity, lifetime, and later operations
remain open. These claims do not increase the checked direct call count.

## Check the source of a slice copy

```sh
./zag check-access tests/static-example --air tests/static-example/air \
  --record /tmp/static.json
```

This [fixture](../tests/static-example/src/root.zig) calls the standard
allocator's `dupe` function with five inputs. The checker establishes
three immutable sources and one conditional borrow. The fifth call uses
a count unrelated to the incoming span and stays open. Six of the 22
bodies pass the typed access checks. Both duplication functions and
their callers still need proofs about allocation. The two indirect
calls in this fixture remain unresolved. Regenerate the fixture from its
source directory using the V8 compiler, the first example's capture
command, `-fstrip` and fresh caches.

### Establish a read at a specific call

For an immutable slice passed by value, V8 records its call site,
argument index, type, pointer identity, element type, view length,
array capacity, stride and backing byte size. The exporter requires a
nonempty, zero-offset view starting at an immutable scalar array with
defined elements. The capacity excludes any array sentinel. The storage
size can include that sentinel. The [checker](../compiler/access_body.py)
matches one descriptor to one operand. Unrelated operands with the
same opaque constant marker acquire no permissions.

At a resolved direct call, the argument must match the formal exactly.
An origin key of `-2^32 - 1 - pointer_id` lies below the private slot
range of `-2^32` through `-1`. A static origin permits a read only.
It cannot supply a mutable slot or escape as a pointer summary. Different
keys do not establish disjointness. The numerical theorem for a storage
layout can be shared across calls. Every binding stays in
`immutableArguments`, even if the containing caller is open.

### Connect the source to the allocator and result

The [body matcher](../compiler/access_allocation.py) requires the whole
two-argument function. It tracks the source length through a private
spill into an allocation and checks that failure immediately returns
the propagated error. Success must copy from that same slice into the
selected payload and return that payload. The allocation analysis
independently checks the length passed to the byte request and used to
build the successful view. Changing the allocator's slice length can
therefore invalidate the copy proof even with the copy body unchanged.

Each direct caller falls into one of three groups.

| Receipt field | Established at this call | Remaining source obligation |
| --- | --- | --- |
| `duplicateSources` | Exact immutable operand and compatible stride | Compiler storage and layout facts |
| `duplicateBorrows` | A first call forwards the original counted span at offset zero | Callers must transfer the listed reads, including this pointer and count |
| `otherDuplicateCalls` | Direct call identity only | Source access still open |

The [Zag proof](../lib/CallClosure.zag) quantifies source, request and
returned lengths separately. Given the two length equalities and disjoint
intervals, it proves the byte bounds, that the destination receives the
source snapshot, that the source stays unchanged and that all memory
outside the destination is preserved. A zero-byte copy changes nothing.
On failure the structural check excludes a copy. The memory snapshot
begins **after allocator effects**. To relate it to the original input,
the allocator must preserve the input's lifetime, readability and contents.

The byte model uses opaque values. For example, a `u24` can occupy four
bytes in the array. Proving its element initialized gives no defined value
to padding. Natural-number bounds still require real machine addresses
and sizes to fit. The returned slice's ABI correspondence, alignment,
writable disjoint storage, callback and lifetime obligations all remain
explicit premises. The copy proof grants no heap authority.

## Check calls on separate branches

```sh
./zag check-access tests/control-example --air tests/control-example/air \
  --record /tmp/control.json
```

Compare two functions in the [fixture](../tests/control-example/src/root.zig).
Both call an open function that changes a global. In `alternative`, that
branch returns. Any path that calls `peek(p)` must have skipped the change.
Zag can check the call given a live initialized byte at `p`. In
`continuation`, both branches can reach `peek`. Zag keeps the site open
because the effects of `change` could reach it. Both callers remain open.

Of the fixture's 37 direct sites, 19 have conditional proofs in open
callers. Sixteen of those rely on control flow across 11 functions.
Inspect `control` next to `prefix` for the entry instruction, complete
successor table, selected instructions and newly covered calls.
Instruction IDs have no execution ordering. To regenerate the fixture,
use the [compiler build below](#both-guillotine-library-compilations) and
run the stripped release capture command from the allocation request
example in `tests/control-example/src`.

The [checker](../compiler/access_control.py) constructs successors from
block continuations, branch destinations, switch arms, loops, returns and
`try` edges. Every selected call must be reachable. Its predecessors
include **every** instruction that could precede the call in this
activation, regardless of branch probability. No path through an open
effect, unresolved target or loop can enter this set. A failure removes
all candidate calls downstream. The checker repeats until it can check
one joint set of requirements for every retained call or falls back to
the original prefix. A projection must strictly extend that prefix.

The [Zag induction](../lib/CallClosure.zag) covers any finite forward
walk ending at a selected instruction. It assumes membership is closed
under every incoming edge and that the local property holds on each
member. The kernel checks that the property holds at every point of the
walk. During replay a forward traversal independently checks the outgoing
edges built by the reverse traversal, including those of omitted arms.
Zag also rebuilds the full prefix record from the original AIR, including
private slots, actual argument roots, counts, guards and result uses.
The connection between AIR and these premises is structural. No return
summary or whole-body proof originates in a projection.

## Check records across a fallible copy

```sh
./zag check-access tests/frame-example --air tests/frame-example/air \
  --record /tmp/frame.json
```

In the [example](../tests/frame-example/src/root.zig), `copy` and
`nonempty` start with a private report whose optional slice is null.
On success they store a read-only view and return the updated report.
On failure they pass the error to `remember` and return the original
report. The checker leaves `changed` out because its error arm also
mutates the report. A dynamic input in `other` still needs a source
contract. Regenerate the V9 fixture from `tests/frame-example/src`
using the stripped release command from the allocation request example.

Inspect `recordFrames` for the two conditional derivations and
`otherRecordCopies` for unmatched immutable inputs. Every derived caller
still has `open` in the main graph. This rule adds no calls to the
prefix or closed counts. No downstream code receives access to the
returned slice through this rule.

* The [checker](../compiler/access_frame.py) replays the original AIR
  with a defined tagged reply at one specific copy call. All other calls
  must be admitted. It checks the saved receiver, allocator field, direct
  constructor, its explicit null at every exit, both branch subjects,
  assignment, handler argument, permission transfers and both returns.
  Value-preserving const widening is local to this analysis.
* `dependency` identifies the duplicate operation, allocation, slice
  layout, byte request and unresolved indirect dispatch. `openPremises`
  separates shared requirements from success and failure requirements.
  On either path, the allocator must preserve the caller's private
  record, saved pointer and live entry permissions. Its own state and
  backing storage can change outside that footprint. Only a successful
  nonempty copy needs a fresh destination. The allocator obligations
  belong to the internal call graph. The foreign policy supplies none.
* The [Zag proofs](../lib/CallClosure.zag) check the field index, byte
  ends and separation of the entire written field from every other
  runtime field. For any field validity predicate and any record
  preserved across the call, the failure result equals the original
  field by field. Given a valid wrapped value on success, the new record
  remains valid and only that field changes. Padding is outside this
  property. The structural checker connects the theorem to both exits.
* `firstErrorHandlers` requires a separate exact check of a handler
  testing an optional field for null and storing the supplied error on
  that branch only. A handler with update permission alone receives no
  such claim. The kernel proves first-error retention for any finite
  sequence of these transitions on one field with no intervening writes.
  The count `firstErrorUses` includes only conditional frames with a
  matching handler.

## Prove a table search and follow both kinds of caller

```sh
./zag check-access tests/text-example --air tests/text-example/air \
  --record /tmp/text.json
./zag check-access tests/text-example --air tests/text-example/air \
  --against /tmp/text.json
```

The [example](../tests/text-example/src/root.zig) has two public functions
accepting an arbitrary byte. Both use a sparse enum with three tags.
`member` returns 1 or 0. `label` returns the name or a fallback through two
wrappers. The capture includes the instantiated Zig standard library search.
To regenerate the V10 fixture, run the stripped release command from the
allocation request example in `tests/text-example/src` with a fresh output path.

| Receipt field | Evidence in the fixture |
| --- | --- |
| `tableSearches` | One search of an immutable three-element table |
| `searchCallers` | Both consumers and three forwarding wrappers |
| `otherSearchCalls` | Empty. A direct caller outside the rule appears here |
| `staticText` | Four bodies, including the separate two-literal return |
| `immediateReturns` | Three closed Boolean or machine-word returns |

The fixture replays 26 kernel claims. Two bodies remain open. The unknown
callback has no resolved target and the non-exhaustive enum can have
unnamed values. A body can also have all its modeled accesses checked and
still lack a result guarantee. For example `mixed` can return the supplied
pointer, whose type alone establishes no static storage.

### Where the search guarantee comes from

[Zag at comptime](../lib/CallClosure.zag) defines a step on a cursor.
If it is in range and the current element differs from the key, advance
by one. A match or exhaustion leaves the cursor unchanged. At any prefix
of the fold the cursor is bounded by the number of steps, every skipped
comparison failed, and an in-range read and its successor fit. At the
table length, an in-range cursor identifies the first match. Otherwise
the table has no match. This holds for any contents and key.

The model constructs the optional from that cursor. Testing it returns
exactly the membership bit. Mapping the payload to a name and defaulting
on absence preserves any predicate that holds for every candidate name
and the fallback. The [structural checker](../compiler/access_search.py)
binds that model to the complete AIR loop and checks the caller's argument,
guard polarity, payload type, result constants, exit and forwarding calls.
It requires an initialized private counter, exact backedge and a genuine
null return of the same optional child type. It records other calls to
the same search separately. The evaluator, target types and correspondence
between AIR and the fold are trusted. The compiler supplies the table
contents and valid typed elements. Source binding of a wrapper does not
imply source binding of its standard library dependencies.

### What a static result allows

The [text checker](../compiler/access_text.py) follows each normal return
to an immutable, initialized zero-offset byte array with a zero sentinel,
a guarded payload of an exhaustive named enum, or a direct call with a
checked result. It checks all name lengths, including enums with more than
64 fields. An exact spill requires the descriptor store and the projection
of its pointer component, with no intervening clobber. A postcondition
cannot be introduced by a cycle of forwarding calls. The structural
checker binds slot identities and all exit operands to the capture.
The kernel proves slot preservation, selection, type transport and the
read-through-zero bound. The scan allows empty strings and interior zeros.

Storage is assumed to remain mapped and immutable for the lifetime of
the loaded image. This result permits a bounded scan through the first
zero. It grants no writes, release, arbitrary indexing or general pointer
permission. The kernel relies on the compiler's lowering of enum names.
The ordinary scalar and valid-tag premises still apply to conditional
checks. A direct unverified enum argument supplies no name evidence.

### Complete single-instruction returns

For a [source-bound function](../compiler/access_total.py) with no
parameters, a single immediate `ret` and no other instructions, Zag
evaluates the exact signed reference encoding as a magnitude. Boolean
returns also need the compiler's truth value. The kernel checks the type,
range and exact result, one normal step and unchanged memory and event
trace for every initial state. The structural checker establishes the
one-instruction shape, source and return operand. There are no internal
calls, scalar operations or input premises. The guarantee ends at the
captured AIR, before legalization. Foreign ABI entry, machine execution
and other callers remain separate. A host signature outside the supported
spelling receives no immediate-return proof.

The verifier regenerates admission and entry requirements before using
these proofs. The [binding checks](../compiler/call_closure.py) recheck
the callees, their table evidence and the original captures alongside
the generated kernel statements. A proof for one result never changes
the whole-project completeness gate.

## Follow a stored function to a call

```sh
./zag check-access tests/callback-example --air tests/callback-example/air \
  --record /tmp/callbacks.json
```

In [roundtrip](../tests/callback-example/src/root.zig) Zag follows a
store at instruction 6 and a load at 9 to resolve the call at 10 to
`query`. The receiver needs update permission. The callee ignores its
argument and returns 7. The [Zag theory](../lib/CallClosure.zag) evaluates
both AIR steps and proves memory and trace preservation after valid
entry. To regenerate the fixture, run this in its `src` directory with
fresh paths and an empty export directory.

```sh
"$ZIG_AIR" build-obj root.zig -OReleaseFast -fllvm -fno-incremental -fstrip \
  --semantic-export=/tmp/callback-air --cache-dir /tmp/callback-local \
  --global-cache-dir /tmp/callback-global -femit-bin=/tmp/callback.o
```

`functionStores` records addresses written. `resolvedDispatch` needs one
exact field on the same receiver, matching types and a straight path
without intervening effects that could change the slot. A conditional
write, an overwritten slot or an unknown incoming table leaves the target
open. Calls in checked prefixes need the same evidence.

For `returnedTables`, Zag follows a successful pointer through its spill,
projections, writes and optional return. The kernel checks which function
remains in each reported field after the ordered writes. The error exit
returns null. `tableAliases` records direct forwarding. These facts depend
on defined writes to a live object and grant no permission to call an
installed function. See the [EVMC example](host-abi.md#methods-on-a-returned-vm).

## Check an enclosing object at the call site

```sh
./zag check-access tests/parent-example --air tests/parent-example/air \
  --record /tmp/parents.json
./zag check-access tests/parent-hop --air tests/parent-hop/air \
  --record /tmp/parent-hop.json
./zag check-access tests/parent-cut --air tests/parent-cut/air \
  --record /tmp/parent-cut.json
```

The [example](../tests/parent-example/src/root.zig) embeds a counter in a
16-byte object at offset 8. The `read` function receives a pointer to the
counter, uses `@fieldParentPtr`, then reads a different field of the
object. A caller with only a valid counter cannot justify this read.

| Function | What the caller must establish |
| --- | --- |
| `read` | This counter belongs to the specified live, readable object. |
| `exact` | Reading the object is allowed. The argument is its counter field. |
| `nested` | The wrapper is readable. Its object supplies the same field. |
| `forward` | The exact caller's read requirement transfers again. |
| `update` | The whole object permits an exclusive preserving update. |
| `local` | The inverse consumes the exact field just projected. |
| `unbound` | Open. No evidence ties the supplied counter to that field. |

`parentRequirements` strengthens a formal's permission to cover the entire
enclosing object, including separation from mutable arguments. Host
permissions on the field never supply it. `parentCalls` records both
proved and open callers. `localParents` checks direct inverse pairs.
`openParents` lists other inverse operations. A `parentFactories` link
pairs an installed method with the constructor's returned field. It
requires the same live object at invocation and leaves dispatch open.

The compiler supplies types, ordinal, offset, sizes and alignments. The
[structural checker](../compiler/access_parent.py) binds the operand
chain and checks that the parent alignment and field offset justify all
intermediate alignments. A cast alone cannot supply that proof. The
[Zag theorem](../lib/CallClosure.zag) compares both descriptors, proves
the field fits inside the same address limit, recovers the base address
by subtraction and transports an arbitrary permission on the original
allocation token and base. An entry theorem describes a requirement.
Only a matching caller or local pair supplies an independent projection.
The allocation, its lifetime and the predicate itself are premises.

The [second example](../tests/parent-hop/src/root.zig) checks offset
zero, a pointer returned by a helper, a call through an installed method
and two calls in open functions. In `branch` only the path reaching the
read is covered. The call to external `finish` remains open. The
[third example](../tests/parent-cut/src/root.zig) checks a local
recovery after such a branch. Passing the field and its sibling through
two parameters cannot establish separation for a parent-wide update.
Passing a separate input leaves an explicit separation requirement.

When a function unwraps an optional field via `orelse return`, a guarded
requirement records the test, the sole continuing payload and the null
exit. The null exit can include calls that remain open. The tag and join
proofs apply only to the path reaching the inverse. See the
[VM example](host-abi.md#methods-on-a-returned-vm).

Regenerate each fixture from its `src` directory using the same isolated
compiler command as the callback example, with fresh output paths.

## Trace a guarded pointer

```sh
./zag check-access tests/guard-example --air tests/guard-example/air \
  --record /tmp/guard.json
```

The [fixture](../tests/guard-example/src/root.zig) has two callers that
test a flag and follow a link on the same receiver. One calls `owner`
directly. The other goes through `maybe`, which can return early.
The structural checker replays the prefix through the call, confirms
that it only reads through the formal and that the exact same SSA
argument reaches `owner`. It binds the slot, the true branch, the two
field projections and the exact target. A test on a different receiver,
an intervening call or a missing guard leaves the site open.

The proof obligation on each receiver is precise. If its flag is true,
its link must point to the designated field of a live readable parent.
A live initialized slot, the receiver, the parent permission, the
allocation identity and the borrow generation must remain valid through
the selected accesses. Other argument values must be defined. The
[Zag proof](../lib/CallClosure.zag) derives the parent address and
transports the permission for that token. It proves bounds on every
subrange of the recovered object. Additional goals prove separation of
the guard and link, and of the embedded object and the sibling field
read after the call. Identical layouts share a universal proof.
[Replay](../compiler/access_route.py) reconstructs the complete list
of matching calls and the complementary list from the AIR.

| Receipt field | What it records |
| --- | --- |
| `inverseReturns` | A complete inverse returning the enclosing pointer, conditional on entry permission |
| `forwardedParents` | A formal that still requires the enclosing object at entry |
| `guardedParents` | A conditional implication for each true arm, including the exact spill and read when matched |
| `otherParentRoutes` | Remaining calls to these targets with no such implication |

These tables leave the ordinary caller verdicts intact. A guard does
not prove its own invariant. In particular, the constructor, every
relevant update, and the lifetime of the parent still need proofs.
The result confers no write permission. Run the fixture capture command
above with `-fstrip` from `tests/guard-example/src` to reproduce the AIR.

### Check the original Guillotine instructions

```sh
./zag check-access "$GUILLOTINE" --air tests/evmc-guard/air
```

This is a three-body extract of the pinned EVMC compilation below.
`get_u256_evm` calls `Reservation.commit` at instruction 143. Inside
`commit`, the first argument is forwarded to `Reservation.of` at
instruction 15. A second path calls `of` directly at instruction 194
and loads `dirty` at instruction 200. The eight-byte read ends at byte
40 of the 40-byte reservation. The proof requires the `reserved` flag
to imply the correct origin of `buffer_ptr`. The fixture has no host
grants. Only `of` has a conditional whole-body result. To regenerate
this extract, select records 134767, 38302 and 38372 by the suffix of
`name` from the V12 EVMC stream and save each original JSON line with
the SHA-256 of its UTF-8 name as the filename, followed by `.json`.

## Follow the origin of an enclosing pointer

```sh
./zag check-access tests/issuer-example --air tests/issuer-example/air
./zag check-access "$GUILLOTINE" --air tests/evmc-pool/air --record /tmp/pool.json
```

The [small example](../tests/issuer-example/src/root.zig) returns a
nested pointer, carries it across an error wrapper and publishes a fresh
projection of a copied parent. These are three separate summaries. The
compiler can also recover the function in the named constant `ops`.
Rebuild the example from its `src` directory with the V13 compiler and
the same flags as the guard example, writing to a fresh AIR directory.

| Receipt | What the checker binds | What still needs a proof |
| --- | --- | --- |
| `projectionResults` | The exact success return, two field layouts, all explicit error exits and the final pointer spill | Initialized live owner and permission for that precise embedded parent |
| `selection` within a result | Indexed load, the same selected owner through its spill, count advance, flag and length reset | Stable pool with a free slot, disjoint objects and header, valid storage for the slice and frame |
| `projectionWrappers` | Direct calls returning the same success payload, mapping errors to OutOfMemory | Valid typed context including alignment, provenance and lifetime, and the underlying callee contract |
| `projectionOthers` | Remaining known direct sites into the recognized producers | All their obligations |
| `receiverUpdates` | A straight-line suffix storing the whole parent and projecting from the destination, then writing separate flags | Defined source, disjoint writable live objects and stable spills, all earlier code and lifetime after publication |
| `methodArguments` | Constant operand, backing object, field, method address, type and available target record | Connection to a later dispatch, continued validity of its context and the target contract |

[CallClosure.zag](../lib/CallClosure.zag) proves the nested bounds,
recovery with the original parent token, success or error transfer,
and the index partition after one advance under `used < size ≤ 2^64−1`.
The final link and flag proofs track which operand was stored in each
field. An SSA identifier does not grant lifetime or provenance. The AIR
checker separately validates the matched instructions. It never treats
a comparison after the increment as evidence of spare capacity.

In the EVMC extract, at call 141 in body 6547 the third operand is a
named table. Its fields reference 514645 and 514647. The former forwards
the result of 454067 at call 7. That producer returns the selected
reservation's list or exits with an error at 24, 33 or 45. Body 38305
copies a reservation at 166, stores the destination's list pointer at
172, clears the inline flag at 175 and sets the reserved flag at 178.
The receiver invariant is needed at later reads. The separate pooled
path, prior branch conditions, grants and stability are still open.

For named tables the exporter saves the interned pointer and operand
position when AIR is live, then resolves the constant after semantic
analysis. Only immutable, unadjusted table and function pointers with
matching types qualify. A record missing its completed footer cannot
be packaged. Members are compiler observations, with no kernel claim
of dispatch. An absent observation or unmatched producer implies
nothing. The examples do not mint any entry permissions.

To regenerate the fourteen-body extract from the V13 EVMC stream, use
the filename rule above with 135, 6547, 8860, 38302, 38305, 38372,
134767, 238115, 238122, 238140, 238365, 454067, 514645 and 514647.
Five of these are library bodies outside Guillotine's source tree.

## Check a constant struct at a call

```sh
./zag check-access tests/argument-example --air tests/argument-example/air
./zag check-access "$GUILLOTINE" --air tests/shared-arguments/air --record /tmp/arguments.json
```

A slice inside a record can be copied without reading its elements.
The [fixture](../tests/argument-example/src/root.zig) passes a record to
`bound`, which only reads a scalar limit. `both` passes two different
constants at one call. Every constant in this example has the same
opaque AIR operand code. Evidence belongs to one caller, instruction
and argument position.

The example contains eight struct arguments. The compiler emits six
witnesses. Five participate in checked calls. `useLabel` would need a
separate proof for the slice access, so its caller stays open. Two more
arguments have missing values and receive no witness at all.
Rebuild the fixture with V14, using the guard example's flags and fresh
caches.

| Receipt item | What it means |
| --- | --- |
| `structArguments` | Emitted constant witnesses. The status distinguishes full-body, prefix and open calls. |
| `missingStructArguments` | Opaque operands without such evidence at direct calls with a resolved struct formal, given as caller, call, target and argument index. |
| `Struct…At…Arg…` | A kernel claim about the exact struct type and the ordered list of field ordinals, types and component counts. |

Zig supplies the constant identity, declaration and field values. Ordinary
fields have to pass its recursive defined-value check. A slice must be
a supported const view with a present pointer and a concrete `usize`
length, even for an empty view. Zag checks that declarations, constants
and lengths agree wherever their interned identities recur. The
[Zag proof](../lib/CallClosure.zag) decodes one present identity per
ordinary field and three per slice, including the pointer and length
identities. It compares the result with the declaration in order. The
compiler's classification of those identities and the operand binding
are trusted. No padding, backing allocation, lifetime, pointer origin
or element access follows from this check.

The shared example contains `ChainSpec.validateTxGasLimit#245746`
and all 23 direct callers from the pinned shared build. Keep those 24
original lines from V14 when regenerating the fixture. Name each file
with the SHA-256 of the UTF-8 function name including its ID and append
`.json`. Of 177 emitted witnesses in these records, 23 establish
conditional calls to the validator. Each checks 32 fields including
six slice descriptors. The 23 callers still have open bodies. For
instance, Monad's `validateTx#255967` passes the check at instruction 10
and has an open argument at instruction 60 in this extract. The extract
replays 27 claims. Targets absent from the extract remain open.

## Trace a typed object through anyopaque

```sh
./zag check-access tests/context-example --air tests/context-example/air
./zag check-access "$GUILLOTINE" --air tests/shared-context/air --record /tmp/contexts.json
```

In the [example](../tests/context-example/src/root.zig), `inspect` and
`update` recover a pointer from an opaque argument. Reading requires a
live initialized object of that exact type. Updating it also requires
exclusive access. A typed caller can supply this premise by passing its
parameter through an immediate cast. Identical layout alone is insufficient.
`read` and `write` pass. The call in `pass` passes before a later open
indirect call. The argument of `erased` carries no typed evidence and
the call stays open. Rebuild the example from its `src` directory with the
V13 compiler and the same flags as the guard example.

Guillotine also uses tiny accessors that take an opaque parameter,
cast it and return it. The shared fixture contains five accessors and
their 25 project callers in Arc, Tempo, Monad and the database reader.
Each caller passes its original parameter to an accessor before any
other effect apart from spilling unrelated parameters. The checker moves
the exact object requirement back to that caller. All 25 calls have
conditional prefix checks. Each of the 25 callers still has an open body.
For example, Arc's `sload#434931` calls `of#434950` at instruction 3.
Its call through a loaded function at instruction 15 remains open.
The 30 source-bound records replay 53 claims including the three graph
rules. To extract this fixture from the shared V13 capture, keep these
five accessors and all their direct callers. Retain the original lines
and the filename convention used for the pool fixture.

| Accessor ID | Caller count |
| --- | --- |
| 434950 | 5 |
| 490798 | 5 |
| 1302214 | 4 |
| 1839611 | 6 |
| 2190243 | 5 |

`contextRequirements` records the opaque and recovered pointer types,
formal position and cast or accessor call. A `via` entry is an additional
precondition for that caller. Even a matching host read or update grant
cannot supply it. `contextCalls` lists resolved incoming sites including
those left open. For checked sites, the structural replay checks exact
arguments, control order, the returned origin when applicable and the
separate mode transfer. Only the exact cast-and-return helper can export
the recovered pointer as a postcondition.

[CallClosure.zag](../lib/CallClosure.zag) checks type identity including
constness and transports a permission indexed by address and borrow
token. This models a cast as preserving both. Linking that model to the
captured Zig operation is trusted. Initialization, alignment, lifetime
and separation remain obligations on the calling path. These checks
give no dispatch or lifetime guarantee for a pointer stored in a table.

## Check both paths to an indexed read

Look up `capacityPaths["454067"]` in the pool receipt. The selector
loads `used` and the list length, compares them at 15 and rejoins at 58.
A valid entry requires `used ≤ length ≤ capacity`. If the two counts
differ, that alone proves there is an element to select. Otherwise,
the checker follows these resolved calls.

| Caller | Call | Callee | What must hold |
| --- | --- | --- | --- |
| 454067 | 21 | 238115 | Reserve one additional cell, preserving existing items |
| 238115 | 11 | 8860 | Reject overflow before a resize can see a truncated length |
| 454067 | 54 | 238122 | Append the newly initialized slot |
| 238122 | 6 | 238140 | Return the cell at the old length, initially uninitialized |
| 238140 | 14 | 135 | Spare capacity implies the assertion follows its returning branch |

The caller of 238140 initializes exactly that cell at instruction 7.
`Growth454067Read` proves the index bound and validity of every element
in the resulting prefix under an arbitrary state-independent predicate.
Existing elements must remain valid through reservation, creation,
initialization and append. The proof accepts
a completely new mapping for the relocated buffer. The proof requires
the old prefix to agree, successful checked addition, enough capacity
for the actual low word sent to the resizer and a valid new element.
A comparison or assertion after a memory access supplies no earlier
permission. The proof does not require a resize on the reuse arm.

On failure at 24, 33 or 45 the code bypasses selection. Only the last
exit goes through cleanup at 43. The cleanup theorem accounts for the
slot operand on every combination of helper outcomes. It relies on
the callees fulfilling their contracts. A failed creation can follow
a successful relocation, so an unchanged buffer address is never
required on failure.

The four remaining sites are listed in `requires`. The resize at
238115 instruction 16 must establish capacity and preserve the logical
contents. Calls 30, 36 and 43 of 454067 still need proofs of fresh
storage, valid initialization and destruction. The two zero stores and
parent assignment alone do not prove every owner field initialized.
All byte extents, exclusive access, disjointness, lifetimes and frame
conditions remain obligations. The kernel checks the arithmetic and
logical transfers. The structural checker matches the AIR. A missing
helper summary or hidden effect leaves the path out of this table
and the original caller open.

## Look up every known caller

Each pinned library receipt includes a `projectInventory` built from Git
and the entire capture. After running the library checks below, list
incoming calls by target ID, caller ID, instruction and status.

```sh
python3 - .zag/evmc-access.json evmc_create_guillotine <<'PY'
import json, sys
d = json.load(open(sys.argv[1]))
for target, groups in d["projectInventory"]["incoming"]["targets"].items():
    if sys.argv[2] in d["records"][target]["name"]:
        for status, sites in groups.items():
            for caller, pc in sites:
                print(target, caller, pc, status, d["records"][str(caller)]["name"])
PY
```

* `body` means the modeled accesses were checked under the caller's
  requirements. `prefix` covers the path to that site in an open caller.
  `open` includes every other known call into source-bound code.
* A body with zero known incoming calls may still be called indirectly.
  Unknown targets stay separate. No internal caller inherits host grants.
* `possibleClosure` starts at exports and every captured stored function
  with a body. V13 also includes resolved immutable table members with a
  body, listed separately as `methodTargets`. This wider graph can include unused functions and miss
  indirect targets. It creates no new host grants.
* `files` lists every tracked Zig file. One matching body counts that file
  once. Other declarations and configurations still require coverage.
  Replay reconstructs the inventory, callers and method table.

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

The direct call total partitions into `admittedDirectSites`,
`prefixDirectSites` and `openDirectSites`. `unresolvedSites` is additional.
An open body can have a `prefix` with its own requirements and transferred
permissions. Only calls reached before a loop, an unsupported effect or
a call without a proof are eligible. From V8 onward a projection may exclude
arms that cannot reach any selected call. `projectedSites` counts the
additional calls already included in `prefixDirectSites`. Each selected
call needs an admitted callee or an exact scalar specialization. The counters
`admittedScalarSites` and `prefixScalarSites` are subsets of the first
two direct counts. `scalarSites` also includes isolated proofs in open
suffixes. Nested steps in a specialized path add no coverage to the
underlying raw sites. The checker never uses a prefix to justify a call
*into* that open function. A prefix supplies no proof of the suffix or
the return. `prefixTransfers` counts prefix calls with nonempty permissions.

## What is checked

The projection captures structured AIR after semantic analysis, before
legalization. It preserves build-local type and function indices, ordinary
pointer flags, selected operands, exact nonnegative integer literals,
static array limits and nested control flow. Unvisited call tags remain
opaque. An unknown effect blocks the enclosing body. A typed access needs
a live ordinary object with adequate extent and alignment. Optional pointer
payloads need a non-null branch. Array element pointers need a constant
index or a proven unsigned upper bound below the static length. A slice access needs a dominating strict
bound on the same slice and index. The analysis follows private spills
and checks initialization by subobject. A branch-local initialization
cannot justify a later read on a different path. Before loops, an explicit
branch join retains only guard and initialization facts present on all
continuing paths. Early return arms do not continue. A block cannot supply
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

For an ordinary many-item pointer followed by a `usize`, the checker can
infer a requirement for that many readable or writable elements. The
signature merely suggests a candidate count. Accesses require a matching
bound or a checked full-span slice construction. Pointer addition is
limited to the zero displacement in these rules. At a foreign entry the
policy must name that very count and grant the requested permission. At
an internal call the binding must forward the original pointer and the
same count. The receipt's `extents` maps pointer positions to count
positions. Each `countSubstitutions` row contains the call instruction,
callee pointer formal and caller count formal. Every `CountXAtYArgZ`
kernel goal requires the enclosing span limit to imply the forwarded
span limit for all assignments to caller words, element widths and bases.
The structural checker establishes those word identities. An unrelated
count, a nonzero displacement or a missing extent remains open.

Pointer requirements propagate from callee formals to actual arguments
and their caller roots until stable. Distinct roots must be separated
where either writes. Two arguments derived from a single root can share
only read access. An initialized private slot can supply a read during
an ordinary call. A fresh declaration may receive a whole-object output
under the stricter rule above. A forced tail call may discard its frame and stays open.
Return summaries start empty. A body can establish an initialized
aggregate, a defined scalar or tagged value, or a specific formal and static subobject path
only when every observed return agrees. A caller substitutes the actual argument's origin at that call.
For example, returning `&p.val` to a caller that passed `&s.child` gives
the origin `s.child.val`. The caller still needs permission to read it.
Private addresses, unknown values and differing paths cannot seed a summary.
The checker reprocesses dependent bodies until no result facts are added.
No cyclic return assumption can bootstrap itself. Inspect `result` and
`instantiations` in the receipt. The latter lists available facts at calls,
even when a subsequent instruction ignores the result.

Rejection propagates back through callers. A separate traversal checks the
inferred invariant, including cycles, before replay.

[CallClosure.zag](../lib/CallClosure.zag) proves closure and preservation
along every finite prefix of ordinary calls by induction. A separately
proved scalar invocation is a local operation in this argument. The raw
inventory and export reachability still follow its target. `InitializedReads` also proves
that a borrowed region initialized at entry remains initialized at each
modeled load. The trace assumptions classify every potentially destructive
write, separate such writes from required reads and require every other
step to preserve initialization. Applying these facts to AIR and proving
initialization of fresh stack slots belong to the structural checker.
For each admitted call with
nonempty requirements it also builds a specific entailment. The theorem
quantifies over an arbitrary permission relation, projects the requested
capabilities, and demands distinct root keys for conflicting arguments.
The same logic checks available cell and counted permissions on admitted
foreign starts. `TransferXAtYToZ` identifies the caller, instruction and
callee. `PrefixXAtYToZ` identifies a call in the checked part of an open
caller. `ForeignX` identifies an export.

Each `ElementXAtY` proof quantifies over a base address, element width and
address limit. If the entire span fits, then the one-past end of the
element also fits. The kernel proves the numerical inequality for fixed
indices and lengths. For a bounded variable the kernel quantifies over all
indices up to the extracted ceiling. For slices the theorem uses `index < length`, supplied
by the structural guard check. These are natural-number bounds. They
depend on a correct mapping to the enclosing object and target layout.

The backend checks the generated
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
Beyond the listed summaries, it gives no general guarantee about contents on return, pointer escape,
allocator or OOM behavior, threads, indirect targets, foreign code, machine
instructions, other build options or code omitted by Zig's lazy analysis.
These matters remain open even if a graph has no rejected bodies.
