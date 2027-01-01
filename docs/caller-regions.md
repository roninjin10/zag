# Proving requirements at the caller

The [Guillotine guide](regions.md) pins the source checkout. Set `G` to that
checkout. Start with the caller in upstream Zig and inspect the obligations
that must hold before a callee can use its arguments.

```sh
./zag check-regions "$G" --plan --explain src/core/verified_evm.zig:344
./zag check-regions "$G" --plan --explain src/instructions/handlers_jump.zig:148
./zag check-regions "$G" --plan --explain src/preprocessor/dispatch.zig:1376
```

These commands only construct a plan. To check the entire batch, create a
fresh receipt and an offline report.

```sh
out="$(mktemp -d)"
./zag check-regions "$G" --callers --html "$out/regions.html" --record "$out/regions.json"
./zag check-regions "$G" --against "$out/regions.json"
```

Search the report for `verified_evm.zig:344` and open **Caller requirements**.
Expand an entry goal to see the exact arithmetic. A return goal belongs to
the callee body. The two directions matter when a call changes how many
bytes the next operation may read.

## The flat interpreter

[The upstream test](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/core/verified_evm.zig#L325-L349)
is one concrete caller. It declares a 1,024-word stack and a 1,024-byte
memory array with undefined contents. The local reader takes the actual
initializer list, array sizes, address arguments and statement order from
the test. Neither array starts with any readable elements. The initial
stack height and memory length must both be zero. The call to
`markJumpDests` establishes the initialized extent of the bitmap. The two
views of `empty` must both have length zero. The final `loadBeWord` uses the
memory prefix established on return from `evmRun`. No expected value from
a test assertion is an input to a proof.

The [frame reader](../compiler/frame_regions.py) instantiates each
pointer-bearing function's own entry predicates at its internal call sites.
It substitutes the current registers, actual formal arguments, physical
lengths and initialized prefixes. This happens before the state transition.
When a step cannot access memory, the transition preserves the caller's
memory length and initialization knowledge.

A separate count over the function tokens must match the caller, line and
target of all 61 direct pointer-bearing calls in the selected core. The
three calls in the upstream interpreter test have their own profile,
`local_frame`. In [the memory tests](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/core/verified_evm_mem.zig#L290-L437),
`local_arrays` covers 15 calls and `local_steps` covers 12. A second
token count across all four files includes tests and requires evidence
at all 91 direct sites. This count concerns the 18 named pointer-taking
procedures in the flat interpreter.

### Why the 16-word test stack is sufficient

The interpreter roots still require a 1,024-word stack. The direct
step callers have smaller requirements, checked against the same
function bodies. For input height `sp` in 0…1,024, `stepMemory` and
`stepMcopy` can access the existing prefix. `stepDataOps` may push a
word, giving an upper bound of `min(sp + 1, 1024)` words. At full height
the push path exits before writing. The callee's indexed reads and writes
use this bound. Every modeled return must also respect it.

These three routines receive an opcode or implement a fixed operation.
They do not fetch the next opcode. Their entry rule is
`pc ≤ code_len + 32`, leaving one increment within the root invariant
`pc ≤ code_len + 33`. The other opcode steps use `pc < code_len`.
Every exit proves that the counter advances by at most one. The
[caller reader](../compiler/step_entry.py) joins all return statuses
using these bounds. The array initializers establish that every physical
cell is readable. A test's expected status, gas or output value adds no
assumptions. Inspect one data call with the following command.

```sh
./zag check-regions "$G" --plan --explain src/core/verified_evm_mem.zig:410
```

For each modeled exit the driver checks the kind and multiplicity of the
return obligations before deduplication. It rejects a missing exit record.
The source reader still determines which paths exist. The kernel checks
the resulting statements. A branch excluded by its path condition can
have a vacuous arithmetic proof.

## Production dispatch

| Link | Checked property | Remaining premise |
| --- | --- | --- |
| [Accumulator](accum-regions.md) | Updates describe each prefix's operand demand and peak. The Zag induction covers any number of modeled steps. | The signed accumulator stays in its checked code-length envelope. |
| [Schedule](schedule-regions.md) | Construction, first-block metadata, skipped guard conditions and selected jump-resolution paths | Valid append and lookup behavior, quick and fused instruction ranges |
| [Entry guards](entry-regions.md) | The accepted height has the required operands and headroom. Selected failures cannot reach dispatch. | Live frame, initialized backing, matching metadata and hooks |
| [Opcode bindings](operand-regions.md) | Table and factory assignments supply matching arities for 71 default opcode bindings. | The corresponding handler is executed without overrides or fusion. |
| [Stack](stack-regions.md) | Checked wrappers establish specific unsafe primitive requirements. | Correct allocation, sentinel and initialization |
| [Tier 0](tier0-regions.md) | Three entry guards, stack placement, padded code and fast and slow MCOPY continuations | The copied code stays live. A true sentinel flag is accurate. The schedule and indirect calls preserve frame invariants. |
| [Memory](word-regions.md) | Calls that create views, grow buffers, consume slices and use checked offsets | Live backing, disjointness where needed, allocator effects and lifetime |
| [Register stack](view-regions.md) | Spills, flushes, indexed arguments, and the push from DUP | Correct ABI and callback effects |
| [Foreign interface](foreign-regions.md) | Four calls to `inputSlice`, null handling, length transfer, and an optional output | The host supplies valid live storage and respects ownership. |

A separate token count checks all direct `_unsafe` applications in the
ordinary memory, synthetic memory and stack handlers. It also checks direct
`copySmall` and `copyEnds` calls in the memory handlers and Tier 0, including
the overlap test. A repeated call on one line needs repeated evidence.
This count does not resolve aliases or function pointers.

These proofs do not yet establish that every dynamically executed handler
matches the logical instruction stream. In particular, proving the stack
effect of a schedule does not prove that every indirect call uses it.

## Borrowed code

The [EVMC guide](evmc-regions.md) traces the production cached slice into
the database and the VM. The [database test](code-store-regions.md) uses
a stack array instead. Both callers have to account for every byte in
the 33-byte zero suffix. Inspect the two cache return paths with
`./zag check-regions "$G" --plan --explain src/evmc_c_api.zig:411`.
Run `zag guide evmc-regions` to read the walkthrough offline.

## Reading the evidence

A receipt has one `profiles[profile].caller_contracts` entry per selected
implication. Each includes a source, line, caller, callee, requirement,
and the arithmetic goal IDs grouped by check. A single call can need
several implications. The number of entries is not a count of all calls.
The flat frame also exposes `exit_counts`, `return_paths`, and the relevant
`return_evidence` on calls. IDs are local to a receipt.

`scope.open_premises` lists conditions that remain at each profile boundary.
The numbers include shared premises. A local caller can satisfy a condition
without establishing it for every client of the same public function.
`scope.blockers` drives the whole-project gate. The source inventory records
other Zig paths under `src` and the Git index counts paths outside that
inventory, including sparse paths, tests and tooling. A missing Git index
is reported as unknown. The inventory supplies no call graph or proof.

To see why a project-wide guarantee needs a host model, consider
[`guillotine_execution_options_default`](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/evm_c_api.zig#L923-L926).
The Zig body decides whether an optional pointer is present. Only the
calling program can establish that a present pointer designates a live,
aligned, writable object for the duration of that call. The foreign
interface, allocator and native execution assumptions remain explicit.
`--require-complete` therefore rejects this checkout.

## Check the call location independently

Before kernel replay, Zag asks the pinned Zig parser for calls and
declarations in the frozen inputs. For every caller implication the
[syntax checker](../compiler/region_calls.py) requires one call expression
with the expected target spelling on the attributed line. It selects the
innermost enclosing function or test and checks its name and declaration
line. Two calls with the same target on the same line are ambiguous.
A mention in a string or an argument does not qualify as a call.

Zag recognizes ordinary calls, inferred members such as `.init` and the
function argument of `@call`. It also recognizes the particular
`outlined(&handler)` argument used by the Tier 0 tail call. Resolving
the actual function address still depends on the program, ABI and target.

The pinned proof batch has 329 implications at 320 distinct calls.
Expand a caller in the replayed HTML for its syntax and half-open call
range in original file bytes. A plan has no parser confirmation. For
machine processing, the receipt stores `call_syntax`. Each entry has
zero-based `implications` indexes into the concatenation of each profile's
`caller_contracts` in `call_profile_order`. The explicit order survives
sorting JSON object keys. Source lines begin at one.

## Inventory all tracked Zig files

With the [documented checkout](regions.md#run-it) and a replayed receipt,
run the following from the Zag source tree. The new output directory must
have an existing parent. The inventory needs Python and the pinned Zig.

```sh
./zag check-regions "$G" --against "$out/regions.json"
python3 tools/guillotine_calls.py "$G" "$out/regions.json" "$out/inventory"
```

The [inventory tool](../tools/guillotine_calls.py) reads the Git index,
checks the selected source hashes, parses private copies of all tracked
Zig files and requires every selected call span to agree with the receipt.
It writes two CSV files. The tool performs no kernel replay of its own.

* `files.csv` reports each file's digest, number of function bodies, tests,
  call expressions, selected calls and implications. The `builtin_calls`
  column counts explicit `@call` expressions.
* `calls.csv` records ordinary call expressions and explicit `@call`
  expressions, with byte ranges, syntax, target spelling where available
  and any matching caller evidence. Other builtins are excluded.
  A row with zero implications has no dedicated call contract in this
  batch. It can still be covered by checks inside a function body.

This count includes tests, tooling, examples, dependencies and comptime
calls. Different generic instantiations can execute the same expression.
Many expressions require no memory contract at all. The inventory gives
neither a resolved call graph nor a memory safety percentage.
