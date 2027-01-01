# Native Guillotine proofs and coverage

The [AIR verifier](air.md) can check selected bodies from the library
builds or inventory the entire captured compilation. Both modes consume a
private archive of the specified upstream Git revision. They share the same
module adapter and use different compiler output formats.

## Check selected production bodies

Use a source checkout of Zag on Apple Silicon with the [build tools](install.md)
and an upstream Guillotine Git checkout. Run these commands from Zag.

```sh
mkdir -p .zag
ZAG_AIR_CALLERS=1 ZAG_AIR_FOCUS=pushValueSlow,readWordFromSlice,bitmapLen,fusablePushSize \
  tools/build-air .zag/production-compiler
for target in evmc shared; do
  python3 tools/guillotine_air.py "$GUILLOTINE" ".zag/proof-$target" \
    --target "$target" --zig-air .zag/production-compiler/install/bin/zig \
    --policy examples/guillotine/Native.zag --capture
done
```

[Native.zag](../examples/guillotine/Native.zag) names source files, symbols
and entry contracts. Each matching resolved function gets a separate
closed-graph check. A missing symbol, absent direct callee or unproved
implication fails the check. Native runs enable arithmetic checking.
The report records the selected bodies, source digests, target configurations,
assumptions, instantiated goals, use sites and kernel result. The compiler
must explicitly include each selected symbol and all needed callees. Build-local
function IDs distinguish separate instantiations even if Zig abbreviates
their names to the same text. In this revision 40 shared-library bodies of
`readWordFromSlice` have only 37 distinct display names.

* `readWordFromSlice` accepts any 256-bit offset. The copy fits both the
  initialized input slice and the zero-filled 32-byte local array.
* `pushValueSlow` handles a guarded loop and a bulk copy. The caller supplies
  an initialized slice. Widths above 32 require start + width ≤ 2⁶⁴, so every
  computed index fits in a 64-bit word.
* `bitmapLen` returns one plus the bytecode length divided by eight, rounded
  down, for every unsigned 64-bit input.

The local byte array must be fully initialized before creating a buffer view.
The checker loses byte contents after writes. These proofs establish bounds
and initialization under entry contracts. They leave the surrounding callers,
allocation lifetimes, ABI inputs and foreign code open. They do not certify
the linked library. The [EVMC regression fixture](../examples/guillotine/evmc-air.json.gz)
uses the upstream [license](../examples/guillotine/LICENSE). Replay it with
`python3 tests/air_native.py "$GUILLOTINE"` and the pinned stock toolchain.

## Check numerical requirements at incoming calls

Run this from the repository with the pinned stock Zig and Lean to reproduce
the [saved caller records](../examples/guillotine/evmc-callers.json.gz).
A replay compares the referenced source files with the local checkout.
It does not recapture the application or check unrelated files.

```sh
python3 tools/guillotine_air.py "$GUILLOTINE" .zag/replay-evmc \
  --target evmc --policy examples/guillotine/Native.zag \
  --prove-arguments --replay examples/guillotine
```

For a fresh verification use the compiler built above. With
`ZAG_AIR_CALLERS=1` it also emits a separate representation of the callers.
This includes scalar operands and branch bodies. Unknown integer producers
are arbitrary values of their declared type. The checker can use unsigned
conversions, comparisons, switch ranges and preceding, defined additions
on the same path. It trusts the exporter to preserve SSA dominance and the
lexical branch structure. It never treats the caller records as verified bodies.
Both fixtures use version 2 records with build-local IDs to distinguish name collisions.

```sh
python3 tools/guillotine_air.py "$GUILLOTINE" .zag/incoming-evmc \
  --target evmc --zig-air .zag/production-compiler/install/bin/zig \
  --policy examples/guillotine/Native.zag --prove-arguments --capture
```

The EVMC replay checks 76 selected bodies and tracks 357 direct incoming
sites from 166 functions. The kernel accepts 80 distinct goals.

| Target symbol | Incoming sites | Sites with proved numerical requirements | Open slice inputs |
| --- | ---: | ---: | ---: |
| `pushValueSlow` | 150 | 150 | 150 |
| `readWordFromSlice` | 30 | 0 | 30 |
| `bitmapLen` | 92 | 0 | 0 |
| `fusablePushSize` | 85 | 0 | 0 |

The last three symbols have no extra scalar precondition. For example, a
dispatcher arm restricts an opcode to 96 through 127. Subtracting 95
produces a width between 1 and 32. Another call path already computed
the same end index with an ordinary unsigned addition. The latter argument
depends on the assumption that the preceding expression was defined.

See `incoming.sites` in `evmc-proof.json` for the instruction index, selected
callee, scalar goal IDs and `unprovedRegions` at each site. These results
assume the caller reached that site with well-typed values and defined scalar
evaluation. Liveness, capacity, initialization, separation and the enclosing
functions’ memory operations remain open. Unsupported or indirect calls may
not be present in the caller records. The overall report retains
`complete: false`.

## Follow a return and a wrapper

The [shared policy](../examples/guillotine/Shared.zag) adds a forwarding
contract to the four functions in the EVMC policy.

* Zag checks each resolved body of `fusablePushSize`. A present result
  is at most 32. To use that fact in a caller, Zag follows the payload
  back to the exact call instruction. It can follow a flat block with
  one value-producing exit and one return. The producer must have no
  entry conditions or memory inputs. Projected callers still assume
  the payload extraction is defined.
* `pushValuePadded` forwards its third argument. Its `forward` policy
  requires a width at most 32. Zag checks this at every captured direct
  incoming site for the particular specialization. It then uses that
  premise at the outgoing call to `pushValueSlow`. Each wrapper must
  have both incoming and outgoing sites. A chain can span multiple
  wrappers. Zag checks the dependency graph and records an entry-first
  `forwardingOrder`. A cycle fails because it would require an inductive
  proof. The first argument, marked `opaque`, and the rest of the wrapper
  body remain open.

```sh
ZAG_AIR_CALLERS=1 ZAG_AIR_VIA=pushValuePadded \
  ZAG_AIR_FOCUS=pushValueSlow,readWordFromSlice,bitmapLen,fusablePushSize \
  tools/build-air .zag/shared-compiler
python3 tools/guillotine_air.py "$GUILLOTINE" .zag/incoming-shared \
  --target shared --zig-air .zag/shared-compiler/install/bin/zig \
  --policy examples/guillotine/Shared.zag --prove-arguments --capture
```

To replay the same checks with stock Zig and Lean, use the shared fixture.

```sh
python3 tools/guillotine_air.py "$GUILLOTINE" .zag/replay-shared \
  --target shared --policy examples/guillotine/Shared.zag \
  --prove-arguments --replay examples/guillotine
```

On the pinned shared-library build Zag checked 58 selected function
bodies under their contracts. The capture includes 755 direct
incoming sites from 200 callers. All 389 width alternatives at
`pushValueSlow` and four incoming requirements at `pushValuePadded`
passed. For example, `fusionDataIn` passes the width from a successful
`fusablePushSize` call. Two other sites use the wrapper contract. The kernel checks
93 distinct goals. There are still 429 open slice inputs and four opaque
wrapper arguments.

The `incoming.forwarding` entries link indices into `incoming.sites`.
Each site's `resultSources` lists producer instructions in its caller.
The kernel checks individual implications. The exporter and verifier
connect them using the source digest, configuration and compiled function ID.

### Track the storage still required

For read-only byte slices, `regionTransfers` distinguishes an unchanged
input from a view derived from its pointer, offset and length. The checker
records the source parameter and the exact arithmetic premises a caller
must establish. It proves the end address fits and every byte in the
callee slice lies in the caller's range and initialized prefix, conditional
on those premises. For a view `code[0..limit]`, the caller still owes
`limit <= code.len`. A separate load of another slice gives no such identity.

A descriptor stored in a local stack slot can retain its identity through
a single store and a load from that same slot. A second store, a call,
a loop or a join on the path to the load stops that inference.

The `regionAlternatives` list identifies calls whose input comes from
either a returned slice or an anonymous empty array. The checker requires
a constant object at offset zero, the right slice type and an exact
zero-length array layout. It proves that a read within the empty slice
must have length zero. The result of `readFrameData` in the other arm
remains an obligation, including the lifetime of the underlying frame data.

In the shared build, 363 slice inputs come directly from caller parameters
and 24 come from a prefix of a caller slice. Of the remaining 42 inputs,
40 have an empty alternative and two are loaded through a wrapper. EVMC
has 150 direct transfers and 30 calls with an empty alternative.

These transfers stay in `unprovedRegions`. The source storage must be
live, readable and preserved. The `frameReview` index lists candidate
effects in the entire caller, including alternative paths and operations
after the use. It omits direct stores to stack allocations.
An empty list is insufficient to establish preservation.

### Check the effects before a call

Each transfer has a `frame` field. A conditional frame establishes that
defined sequential execution from entry to just before the call preserves
the borrowed input under the listed premises. The slice must start live,
initialized and readable, with ordinary memory, fresh stack allocations
and no interference from outside the modeled execution. Validity of
earlier loads, arithmetic and other operations remains a premise.
The source region remains an open caller obligation.

The structural checker follows AIR execution order, including nested
blocks. Sibling branches start with the same state. Continuations after
a join inherit possible writes from every arm. A store directly into a
fresh stack allocation is local. A call to an independently verified
scalar leaf with no calls, loads or writes preserves storage. Other
calls, loops and unknown operations stop this analysis. An open frame
identifies a blocking instruction and its tag. Earlier captures without
the destination of a payload write leave that effect open.

A `ret_ptr` can name storage provided by the caller. The analysis treats
an optional payload initialization there as potentially overwriting the
entire return area. The caller supplies its address `out` and its full
writable extent `out_bytes`, including padding. One of two conditions
must hold. The result ends at or before the input, or the input ends at
or before the result. For each ordering the kernel proves that **every**
byte in the forwarded slice differs in address from **every** byte in
the result area. The exporter and structural checker connect these facts
to AIR writes. The kernel does not infer the actual return address or
its size.

On the two pinned builds, all 15 EVMC and 8 shared-library calls from
`staticJumpiAfter` to `pushValueSlow` have this conditional frame. The
required return-area separation remains an obligation at the entry to
`staticJumpiAfter`. Calls to other helpers prevent the same inference on
the remaining transferred slices.

Use `--require-complete` to reject partial results in automation.
The report is written before the command fails. Both native examples
currently fail this gate.

## Inventory both module graphs

```sh
mkdir -p .zag
ZAG_AIR_COMPACT=1 tools/build-air .zag/scope-compiler
python3 tools/guillotine_air.py "$GUILLOTINE" .zag/native-scope \
  --zig-air .zag/scope-compiler/install/bin/zig
```

Use `--target shared` or `--target evmc` for a single target. The command
reads the upstream commit at HEAD into a fresh temporary directory using
`git archive`. Local changes are excluded. The chosen project's build script
runs during configuration, so use a trusted checkout.

The [adapter](../tools/guillotine_modules.zig) asks the original build script
for the two library root modules and keeps their resolved imports, generated
translations and build options. It removes link inputs and their include-step
dependencies for a no-output compilation. The tool captures the resulting
`build-lib` arguments, requires compiler success, and joins records by name,
build-local function index, source path and source digest. A display name
can refer to multiple instantiations. Compiler indices only identify bodies
inside one capture. The temporary capture can take several minutes
and multiple gigabytes. The compact exporter keeps call
targets and instruction tags. It omits nested aggregates and emits a
separate schema rejected as proof input. Both reports have `proof: false`
and `complete: false`.

The reports `shared.json` and `evmc.json` contain the following fields.

| Field | Meaning |
| --- | --- |
| `roots` | Public exports selected from the C API modules in the archived revision. |
| `records` | Compiler bodies including dependencies, specialization flags, instruction-indexed call sites and unresolved calls. |
| `sourceBound` | The record has a matching path and SHA-256 digest under the project’s `src/` directory. Other modules may originate in dependencies or generated files. |
| `directClosure` | Bodies reachable by following observed direct calls from those exports. An indirect call does not add a target. |
| `counts` | Separate totals for entries, direct closure and all records in this compilation. |

These totals can undercount runtime reachability. Unsupported containers may
hide descendants, callbacks can enter exported or internal functions and
native link inputs can supply additional behavior. Even an exact signature
match says nothing about allocation lifetime or what a caller supplies.
No inventory record can satisfy a precondition. Verification requires a
fresh proof-mode capture and successful replay of every corresponding goal.


## Cross-check observed direct calls

Pass `--against-scope .zag/native-scope/shared.json` to a shared
`--prove-arguments` run to compare its incoming calls with a separate
compact inventory. Use `evmc.json` for indexed EVMC captures. For a
fresh check the revision, adapter, Zig version, target and configuration
must agree. Offline checks depend on the selected fixture and only bind
its referenced sources. Older v1 samples lack indexed IDs.

The comparison groups outside callers by display name and the list of
instruction positions and target names. It retains duplicate groups.
Build-local IDs can change, so a match establishes agreement on these
observations only. It cannot distinguish permutations of identically named
specializations across builds. The checker also counts all selected bodies
and wrappers. Missing groups fail the comparison even if all the remaining
implications pass. Unknown sites stay open, and no proof relies on the
inventory for a memory fact.

## Measured coverage

For [Guillotine 2cf86f4](https://github.com/evmts/guillotine/commit/2cf86f4ffcdb82a450870753c1ccde5cf079e673)
on Apple Silicon in ReleaseFast mode, the compact capture produced these
counts, including dependencies. Each row is a separate compilation.

| Target | Exports | All captured bodies | Bodies reached by direct calls | Resolved sites in that closure | Unresolved sites in that closure |
| --- | ---: | ---: | ---: | ---: | ---: |
| EVMC | 3 | 29,440 | 8,736 | 30,159 | 678 |
| Shared | 74 | 52,176 | 19,057 | 94,734 | 2,392 |

The focused EVMC proof selects 76 bodies, including 30 specializations of
each slice reader, 15 optional byte producers and one bitmap length function. Callback handlers can be
outside the direct closure. In particular, all 30 EVMC instantiations of
`readWordFromSlice` are called by handlers outside that closure. Avoid
dividing the proof count by the direct closure count to estimate coverage.
