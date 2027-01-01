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
ZAG_AIR_CALLERS=1 ZAG_AIR_FOCUS=pushValueSlow,readWordFromSlice,bitmapLen \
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
The original EVMC fixture uses unique display names in that capture. Fresh
version 2 records include build-local IDs to distinguish name collisions.

```sh
python3 tools/guillotine_air.py "$GUILLOTINE" .zag/incoming-evmc \
  --target evmc --zig-air .zag/production-compiler/install/bin/zig \
  --policy examples/guillotine/Native.zag --prove-arguments --capture
```

The EVMC replay has 70 distinct kernel goals, including the 61 from the body
checks. Across 166 enclosing functions the result tracks 272 incoming sites.

| Target symbol | Incoming sites | Sites with proved numerical requirements | Open slice inputs |
| --- | ---: | ---: | ---: |
| `pushValueSlow` | 150 | 150 | 150 |
| `readWordFromSlice` | 30 | 0 | 30 |
| `bitmapLen` | 92 | 0 | 0 |

The last two symbols have no extra scalar precondition. For example, a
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


## Measured coverage

For [Guillotine 2cf86f4](https://github.com/evmts/guillotine/commit/2cf86f4ffcdb82a450870753c1ccde5cf079e673)
on Apple Silicon in ReleaseFast mode, the compact capture produced these
counts, including dependencies. Each row is a separate compilation.

| Target | Exports | All captured bodies | Bodies reached by direct calls | Resolved sites in that closure | Unresolved sites in that closure |
| --- | ---: | ---: | ---: | ---: | ---: |
| EVMC | 3 | 29,440 | 8,736 | 30,159 | 678 |
| Shared | 74 | 52,176 | 19,057 | 94,734 | 2,392 |

The focused EVMC proof selects 61 bodies, including 30 specializations of
each slice reader and one bitmap length function. Callback handlers can be
outside the direct closure. In particular, all 30 EVMC instantiations of
`readWordFromSlice` are called by handlers outside that closure. Avoid
dividing the proof count by the direct closure count to estimate coverage.
