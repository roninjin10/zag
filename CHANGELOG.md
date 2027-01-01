# Unreleased

[`zag check-access`](docs/air-access.md) now checks conditional typed
accesses and caller permissions on structured Zig AIR. Generate the new
projection with `ZAG_AIR_ACCESS=1`. The checker tracks scalar and pointer
return summaries, checks calls before unsupported effects separately,
replays element end bounds and checks counted pointer forwarding. The V3
projection supports aggregate operands and unsigned subscript bounds.
The kernel also checks initialization preservation for borrowed regions.
Regenerate access receipts after upgrading.
The original AIR and inventory formats are unchanged.

The [host manifest](docs/host-abi.md) makes foreign entry assumptions
explicit. Run `zag check-host` against Guillotine 2cf86f4 to check the 77
export declarations. Existing proof receipts remain separate.

The new [caller checks](docs/caller-regions.md) instantiate callee entry
conditions at real calls, track exit evidence and cover selected dispatch
and C ABI requirements. `StackPrefixes` proves operand availability and
result capacity by induction over an arbitrary modeled block. Use
`--callers` to inspect the implications. Regenerate older region receipts
for the new `zag.regions.2` format. Whole-project checks remain incomplete.

[Guillotine region checks](docs/regions.md) read unchanged upstream sources.
Use `zag check-regions PATH --plan` to see scope or omit `--plan` to run
the proofs. The command checks conditional memory obligations, overlapping
copies and initialization. Checks now include StackView, generated stack
opcodes, fused handlers and overlapping two-window vector copies.
`--html report.html` creates a searchable offline report with source lines,
caller assumptions, coverage gaps and exact goal bounds. Regenerate region
receipts after upgrading. Stale receipts now identify changed inputs before
starting a new proof.

Safe builds now cross-check the resolved commands with an independent
source reader and the Zig parser's rendered source. The [safe starter](docs/safe.md)
includes an additional Zag proof of failure propagation and cleanup on
resize. Regenerate receipts and use a fresh starter directory to get the
new example.

[Meter, Arena and Gas](examples/policies/README.md) now each have a standalone pair of Zag files. The examples define their own state, handlers, propositions and tactics in comptime. Run `python3 tests/policies.py` to check replay, failed claims and proof erasure.

Initial Zag bootstrap for arm64 macOS. Adds native run and build, erased proof declarations, typed reflection, Lean execution and kernel replay, a checked object gate and local identity receipts. Examples cover copy, arithmetic, arena lifetime and gas batching. No prior version or migration.

Added the optional instrumented Zig compiler, scalar and structured AIR admission, cross-representation proofs and superseding edit checks with `zag watch`. Regenerate any development receipts after updating.

Added erased `proof comptime` programs, adjacent Zag libraries, typed program reflection, symbolic worlds, proof composition, induction and a checked loop rule. The [two pinned Guillotine examples](examples/guillotine/README.md) run on stock Zig. Existing proof directives still work. Regenerate development receipts after updating.

Migrated the primary examples to Zag, added nested proof imports, programmable return observations, invariant-based state guards, loop diagnostics and the [author guide](docs/authoring.md). The old examples moved to `examples/legacy`. The optional AIR suite exercises both proof boundaries. Change paths in existing scripts and regenerate local receipts.

Added an abstract handler binder, relational induction with programmable effect cases and symbolic projections of text and scalar AIR. The Zag AIR example now checks seven claims, including all-handler copy agreement and in-kernel reduction of scalar decoding.

Generic proof policies now keep their module names in diagnostics. The tariffs example instantiates one Zag library twice on the same program.

Added local Zig import and embed tracking, a checked executable build, JSON results, the bundled `zag/ByteLoop` library and a multi-file [packet example](examples/project/main.zag). Proof drivers can select a separate source tree with `--zig-root`. Regenerate receipts after updating.

Added [direct attachment to the pinned Guillotine module](examples/guillotine/README.md), source locations for capture failures and joint staging of receipts and build outputs. Regression checks cover linker input identity, output collisions, policy repair and edits during replay.

`zag check` can now check an explicit list of proof drivers with one JSON report. It revalidates local dependencies after the last check and reports individual failures.

Added `zag init PATH`, `zag doctor [--air]`, `zag version` and a private [offline installer](docs/install.md). [Watch](docs/performance.md) keeps the checker warm and replays each comptime edit in a clean environment. Fresh isolated checks remain the build gate.

Added [offline guides](docs/learn.md), `zag guide`, five more `zag init --example` projects and reproducible preview ZIPs. Moved the worked fee proof to [examples/fee](examples/fee). The optional `doctor --air` probe now submits and checks an explicit claim about the captured addition.

Human-readable `zag reflect` output now ends with a newline. Ordinary and checked builds use identical linker arguments to keep the executable UUID and ad hoc signature consistent on the tested Apple toolchain. The preview setup sheet includes prerequisite version checks. Regenerate old development receipts after upgrading.

Added `zag init pixels --example pixel` and [the offline heap tutorial](docs/pixel.md). Two ordinary Zig functions share a model with configurable access rules, four-channel views and a proof about every address. Diagnostics now distinguish completion, observed results and direct heap equality.

Added [cross-function ownership and lifetime checks](docs/ownership.md).
The new `@flow` subject follows acyclic direct calls and branches.
`zag/Ownership` and custom Zag policies run against all captured paths.
Regenerate receipts after updating the proof library and checker.

Run `zag check app.zig --policy ownership` or supply a separate Zag policy
to check every compiled function export. The same policy gates
`zag build --checked`. Try `zag init loans --example ownership` and
`zag guide ownership`. Existing Zig projects need no changes.

Ownership contracts now support integer regions and stack locals with
8-, 16-, 32- and 64-bit elements. [Move a local](examples/ownership/words.zag)
without extending its storage lifetime. Custom flow policies should inspect
`e.width` when counting bytes. Regenerate earlier receipts.

`zag check file.zig --function NAME` checks a single top-level function
without a manual wrapper, including a function imported from another file.
Supply a [separate contract](examples/pixel/Bounds.zag) for pointer inputs.
This analysis mode cannot publish an object.

Added [Safe Zag](docs/safe.md) for a sequential subset of Zig. Every
public entry requires an independently replayed safety derivation.
Programs can use dynamic buffers, scoped loans, returned views, transfers,
loops and recoverable allocation failure. Try `zag init ramp --example safe`
and `zag guide safe`. Earlier modes still accept ordinary Zig under their
own contracts. Regenerate development receipts after upgrading.

Safe Zag now defines its [execution semantics](lib/Semantics.zag), safety
statement and proofs in Zag. Proof libraries can define records, inductive
types and functions over them. The backend replays the mandatory safety
proofs and any additional policy claims. Regenerate earlier safety receipts.
