# Unreleased

[Meter, Arena and Gas](examples/policies/README.md) now each have a standalone pair of Zag files. The examples define their own state, handlers, propositions and tactics in comptime. Run `python3 tests/policies.py` to check replay, failed claims and proof erasure.

Initial Zag bootstrap for arm64 macOS. Adds native run and build, erased proof declarations, typed reflection, Lean execution and kernel replay, a checked object gate and local identity receipts. Examples cover copy, arithmetic, arena lifetime and gas batching. No prior version or migration.

Added the optional instrumented Zig compiler, scalar and structured AIR admission, cross-representation proofs and superseding edit checks with `zag watch`. Regenerate any development receipts after updating.

Added erased `proof comptime` programs, adjacent Zag libraries, typed program reflection, symbolic worlds, proof composition, induction and a checked loop rule. The [two pinned Guillotine examples](examples/guillotine/README.md) run on stock Zig. Existing proof directives still work. Regenerate development receipts after updating.
