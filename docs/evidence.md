# What an accepted claim means

The [Safe Zag gate](safe.md) uses a separate closed source profile and
mandatory safety theorems for every public root. The optional proof
drivers and LLVM flow policies described here do not enforce that profile.

## Language and phase boundary

The [author guide](authoring.md) describes the proof phase. A UTF-8 runtime unit ends at the first column-zero line beginning with `proof `. The driver writes the prefix to a private `unit.zig`. The native linker uses C ABI exports and expects `export fn main() c_int` for executables. A [project](projects.md) can import local Zig modules, data and Zig's installed libraries. The driver snapshots the transitive graph of literal runtime imports, embeds and local proof libraries. Arbitrary external comptime inputs, build scripts and user package maps are outside this profile.

The Zig compiler evaluates the `proof comptime` suffix in a separate unit containing [typed bindings](../compiler/view.py) constructed from the same decoded definitions as the checker. The driver copies local proof imports and compiles with a fixed branch quota. It reads a data section from the resulting Mach-O file without running a proof binary. [The translator](../compiler/logic.py) handles a closed set of expression and proof constructors, validates names and numbers and generates statements and derivations. This does not establish the correctness of that translation or the choice of theorem. The exact expected statement at replay is a generated predicate applied to the captured subject constants. Inspect the generated backend module with `./zag reflect --backend FILE.zag` when auditing the implementation.

The current logic supports quantified natural numbers and heaps, products of those types as worlds, logical connectives, observations, arithmetic, case analysis, induction, named lemmas and a specialized proof rule for counted loops. The proof program itself has Zig's comptime control flow, functions, types and generics. Authors can implement new interpretations of reflected data directly or choose handlers in the block interpreter. An interpreter written in Zag can either compute a result at comptime or construct a symbolic computation over subject projections. The first approach trusts the computation. The second carries operations from the captured data into kernel replay. The theorem covers the actual generated term. It does not certify the generating algorithm or its faithfulness to an external standard.

The [compatibility examples](../examples/legacy) retain the previous backend-language extension point and regression proofs. Do not combine both syntaxes in one file. Both modes allow producer-selected claims. Mentioning a subject does not guarantee a useful theorem. Review its actual definition, premises and observation policy.

## Capture

The driver uses Zig 0.17.1 with `-O ReleaseFast -fllvm -fstrip -fomit-frame-pointer -target aarch64-macos.15.0...15.0 -mcpu baseline`. In proof mode the same invocation emits the object and the **unoptimized LLVM IR** via `--verbose-llvm-ir`. This is after Sema, specialization and Zig lowering. The capture point can already have lost source checks, types and operations. A proof driver selects named definitions. A [flow policy](ownership.md) on a plain Zig file selects every compiled function export in that unit. Other compilation units and external callers remain unchecked. The target and CPU follow Guillotine's [Zean settings](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/zean.json). The loop follows its [forward byte copy](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/core/verified_ops.zig#L373-L378).

[The decoder](../compiler/capture.py) resolves a unique ordinary export alias and private definition. It checks operand types and references, slot widths, memory alignment and branch targets while constructing [typed block data](../lib/Core.lean). It trusts Zig to emit well-formed SSA with valid dominance, aliases, attributes and target metadata. It is a partial decoder of this pinned dialect. It does not verify the compiler. Unsupported syntax in a requested body fails the entire request, even in unreachable blocks. Unsupported operations removed before this point cannot be diagnosed here.

The admitted dialect includes void returns, i8/i32/i64 integer words, nonnull pointers with optional readonly, private entry slots, byte loads and stores, inbounds byte offsets, add/sub/mul with wrapping or nuw, logical right shift, zero extension from 6/8/32 to 64 bits, unsigned less than and less or equal, equality and inequality, branches and returns. ABI modifiers can narrow this further. A wrapper that forwards its parameters and result unchanged through a single matching private call reduces to the captured callee. The call itself is omitted from the model. Other calls, phi nodes, arbitrary type punning, signed overflow flags, atomics, volatile accesses, inline assembly and floating point are outside this decoder.

## Execution and assumptions

[Exec.lean](../lib/Exec.lean) defines a reference interpreter. One unit of fuel executes one block. A timeout is distinct from a fault or normal return. Registers and private slots are separate from external byte observations. External pointer values are logical region/offset pairs. Reads and writes can reject, return bytes or update a library-defined state. Typed arguments, byte values in range, non-null provenance, legal offsets, disjointness where needed, valid initialization, non-aliasing of private slots and defined execution remain assumptions of interpretation or explicit contract premises. Offsets use natural addition. This omits signed GEP interpretation, physical overflow, poison, padding, pointer provenance rules and the rest of LLVM semantics. Interpreter calls accept raw mathematical inputs. Check each proposition's domain before applying it. No compiler proof transports the models back to Zig or forward to the CPU.

- [The Zag copy proof](../examples/guillotine/README.md) uses independent, initialized regions and per-address equality. ByteLoop reads register assignments and successors from reflected data. It still assumes a specific ABI, entry shape, branch direction and unit-stride count. The checked induction rule depends on that live register map and a 64-bit bound.
- The legacy copy proof uses separate region identities for source and destination with an explicit shared heap in `Copy.bytes`. The frame theorem assumes initialized source, disjoint ranges, length below 2^63 and representable ends. No access at length zero. The destination is writable by construction. `Copy.Summary` discharges the loop at exactly `3*n+4` blocks using an invariant over the world. Meter counts requests in its own interpretation. The optimizer can eliminate requests. The low-level induction proof mentions SSA numbers and must be repaired if the lowering changes.
- Arena models two slots, one permanent parent and one published root. It records every external write in a sticky violation flag. There are no escaped aliases, callbacks, general allocator failures, concurrent readers or unbounded allocation graphs in this model.
- Gas uses a one-byte frame and unsigned sentinel for out of gas. Equivalence concerns fixed costs, modulo byte addition and discarding failed frames. It is silent on timings.
- `@text` extracts little-endian AArch64 words from an external Mach-O text symbol up to the next symbol or section end and rejects relocations in that range. The Zag leaf interpreter and compatibility arithmetic library decode a sequence of unshifted 32-bit register ADD, SUB and MUL instructions followed by RET X30. Only W0/W1 are initialized, W0 through W17 can be destinations, and the model observes W0 at return. The parser, instruction model, ABI, linker, loader, CPU, instruction fetch and normal return remain trusted or assumed. The Zag example binds exact text and scalar AIR data by equality. It constructs a length-specialized symbolic interpreter in the proposition itself. The kernel evaluates register selectors and operators directly from the subject. The compatibility example uses separately defined recursive interpreters within its proposition. Neither proves native execution on the processor. No machine-code claim is made about other functions.

## Replay and invalidation

Each check creates a fresh workspace. Lean elaborates with warnings treated as errors. A second Lean process reads the new module as data and replays its safe, non-partial declarations through `Lean.Kernel.Environment.replay` over the installed Init environment. It rejects new axioms, duplicate declarations, missing goals and a theorem whose kernel type differs from the exact requested application. It walks dependencies of every claim allowing only `propext`, `Classical.choice` and `Quot.sound` as axioms. This uses the same pinned Lean kernel, independently of tactic search. It trusts Init, the toolchains, the driver, the checker, the operating system and a non-adversarial build environment. Lean metaprograms are executable code. There is no security sandbox for hostile projects, forged module files or concurrent tampering.

The receipt identifies the source, erased source, transitive local runtime inputs, forwarding paths, LLVM IR, requested AIR records, object, compiler executable, flags, driver, decoder, Lean version, checker, generated module, imported fragments and ordered goals. For comptime proofs it also covers the library, translator, generated bindings and entire proof object. A wrapper on PATH counts as a different executable. This is neither a signed attestation nor a complete transitive toolchain fingerprint. No cached proof verdict is consumed. The fresh check compares the source and library bytes again before publication. Timeout is unknown. Missing or failed evidence blocks publication.

## Moving the boundary earlier

Guillotine pins [Zean at 68f76f8](https://github.com/okcontract/zean/tree/68f76f88e57704c54c64f8885fbe44f27fe4019f). Its [compiler patch](https://github.com/okcontract/zean/blob/68f76f88e57704c54c64f8885fbe44f27fe4019f/src/patch_data.zig) hooks Zig 0.17.1 revision `be248cc1fdc3cc654f9ec8ba68514bcb93b204fe` after semantic analysis and before legalization. [Zag’s optional build](compiler.md) applies this patch to the digest-pinned Zig 0.17.1 source release. It produces fresh, per-compilation AIR with raw record hashes bound to the receipt. Zag uses its own decoders and Lean proofs. It does not run Zean’s full provenance or correspondence suite.

The scalar profile has its own straight-line interpreter. The memory profile translates a checked subset of AIR into Zag blocks. The translation is trusted. The Zag and compatibility loop agreement theorems compare execution of those blocks with separately decoded LLVM blocks under one handler and fixed fuel, including rejected memory effects. Neither compares two complete compiler semantics. Future work includes neutral decoding in Lean, preserving source obligations through specialization and a self-hosted certificate checker with an independent reference replay.

## Remaining gaps

The author API is a fragment of dependent logic. It lacks an unrestricted inductive type or theorem language, general recursion in the checked logic and user-defined kernel tactics. The standard block interpreter supplies the control semantics and arithmetic. Direct symbolic models depend on the author's chosen definitions and the translation into checked terms. There is no Zig source validity certificate, generic-instance capture, complete memory or ISA model, automatic loop invariant discovery or self-hosted checker. The [watch session](performance.md) retains the model library and repeats capture, elaboration and replay per comptime edit. Watch results cannot publish artifacts. Legacy edits still invoke full checks. Receipts are local and producer-selected. There is no consumer policy negotiation or portable replay bundle. Proof checking applies to selected exports on one pinned target, with no claim about the entire application.

## Interprocedural flow claims

The optional [flow profile](ownership.md) uses a separate decoder of the
same unoptimized IR. It abstracts scalar values and trusts the expansion
of direct calls, branches, pointer identities and loan ends. Kernel replay
verifies the policy fold over the resulting paths. Each policy defines the
meaning of success. Ownership claims assume the entry contract and cover
the modeled memory operations reachable from that entry. They provide no
general ownership guarantee for code outside this subset.

With `--function`, the checker appends a reference to a single named
declaration in a temporary copy. It admits the function reached through
the reference in that compilation. Both source digests and the resolved
symbol are recorded. An added declaration can affect Zig introspection,
so these checks cannot publish the analysis object. Use the all-export
policy without `--function` to gate an unmodified build.
