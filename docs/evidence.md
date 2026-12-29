# What an accepted claim means

## Language and phase boundary

One UTF-8 compilation unit contains Zig 0.17.1 source up to the first line beginning with `proof ` at column zero. The remaining lines must be blank, line comments, resource declarations or claims. Runtime commands erase the suffix before invoking Zig, even when the proof code is broken. The bootstrap builds an object with C ABI exports. To run it, provide `export fn main() c_int` and any libc declarations you use. The host C driver links it. A private temporary `unit.zig` is the root. This version supports one runtime file and Zig's installed libraries. It does not assemble a multi-file Zig project or track arbitrary external comptime inputs.

```text
proof use "relative/path.lean";
proof Qualified.predicate(exportName, otherExport, @text(exportName)) by tactic;
```

Each claim takes one or more named arguments. Export names are ASCII identifiers beginning with a letter. One directive per line. Library fragments are appended in order after the generated `Zag.Subject` definitions, in one Lean module importing Init. They can define types, semantics, propositions, induction lemmas and tactic macros. The goal is a closed application of the named proposition to the named subjects. A library can examine arbitrary relations between programs or ignore a subject entirely. Review its definition and hypotheses. A true but vacuous theorem earns only its literal statement.

## Capture

The driver uses Zig 0.17.1 with `-O ReleaseFast -fllvm -fstrip -fomit-frame-pointer -target aarch64-macos.15.0...15.0 -mcpu baseline`. In proof mode the same invocation emits the object and the **unoptimized LLVM IR** via `--verbose-llvm-ir`. This is after Sema, specialization and Zig lowering. The capture point can already have lost source checks, types and operations. Only named definitions are admitted. Other exports, main and callers remain unchecked. The target and CPU follow Guillotine's [Zean settings](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/zean.json). The loop follows its [forward byte copy](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/core/verified_ops.zig#L373-L378).

[The decoder](../compiler/capture.py) resolves a unique ordinary export alias and private definition. It checks operand types and references, slot widths, memory alignment and branch targets while constructing [typed block data](../lib/Core.lean). It trusts Zig to emit well-formed SSA with valid dominance, aliases, attributes and target metadata. It is a partial decoder of this pinned dialect. It does not verify the compiler. Unsupported syntax in a requested body fails the entire request, even in unreachable blocks. Unsupported operations removed before this point cannot be diagnosed here.

The admitted dialect includes void returns, i8/i32/i64 integer words, nonnull pointers with optional readonly, private entry slots, byte loads and stores, inbounds byte offsets, add/sub/mul with wrapping or nuw, unsigned less than and less or equal, equality and inequality, branches and returns. ABI modifiers can narrow this further. Calls, phi nodes, arbitrary type punning, signed overflow flags, atomics, volatile accesses, inline assembly and floating point are outside this decoder.

## Execution and assumptions

[Exec.lean](../lib/Exec.lean) defines a reference interpreter. One unit of fuel executes one block. A timeout is distinct from a fault or normal return. Registers and private slots are separate from external byte observations. External pointer values are logical region/offset pairs. Reads and writes can reject, return bytes or update a library-defined state. Typed arguments, byte values in range, non-null provenance, legal offsets, disjointness where needed, valid initialization, non-aliasing of private slots and defined execution remain assumptions of interpretation or explicit contract premises. Offsets use natural addition. This omits signed GEP interpretation, physical overflow, poison, padding, pointer provenance rules and the rest of LLVM semantics. Interpreter calls accept raw mathematical inputs. Check each proposition's domain before applying it. No compiler proof transports the models back to Zig or forward to the CPU.

- Copy uses separate region identities for source and destination with an explicit shared heap in `Copy.bytes`. The frame theorem assumes initialized source, disjoint ranges, length below 2^63 and representable ends. No access at length zero. The destination is writable by construction. `Copy.Summary` discharges the loop at exactly `3*n+4` blocks using an invariant over the world. Meter counts requests in its own interpretation. The optimizer can eliminate requests. The low-level induction proof mentions SSA numbers and must be repaired if the lowering changes.
- Arena models two slots, one permanent parent and one published root. It records every external write in a sticky violation flag. There are no escaped aliases, callbacks, general allocator failures, concurrent readers or unbounded allocation graphs in this model.
- Gas uses a one-byte frame and unsigned sentinel for out of gas. Equivalence concerns fixed costs, modulo byte addition and discarding failed frames. It is silent on timings.
- `@text` extracts little-endian AArch64 words from an external Mach-O text symbol up to the next symbol or section end and rejects relocations in that range. The arithmetic library accepts exactly one unshifted 32-bit register ADD into W0 using W0/W1 followed by RET X30. Its model observes W0 at return. The parser, instruction model, ABI, linker, loader, CPU, instruction fetch and normal return remain trusted or assumed. No machine-code claim is made about the other functions.

## Replay and invalidation

Each check creates a fresh workspace. Lean elaborates with warnings treated as errors. A second Lean process reads the new module as data and replays its safe, non-partial declarations through `Lean.Kernel.Environment.replay` over the installed Init environment. It rejects new axioms, duplicate declarations, missing goals and a theorem whose kernel type differs from the exact requested application. It walks dependencies of every claim allowing only `propext`, `Classical.choice` and `Quot.sound` as axioms. This uses the same pinned Lean kernel, independently of tactic search. It trusts Init, the toolchains, the driver, the checker, the operating system and a non-adversarial build environment. Lean metaprograms are executable code. There is no security sandbox for hostile projects, forged module files or concurrent tampering.

The receipt identifies the source, erased source, LLVM IR, object, compiler executable, flags, driver, decoder, Lean version, checker, generated module, imported fragments and ordered goals. A wrapper on PATH counts as a different executable. This is neither a signed attestation nor a complete transitive toolchain fingerprint. No cached proof verdict is consumed. The fresh check compares the source and library bytes again before publication. Timeout is unknown. Missing or failed evidence blocks publication.

## Moving the boundary earlier

Guillotine pins [Zean at 68f76f8](https://github.com/okcontract/zean/tree/68f76f88e57704c54c64f8885fbe44f27fe4019f). Its [compiler patch](https://github.com/okcontract/zean/blob/68f76f88e57704c54c64f8885fbe44f27fe4019f/src/patch_data.zig) hooks Zig 0.17.1 revision `be248cc1fdc3cc654f9ec8ba68514bcb93b204fe` after semantic analysis and before legalization. The installed Zean client lacked a bundled compiler and toolchain report. The Pro had about 1 GiB available initially, too little headroom to attempt the LLVM compiler rebuild safely. No retained Guillotine model was substituted.

The next proof interface should independently admit those records, preserve source validity obligations, establish correspondence to the block model for each supported profile and rerun the negative corpus. Keep the native correspondence obligation separate. Self-hosting can begin with a narrow certificate decoder and a soundness proof while retaining independent replay.
