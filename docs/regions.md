# Verify an unchanged Guillotine checkout

Use `zag check-regions` to check selected production functions in
[Guillotine](https://github.com/evmts/guillotine/tree/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src).
The command takes a checkout as input. It writes no annotations, generated
wrappers or build files there. It accepts the original many-item pointers,
manual stack movement, overlapping copies, allocator cleanup and VM loops.

**The result is conditional.** A successful run proves the generated arithmetic
conditions, four heap properties and an inductive block stack theorem. It relies on trusted interpretation of
the source, the target layout and caller contracts. The profile does not
certify a complete EVM, compiled artifact, JIT or external host. The separate
[`--safe` profile](safe.md) has its own closed entry language and guarantee.

## Run it

Given an existing checkout, set `G` to its root. To reproduce CI from a
Zag source checkout, use a fresh directory and the pinned upstream commit.

```sh
G="$(mktemp -d)/guillotine"
git init -q "$G"
git -C "$G" remote add origin https://github.com/evmts/guillotine.git
git -C "$G" sparse-checkout set --no-cone '/src/' '*.zig'
git -C "$G" fetch --depth=1 --filter=blob:none origin 2cf86f4ffcdb82a450870753c1ccde5cf079e673
git -C "$G" checkout --detach FETCH_HEAD
./zag check-regions "$G" --plan
```

Planning needs only Python. It lists candidate checks. No proof has run
at this point. For a kernel check, [install the pinned tools](install.md)
on Apple Silicon and run the following. Use `zag` in place of `./zag` with
an installed copy.

```sh
out="$(mktemp -d)"
evidence="$out/regions.json"
./zag check-regions "$G" --record "$evidence" --html "$out/regions.html"
./zag check-regions "$G" --against "$evidence"
git -C "$G" status --short
```

A successful check prints a kernel replay count. `--record` creates a new
receipt and refuses an existing path. `--against` first identifies stale
inputs, proof libraries, checker code or tool versions. Matching inputs
still require a new kernel replay and full result comparison. A stale receipt, unsupported source shape in a
required body, missing input or unproved goal stops the check. A timeout
is reported as unknown. Use `--timeout SECONDS` to change the per-process
limit. The receipt contains hashes, assumptions, goals and provenance. It
supports reproducible checks. It carries no signature or portable proof object.

To refuse any partial result in automation, add `--require-complete`.
**This fails on the pinned project** even if the conditional replay passes.
It also fails on a sparse checkout with only the selected files. Use
`--json` with either mode. Success is labeled `plan` or `proved-conditional`.

## Explore the report

Open `$out/regions.html` in a browser. It works offline and includes the
original source lines attributed to checks. Consider those excerpts before
sharing a report from a private checkout. Each successful
[Guillotine CI run](https://github.com/roninjin10/zag/actions/workflows/guillotine.yml)
also publishes a `guillotine-regions` artifact with the report, receipt
and [repository-wide call inventory](caller-regions.md#inventory-all-tracked-zig-files)
for 14 days. The verifier itself only needs the selected inputs under
`src`. The optional inventory uses all tracked Zig files.

1. Search for `pushHandler` and compare the two comptime factories. The
   declaration lines disambiguate their implementations.
2. Search for `#171` to find every source check linked to goal 171, or
   `verified_evm_mem.zig:153` to see every check on that line. Numbers
   can change when generating a report from a different revision.
3. Expand a source check to see its assumptions and conclusion. Expand
   **Normalized arithmetic** to see the smaller goal checked by the kernel.
   Goal numbers are zero-based. Multiple paths can share a goal.
4. Reset and select **Uncovered** to see functions without checks in the
   selected files. Expand the list at the bottom to see other source files.

Use `--plan --html plan.html` for an explicitly unproved preview. Add
`--explain src/core/verified_evm_mem.zig:153` to open the report on the
reverse copy. These view options preserve the full scope of the check.
Choose new, distinct paths for the report and receipt. A failed check
publishes neither. The HTML is for inspection. Use the JSON receipt with
`--against` for verification.

## Check what callers establish

The [caller guide](caller-regions.md) follows actual arguments through the
flat interpreter, block metadata, handler dispatch and the C interface.
Use `--callers` to print each checked implication. In the offline view
search for `verified_evm.zig:344` and expand **Caller requirements**. The
report separates goals checked on entry, callee return evidence and open
profile assumptions. This example uses an actual upstream test caller.

## Look up one access

Inspect the reverse-copy store in the pinned checkout. Use the source path
relative to Guillotine's root and the original line number.

```sh
./zag check-regions "$G" --plan --explain src/core/verified_evm_mem.zig:153
```

For the replayed version, remove `--plan`. The explanation always uses the
full profile. It shows path conditions before simplification and links them to
goal numbers. For the frame reader, `v` followed by digits names a fresh
symbol such as an arbitrary loop cursor. The entry registers `r0` through
`r9` represent PC, stack height, gas, memory length, memory capacity, code
length, calldata length, returndata length, output offset and output size.
A location without an attributed arithmetic condition returns an error.
`--json` places this view under `explanation` alongside the unchanged report.

For example, inspect the source and destination reads and writes in
`memmoveBytes`, including its reverse countdown. Each site has indices into
the deduplicated obligation table. Branches can produce several goals for
one line. The arithmetic variables are renamed locally in each goal.

```sh
python3 - "$evidence" <<'PY'
import json, sys
r = json.load(open(sys.argv[1]))
for s in r["sites"]:
    if s["method"] == "memmoveBytes" and "mem" in s["kind"]:
        print(s["file"], s["line"], s["kind"])
        for i in s["goals"]:
            print(i, r["obligations"][i])
print(r["profiles"]["frame"]["external_preconditions"])
print(r["profiles"]["frame"]["loop_traces"])
PY
```

`declarations` distinguishes named functions with obligations, partially
checked callers, structural checks, scalar-only footprint checks and
uncovered declarations. It is a lexical inventory, including some test
helpers and the selected named array and padding tests. A function with obligations has the specific checks listed in the
report. Its mere presence does not imply a complete proof of every property.
`other_src_zig_files` lists other files present below `src`. Files outside
that tree, excluded checkouts, dependencies, other test blocks, generated
code and foreign code are outside the declaration inventory. The separate
Git index count includes tracked Zig paths outside the checked source tree. Only `zig_inputs` are hashed
as source subjects. The other file names show scale. The checker does
not infer a proof boundary from a build graph.

## What was checked

| Source area | Verified conditions | Key remaining obligation |
| --- | --- | --- |
| Flat interpreter | All pointer-bearing procedures reachable from `evmRun`, `evmStep` and `markJumpDests` in the accepted core. See below. | The caller supplies the regions described below. |
| [Production block callers](caller-regions.md) | Accumulation, schedule construction, guard use and opcode binding | Correspondence to runtime dispatch and external effects |
| [Tier 0](tier0-regions.md) and [code padding](pad-regions.md) | Entry arguments, the instruction byte, stack reloads, MCOPY windows and the 33-byte pad | Live frame, truthful padding flags, allocator contracts and indirect targets |
| [EVMC bytecode loans](evmc-regions.md) | Host length validation, cache indexing, both padded return paths, stateless forwarding and deferred reset | Live host input, preserved cache slots and dirty flags, VM effects and callback discipline |
| [Bytecode stores](code-store-regions.md) | Padded ranges, allocator selection, insertion errors, rollback and overlay release | Ownership across map history, reader lifetimes, allocator and arena contracts |
| [C ABI](foreign-regions.md) | Selected optional pointers and slice arguments | External object lifetime, alignment and extent |
| [Stack](stack-regions.md) and [entry guards](guard-regions.md) | Word addresses, initialized suffixes, one-slot effects, guard arithmetic including wrapping subtraction | Correct block metadata, live aligned allocation and valid unsafe-call preconditions |
| [Memory](word-regions.md) | Views, byte ranges, growth, conditional ownership and local cleanup | Storage, allocator contracts and lifetime of borrowed slices |
| [Frame memory pool](pool-regions.md) and [reservations](reservation-regions.md) | Table indices, grants, releases and allocation failure paths | Valid leases, page and OS contracts |
| [Register stack](view-regions.md) | Cached top, spills, reloads, initialized suffix, limb and cursor accesses | Actual ABI, assembler semantics, hooks and live input regions |
| [Stack instructions](stackops-regions.md) | Generated PUSH, DUP, SWAP and POP widths, operands and stack effects | Validated block height and dispatch metadata |
| [Fused memory instructions](fusion-regions.md) | Inline operations, growth and post-growth rechecks, transfers | Valid schedule, gas and allocator contracts |
| [Frame stacks](depth-regions.md) | Chunk indices, acquisition, release, trimming and selected defer scopes in `evm.zig` | Four callers are only partially checked. External callees must respect lifetimes. |
| [Bytecode](bytecode-regions.md) and [search](search-regions.md) | Bitmap initialization, PUSH ranges, lookup, scanning, binary search and copy | Valid view metadata and the stated fusion and iterator contracts |
| [Memory handlers](handler-regions.md) and [baseline interpreter](baseline-regions.md) | Direct accesses, selected caller-side stack and memory obligations, small copy windows | Prevalidated dispatch, ABI, hooks and growth effects |

The shared bounds checks read both the fast and reference implementations of
`checkMemoryBounds`. Each must accept exactly when the mathematical end
`offset + size` fits the memory limit, including when the machine sum would
overflow. The profile also checks alignment rounding and both word-count
formulas. The fast success contract supplies the width and offset bounds used
by the handlers. The translation of mask, shift and carry into natural-number
arithmetic is trusted.

### One interpreter frame

The frame reader follows the checked imports, ABI, status codes, aliases,
register layout, guarded expressions, short-circuit loads, stores, calls and
loop updates. It checks call preconditions before using callee summaries.
Loop obligations cover entry, an arbitrary iteration and exit. The dispatch
loop checks the next frame on each running edge. This is a partial-correctness
argument. A frame may run indefinitely or yield to a host.

Supply live, aligned, disjoint regions with exclusive writable buffers,
initialized input bytes and a 64-bit address space. The ten initialized
registers specify a stack height at most 1,024, a memory length no greater
than capacity, and a PC no greater than code length plus 33. Capacity and
code length are at most `0xffffff`, calldata and returndata lengths at most
`0xffffffff`. For the interpreter roots, provide 1,024 stack words, an initialized stack prefix through
the height, memory initialized through its length, and buffers covering all
declared lengths. For dispatch, supply the initialized jump bitmap covering
the code. The separate bitmap builder only needs readable code and writable
bitmap storage of the indicated length. No other party may mutate these
regions during execution.

The reader tracks the initialized prefixes separately from physical capacity.
A successful growth must cover the requested nonempty range. The zero-fill
loop must extend the initialized prefix. Each stack push can extend the stack
prefix by one. RETURN and REVERT must publish ranges within initialized
memory, including at the public dispatch loop exit. A scalar dependency can
have an unknown return value. Its result must still satisfy the relevant
access bounds before use. Defined scalar behavior, arithmetic outside the
modeled operations and external effects remain assumptions.

### How proof and source meet

The Python readers and their effect summaries are trusted compiler code.
They compute conditions from the supplied bytes, with specialized syntax
rules for each supported module. A support rule can require a particular
statement sequence. Adding a new module can require writing a new rule.
The full check also runs Zig's parser on the same frozen inputs. The readers
do not implement the whole Zig compiler.

[Regions.zag](../lib/Regions.zag) constructs universally quantified claims at
comptime. Shared claims are replayed once. Removing unrelated hypotheses can
only strengthen a claim. A branch with contradictory path conditions may
have a vacuous proof. Counts are useful for reproducing a run, never as a
coverage percentage. The driver compares the structured statements with
the required goals before submitting them to Lean.

[RegionTrace.zag](../lib/RegionTrace.zag) defines a heap after each store
and proves two lemmas by induction. An unwritten address keeps its original
value. The last write to an address determines its final value. The forward
move requires `dst < src`. The backward move requires `dst > src`. Under
those conditions, each read sees the original source byte even when the
regions overlap. Bytes outside the destination are preserved. The
third theorem proves exact zero-fill and preservation outside the interval.
The fourth checks the two vector stores in `copyEnds` when
`width ≤ count ≤ 2 × width`. Both loads must precede either store and
use the original heap. Every byte in the destination comes from its corresponding
source byte and every byte outside it is unchanged, even with overlap.
The checker requires the corresponding loop schedules and independently
checks the effect definitions and postconditions. A clean Lean kernel
replays the declarations and checks the requested theorem types.

`StackPrefixes` checks an arbitrary block length by induction. It computes
the minimum incoming height using the transient depth after each pop, and
the peak growth using the depth after each push. Under these two entry
bounds it proves every instruction has its operands, its result fits and
its outgoing height balances. A zero net stack effect can still require
operands. The theorem works over logical stack effects. It requires a
separate link between the scheduled instructions and those effects.

The kernel does not prove that the readers correctly translate Zig, that
all real callers satisfy these contracts, or that compiler optimizations
preserve the source behavior. The [hosted tests](https://github.com/roninjin10/zag/actions/workflows/guillotine.yml)
exercise the production module tests and a separate native caller on
unchanged copies. These runs complement the universal claims. They do not
extend the proof to the rest of the VM.
