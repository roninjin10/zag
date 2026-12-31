# Write a safety proof in Zag

Run this in a checkout with the [pinned toolchain](install.md).

```sh
./zag check --safe examples/safe/main.zig --policy examples/safety-proofs/FirstFailure.zag
./zag reflect --safe examples/safe/main.zig --policy examples/safety-proofs/FirstFailure.zag --backend
```

Expect four replayed theorems. Each of `checksum` and `lookup` has a
mandatory memory safety theorem and a separate failure-recovery theorem.
Use `--json` with `check` to inspect the ordered goals and library digests.
`reflect` shows the generated statements and derivations without certifying them.

## Add an obligation

[FirstFailure.zag](../examples/safety-proofs/FirstFailure.zag) defines a
recovery condition in `theory()`. The result must indicate an allocation
failure and every component of the pre-call state must be unchanged.
Its `prove(entry)` inspects the command tree at comptime, requires an
initial allocation, then proves recovery for every input and every
positive evaluation depth when the first request fails. There is no
assumption about the results of later requests. Change `Code.oom` to
`Code.ok` in a copy. Verification fails and a checked build publishes
neither the executable nor a receipt.

A policy is a Zag module with a `pub fn prove(comptime entry: safety.Entry)
d.Claim`. It can import other local Zag modules and these bundled libraries.

- [zag/Safety](../lib/Safety.zag) exposes the entry name and its typed
  command tree, including guards, loops, scopes, transfers and expressions.
- [zag/Semantics](../lib/Semantics.zag) provides the execution model.
  The compiler always includes its definitions in the mandatory theory.
  A policy can refer directly to `State`, `run`, `Safe` and the other
  declarations without having to import or repeat them.
- [zag/Derive](../lib/Derive.zag) constructs propositions and derivations.
  Use strings for identifiers, tuples for function applications and
  `d.subject` for the exact program bound by the checker. `d.all` binds
  typed variables. `d.implies` constructs implications and function types.
  `d.seq` composes proof steps. `d.claim` pairs a statement with its proof.

The optional `pub fn theory() []const u8` returns `d.theory` applied to
a tuple of declarations. Use `d.alias` for type abbreviations, `d.data`
for inductive types and `d.record` for records. Use `d.define` for an
expression, `d.definition` for constructor equations, `d.match` for
case analysis and `d.theorem` for a reusable lemma. These
declarations are elaborated in a separate namespace after the mandatory
proofs. A project policy can add obligations without replacing the safety
requirement. The proof object contains structured data. A string of
backend code is not a proof step.

For an example with new types, [Audit.zag](../examples/safety-proofs/Audit.zag)
defines an audit result and classifies an outcome by matching on its code.
It reuses the safety derivation to prove that its classifier accepts every
finite observation, including checked errors. Run it on the byte-slice entry.

```sh
./zag check --safe examples/safe/bytes.zig --policy examples/safety-proofs/Audit.zag
```

## How the mandatory proof works

The [Zag model](../lib/Semantics.zag) defines execution, permissions,
checked errors, the live-storage invariant and the required statement.
It models a buffer as a length and a function from bounded indices to
bytes. A slice access needs a proof that its index plus the slice offset
falls inside the parent. The `parentIndex` term constructs this proof
from the index bound and the range checks using `d.arithmetic`.

The [Zag library](../lib/Safety.zag) walks the program at comptime for early
diagnostics. It separately constructs a recursive typing judgment and
proves the following facts in the kernel.

1. Updating a scalar preserves live storage. Opening and closing a buffer
   changes the live slots exactly as specified. A loan or transfer changes
   authority while preserving which slots are live.
2. Each admitted primitive preserves the live-storage invariant and avoids
   the authority fault, including on a checked error. Growth preserves the
   common prefix and zeroes new bytes. A failed growth leaves the old state
   intact. Slice writeback preserves bytes outside the borrowed range.
3. Induction over evaluation depth extends the primitive result to all
   commands, including loops. It covers all inputs and all allocation
   oracles. The checker elaborates this argument once for the module.
4. For each entry, [zag/Source](../lib/Source.zag) expands the independently
   resolved operations into commands. In the generated proof, `agrees`
   identifies the exact command tree with that expansion. The proof of
   `typed` transports the computed typing result along this equality.
   Replacing even a scalar return by a different well-typed return fails
   the equality check.
5. Each entry separately proves that it satisfies the safety statement.
   Starting with an empty heap, every observed outcome has no fault and
   leaves the heap empty after scope cleanup. A depth cutoff is an
   observation with cleanup, without a termination guarantee.

The compiler fixes the mandatory goal for every public entry. The
[lowerer](../compiler/safe_policy.py) translates the structured declarations
and proof steps mechanically. Lean supplies general elaboration, tactics
and kernel checking. The generated module imports only `Init`. Fresh
kernel replay checks its exact application and all requested extra claims
before publication. The [trust boundary](safe.md#admission-and-evidence)
includes source translation, runtime implementation and native tools.
Changing the proof libraries or adding a policy changes the proof digest.
Regenerate older receipts with a fresh output path.
