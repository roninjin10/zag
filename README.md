# Zag

Write the runtime in Zig. Choose a meaning of execution and prove a proposition about **the code Zig compiled**. A Zag file ends with optional proof declarations.

```zig
export fn plus(a: u32, b: u32) u32 {
    return a +% b;
}

proof use "Arithmetic.lean";
proof Arithmetic.wrap(plus) by exact Arithmetic.wrap_ok;
proof Arithmetic.leaf(plus, @text(plus)) by exact Arithmetic.leaf_ok;
```

The first theorem quantifies over every pair of 32-bit inputs. The second decodes two AArch64 words extracted from the object and compares their modeled return value to the first program. Both are model claims. See [the exact assumptions](docs/evidence.md).

## Run the starter

Use Apple Silicon macOS 15 or later with Command Line Tools (`cc`), Python 3.12+ and Zig **0.17.1** on PATH. For proofs, install Lean **4.35.0** with `elan toolchain install leanprover/lean4:v4.35.0` and put `~/.elan/bin` on PATH. A direct installation of that Lean release also works. The toolchain pins are in `.zigversion` and `lean-toolchain`. Development was on macOS 27.2.1 arm64 with Python 3.14.4.

```sh
git clone git@github.com:roninjin10/zag.git
cd zag
./zag run examples/hello.zag
./zag check examples/hello.zag
```

Expect `Hello, Zag!` and `kernel replay accepted 5`. A nonzero exit means failure. If Zig reports an unknown option or the version check fails, check `which zig` and `zig version` in that shell. No package install, network access or Lean invocation is needed for a runtime build. The repository is private. You need read access to clone it. Only check trusted projects. Zig comptime, Lean tactics and commands run with your user permissions.

## Check post-Sema AIR

The [optional compiler build](docs/compiler.md) applies pinned Zean instrumentation to the Zig 0.17.1 release. With that compiler on PATH, run the following.

```sh
./zag run examples/air.zag
./zag check examples/air.zag
```

Expect five checked claims. Two arithmetic examples compare AIR, unoptimized LLVM IR and the emitted AArch64 words. The byte-copy example proves that its AIR and LLVM models return the same outcome under **every** memory handler at the stated fuel budget. It transfers the frame and access-count results to AIR. A stock compiler cannot satisfy an `@air` request.

## Gate a build

```sh
out=$(mktemp -d)
./zag check examples/hello.zag --emit-object "$out/hello.o" --record "$out/build.json" &&
  cc "$out/hello.o" -o "$out/hello" && "$out/hello"
./zag check examples/hello.zag --against "$out/build.json"
./zag build examples/hello.zag -c -o "$out/plain.o"
cmp "$out/hello.o" "$out/plain.o"
```

Use a fresh path per build. The checker stages the captured bytes privately and atomically publishes the object only after replay and input revalidation. It never recompiles for publication. Pre-existing outputs stop the command before verification. Use the exit status as the gate. `--against` compares all recorded identities and rechecks from scratch. Receipts are local change detectors. Keep them with the source revision and test logs. An object hash alone proves no theorem.

## Change the policy

- [hello.zag](examples/hello.zag) proves wrapping arithmetic, scalar instruction correspondence, a general induction rule for the copy loop, byte equality and framing, and exact logical traffic.
- [Meter.lean](examples/Meter.lean) adds a world, an interpreter for read and write effects, a proposition and a tactic. The copy proof works for every handler meeting the stated invariant. This library derives its own result without changing the compiler.
- [arena.zag](examples/arena.zag) and [Arena.lean](examples/Arena.lean) distinguish a returned graph from liveness after each logical store. Reuse of a slot advances its generation. The two orders agree on return. Rewinding before restoring violates continuous liveness.
- [gas.zag](examples/gas.zag) and [Gas.lean](examples/Gas.lean) prove that batching two operations preserves committed results. Observing a discarded frame distinguishes the programs with one unit of gas.

```sh
./zag run examples/arena.zag
./zag check examples/arena.zag
./zag run examples/gas.zag
./zag check examples/gas.zag
./zag reflect examples/hello.zag > "$out/Proof.lean"
```

Use `./zag watch examples/hello.zag` to follow source and proof library edits. Each edit invalidates the current result and cancels obsolete checks. Stop with Ctrl-C. Watch performs fresh checks and never publishes objects. Inspect the generated definitions and goals with `reflect`. Edit `i < n` to `i <= n` in a scratch copy of the examples and run **only** `check` on that mutation. It should fail. Do not execute the out-of-bounds loop. Proof diagnostics use line numbers in the generated file.

To add a policy, put this in `examples/Cost.lean` in your working copy.

```lean
open Zag
namespace Cost
def TwoPerByte (p : Fn) : Prop :=
  ∀ n, n < 2^64 → ∃ r w,
    run p Meter.traffic (3*n+4) [.buf 0 0, .buf 1 0, .word n] (0,0)
      = .done none (r,w) ∧ r+w = 2*n
theorem cost : TwoPerByte Subject.copy := by
  intro n hn
  exact ⟨n, n, Meter.ofSummary _ Copy.summary n hn, by omega⟩
end Cost
```

Append these lines to `examples/hello.zag` and run `./zag check examples/hello.zag`. Expect six replayed claims. The ordinary object stays identical.

```zig
proof use "Cost.lean";
proof Cost.TwoPerByte(copy) by exact Cost.cost;
```

## Development

```sh
python3 tests/check.py
python3 tests/bench.py -n 7
```

The tests include native execution, mutation rejection, axiom auditing, proof erasure, the single-compile gate and differential execution of the captured models. See [evidence and limitations](docs/evidence.md) and the [changelog](CHANGELOG.md). This is a development checkout. No previous release, stable receipt compatibility or registry installation exists. Preserve your sources, upgrade by checking out the target revision and its pinned tools, then regenerate receipts at new paths. Revert to the prior revision and toolchains to recover. Delete only your own scratch outputs when finished. Build workspaces are temporary.
