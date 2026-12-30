# Write a model and its proof

A single `.zag` file contains a Zig compilation unit followed by one optional
`proof comptime (exports) {` line at column zero and the body of a function
returning `[]const z.Claim`. The driver supplies `z` and `code` inside this
function. The runtime compiler sees only the prefix. The proof compiler sees
the captured exports and your proof code. Runtime declarations are out of
scope in the proof phase. Use `@src()` at each claim so errors point to your file.

## A new cost semantics in five minutes

From the checkout root, copy the working relay and its library to a fresh directory.

```sh
demo=$(mktemp -d)
cp examples/guillotine/relay.zag examples/guillotine/ByteLoop.zag "$demo/"
sed -i '' 's/Handshake.zag/Cost.zag/' "$demo/relay.zag"
```

Save this as `Cost.zag` in that directory. It assigns two units to each
logical read and three to each write. A generic procedure proves the total
for every unsigned 64-bit length.

```zig
const z = @import("zag");
const Cost = @This();
name: []const u8 = "fivePerByte",
pub const State = struct { units: z.Nat };

pub fn initial(_: Cost) State { return .{ .units = z.num(0) }; }
pub fn read(_: Cost, s: State, _: z.Nat, _: z.Nat) z.Read(State) {
    return .{ .value = z.num(0), .state = .{ .units = s.units.add(z.num(2)) } };
}
pub fn write(_: Cost, s: State, _: z.Nat, _: z.Nat, _: z.Nat) z.Write(State) {
    return .{ .state = .{ .units = s.units.add(z.num(3)) } };
}
pub fn observe(_: Cost, s: State, i: z.Nat) z.Prop {
    return s.units.eq(i.mul(z.num(5)));
}
pub fn variables(_: Cost, n: z.Nat) @TypeOf(.{n}) { return .{n}; }
pub fn introduce(_: Cost) z.Proof { return z.intro(.{"n", "bound"}); }
pub fn base(_: Cost) z.Proof { return z.refl; }
pub fn advance(_: Cost, _: z.Nat) z.Proof { return z.linear; }
```

```sh
./zag check "$demo/relay.zag"
./zag reflect "$demo/relay.zag"
```

Expect `fivePerByte` and `kernel replay accepted 1`. Change the write cost
to four and check again. Expect `advance did not restore the invariant`.
The procedure can establish the initial total and take one trip, but adding
two and four does not preserve the proposed cost. Change the multiplier
in `observe` to six to restore the proof. This is logical traffic under this
policy. It measures neither elapsed time nor physical loads.

For a generic version run `./zag check examples/guillotine/costs.zag`.
[Tariff.zag](../examples/guillotine/Tariff.zag) defines `Price(read_rate, write_rate)`
as a type-producing function. [costs.zag](../examples/guillotine/costs.zag)
instantiates it twice. The same captured function has both a five-unit
tariff and a writes-only tariff. Expect two proofs for all lengths under
the respective fixed rates. These are proof-library specializations.
Capturing arbitrary generic runtime instances is a separate, open problem.

## How the pieces fit

* [relay.zag](../examples/guillotine/relay.zag) passes a reflected function and
  a policy to [ByteLoop.zag](../examples/guillotine/ByteLoop.zag).
  The library walks successors, computes fuel and derives the stack map from
  entry instructions. It expects two byte regions, an unsigned length in
  argument 2 and a zero-based, unit-stride loop. It is a specialized library.
* A policy defines a record `State`, and functions `read(self, state, base, index)`
  and `write(self, state, base, index, value)`. Every symbolic field has type
  `z.Nat` or `z.Heap`. Reads return a value and state. Writes return a state.
  Both can supply `.allow`, a proposition that must hold for the transition.
  Rejection produces a fault. A successful postcondition cannot discard it.
* `initial`, `variables`, `introduce`, `observe`, `base` and `advance` are
  conventions of ByteLoop. Here `observe(state, i)` is the invariant after
  `i` trips. At zero, `z.refl` suffices. At the next trip `z.linear` checks
  the symbolic equation. The exit uses `z.exact("inv")` at the final index.
* [Handshake.zag](../examples/guillotine/Handshake.zag) requires the next
  read to be in order and the next write to consume precisely its pending
  byte. The invariant supplies the current next index and idle status. The
  loop rule exposes non-quantified conjuncts while simplifying guards.
  [Frame.zag](../examples/guillotine/Frame.zag) specializes a quantified
  invariant at an arbitrary address and splits the proof into cases.
* For a proof without ByteLoop, see [Fee.zag](../tests/policy/Fee.zag).
  It traverses captured instructions, constructs a price proof, introduces
  an existential witness and uses a named induction lemma. Run
  `./zag check tests/policy/touch.zag`. Expect two checked declarations.
* [Leaf.zag](../examples/Leaf.zag) uses [symbolic interpreters](../examples/Decode.zag)
  over two representations. It branches on actual operand order to decide
  whether the proof needs commutativity.
  [Fuel.zag](../examples/Fuel.zag) and [Lifetime.zag](../examples/Lifetime.zag)
  select observations of the interpreter's final state inside the checked logic.

## API reference

See [the complete library](../lib/proof.zig). Import it as `const z = @import("zag");`
in a proof library. Import libraries with literal paths like
`@import("models/Prices.zag")`. Paths are relative to the importer, below
the source directory, without symlinks. Use ASCII letters, digits and
underscores, beginning each component with a letter. The bootstrap
recognizes literal imports in this exact spelling, including in comments.
Keep filenames distinct on case-insensitive filesystems. Use Zig comptime
`if`, `switch` and `for` to inspect known data and build symbolic terms.
For symbolic branches use `Prop.choose` or a proof by cases.

| Expression | Meaning |
| --- | --- |
| `z.nat("i")`, `z.heap("m")`, `z.num(42)` | Symbolic natural, total function from naturals to naturals, literal. Bind names explicitly. |
| `x.add(y)`, `sub`, `mul`, `div`, `mod` | Mathematical naturals. Subtraction saturates at zero. Division by zero gives zero and remainder by zero gives the dividend. Model machine width explicitly. |
| `x.eq(y)`, `lt`, `le`, `p.neg()`, `both`, `either`, `implies` | Equality, order and logical connectives. `p.choose(x,y)` selects a natural under a decidable condition. |
| `z.constant(x)`, `m.get(i)`, `m.set(i,x)`, `m.eq(other)` | Constant heap, lookup, functional update, function equality. |
| `z.all(.{x,m}, p)`, `z.exists(.{x}, p)` | Universal or existential quantification. Binder names must match uses in the body. |
| `z.pure(f, args)` | One block with no external memory allowed. |
| `z.run(f, model, fuel, args, initial)` | Fuel counts blocks. Arguments are a tuple of `z.word(x)` and `z.buf(region, offset)`. |
| `r.returns(x,s)`, `r.finishes(s)`, `r.fault()`, `r.eq(q)` | Word return with exact world, void return with exact world, fault or outcome equality. Equality alone can include two faults or timeouts. |
| `r.ensures(p)` | Successful void return with some final world satisfying `p`. Refer to its fields through `z.after(State)`. |
| `r.observeVoid(view)`, `r.observeWord(view)` | Map a successful outcome to a record over `z.after(State)` and, for word returns, `z.returned`. Preserve timeout and fault. Wrong return kind becomes a fault. |
| `z.claim(@src(), name, p, pf)`, `z.lemma(...)` | Checked named declarations in order. A claim must mention a captured subject. Only lemmas can omit one. |

| Proof expression | What it asks the checker to do |
| --- | --- |
| `z.seq(.{a,b})`, `z.intro(.{"x","bound"})` | Sequence steps, introduce variables and hypotheses in order. |
| `z.refl`, `z.reduce`, `z.linear`, `z.decide` | Close by definitional equality, simplify with local facts and execution rules, solve linear natural arithmetic, compute a decidable goal. Simplification can leave obligations. |
| `z.pair(left,right)`, `z.cases(p,yes,no)` | Prove both conjuncts or split on a condition. |
| `z.natCases("n",zero,succ)`, `z.induction("n",base,step)` | Cases on a natural or induction. In the successor branch `n` denotes the predecessor. Induction adds `ih`. |
| `z.have("h",p,pf)`, `z.exact("h")`, `z.assumption`, `z.rewrite("h")` | Prove a local fact, use a named or matching fact, rewrite with an equality. |
| `z.use("lemma",.{x})`, `z.specialize("inv",.{j})`, `z.witness(x)` | Apply an earlier declaration, instantiate a local hypothesis, provide a natural witness. |
| `z.change(p)`, `z.split`, `z.each(step)` | Replace the goal by a definitionally equal form, split a conditional, apply a step to every open branch. |
| `z.loop(result, post, schedule)` | Induct on remaining trips with a supplied header, entry/stride/tail block counts, live registers and slots, invariant, base, advance and finish. |

For `z.loop`, the successful result must have a void return. The loop index
is `z.nat("index")`, state is `z.current(State)`, count is an unsigned 64-bit
natural with the bound in scope. Use `z.Binding` entries for `.reg` and
`.cell` with symbolic arguments or `z.slot(id)`. The procedure expects a
nonempty live map, one index increment and the stated number of blocks per
trip. It checks entry, induction and exit by unfolding the captured code.
It can fail when a guard needs reasoning beyond rewriting. Quantified
invariants are left for the author's proof. The rule does not discover
loop invariants or handle arbitrary recursion.

## What can I reflect?

* `proof comptime (f)` supplies `code.f: z.Code` with `params`, `result` and
  `blocks`. A block has `label`, `instructions`, and a tagged `exit` of
  `jump`, `branch` (condition, yes, no) or `ret`. Use `f.block(label)`.
  Instructions contain a tag, optional result, type, operator, width,
  no-unsigned-wrap flag and operands. Operands are `.reg` or `.lit`.
  For a store, lhs is the value and rhs the address. For a load lhs is
  the address. Offsets take base and index.
* `@air(f)` supplies `code.air_f` with the optional patched compiler.
  Structured AIR gives `z.Code`. Scalar AIR gives `z.Air` with arity, an
  ordered SSA body and the result index. `@text(f)` gives `code.text_f.words`.
  `matches()` on scalar AIR or text asserts exact data equality in a claim.
  It does not verify the algorithm you wrote to interpret that data.

## When a check fails

Read the policy name and induction stage first. A trip failure usually
means the supplied state facts cannot discharge a guard, the next header
was not reached or the live map changed. An advance failure means the
new state still needs a proof of the invariant. A base failure asks you
to compare `initial` with `observe(state, 0)`. Check reflected operands
and successors with `./zag reflect FILE.zag`. Isolate arithmetic with
`z.have`, then introduce it into the larger proof. A timeout is unknown.
Never run a failed mutation as part of the proof.

## Compare two implementations

With the optional compiler, run `./zag check examples/air.zag`. Look for
`allHandlers` and `kernel replay accepted 7`. The procedure in
[ByteLoop.zag](../examples/guillotine/ByteLoop.zag) builds a relation between
two loop headers. The left and right headers, stack slots and registers can
differ. Each binding gives an equality to a symbolic value. Both machines
start with the same arbitrary world and handler. A read may return any
natural and a new world, or reject. A write may also reject or update the
world in any way. The proof checks the complete outcome including failure.

```zig
const success = z.seq(.{z.executeBoth, z.resumeBoth});
const write = z.writeCases(zero, index, z.nat("value"), z.executeBoth, success);
const trip = z.readCases(z.num(1), index, "value", z.executeBoth, write);
```

Use `z.forHandlers(p)` and `z.introHandler` to quantify and introduce an
arbitrary state type, a handler on that type and a starting state.
`z.abstractRun(code, fuel, args)` executes with those common parameters.
Compare two executions with `.eq`. The proof `z.lockstep(n,left,right,exit,trip)`
takes two `z.Path` values with equal entry, stride and exit block counts.
Each path describes a captured function, header and its live register and
cell map. The proof generator unfolds both entry paths and inducts on
remaining trips. At exit and in every effect branch, `z.executeBoth`
reduces both executions. `z.resumeBoth` must then restore the live maps
at the next index and invoke the induction hypothesis. An incorrect case
tree does not supply any extra assumptions. It leaves a goal unsolved.
This proof rule requires a shared handler, equal worlds at the header,
one index increment per trip and a 64-bit length bound. The example uses
exactly `3*n+4` blocks of fuel. It does not establish trace agreement
for complete compiler semantics or arbitrary fuel.

### Scalar agreement

[Decode.zag](../examples/Decode.zag) illustrates the distinction between
inspecting a known instruction to choose a proof and putting the instruction
itself inside a theorem. `text.words[i]` is a Zig integer available at
comptime. `text.at(i)` is a symbolic natural projected from the theorem's
text argument. Similarly, `air.operand(i,.lhs)`, `air.is(i,.add)` and
`air.resultIndex()` are symbolic projections. These indexing operations
default to a zero word or an add of indices zero on a missing element.
Require `matches()` and use the reflected lengths when unrolling a decoder.
Use `z.letIn(symbol, value, body)` to bind a symbolic natural or heap in
a local term. The decoder threads an SSA vector or a register file through
these bindings.

The AArch64 model accepts unshifted 32-bit register ADD, SUB, MUL and a
final RET X30. Invalid operands and instructions produce an out-of-range
sentinel. The two-input examples prove a 32-bit return, ruling that sentinel
out. The proof checks the selected symbol's words and the symbolic
decoding of those words. It assumes that the chosen model, captured ABI,
compiler and environment have the intended meaning. A library that only
checks `matches()` establishes no execution result.
