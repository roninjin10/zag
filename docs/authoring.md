# Write a model and its proof

A single `.zag` file contains a Zig compilation unit followed by one optional
`proof comptime (exports) {` line at column zero and the body of a function
returning `[]const z.Claim`. The driver supplies `z` and `code` inside this
function. The runtime compiler sees only the prefix. The proof compiler sees
the captured exports and your proof code. Runtime declarations are out of
scope in the proof phase. Use `@src()` at each claim so errors point to your file.

## A new cost semantics in five minutes

From a working directory with the installed `zag` on PATH,
create a packet project and point it at a new proof library. With a
source checkout, first put the checkout root on PATH.

```sh
demo=$(mktemp -d)
zag init "$demo" --example packet
sed -i '' 's/Budget.zag/Cost.zag/' "$demo/main.zag"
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
zag check "$demo/main.zag"
zag reflect "$demo/main.zag"
```

Expect `fivePerByte` and `kernel replay accepted 1`. Change the write cost
to four and check again. Expect `advance did not restore the invariant`.
The procedure can establish the initial total and take one trip, but adding
two and four does not preserve the proposed cost. Change the multiplier
in `observe` to six to restore the proof. This is logical traffic under this
policy. It measures neither elapsed time nor physical loads.

## How the pieces fit

* [main.zag](../examples/project/main.zag) passes a reflected function and
  a policy to [ByteLoop.zag](../lib/ByteLoop.zag).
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
* For a proof without ByteLoop, see [Fee.zag](../examples/fee/Fee.zag).
  It traverses captured instructions, constructs a price proof, introduces
  an existential witness and uses a named induction lemma. Run
  `zag init charges --example fee`, then `zag check charges/touch.zag`. Expect two checked declarations.
* [Meter.zag](../examples/policies/Meter.zag) builds its own loop proof.
  [Gas.zag](../examples/policies/Gas.zag) splits on symbolic gas budgets.
  [Arena.zag](../examples/policies/Arena.zag) proves two observations about
  the same pair of programs.

## API reference

See [the complete library](../lib/proof.zig). Import it as `const z = @import("zag");`
in a proof library. Import libraries with literal paths like
`@import("models/Prices.zag")`. Paths are relative to the importer, below
the driver directory, without symlinks. Use unescaped literal paths.
The compiler ignores commented imports and recognizes multiline forms.
Use `@import("zag/ByteLoop")` to access the installed byte-loop procedure.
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

## Working with heaps

The [pixel walkthrough](pixel.md) compares a four-channel view with a
pointwise proof about every heap address. If `z.refl` fails on a heap,
check successful completion separately using `observeVoid(.{})`. Compare
specific values with a named struct of `z.Nat` fields. A struct literal
with inferred comptime fields can accidentally require identical expressions
when constructing the expected result. Use an explicit type as in
[Pixel.zag](../examples/pixel/Pixel.zag). If preservation outside the
observed cells matters, quantify over an arbitrary index.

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
and successors with `zag reflect FILE.zag`. Isolate arithmetic with
`z.have`, then introduce it into the larger proof. A timeout is unknown.
Never run a failed mutation as part of the proof.
