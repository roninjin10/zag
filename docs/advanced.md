# Additional proof examples in the full checkout

Use a checkout for these examples. The basic [authoring guide](authoring.md)
and [packet tutorial](learn.md) also work with the offline installation.

## Reuse one library across prices and observations

For a generic version run `./zag check examples/guillotine/costs.zag`.
[Tariff.zag](../examples/guillotine/Tariff.zag) defines `Price(read_rate, write_rate)`
as a type-producing function. [costs.zag](../examples/guillotine/costs.zag)
instantiates it twice. The same captured function has both a five-unit
tariff and a writes-only tariff. Expect two proofs for all lengths under
the respective fixed rates. These are proof-library specializations.
Capturing arbitrary generic runtime instances is a separate, open problem.

* [Handshake.zag](../examples/guillotine/Handshake.zag) requires the next
  read to be in order and the next write to consume precisely its pending
  byte. The invariant supplies the current next index and idle status. The
  loop rule exposes non-quantified conjuncts while simplifying guards.
  [Frame.zag](../examples/guillotine/Frame.zag) specializes a quantified
  invariant at an arbitrary address and splits the proof into cases.
* [Leaf.zag](../examples/Leaf.zag) uses [symbolic interpreters](../examples/Decode.zag)
  over two representations. It branches on actual operand order to decide
  whether the proof needs commutativity.
  [Fuel.zag](../examples/Fuel.zag) and [Lifetime.zag](../examples/Lifetime.zag)
  select observations of the interpreter's final state inside the checked logic.

## Compare two implementations

With the optional compiler, run `./zag check examples/air.zag`. Look for
`allHandlers` and `kernel replay accepted 7`. The procedure in
[ByteLoop.zag](../lib/ByteLoop.zag) builds a relation between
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
