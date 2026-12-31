# Checking Guillotine’s stack

Zag reads the production [Stack](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/stack/stack.zig#L30-L369)
and its [DUP and SWAP index helpers](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/core/verified_ops.zig#L585-L604)
as ordinary Zig. The [reader](../compiler/stack_regions.py) consumes the full
stack type, the matching imports and the selected top-level helper bodies.
It recognizes specific expression and control-flow shapes. It takes guard
comparisons, pointer steps, subscripts and literal operands from the input.
Unsupported statements and unmatched declarations stop the check.

## Frame invariant

The model specializes `WordType` to `u256`, with 32 bytes per word, a 64-bit
`usize` and a capacity `cap` in the full `u12` range, including zero.
`base` is the address of `buf_ptr`. The allocation has `cap + 1` words.
Its exclusive byte end is at most 2⁶⁴. The obligations relate any valid
word index to all 32 bytes of that word.

The stack grows toward lower addresses. Write `sp` for the word offset of
`stack_ptr` from `buf_ptr`. At every ordinary method boundary, `sp <= cap`
and the closed interval `[sp, cap]` is initialized. Stack **items** occupy
`[sp, cap)`. The extra word at `cap` is the empty stack’s sentinel.

- `initWithTracer` checks the allocation size and forwards the exact slice
  on success. `initBorrowed` writes the sentinel and establishes the empty
  frame without assuming any prior initialization.
- On a successful `push`, the pointer subtraction must be defined and the
  store must land below the sentinel. For every word in the new initialized
  interval other than the store destination, Zag asks the kernel to prove
  that the word belonged to the old interval.
- `pop` and `binary_op_unsafe` must keep the advanced pointer in range and
  retain an initialized suffix. Other item accesses use nonnegative offsets
  from the incoming pointer and must lie strictly below the sentinel.
- `size_internal` must compute `cap - sp` by non-wrapping byte subtraction
  and division by the word size. `get_slice` must return an empty slice or
  a range of initialized items. `deinit` must free the original extent.

## Checked and unchecked calls

The checked push, pop, peek and set-top methods prove the preconditions of
their actual callees using the continuation after a guarded error return.
DUP and SWAP use the non-null branches of the two imported functions and
the checked height calculation. The reader checks the subtraction in DUP
and the distinct indices passed to `std.mem.swap`. Early errors leave
the frame untouched. No debug assertion supplies a premise.

Direct callers of the unchecked methods still owe the following conditions.
`n` is a `u8` and `height = cap - sp`.

| Method | Additional condition |
| --- | --- |
| `push_unsafe` | `sp > 0` |
| `pop_unsafe`, `peek_unsafe`, `set_top_unsafe` | `height >= 1` |
| `binary_op_unsafe` | `height >= 2` and a memory-safe callback preserving the frame and returning a defined word |
| `dup_n_unsafe` | `1 <= n <= height` and `sp > 0` |
| `swap_n_unsafe` | `n < height` |

A zero swap operand in the unchecked body can access the same initialized
slot twice. The checked method rejects zero. The unchecked DUP requires a
positive operand before forming `n - 1`.

The six [raw top helpers](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/core/verified_ops.zig#L380-L411)
take separate pointers. Each `stackPush*Top` reads and replaces one word.
`stackSwap1Top` reads and writes two consecutive words. The caller provides
at least that many live, initialized, writable and aligned `u256` words.
Their byte length fits `usize` and their exclusive end is at most 2⁶⁴.
The obligations check both the supplied extent and address arithmetic.
A caller using stack items must ensure that the items are present and
materialized in memory before passing their address.

## Scope and reproduction

The caller supplies a valid, disjoint stack header and a live, writable,
64-byte-aligned buffer. All inputs must be defined and the frame must be
protected from other mutations during the call. Borrowed storage must stay
alive and must never be passed to `deinit`. Owned storage must be freed once
by the original allocator. Users of a returned slice are responsible for
its lifetime and aliasing. The allocator, panic handler and standard library
swap obey their contracts.

The arithmetic results rely on the source translation and these contracts.
They leave ownership at external call sites, register-cached `StackView`,
Zig compiler correctness, other word types and functional EVM results open.

From Zag’s root with `GUILLOTINE` pointing to the linked checkout, run

```sh
python3 tests/stack_regions.py "$GUILLOTINE"
```

This tests the translation and source locations. The integrated Zag check
performs kernel replay separately. At the linked revision the reader consumes
55 stack methods and eight imported functions and emits 101 obligations.
Push, pop and a binary reduction must move the stack pointer by exactly
one slot. This is also the postcondition used by memory handlers.
Of these, 32 check the literal `u8` arguments of the numbered DUP and SWAP
forwarders. The `init` and `size` forwarders, `stack_limit` and the assertion
helper have no independent arithmetic obligations.
