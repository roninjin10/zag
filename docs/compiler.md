# Building the instrumented compiler

The optional AIR route uses Zean's instrumentation in a source build of Zig 0.17.1. The Zig release tarball is pinned by SHA-256. [Zean's patch data and two exporters](https://github.com/okcontract/zean/tree/68f76f88e57704c54c64f8885fbe44f27fe4019f) are pinned by commit and individual hashes. The bootstrap script applies every anchor exactly once and links SDK libc++ and shared LLVM. The upstream source checkout stays untouched.

On Apple Silicon with Xcode, Homebrew LLVM and LLD 22, zstd, CMake, Ninja, git, curl, Python 3.12+ and the extracted arm64 Zig 0.17.1 distribution on PATH, run from Zag's root.

```sh
export STOCK_ZIG_DIR="$(dirname "$(command -v zig)")"
mkdir -p .zag
tools/build-air .zag/compiler
export PATH="$PWD/.zag/compiler/install/bin:$PATH"
./zag run examples/air.zag
./zag check examples/air.zag
python3 tests/air.py
```

Use a fresh output directory on each build. An existing checkout at the pinned Zean revision can be supplied as a second argument. The generated compiler depends on the original Zig library and the Homebrew dynamic libraries. Leave them installed. The script requires network access to fetch sources. Allow several minutes and ample spare disk and memory for compiler bootstrapping. To revert, restore PATH and remove only your generated compiler directory. Do not replace the system compiler.

When a claim contains `@air(name)`, Zag passes Zean's `--semantic-export` flag to the same Zig process that produces the pre-optimization LLVM IR and the Mach-O object. An unpatched compiler must fail. There is no fallback to retained records. Each function record is checked against the erased source digest, specialization name, phase, configuration and supported types. The digest of the full record is kept in the receipt. Run `./zag reflect examples/air.zag` to see the admitted structures.

The scalar AIR decoder accepts straight-line, non-generic functions of unsigned 32-bit arguments with wrapping add, subtract and multiply on preceding instruction references and a single return. It rejects gaps, unused placeholders outside the body, unvisited payloads, calls and other control flow. [Leaf.zag](../examples/Leaf.zag) and [Decode.zag](../examples/Decode.zag) construct symbolic interpreters for the vector and AArch64 words. The kernel checks the exact data and evaluates the projections, register updates and arithmetic of the unrolled expressions. The separate compatibility theorem uses recursive definitions inside the kernel. The experiment relates modeled output values across this representation, the unoptimized LLVM blocks and the instructions at the named symbol. It does not prove the correctness of the exporters, decoders, ABI, optimizer or machine semantics. In particular Zean's partial source validity inventory cannot justify omitting Zig-level preconditions.

[Structured AIR](../compiler/structured.py) accepts void functions of unsigned words and many-item byte pointers. It translates scoped blocks, loops, conditional branches, lexical exits and repeats into explicit successors. It admits private stack allocation, typed loads/stores, byte offsets, identity bit casts, adding pointer constness, unsigned comparisons and wrapping or checked arithmetic. It checks scope and operand types. Only exporter placeholders marked outside the decoded body closure may be left unvisited. Any reference to such a placeholder fails admission. The interpreter treats non-wrapping unsigned overflow as a fault, under the model assumptions described in [evidence](evidence.md).

The primary [AIR example](../examples/air.zag) checks two scalar claims, four separate loop contracts for the AIR and LLVM forms and a relational induction covering arbitrary memory handlers. [The Zag procedure](../examples/guillotine/ByteLoop.zag) and [the compatibility proof](../examples/legacy/AirCopy.lean) both consider failed reads and writes separately. Agreement holds for the modeled entry arguments and a budget of `3*n+4` blocks. The initial LLVM-only starter, arena and gas examples continue to work with stock Zig.
