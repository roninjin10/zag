# Check the Guillotine host boundary

A C caller can supply a pointer and a count. The signature alone cannot
establish how much storage the caller owns, who may write it, or how long
it will live. [Host.zag](../examples/guillotine/Host.zag) states those
premises for the foreign side of the interface.

Use the [pinned Guillotine checkout](regions.md#run-it) and
[Zig 0.17.1 on Apple Silicon](install.md#prerequisites-and-diagnosis).
From the Zag source root, with `G` set to that checkout, run

```sh
GUILLOTINE="$G"
./zag check-host "$GUILLOTINE" --policy examples/guillotine/Host.zag --json
```

**A pass checks the manifest against the source.** Expect `status` set to
`explicit assumptions only` with `proof` and `complete` both false. It
discharges zero internal caller obligations. Inspect the top-level
`requires` and the `entries` record for the symbol your host calls.
The expected inventory has 77
direct exports at [evmts/guillotine 2cf86f4](https://github.com/evmts/guillotine/tree/2cf86f4ffcdb82a450870753c1ccde5cf079e673).

| Pinned declaration module | Exports | Interface |
| --- | ---: | --- |
| [evm_c_api.zig](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/evm_c_api.zig) | 67 | Library lifecycle, EVMs, results and bytecode |
| [evm_c_api_chains.zig](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/evm_c_api_chains.zig) | 7 | Chain metadata, creation and transactions |
| [evmc_c_api.zig](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/evmc_c_api.zig) | 3 | Two factories and execution with an optional digest |

[Air.zag](../lib/Air.zag) serializes the policy's `units` at compile time.
The [reader](../compiler/air_host.py) compares the expanded entries with
the pinned declarations. Each records the source file, symbol, signature,
pointer paths and local requirements. Signature comparison removes white
space and a trailing parameter comma. It retains parameter names, types,
optionality, calling convention and return type. The reader derives the
expected pointer permissions and extent paths from declarations and
selected record fields. A digest fixes the expanded policy, including
requirements expressed in prose. A match preserves their wording without
proving their truth. A source mismatch means the reader needs the pinned
files. Check the checkout and local changes
before interpreting any results. A new ABI needs a fresh review of the
layouts, callbacks and policy.

## Read a pointer contract

Take `guillotine_set_access_list`. For two entries with three keys in the
first and none in the second, the host must supply two aligned 40-byte
records and 96 readable key bytes for the first entry. The second record
can use a null key pointer with count zero. Both records and all keys stay
stable through return.

| Path | Mode | Extent | Meaning |
| --- | --- | --- | --- |
| `handle` | `borrow` | `1` | A live EVM token from this library |
| `entries` | `read` | `count` | Complete initialized AccessListEntryFFI records |
| `entries[].storage_keys` | `read` | `entries[].storage_keys_len` | Each record supplies its own count of 32-byte keys |

Counts are in pointed-to elements. One `[20]u8` means 20 bytes. One
`[*]u8` output slot holds a pointer. Each `[]` ranges over the elements
of its parent, including in the corresponding count expression. Missing
optional parents have no children to visit. Positive array counts require
storage. Some callers can receive a diagnostic for malformed input outside
this domain. The [foreign slice checks](foreign-regions.md) cover specific
null and zero-length paths separately.

The LP64 contract requires a live, correctly aligned allocation for each
nonempty span. Multiplying its count by the element size must fit in
`usize`, and adding the byte extent to the base address must give at most
`2^64` in mathematical integers. A `write` span grants exclusive access
and must be separate from every other active span. Some output records
also have inputs. For example, initialize `options.struct_size` before
`guillotine_get_execution_options`. Only read output fields known to have
been initialized.

## Track loans and releases

- **EVM handles.** Initialize before creation. Use the live token from
  the issuing library, never its numeric value as an address. Destroy
  once or retire through cleanup. Keep callback state alive until all
  outstanding calls have returned. A bytecode token has its own constructor
  and destructor. Neither token can stand in for an EVMC VM.
- **Transactions.** Keep each input and its parents stable for the call.
  This includes the chain envelope, every worker's transaction inputs,
  access lists and keys, blob hashes, optional fee and authorizations.
  The contract supplies only the specified ranges. A proof that reads
  [additional padding](evmc-regions.md) has to establish it separately.
- **Owned outputs.** `release` transfers the exact original allocation
  or token once after all users finish. Return a result, block result
  or state dump with the matching free function. Return its nested
  descriptors intact, including any empty placeholders and the original
  error string through its first NUL. Nested release paths travel with
  their parent. Calling a separate free on such a child violates the
  contract. For bytecode analysis the host owns the writable descriptor
  and returns the arrays together with `evm_bytecode_free_analysis`.
- **Other buffers.** Give a nonempty `guillotine_get_code` copy back to
  `guillotine_free_code` with its exact base and length. A nonempty
  `guillotine_free_output` requires a separate transfer for that function.
  `EvmResult.output` carries no such authorization. Borrow the thread-local
  diagnostic only until the next failure on that thread or thread exit.

## Callback direction matters

The [C state table](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/callback_host_db.zig#L14-L72)
is an input record during construction. The host must keep installed
`callback` functions and their context usable for every later invocation.
Each callback respects the argument ranges for that invocation. For
example, `get_code` reports a size on query and initializes exactly the
reported prefix on copy. V2 also requires `has_storage`, which receives
a borrowed list of excluded keys and initializes one boolean on success.

The [EVMC v12 tables](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/src/evmc_types.zig#L88-L197)
run in both directions. Each factory entry includes the host's obligations
when using the returned VM's `execute`, `get_capabilities`, `set_option`
and `destroy` methods. These are indirect calls outside the 77 direct
exports. Use the original receiver. Keep option strings readable through
an in-bounds NUL. The execution contract covers the message, code,
optional host table and its 16 functions, context, callback output ranges
and result release. The [digest extension](https://github.com/evmts/guillotine/blob/2cf86f4ffcdb82a450870753c1ccde5cf079e673/sdks/c/include/evmc_guillotine.h)
adds the caller's exact-code digest obligation when applicable.

This profile excludes callback reentry on the same receiver. It assumes
only foreign actions and supplied data at the boundary. It gives no
evidence about actual host compliance, callback implementations, binary
layout at runtime, registry lifetime management, internal allocation,
cache preservation, worker scheduling or VM correctness. A Zig caller
inside Guillotine must establish its own obligations even when it calls
a function that is also exported.

## Methods on a returned VM

The EVMC [library receipt](air-access.md#both-guillotine-library-compilations)
has an `evmcMethods` section. It matches slots 3 through 6 of the
returned VM to `destroy`, `execute`, `get_capabilities` and `set_option`.
Both factories have the same external policy. The alias forwards the
first factory's result. The installation claims start with a live,
writable success object and require defined writes to disjoint fields.

On this build, `get_capabilities` returns 1 without reading the receiver
or changing memory or the event trace. This theorem starts at valid AIR
entry. A caller must still establish the ABI, the receiver's identity and
lifetime and the current function in the slot. Zag leaves dispatch open.
The remaining three method bodies, the allocation, the lifetime of the
enclosing VM and the release callbacks remain open as well. These internal
obligations cannot be discharged by assuming the host calls a named slot.

V12 records the factory's projection of a 56-byte VM field at offset
zero in a 96-byte parent on this build. The inverse projections in
`destroy`, `execute` and `set_option` match that field. For each one,
`parentFactories` checks the layout against the constructor separately.
A caller must use the original live field. A copied table with identical
function pointers cannot satisfy this condition. Host compliance and
the internal lifetime of the containing object remain separate duties.

In `guillotine_evmc_execute_with_code_hash`, the null receiver path
returns early. `parentRequirements` records the branch and the unique
value reaching the inverse. Kernel replay checks the tag and the join.
This leaves the calls on the null path and the remainder of the wrapper
subject to their own verification. The receipt gives no internal caller
the host's promise of an original live receiver.
