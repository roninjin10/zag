# Zag guides

| I want to… | Start here |
| --- | --- |
| Set up Zag | [Install and check the toolchain](install.md) or [upgrade and roll back](install.md#upgrade-roll-back-or-remove) |
| Try a first project | [Run, inspect and prove a program](learn.md) |
| Require memory safety for every entry | [Safe Zag, allocation failure and the trusted boundary](safe.md) |
| Verify production code in Guillotine | [Check unchanged Zig, inspect caller obligations and replay a receipt](regions.md) |
| Ask my agent for a one-off check | [Check ownership and buffer bounds without changing the project](one-off.md) |
| Check ownership across calls | [Track loans, moves and returned references](ownership.md) |
| Check my own Zig code | [Import existing modules and gate a build](projects.md) |
| Write my own rules | [Define a model and prove a loop invariant](authoring.md) |
| Get feedback while editing | [Recheck on save](performance.md) |
| Run checks in CI | [Check multiple files and read the JSON report](projects.md#check-a-project-in-ci) |
| Understand the guarantee | [Supported operations, assumptions and limits](evidence.md) |

## Worked examples

- [Pixel swap](pixel.md) shows how a function can produce the right bytes while accessing a forbidden channel.
- [Guillotine](../examples/guillotine/README.md) proves a copy stays within bounds for every 64-bit length and leaves surrounding bytes unchanged.
- [Memory policies](../examples/policies/README.md) count reads and writes, track live references during arena rollback and compare transaction costs.
- [Advanced proofs](advanced.md) compare two implementations under every modeled memory handler. This example uses the [optional instrumented compiler](compiler.md).

## Development

Run these from the repository root with the [standard tools](install.md#prerequisites-and-diagnosis).
The last command measures latency.

```sh
python3 tests/onboard.py
python3 tests/project.py
python3 tests/flow.py
python3 tests/ownership.py
python3 tests/safe.py
python3 tests/safe_policy.py
python3 tests/pixel.py
python3 tests/session.py
python3 tests/comptime.py
python3 tests/policies.py
python3 tests/check.py
python3 tests/bench.py -n 7
```

[Verification history](verification.md) · [Legacy proof examples](../examples/legacy) ·
[Changelog](../CHANGELOG.md)
