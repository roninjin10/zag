# Bootstrap verification, 29 December 2026

Apple M3 Max, arm64 macOS 27.2.1, Python 3.14.4, Zig 0.17.1, Lean 4.35.0. The tested source tree before adding this record was `16bd0b26e44ba5a361b2f82831b047dd2e716fa9`.

- `python3 tests/check.py` passed ten groups. It compared 17 byte-copy inputs including the zero-length case and two guard bytes with a real shared library, plus 25 arithmetic inputs. It also tested cancellation, stale source and compiler identity, mutations, the object gate, rejection of unsupported instructions, axiom use, native decision shortcuts and admission holes.
- `python3 tests/air.py` passed with the pinned patched compiler and the stock compiler for comparison. Five claims replayed and the object matched the ordinary build. Its SHA-256 was `ebc9a93173f757c8c4dcc14cf79597623d66e0caaf14fdec431e9cec2ae2c530`. A mismatched source digest, branch into an unvisited payload, changed bound, changed operation, unsupported operation and stock compiler lacking the exporter all failed.
- The [README](../README.md) first-success commands were rehearsed from an isolated source archive of the initial bootstrap, including its sixth example claim. All six claims replayed and the ordinary and gated objects had SHA-256 `27d5f6d9571599ae6bb503536db5cf775f9c7af3fe35221fff5fe252727ebfad`. The rehearsal was assisted by preinstalled tools. The AIR build used an already available pinned Zean checkout and the steps now collected in `tools/build-air`. The initial compiler build encountered a missing shared Zig maker executable. A private global cache fixed it and is part of the recipe.
- The original negative tests exposed a compiler identity change from the invocation counter, an unused parameter caught before Lean, a non-reduced proposition in a decision test and a proof admission caught at elaboration. The suite now distinguishes those stages and exercises fresh kernel audit separately.

## Starter latency

`python3 tests/bench.py -n 7` measured end-to-end wall time for separate CLI processes using installed toolchains and a warm system cache. The Lean phases ran with two threads and fresh proof workspaces. Every check included replay. There were no timeouts.

| Operation | Median | p95 | Maximum |
| --- | ---: | ---: | ---: |
| Stock-backed Zag object build | 177 ms | 178 ms | 178 ms |
| Change greeting and reflect | 178 ms | 179 ms | 179 ms |
| Full starter check | 2595 ms | 2652 ms | 2652 ms |

With seven samples the p95 is the maximum. This is a smoke measurement. It does not establish a 150 ms edit budget, a subsecond check, a speedup from summaries, performance against direct Zig or the proposed 40-function gate.

## Independent onboarding

**Passed unaided on 29 December 2026.** An independent agent followed the [README at the tested revision](https://github.com/roninjin10/zag/blob/e3ca6bf88952490ee2138696ce5031d43ec77b50/README.md) from a fresh clone with empty build caches, the tools listed above and no private project hints. The agent bypassed a host Git rule that rewrote SSH URLs to HTTPS for the clone process only and selected the documented prerequisites on `PATH`.

The starter printed `Hello, Zag!`. The first check took 2.76 seconds and reported `kernel replay accepted 5`. The gated object linked and ran, and the receipt recheck passed. Adding the documented `Cost.lean` policy without compiler changes raised the replay count to six. The gated object and the ordinary objects built before and after the policy change were byte-identical, all with SHA-256 `27d5f6d9571599ae6bb503536db5cf775f9c7af3fe35221fff5fe252727ebfad`.

The rehearsal excluded the optional patched compiler rebuild. No registry publication or prior version exists. Upgrade and post-release rehearsals are inapplicable. No release-readiness claim is made.
