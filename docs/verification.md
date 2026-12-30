# Verification on 29 December 2026

## Zag comptime revision

**Assisted rehearsal.** A fresh clone of
[`8e1dd01`](https://github.com/roninjin10/zag/commit/8e1dd01a820c62d3ebaf3581834f8bd4485c5518)
started with empty Zig local and global caches. The implementing agent used
preinstalled tools, selected the prerequisites on PATH and bypassed the
host's SSH-to-HTTPS rewrite for the clone process. The machine was an
Apple M3 Max with arm64 macOS 27.2.1, Python 3.14.4, stock Zig 0.17.1
and Lean 4.35.0. This was a development check. It does not establish
independent onboarding or release readiness.

The [starter and object gate](../README.md) printed `Hello, Zag!`.
The first proof reported `kernel replay accepted 1` in 2.110 seconds
summed across the three reported phases. Reflection showed `.op = .add`.
Linking, running the gated object, checking the receipt again and comparing
the ordinary and gated objects passed. Both objects had SHA-256
`a26951b241a54c81ced9f40dd0991b52b066decd58e203491640a738764241b6`.
The pinned Guillotine examples replayed three claims. The independent
handoff policy replayed one.

### Coverage

* `python3 tests/comptime.py` passed all ten groups in the clean clone in 79.505 seconds.
  It exercises the author tutorial, external
  policies, generic pricing, guarded transitions, nested edits during
  verification, native samples, erasure, mutation rejection and relational
  induction. The tutorial is extracted from the author guide. It passes
  at the original price, fails with an increased charge, then passes with
  the corrected formula. The earlier generic policy experiment exposed
  a diagnostic name bug. The correction keeps only the module component
  of a specialized type name. A nested edit test also exposed a path
  normalization mismatch for temporary directories, fixed in the watcher.
* Five standalone policy groups and ten compatibility groups passed in
  the regression run. The latter include admission, axiom, stale input,
  watch cancellation and differential execution tests.
* `python3 tests/air.py` passed on the [relational implementation](https://github.com/roninjin10/zag/commit/c7e7ba40096c4da96fcb6563895d475cc741f882)
  with the installed instrumented compiler. The five compatibility claims
  and seven Zag claims replayed. Both gated objects matched the stock
  build with SHA-256 `ebc9a93173f757c8c4dcc14cf79597623d66e0caaf14fdec431e9cec2ae2c530`.
  An incorrect symbolic scalar AIR operator blocked publication. The
  seven Zag claims passed again after the generic diagnostic correction.
  This rehearsal excluded rebuilding the optional compiler.
* The [scope notes](evidence.md) distinguish model agreement, actual
  symbol words, source assumptions and native behavior. No complete
  application or processor was verified.

### Starter latency

Seven wall-clock samples per command from `python3 tests/bench.py -n 7`
on the generic-policy revision, with warm host caches and fresh proof
workspaces. These are smoke measurements on a shared machine.

| Command | Median | Maximum and sample p95 |
| --- | ---: | ---: |
| Object build | 197 ms | 229 ms |
| Reflect a changed greeting | 303 ms | 394 ms |
| Full check with replay | 2692 ms | 2982 ms |

That revision repeated the full check. These results miss the 150 ms
edit and subsecond full-check targets. See the [session measurements](performance.md)
for the newer watch implementation.

## Historical bootstrap

Apple M3 Max, arm64 macOS 27.2.1, Python 3.14.4, Zig 0.17.1, Lean 4.35.0. The tested source tree before adding this record was `16bd0b26e44ba5a361b2f82831b047dd2e716fa9`.

- `python3 tests/check.py` passed ten groups. It compared 17 byte-copy inputs including the zero-length case and two guard bytes with a real shared library, plus 25 arithmetic inputs. It also tested cancellation, stale source and compiler identity, mutations, the object gate, rejection of unsupported instructions, axiom use, native decision shortcuts and admission holes.
- `python3 tests/air.py` passed with the pinned patched compiler and the stock compiler for comparison. Five claims replayed and the object matched the ordinary build. Its SHA-256 was `ebc9a93173f757c8c4dcc14cf79597623d66e0caaf14fdec431e9cec2ae2c530`. A mismatched source digest, branch into an unvisited payload, changed bound, changed operation, unsupported operation and stock compiler lacking the exporter all failed.
- The [original README](https://github.com/roninjin10/zag/blob/16bd0b26e44ba5a361b2f82831b047dd2e716fa9/README.md) first-success commands were rehearsed from an isolated source archive of the initial bootstrap, including its sixth example claim. All six claims replayed and the ordinary and gated objects had SHA-256 `27d5f6d9571599ae6bb503536db5cf775f9c7af3fe35221fff5fe252727ebfad`. The rehearsal was assisted by preinstalled tools. The AIR build used an already available pinned Zean checkout and the steps now collected in `tools/build-air`. The initial compiler build encountered a missing shared Zig maker executable. A private global cache fixed it and is part of the recipe.
- The original negative tests exposed a compiler identity change from the invocation counter, an unused parameter caught before Lean, a non-reduced proposition in a decision test and a proof admission caught at elaboration. The suite now distinguishes those stages and exercises fresh kernel audit separately.

### Starter latency

`python3 tests/bench.py -n 7` measured end-to-end wall time for separate CLI processes using installed toolchains and a warm system cache. The Lean phases ran with two threads and fresh proof workspaces. Every check included replay. There were no timeouts.

| Operation | Median | p95 | Maximum |
| --- | ---: | ---: | ---: |
| Stock-backed Zag object build | 177 ms | 178 ms | 178 ms |
| Change greeting and reflect | 178 ms | 179 ms | 179 ms |
| Full starter check | 2595 ms | 2652 ms | 2652 ms |

With seven samples the p95 is the maximum. This is a smoke measurement. It does not establish a 150 ms edit budget, a subsecond check, a speedup from summaries, performance against direct Zig or the proposed 40-function gate.

### Independent onboarding

**Passed unaided on 29 December 2026.** An independent agent followed the [README at the tested revision](https://github.com/roninjin10/zag/blob/e3ca6bf88952490ee2138696ce5031d43ec77b50/README.md) from a fresh clone with empty build caches, the tools listed above and no private project hints. The agent bypassed a host Git rule that rewrote SSH URLs to HTTPS for the clone process only and selected the documented prerequisites on `PATH`.

The starter printed `Hello, Zag!`. The first check took 2.76 seconds and reported `kernel replay accepted 5`. The gated object linked and ran, and the receipt recheck passed. Adding the documented `Cost.lean` policy without compiler changes raised the replay count to six. The gated object and the ordinary objects built before and after the policy change were byte-identical, all with SHA-256 `27d5f6d9571599ae6bb503536db5cf775f9c7af3fe35221fff5fe252727ebfad`.

The rehearsal excluded the optional patched compiler rebuild. No registry publication or prior version exists. Upgrade and post-release rehearsals are inapplicable. No release-readiness claim is made.
