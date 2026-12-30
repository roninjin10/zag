# Zag private preview

Commit `@REVISION@`

SHA-256 of `zag.tar.gz` is `@SHA256@`.

This is a development preview for approved users. Keep it private. No
public distribution license is included. Only build trusted projects.

## Prerequisites

Use a native arm64 shell on Apple Silicon macOS 15 or newer. Install
Python 3.12+, Apple Command Line Tools, Zig 0.17.1 and Lean 4.35.0 before
going offline. Place the actual binaries on PATH. The extracted
`zag/docs/install.md` also lists supported local tool directories. The
toolchains are separate installations subject to their own terms. No Git
checkout, credentials, patched compiler or proof language setup is needed
once these tools are installed.

Check your versions before installing. For binaries directly on PATH,
compare the output of these commands with the right column.

| Command | Expected result |
| --- | --- |
| `uname -m` | `arm64` |
| `sw_vers -productVersion` | 15 or newer |
| `python3 --version` | Python 3.12 or newer |
| `xcode-select -p` and `cc --version` | A developer directory and Apple clang |
| `zig version` | `0.17.1` |
| `lean --version` | Lean 4.35.0 |

If Zig or Lean is managed by a shim, use `zag doctor` in the sequence
below for those two version checks. It can find installed toolchains
without triggering a download. If it reports a mismatch, use its suggested
PATH and rerun `zag doctor` before creating the project.

## Your first checked program

Compare the digest to one from a trusted sender. A checksum alone cannot
authenticate the sender. In a fresh directory containing these three files,
run the following commands. If a command fails, stop and read its diagnostic.

```sh
shasum -a 256 -c zag.tar.gz.sha256 &&
  tar -xzf zag.tar.gz &&
  python3 zag/tools/install.py --prefix "$PWD/tools" &&
  export PATH="$PWD/tools/bin:$PATH" &&
  zag version &&
  zag doctor &&
  zag init counter &&
  zag build counter/main.zag --checked -o app --record app.json &&
  ./app
```

Expect `zag.tar.gz: OK`, the revision above, `Ready`, `kernel replay accepted 1`
and `Two half turns landed on zero.` Try the change in `counter/README.md`.
Use `zag check counter/main.zag --against app.json` to recheck the original.
Checked builds require fresh output paths.

## Go further offline

Use `zag guide` or open [the walkthrough](zag/docs/learn.md). Start in a
fresh working directory for its examples. Use the same shell so that
`zag` stays on PATH. Try `zag init packet --example packet` followed by
`zag check packet/main.zag`. Try `zag guide pixel` for a [worked heap proof](zag/docs/pixel.md).
The [projects guide](zag/docs/projects.md)
shows how to attach proofs to ordinary Zig without changing the module.
The [author guide](zag/docs/authoring.md) covers the API. The
[installation guide](zag/docs/install.md) explains upgrade and removal.

Each theorem concerns selected functions under a chosen execution model.
It assumes the compiler and native environment. The walkthrough lists
the supported subset, limitations and notices. This archive excludes
third-party project code and external toolchains.
