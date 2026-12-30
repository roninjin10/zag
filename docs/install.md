# Install Zag for one user

Use a native arm64 shell on Apple Silicon with macOS 15 or newer. Install
Python 3.12+ and Apple Command Line Tools (`xcode-select --install`).
Check with `python3 --version` and `cc --version`. Only build trusted code.
The installer uses your chosen Python, writes under the selected prefix
and leaves your profile, machine settings and projects alone. No sudo.

## From the public repository

Clone Zag over HTTPS without a GitHub account or SSH key. If you already
have a clean checkout, start with the installer command in its root.

```sh
git clone https://github.com/roninjin10/zag.git
cd zag
python3 tools/install.py
"$HOME/.local/bin/zag" version
"$HOME/.local/bin/zag" doctor
```

Or use `python3 tools/install.py --prefix "$HOME/Zag tools"` and the printed
launcher path. You can move the **whole prefix** with its `bin` and `lib`
directories. Leave Python and the toolchains installed. If Python moves,
run the installer again with the new Python. Use absolute launcher paths or
add the bin directory to your shell profile once, for example
`export PATH="$HOME/.local/bin:$PATH"`. Use that line in the current shell
too if you want to type just `zag` right away.

## Prerequisites and diagnosis

* **Zig 0.17.1** is required. Extract the macOS aarch64 distribution so
  `$HOME/.local/opt/zig-0.17.1/zig` and its adjacent `lib` exist. An existing
  mise install under `$MISE_DATA_DIR/installs/zig/0.17.1` (default
  `~/.local/share/mise/installs/zig/0.17.1`) works too.
* **Lean 4.35.0** is the proof backend. With elan, run
  `elan toolchain install leanprover/lean4:v4.35.0` once. No default switch
  is needed. Zag finds it in `$ELAN_HOME/toolchains` (default
  `~/.elan/toolchains`). Or extract the arm64 release so
  `$HOME/.local/opt/lean-4.35.0/bin/lean` exists. Only the checker needs it.
  Run, ordinary build and reflect work without it.
* **Tool selection** uses the first direct executable on PATH, then the
  local directories above when the command is absent or a recognized shim.
  Keep the entire distributions intact. Zag skips tool manager proxies that
  could trigger a download. With a conflicting version, use the corrected
  PATH printed by `zag doctor`, or put the actual release directory first,
  e.g. `export PATH="$HOME/.local/opt/zig-0.17.1:$PATH"`. The doctor prints
  the selected paths and versions. Check that these are the ones you intended.
* **Optional AIR** requires a patched Zig of the same version. Stock Zig
  handles this entire starter. See `docs/compiler.md` in a full
  checkout to build the patch. Put its `install/bin` first on PATH and run
  `zag doctor --air` to require a successful export and decode.

Install prerequisites separately before going offline. Zag itself needs
no package manager, login or download. The doctor runs the native sample
and checks its claim in a temporary directory. Expect `kernel replay accepted 1`
and `Ready`. A nonzero exit means a check failed. If only Lean is missing
you can start with the native command and add proof checking later.

## The first five minutes

From a folder where you keep projects, choose a new path or an empty
directory. Even a hidden file prevents initialization.

```sh
zag init counter
cd counter
zag run main.zag
zag check main.zag
```

Expect `Two half turns landed on zero.` and `kernel replay accepted 1`.
Change `position +% distance` to `position -% distance` in `main.zag`.
Run both commands again. The sample still works but the proof fails at
`WrapsForward`. One half turn looks the same in either direction.
Inspect `.op = .sub` with `zag reflect main.zag`. Restore `+%` and check
again. Edit the reusable specification in `Counter.zag` with
`zag watch main.zag` running. Stop with Ctrl-C. Everything you author
here is Zag. Replay checks the captured block model, with the compiler,
ABI and native execution left as assumptions.

## Keep learning offline

Run `zag guide` for [the walkthrough](learn.md), `zag guide authoring` for
[proof combinators](authoring.md) and `zag guide projects` for [working
with existing Zig](projects.md). Use `zag guide --path` to locate the
installed Markdown and source links. Try `zag init packet --example packet`,
then `zag check packet/main.zag`. Once installed, all the example projects
in the walkthrough work offline with stock Zig.

## Private offline handoff

From a clean checkout at the desired commit, run
`python3 tools/package.py ../zag.tar.gz`. Keep the printed full revision
and SHA-256. For a self-contained handoff, run
`python3 tools/package.py --preview ../preview` with a new output directory.
This creates the archive, checksum, first-use guide and a ZIP containing
those same three files. Extract the ZIP in a fresh location, then follow
its `START-HERE.md`. The archive contains the driver, compiler, runtime libraries,
tool pins, example projects, installer and offline guides from that commit. It excludes
Git history, caches, development tests and third-party tools.

Receive the archive and matching `.sha256` file from a trusted source.
Compare with the expected digest from the sender. In a fresh directory
containing just those files run

```sh
shasum -a 256 -c zag.tar.gz.sha256 &&
  tar -xzf zag.tar.gz &&
  python3 zag/tools/install.py
"$HOME/.local/bin/zag" version
"$HOME/.local/bin/zag" doctor
```

Require `zag.tar.gz: OK` before extracting and the expected commit in the
version output. A checksum detects a changed file. It cannot authenticate
its sender. No Git checkout is required on the receiving end.

## Upgrade, roll back or remove

Run the new installer with the **same prefix**. It stages the new revision,
checks its version and switches the launcher. Recheck your existing projects
with `zag doctor` and `zag check main.zag` in each project. Regenerate build
receipts at fresh paths. Your sources and earlier revisions stay in place.
To switch back, use `python3 tools/install.py --rollback` from either setup
directory and restore the old tool versions. Run doctor and recheck.

Use `python3 tools/install.py --uninstall` to unlink the managed launcher.
Pass the same `--prefix DIR` for each operation if you changed the default.
After inspecting the retained files, remove only Zag's `DIR/lib/zag`
directory if you no longer need any versions. Remove your optional shell
profile line if it served only Zag. Keep shared toolchains and projects.
