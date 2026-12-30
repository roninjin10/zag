# Verify existing Zig source

To check one top-level function, use `zag check app.zig --function next`.
For an ordinary Zig file with function exports, run
`zag check app.zig --policy ownership` or supply an external policy for
pointer inputs. The [ownership guide](ownership.md) explains the checks
across direct calls. Use the driver below to prove a loop property.

Start with [main.zag](../examples/project/main.zag) and
[Budget.zag](../examples/project/Budget.zag). These can live outside the
application. The example's [public module](../examples/project/src/packet.zig)
re-exports [a regular Zig function](../examples/project/src/detail/bytes.zig)
and embeds a message. The export in the driver supplies the C ABI entry
point. The byte loop runs in the existing Zig source.

Use the installed `zag` in an empty working directory. With a checkout,
first put the checkout root on PATH. The following moves the proof files
out of the ordinary Zig tree.

```sh
out=$(mktemp -d)
zag init "$out/app" --example packet
mv "$out/app/main.zag" "$out/app/Budget.zag" "$out/"
zag build "$out/main.zag" --zig-root "$out/app" --checked -o "$out/packet"
"$out/packet"
```

Expect one proof and `Packet copied.`. The checker stores SHA-256 digests of
all referenced local runtime files under `zig_inputs` in the receipt. Names
are relative to the Zig root, which defaults to the directory of the driver.
Local proof libraries always resolve relative to their importer under the
driver's directory. The installed `@import("zag/ByteLoop")` is separate.
A receipt records both local and installed library identities.

The runtime loader follows literal `@import("file.zig")`, `.zon` imports and
`@embedFile("asset")` relative to each importing module. It freezes a copy
of the dependency graph before compiling and compares the inputs again
before publishing. Even unused literal imports must resolve. The profile
supports Zig's installed standard library, builtin and root. Keep local
references inside the selected root without symlinks. The virtual root
filename `unit.zig` is reserved. Package maps, build.zig configuration,
C imports, computed paths and paths with escapes are outside this profile.
The toolchain installation, including its standard library, is trusted.

A normal public function often lowers to one direct forwarding call.
Zag recognizes this only when the private callee, argument types and
order, and return value exactly match, with no extra instructions.
The receipt's `forwarding` field names the traversed bodies. The modeled
blocks and fuel describe the final body. Call overhead and ABI behavior
are outside the model. Inline functions may instead expose their bodies
directly. Other calls remain unsupported in the block interpreter. The checked object also contains
ordinary application code outside the selected exports. Its presence
does not extend the scope of a theorem.

For CI, use `check --json` or `build --checked --json` and test the process
exit status. A successful result contains `status`, `claims`, `receipt`,
`seconds`, `artifact` and `artifact_sha256`. Check failures return a nonzero
status with an error message. A timeout reports unknown. Use a fresh
output directory and retain the local receipt with the source revision.
`--against` compares the model and object inputs before running a new
proof. It does not certify linker output or transitive system libraries.

## Compare ordinary and checked builds

With the packet project above, compare the linked executables directly.

```sh
zag build "$out/main.zag" --zig-root "$out/app" -o "$out/plain"
cmp "$out/plain" "$out/packet"
codesign --verify "$out/packet"
```

Expect silent success with the tested Apple linker. Both paths run
`cc unit.o -o program` in their private workspaces. Output paths are
assigned after linking. This keeps the linker arguments identical even
when the chosen destination directories differ. The checked path still
replays the proof before linking and never replaces an existing output.

A Mach-O file contains a UUID and an ad hoc signature alongside the
instructions. Differences in linker paths can affect these fields even
for byte-identical input objects. The comparison checks the complete
files on one toolchain. It cannot establish equivalence across toolchains
or prove that the generated code preserves the execution model.

## Fail a check and repair the policy

In the scratch folder from the command above, change the cost of writing
a byte from three to four while keeping the original five-unit invariant.

```sh
sed -i '' 's/add(z.num(3))/add(z.num(4))/' "$out/Budget.zag"
zag build "$out/main.zag" --zig-root "$out/app" --checked -o "$out/revised"
test ! -e "$out/revised"
```

The check must fail. `Budget.zag` should be named in the diagnostic for
the induction step. Restore agreement between the observation and the two
effects, then check again.

```sh
sed -i '' 's/mul(z.num(5))/mul(z.num(6))/' "$out/Budget.zag"
zag build "$out/main.zag" --zig-root "$out/app" --checked -o "$out/revised"
"$out/revised"
```

Expect one accepted claim and the same message. The earlier executable
remains at `$out/packet`. The gate never replaces a prior build. If two
builds request the same path, a collision fails and leaves the winning
artifact intact.

## Check a project in CI

Pass an explicit list of drivers to check them in order. For example, this
command checks two projects in a new working directory.

```sh
zag init counter
zag init packet --example packet
zag check counter/main.zag packet/main.zag --json
```

The exit code is zero only when every driver passed. The JSON report has
one aggregate `status` and an ordered `checks` array. Every element includes
`file` and the individual check result. A failed proof does not prevent the
next driver from reporting its own result. If an observed input changes
while a later check runs, the previous result is marked stale. Use stable
sources in CI. The before/after comparison cannot observe a transient edit
that was reverted during the run.

Each driver gets a new workspace and replay. List only entry files,
excluding proof libraries. A shared `--zig-root` applies to all drivers.
Otherwise each driver uses its own directory. To emit objects, compare
a receipt or gate an executable, check the specific driver separately.
