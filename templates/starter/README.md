# Can one example tell which way we turned?

From this directory, run `zag run main.zag`. Expect
`Two half turns landed on zero.` Then run `zag check main.zag`. Look for
`WrapsForward` and `kernel replay accepted 1`.

1. Change `return position +% distance;` to `return position -% distance;`
   in **main.zag**. Try `zag run main.zag` again. It still passes. Half a turn
   backwards lands in exactly the same place.
2. Run `zag check main.zag`. The claim should fail. From position 0, a step
   of 1 would now take us to 4294967295 instead of 1. Look for `.op = .sub`
   in `zag reflect main.zag`.
3. Restore `+%` and check again. You can also leave `zag watch main.zag`
   running while you edit either file. Stop it with Ctrl-C.

**Counter.zag** describes addition modulo a power of two. To reuse it,
copy it next to another Zag program, capture your two-input counter in
`proof comptime` and pass its `code` entry and width to `Counter.wraps`.
The claim concerns the captured block model. It says nothing about the
linker, the machine or the call to `puts`. Only run code you trust.
