# [S] rind's library tests rebuild incrementally under mbx

## Goal

After an edit to a rind primitive, `just check` through mbx rebuilds rind's library test binary incrementally, so the warm edit-to-test loop no longer waits on a from-scratch compile of it.

## Plan

Measured on 2026-11-29 (Apple M5 Pro, mbx 1.31.0, a body edit to `rind/src/mid/chacha20poly1305.rs`): after [warm-rust-edit](https://github.com/kixel-ai/rind/pull/1209), the warm `just check` takes about 25 s. Rind's lib-test unit is its critical path, at 14-17 s, while the rlib and the nine scoped integration tests finish within 8 s.

mbx forces `CARGO_INCREMENTAL=0` and gives an edited workspace crate private incremental state instead ("learned incremental"), but not this unit, for two reasons:

- It skips any compile above opt-level 0, since rustc's local ThinLTO rewrites the previous session in place (mbx's `docs/incremental.md`). `test-fast` is opt-level 1. `lto = "off"` in `[profile.test-fast]` lifts that: rind's rlib then compiles incrementally (4 s to 2-3 s).
- On macOS in the dev shell, it bypasses the unit as `unportable-native-link`, even with `lto = "off"` or `MBX_INCREMENTAL=1`, and that bypass also skips learned incremental. `mbx explain` names the cause: mbx cannot identify the nixpkgs Apple SDK the shell sets through `SDKROOT` and `DEVELOPER_DIR` under `/nix/store`, so it cannot identify the link either.

The link was the only other obstacle (measured 2026-11-29, mbx 1.31.0, seconds for the unit on successive edits after a prime, with `lto = "off"`):

| Setup | Edits | mbx |
| --- | --- | --- |
| macOS, dev shell (Nix apple-sdk) | 9.4, 9.5, 9.4, 9.3 | `unportable-native-link` |
| macOS, Nix SDK variables unset (Xcode SDK) | 10.6, 6.2, 2.0 | learned incremental |
| fedora, dev shell | 11.8, 3.0 | learned incremental |

So on Linux, `lto = "off"` alone already gets the unit learned incremental; macOS needs mbx to change. [jdx/mr-boxington#1039](https://github.com/jdx/mr-boxington/discussions/1039) proposes either giving a unit whose link it cannot identify private incremental state anyway, or identifying a `/nix/store` Apple SDK by its store path.

The same unit built incrementally by plain Cargo, outside mbx, rebuilds in 3 s instead of 14 s. But plain Cargo's whole warm `just check` took 36-46 s, slower than mbx's 25 s, so measure the whole loop before and after, not the unit alone, and check what `lto = "off"` costs rind's test run times.

Add `lto = "off"` to `[profile.test-fast]` and measure the whole loop on both hosts, once mbx covers the unit on macOS or as soon as the Linux gain alone is worth landing.

## Waiting

- jdx/mr-boxington: a reply to, or a release implementing, [discussion #1039](https://github.com/jdx/mr-boxington/discussions/1039), which asks mbx to give rind's lib-test unit learned incremental on macOS in a Nix dev shell, where the nixpkgs Apple SDK makes mbx bypass its link as `unportable-native-link`. Check the discussion and mbx's release notes; then rerun `mbx explain test --profile test-fast -p rind --lib --no-run` after an edit, with `lto = "off"` in `[profile.test-fast]`, inside the dev shell on macOS.

## Related

- [Shared build cache in the dev shell](/quest/m2/mbx-dev-shell.md) - puts mbx in the dev shell, where this loop then runs
