# [S] X-Wing's decapsulation key wipes every byte on armv7

## Goal

`rind/tests/zeroing.rs`'s `mlkem` test passes on armv7, so the nightly
`coverage` workflow's armv7 tier, which runs it, passes again.

## Plan

- Since [kixel-ai/rind#861](https://github.com/kixel-ai/rind/pull/861) added
  X-Wing, the armv7 tier fails `zeroing::mlkem` on its `check::<XWing>()`
  call: a 4984-byte `DecapsulationKey<XWing>` keeps byte 4980 after drop
  (main's nightly
  [run 46325235411](https://github.com/kixel-ai/rind/actions/runs/46325235411),
  and the same in
  [run 46337581233](https://github.com/kixel-ai/rind/actions/runs/46337581233)).
  The 2026-11-28 nightly, before #861, passed armv7.
- Likely a 32-bit field or padding that `DecapsulationKey`'s `Drop`
  (`rind/src/high/kem.rs`) and X-Wing's private key's own drop leave out,
  such as a pointer or length in its decoded or X25519 part. Reproduce with
  `just armv7` on Linux (best an aarch64 host that runs AArch32 code), then
  wipe the whole value as AGENTS.md requires, not just the reported byte.
