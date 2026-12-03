# [S] X-Wing's decapsulation key wipes every byte on 32-bit targets

## Goal

`rind/tests/zeroing.rs`'s `mlkem` test passes on every 32-bit target that runs it, so `build`'s `i686-windows` job and `coverage`'s armv7 `measure` row pass again.

## Plan

- Since [kixel-ai/rind#861](https://github.com/kixel-ai/rind/pull/861) added
  X-Wing, 32-bit targets fail `zeroing::mlkem` on its `check::<XWing>()`
  call: a 4984-byte `DecapsulationKey<XWing>` keeps byte 4980 after drop.
  - armv7: main's nightly `coverage`
    [run 46325235411](https://github.com/kixel-ai/rind/actions/runs/46325235411)
    (`measure (ubuntu-24.04-arm, armv7)`), and the same in
    [run 46337581233](https://github.com/kixel-ai/rind/actions/runs/46337581233).
  - i686: main's nightly `build`
    [run 46324616672](https://github.com/kixel-ai/rind/actions/runs/46324616672),
    `i686-windows`, `rind\tests\zeroing.rs:700:13: byte 4980 (0xe8) was not cleared after drop`.
  - The 2026-11-28 nightlies, before #861, passed both. 64-bit targets pass.
- Same size, same offset on two 32-bit architectures: likely a 4-byte field
  or padding at the value's end that `DecapsulationKey`'s `Drop`
  (`rind/src/high/kem.rs`) and X-Wing's private key's own drop leave out,
  such as a length, a pointer, or an enum tag in its decoded or X25519 part.
  Reproduce on i686 Linux (`cargo nextest run --target i686-unknown-linux-gnu --test zeroing mlkem`,
  quickest) or with `just armv7`, then wipe the whole value as AGENTS.md
  requires, not just the reported byte.
- Planned 2026-11-30 (`/quest-plan`, unattended) into the
  [nightly-green](/quest/m0/nightly-green/README.md) epic, since it fails
  `build`'s `i686-windows` and `coverage`'s armv7 legs, and the i686 and armv7
  legs gate every release through `release-checks.yml`; it was first planned
  in m2 for armv7 alone.
