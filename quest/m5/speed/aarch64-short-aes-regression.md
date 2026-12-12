# [S] Bisect Apple silicon slowdown on short aarch64 AES-GCM seals

## Goal

Bisect the `8008a0744..f5a6f4784` Apple silicon slowdown on short `aes{128,256}-gcm/32B` seals (and confirm whether `quic-header-protection/aes*` shares the cause), recovering the ~4 ns regression if caused by code layout, toolchain, or an indirect change, or documenting the cause if external.

## Plan

Decided 2026-12-07 (maintainer, `/quest-import`): ✅ bisect and fix if internal (rejected: closing because rind stays ~3.5x faster than `aws-lc-rs` with no report gap).

- PR [#1480](https://github.com/kixel-ai/rind/pull/1480) measured `aes128-gcm/rind/32B` rising from 10.3 ns (`8008a0744`) to 14.0 ns (`f5a6f4784`) and `aes256-gcm/rind/32B` from 11.3 to 15.1 ns on `mini` (M5 Pro) across two quiet reserved-core runs, with `kixtop` (M4) showing a similar shift from its 0.4 Criterion baseline while `aws-lc-rs` and `nixos` (Zen 3) did not move.
- `git diff 8008a0744..f5a6f4784` confirms zero runtime Rust edits to `rind/src/low/aarch64/aes.rs`, `aes_gcm.rs` (AES-128/256 paths), `mid/aes.rs`, `aead/quic.rs`, or `low/entry.rs` (#1253 changed only VG AES-192 and large VG tables; #1634 changed only ChaCha20-Poly1305; `flake.lock` bumped `nixpkgs` and `rust-overlay` while `rust-stable` stayed 1.98.1). Treat #1253/#1634 as candidates, not attribution.
- Bisect on `mini` on a reserved core with interleaved runs using the same harness and toolchain (`admin/bench-report collect --host mini --match 'aes128-gcm/.*/32B|aes256-gcm/.*/32B|quic-header-protection/aes'`), keeping `aws-lc-rs` and a longer message size as controls.
- Once the exact boundary commit is isolated, inspect emitted code/alignment/dispatch before deciding the fix, and reconcile with PR [#1426](https://github.com/kixel-ai/rind/pull/1426) if QUIC header protection shares the root cause. Keep any proven routine's bytes and proof claims intact.

## Related

- [AES header protection on Apple silicon matches aws-lc-rs](/quest/m5/speed/aarch64-quic-header-protection.md) - tracks the `quic-header-protection/aes*` gap on `mini`

## Closes

- [#1676](https://github.com/kixel-ai/rind/issues/1676)
