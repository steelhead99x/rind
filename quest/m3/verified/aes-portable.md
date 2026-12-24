# [M] Register the portable backend's AES proofs

## Goal

Publish the portable backend's AES proofs in `benchmarks/verified.toml`, on both
32-bit and 64-bit targets. The `Portable` and `Mcu` translations already prove
`cipher`'s AES keys, block, CTR and CBC APIs, one-shot and incremental AES-GCM,
AES QUIC header protection, and AES key wrap through the exported API, as
[AES](/proofs/docs/aes.md) describes.

## Plan

Decided 2026-12-22 (maintainer, `/quest-import`): ✅ build on the shared `u32`
lane proofs on both widths. Incremental sealing's rows are
[their own quest](/quest/m3/verified/gcm-sealer.md).

- Register the measured portable operations in `benchmarks/verified.toml`: CTR,
  CBC, AES-GCM, header protection and key wrap. New theorem roots need a full
  `admin/prove lean`. Apply the
  [composition rule](/quest/m2/verified/README.md#composition-rule) to both
  translations. `Rind/{Portable,Mcu}/Axioms.lean` already pin each API theorem's
  axioms.
- List each target's AES modules the rows rest on in `admin/lean-reviewed`.
  AES-GCM opening and key unwrap also rest on `Rind/Portable/Compare.lean`, a
  hand model that `admin/lean_foundations.py` holds at `?`.
