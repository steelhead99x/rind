# [M] armv7's x25519_NEON has a secret-independent trace proof

## Goal

BoringSSL's `x25519_NEON` (SUPERCOP's `neon2`), which armv7 runs for X25519 shared secrets on CPUs with NEON, is proven on the AArch32 model to branch and access memory independently of the scalar and point (`_SAFE` theorem), and the proof and constant-time docs are updated to match.

## Plan

Follow-up from [kixel-ai/rind#1254](https://github.com/kixel-ai/rind/pull/1254) (armv7's X25519 functional proof), deferred by maintainer decision on 2026-12-02 ([comment](https://github.com/kixel-ai/rind/pull/1254#issuecomment-7331760392)). Today `proofs/hol-light/armv7/x25519_neon.ml` proves `X25519_NEON_SUBROUTINE_CORRECT` functionally only, and `low::arm::curve25519::neon_matches_dalek` checks constant time empirically under ctgrind.

- Add an `X25519_NEON_SUBROUTINE_SAFE` theorem (modeled on `proofs/hol-light/armv7/ct_compare_16.ml`'s `CT_COMPARE_16_SAFE` and `aarch32/proofs/consttime.ml`): the AArch32 model's `events` depend only on `res`, `scalar`, `point`, `pc`, `returnaddress`, and `stackpointer`, and `memaccess_inbounds` holds every access within the three buffers and the 832 bytes below `sp`.
- Follow the functional proof's block structure (`X25519_NEON_CORE`: prologue/clamp, unpack, ladder init, 255-bit masked-swap ladder under one invariant, 12-round inversion, freeze), checking first whether `DISCHARGE_SAFETY_PROPERTY_TAC` discharges the 255-bit ladder loop directly.
- Because `x25519_NEON` aligns its frame down to 32 bytes, write the frame wrapper by hand following `X25519_NEON_SUBROUTINE_CORRECT` and [the armv7 epic's conventions](/quest/m5/verified-armv7/README.md#aarch32-assembly-proofs).
- Remove "its constant time is not proven" from `proofs/README.md`, `proofs/Rind/Armv7/Curve25519.lean`, `rind/src/low/arm/curve25519.rs`, and `ALGORITHMS.md`, and update `TESTING.md`'s constant-time column for `x25519_NEON`. Update [the armv7 epic's README](/quest/m5/verified-armv7/README.md) to drop the deferred-trace note.
- Replay `admin/prove hol-light armv7` and `admin/prove lean`.

## Closes

- [#1304](https://github.com/kixel-ai/rind/issues/1304)
