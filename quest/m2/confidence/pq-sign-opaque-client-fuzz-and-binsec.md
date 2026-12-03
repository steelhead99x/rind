# [M] BINSEC checks AES-GCM's GHASH on aarch64

## Goal

`admin/ct-binsec` finishes AES-GCM on aarch64, the CPUs without the crypto extension that run aws-lc's NEON GHASH, in a scheduled run's 480 s, so `ct_binsec_aes_gcm` runs on every backend and `AUDIT.md` no longer lists it as unchecked.

## Plan

[kixel-ai/rind#1232](https://github.com/kixel-ai/rind/pull/1232) measured it on aarch64: AES, CTR (`ct_binsec_aes`), and `gcm_init_neon` on a secret key (`ct_binsec_ghash_init`) finish in seconds, but `gcm_ghash_neon` times out on a single secret block, with no solver query: BINSEC stalls building terms from its 24 8-bit `pmull` per block ([UPSTREAM.md](/UPSTREAM.md), "BINSEC stalls on aws-lc's NEON GHASH"). Splitting regions by key size or direction, or shortening the message, changes nothing, so the fix is to stop BINSEC exploring that routine or to make the exploration cheap:

- **Stub it as a contract** (`CONTRACTS` in `admin/ct-binsec`, as it does verified-garbage's ML-KEM): aws-lc's routine has no s2n-bignum `_SAFE` theorem, so first plan its Lean leakage contract (`proofs/Rind/Aarch64/`), then stub `gcm_ghash_neon` with it, so BINSEC checks the Rust that calls it with public pointers. `VgMlKem768Ct` is an axiom only because it restates a theorem verified-garbage proves; no upstream theorem covers this routine, so the contract must be proven of the emitted routine (or restate one pinned upstream) before the stub is enabled, or BINSEC would pass on the trust of an unproven axiom.
- **Or cheapen the exploration**: give `admin/ct-binsec` a smaller stub for the 8-bit `pmull` of secret operands (like its `tbl` and `cnt` stubs), if BINSEC then finishes; measure with the `neon_ghash` harness of [kixel-ai/rind@c83ba96f0](https://github.com/kixel-ai/rind/blob/c83ba96f0/rind/src/test/binsec.rs) (`ct_binsec_ghash_1`, which [the PR](https://github.com/kixel-ai/rind/pull/1232)'s squash drops).

Then restore `ct_binsec_aes_gcm` on aarch64 (its `#[cfg(not(rind_backend = "aarch64"))]`), update the BINSEC cells in `TESTING.md`, `AUDIT.md`, and `AUDIT-SCOPE.md`, and drop the UPSTREAM.md entry if the stall is gone.

The maintainer settled the scoping on 2026-12-01 ([PR comment](https://github.com/kixel-ai/rind/pull/1232#issuecomment-7328050676)): this quest stays as the home for aarch64 BINSEC of AES-GCM's GHASH; trying the `pmull` stub inside that PR and dropping aarch64 AES-GCM from BINSEC were both rejected.

## Waiting

- Maintainer: how should `admin/ct-binsec` get past aws-lc's `gcm_ghash_neon` on aarch64?
  - Lean leakage contract, then stub it (Recommended) - the repo's rule for non-`_SAFE` assembly, as for verified-garbage's ML-KEM, and it makes the check independent of BINSEC's term building.
  - Cheaper lift of the 8-bit `pmull` in `admin/ct-binsec` - small if BINSEC then finishes, but each try costs a 25 to 60 minute dispatch and the terms may not shrink.
