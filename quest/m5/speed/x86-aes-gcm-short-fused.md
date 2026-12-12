# [L] x86_64 fused single-reduction short-message AES-GCM

## Goal

Replace serial single-block encryption and three separate GHASH reductions on short x86_64 AES-GCM messages (under 256 B) with a fused single-reduction path (VAES+VPCLMULQDQ where available, parallel SSE AES-NI otherwise), dropping Vale from `VaesAvx2` if the fused path beats it on Zen 3 and Arrow Lake, while keeping proofs and constant-time checks intact.

Non-goals: changing bulk (>= 256 B) kernels or public APIs.

## Plan

Decided 2026-12-09 (maintainer, `/quest-plan`):
- ✅ Fused single-reduction short-message AES-GCM under 256 B on x86_64 (rejected: Drop).
- ✅ Keep Lean proofs green in the same PR so `aes{128,256}-gcm/*` never loses its `✓` in `BENCHMARKS.md` (rejected: land speed first and defer Lean proofs to m4).

Why:
- On `Avx512` and `VaesAvx2`, `rind/src/low/x86_64/aes_gcm.rs` currently falls back to SSE `by8` below 256 B. Below 128 B, `by8` encrypts blocks one at a time in a serial loop (`blocks_iter`) and executes three separate GHASH passes and GF(2^128) reductions (`ghash.add(aad)`, `ghash.add(cipher_inout)`, `ghash.add_lengths`). On the CPU tiers table in `BENCHMARKS.md`, `quic-64B` and `quic-128B` opens currently sit at 1.00-1.02x.
- `GhashTable::VaesAvx2` currently keeps a second, 128-byte `AvxKernel` (Vale) solely for `< 256 B` opens.

Implementation:
- Add a one-pass fused short path in `rind/src/low/x86_64/aes_gcm.rs` (mirroring aarch64's `short()` aggregation strategy, with `y0` and counter blocks encrypted in parallel and AAD, ciphertext, and the length block accumulated into one GF(2^128) reduction per group):
  - On `Avx512`: use VAES and VPCLMULQDQ with masked loads/stores for partial AAD and payload (benchmarking 512-bit ZMM vs 256-bit YMM on `fedora` Zen 5 and CI's Granite Rapids/EPYC runners, keeping whichever wins across sizes without over-fitting).
  - On `VaesAvx2`: use 256-bit YMM VAES and VPCLMULQDQ for `[y0, ctr+1, ...]` and aggregated GHASH.
  - On `Clmul` and `Avx` (AES-NI without VAES): parallelize `y0` and counter blocks across XMM registers and fold AAD, ciphertext, and lengths into one PCLMULQDQ reduction. On `Avx`, `by8` currently covers seals under `AVX_VALE_SEAL_FROM` (129 B) while Vale handles opens and longer seals; time the fused SSE path against Vale on `< 256 B` `Avx` opens and seals and update `vale()`'s `Avx` thresholds only where the fused path wins.
- Measure paired `swole bench` runs at 32 B, 64 B, 128 B, 192 B, and 240 B (with 0 B and 13 B AAD, seal and open, AES-128/192/256) on Zen 5 (`fedora`), Zen 3 (`nixos`), Arrow Lake P- and E-cores (`desktop`), and a non-VAES tier.
- If the fused path beats Vale's `< 256 B` opens on Zen 3 and Arrow Lake, remove `AvxKernel` from `GhashTable::VaesAvx2` (shrinking `GhashTable` by 128 B) and simplify `vale()` dispatch accordingly.
- Update `proofs/Rind/X86_64/AesGcm*.lean` (and any new SIMD intrinsic models tested against the CPU), `admin/ctgrind`, `admin/ct-sde` (`ct_sde_aes*_gcm` and `ct_sde_aes_gcm_vaes_avx2`), `paths_match`, `counter_wraps`, and `ALGORITHMS.md` in the same PR.

## Related

- [Mobile Zen 5 measures its 512-bit kernels and both core types](/quest/m5/speed/zen5-mobile-512.md) - measures Zen 5 short-record 512-bit vs 256-bit dispatch
- [Specialize aead::Key Ops dispatch by CPU tier and key size](/quest/m5/speed/aead-key-ops-specialization.md) - eliminates invariant per-call enum dispatch above the short path
