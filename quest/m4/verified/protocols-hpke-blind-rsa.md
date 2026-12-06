# [M] HPKE and Blind RSA are proven

## Goal

HPKE (RFC 9180 over X25519, P-256, and P-384 with HKDF and AES-GCM/ChaCha20-Poly1305) and Blind RSA (RFC 9474) earn `benchmarks/verified.toml`'s strict `✓` in Lean via Aeneas on x86_64 and aarch64, composing directly on top of rind's already-proven primitives.

## Plan

Decided 2026-11-28 (maintainer, `/quest-plan`): ✅ group HPKE and Blind RSA into one quest independent of the `ristretto255 + hash-to-curve` foundation, since both build directly on already-proven KEM/ECDH, HKDF, AEAD, and RSA primitives (rejected: one quest per protocol; one combined umbrella quest).

- **HPKE (`rind/src/high/hpke.rs`)**:
  - Translate `high/hpke.rs` through Aeneas to Lean and prove `LabeledExtract`, `LabeledExpand`, `KeySchedule`, `SetupBaseS`, `SetupBaseR`, `Context::seal`/`open`, `Context::export`, and single-shot `seal`/`open` against RFC 9180 (including sequence-number overflow refusal and nonce XOR calculation).
  - Compose with `X25519.lean`, `P256.lean`, `P384.lean`, `Hkdf.lean`, `AesGcmApi.lean`, and `ChaCha20Poly1305.lean` (and P-521 / PQ HPKE once `/quest/m4/verified/p521.md` and `/quest/m4/protocols/hpke-pq.md` land).
- **Blind RSA (`rind/src/high/blind_rsa.rs`)**:
  - Translate `high/blind_rsa.rs` through Aeneas to Lean and prove `Blind`, `BlindSign`, `Finalize`, and `Verify` (all four RSABSSA-SHA384-PSS modes, randomized and deterministic, PSS and PSSZero) against RFC 9474 over `RsaPublic.lean`, `RsaPrivate.lean`, `RsaPss.lean`, and `Sha512.lean`, including blinding-factor coprimality and unblinding inversion (`safegcd` / modular inverse).
- Pin top-level HPKE and Blind RSA theorems in `proofs/Rind/{X86_64,Aarch64}/Axioms.lean`, document all proven suites in `proofs/README.md`, and add `benchmarks/verified.toml` entries for the existing `admin/bench-report` `OPERATIONS` rows (`blind-rsa2048-*` and HPKE `X25519`/`AES-128-GCM`; register additional HPKE suite rows first if badging them).

## Required

- [RSA signing, decryption, and key generation are proven](/quest/m4/verified/rsa-sign.md) - proves the underlying x86_64 RSA private operation and PSS encoding that Blind RSA composes over
- [RSA verification and signing are proven end to end on aarch64](/quest/m4/verified/rsa-aarch64-end-to-end.md) - instantiates `MontProducts` and `RsaPrivate` on aarch64 for Blind RSA's aarch64 `✓`

## Related

- [HPKE supports ML-KEM and hybrid KEMs](/quest/m4/protocols/hpke-pq.md) - adds PQ KEM suites to HPKE
- [P-521 is proven](/quest/m4/verified/p521.md) - extends HPKE `✓` to `DHKEM(P-521, HKDF-SHA512)`
