# [M] HPKE (including post-quantum KEMs) is proven

## Goal

`rind::hpke` (RFC 9180 base mode and secret export over X25519, P-256, P-384, and P-521, plus `draft-ietf-hpke-pq`'s ML-KEM-512, ML-KEM-768, ML-KEM-1024, and MLKEM768-X25519/X-Wing, with HKDF-SHA256/384/512 and AES-128/256-GCM or ChaCha20-Poly1305) earns `benchmarks/verified.toml`'s strict `✓` in Lean via Aeneas on x86_64 and aarch64, composing directly on top of rind's proven KEM/ECDH, HKDF, and AEAD theorems without waiting on RSA proofs.

## Plan

Decided 2026-12-11 (maintainer, `/quest-plan`): ✅ split HPKE out of `protocols-hpke-blind-rsa.md` into `m1` so TLS ECH and post-quantum HPKE proofs are not blocked behind RSA signing and aarch64 RSA proofs (rejected: keeping HPKE bundled with Blind RSA; deferring cold-tier PQ proofs).

- Translate `rind/src/high/hpke.rs` through Aeneas to Lean and prove `LabeledExtract`, `LabeledExpand`, `KeySchedule`, `SetupBaseS`, `SetupBaseR`, `Context::seal`/`open`, `Context::export`, and single-shot `seal`/`open` against RFC 9180 and `draft-ietf-hpke-pq` (including sequence-number overflow refusal, nonce XOR calculation, and SHAKE256 labeled derivation for PQ KEMs).
- Compose with `X25519.lean`, `P256.lean`, `P384.lean`, `Hkdf.lean`, `AesGcmApi.lean`, `ChaCha20Poly1305.lean`, `MlKemApi.lean`, and `XWing.lean` (and `P521.lean` for `DHKEM_P521_HKDF_SHA512`).
- Add executable Lean HPKE spec tests in `admin/spec-tests` against RFC 9180, Wycheproof HPKE, and `draft-ietf-hpke-pq` Appendix A vectors.
- Pin top-level HPKE theorems in `proofs/Rind/{X86_64,Aarch64}/Axioms.lean`, document all proven suites in `proofs/README.md`, and add `benchmarks/verified.toml` entries for the existing `admin/bench-report` HPKE rows (and any PQ HPKE rows registered).

## Related

- [No ML-KEM proof of the verified-garbage glue assumes SampleNTT finishes](/quest/m1/tls-pq-proofs/mlkem-halts-glue.md) - removes the remaining `Halts` assumption from ML-KEM-768 VG fallback paths
- [X-Wing is proven on x86_64 and aarch64 with SHA3 instructions](/quest/m1/xwing-tiers.md) - completes the x86_64 and aarch64+SHA3 X-Wing `✓` rows that HPKE composes over
