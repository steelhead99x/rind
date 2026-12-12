# [M] ML-DSA streaming Signer/Verifier and expanded PKCS#8 key loading are proven

## Goal

`rind::ml_dsa`'s incremental streaming API (`Signer` and `Verifier`, hashing a message across arbitrary `update` chunk boundaries) and expanded secret-key loading (`KeyPair::from_secret_key` and `KeyPair::from_pkcs8` for expanded and seed-plus-expanded encodings) are proven in Lean via Aeneas against FIPS 204 and `Rind/Der/Keys.lean` on x86_64 (AVX2+) and aarch64, closing the hot-tier ML-DSA API gaps left outside `m1/tls-pq-proofs`.

## Plan

Decided 2026-12-11 (maintainer, `/quest-plan`): ✅ add a dedicated `m1` quest for ML-DSA's remaining hot-tier public API surface (streaming `Signer`/`Verifier` and expanded PKCS#8 `from_secret_key`) alongside PQ constant-time proofs and HPKE-PQ (rejected: leaving streaming and expanded-key ML-DSA unproven).

- **Streaming `Signer` / `Verifier` (`rind/src/mid/mldsa.rs`, `rind/src/high/signature/ml_dsa.rs`)**:
  - Prove that initializing `MuHasher` / `Signer` / `Verifier`, calling `update` on any list of byte slices, and finalizing produces the exact FIPS 204 `μ` (`H(tr || M')`) of the concatenated message (`List.flatten`), and that signing/verifying through `Signer`/`Verifier` matches `MlDsaSignApi` and `MlDsaApi`.
- **Expanded secret-key and PKCS#8 loading**:
  - Prove `mid::mldsa::KeyPair::from_secret_key` and `high::signature::ml_dsa::KeyPair::from_pkcs8` (seed-only, expanded-only, and both-present forms per `draft-ietf-lamps-dilithium-certificates`) decode canonical DER via `Rind/Der/Keys.lean`, validate length, coefficient bounds, and seed-vs-expanded consistency, and yield a key pair meeting `MlDsaKeyPair`'s invariant.
- Pin the new top-level theorems in `proofs/Rind/{X86_64,Aarch64}/Axioms.lean` and document coverage in `proofs/README.md`.

## Related

- [TLS 1.3's post-quantum operations earn the strict ✓](/quest/m1/tls-pq-proofs/README.md) - proved one-shot ML-DSA signing and verification
- [ReuseCache's ownership invariant takes a value predicate](/quest/m1/reuse-cache-owns-predicate.md) - strengthens the cached key-expansion invariant shared with ML-DSA
