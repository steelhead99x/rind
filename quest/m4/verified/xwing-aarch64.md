# [S] X-Wing is proven on aarch64 without the SHA3 instructions

## Goal

The three X-Wing report rows earn the ✓ on aarch64 CPUs without SHA3 instructions, where rind runs its own ML-KEM construction for all three operations.

## Plan

- Compose the X-Wing construction with the shared `high::kem` model (`Rind/X86_64/KemModel.lean`) and ML-KEM-768's API theorems (`Rind/X86_64/MlKemApi.lean`, `Rind/Aarch64/MlKemEncaps.lean`). `Rind/Aarch64/XWing.lean`'s `xwing_*` theorems state the X-Wing-specific methods over ML-KEM-768 contracts (`KeygenHolds`, `PublicHolds`, `FromBytesHolds`, `EncapsHolds`, `CiphertextHolds`, `DecapsHolds`) that this quest discharges. Prove generation, seed import/export (including an all-zero seed), cached public-key access, encapsulation and decapsulation for `XWing`. Keep this public-wrapper theorem parametric in the component contracts so the later x86_64 and aarch64 instantiations reuse it. `Rind/X86_64/MlKemKem.lean` proves `keygen_mitigated_fips` and `decaps_mitigated_fips` on both targets, and `Rind/Aarch64/MlKemEncaps.lean` proves `encaps_mitigated_fips` and `parse_mitigated_fips`; for those two, derive `NoVgEncaps` from this CPU tier. Use `Rind/X86_64/MlKemApi.lean`'s proven wrappers and key-accessor lemmas to carry the key invariant to the parsed and cached forms.
- Discharge the remaining calls with the aarch64 X25519 and SHA-3 proofs. SHAKE256 and SHA3-256 both run on this tier. The CPU feature selects the implementation. Pin the three concrete theorems in the aarch64 axiom ledger.
- Check the paths timed in `rind-bench/benches/xwing.rs`. They include generating the cached public key, reparsing the public key on encapsulation, and parsing the ciphertext on decapsulation. Record exactly this tier and the inherited sampling conditions in `benchmarks/verified.toml` and `proofs/README.md`, then regenerate the report. TLS's `X25519MLKEM768` uses a different combiner.
