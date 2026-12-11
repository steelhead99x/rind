# [L] Compose ARMv7 ML-KEM key generation, encapsulation, and decapsulation proofs

## Goal

ARMv7's ML-KEM-512, ML-KEM-768, and ML-KEM-1024 key generation, encapsulation, and decapsulation paths (including public API key parsing and serialization; armv7 stubs `mlkem768_vg`, so encapsulation runs the same portable polynomial arithmetic + armv7 Keccak as keygen and decapsulation) are proven against FIPS 203 in Lean over the ARMv7 SHA-3/SHAKE contracts, shared construction proof, and portable polynomial arithmetic proof, and armv7 coverage is recorded in `benchmarks/verified.toml` once every tier and contract is checked.

## Plan

Follow-up from [kixel-ai/rind#1308](https://github.com/kixel-ai/rind/pull/1308) (ARMv7 Keccak). Neither the construction's proof (`proofs/Rind/X86_64/MlKemApi.lean` and the files below it, on x86_64 and aarch64) nor the portable arithmetic's proof (`proofs/Rind/X86_64/MlKemPortable*.lean`, on x86_64 without AVX2) composes ML-KEM-768 on ARMv7, and `admin/prove` does not yet translate `mid::mlkem` or `low::generic::mlkem_poly` for armv7.

- Extend `admin/prove`'s armv7 Aeneas extraction to cover `mid::mlkem`, `low::generic::mlkem_poly`, and the public ML-KEM-512/768/1024 API entry points (key parsing, serialization, keygen, encapsulation, decapsulation).
- Apply [ARMv7 Keccak](/quest/m5/verified-armv7/keccak.md)'s SHA-3 and SHAKE contracts to the shared ML-KEM construction proof (`proofs/Rind/X86_64/MlKem*.lean`) over the portable polynomial arithmetic proof (`proofs/Rind/X86_64/MlKemPortable*.lean`), covering rank-2, rank-3, and rank-4 parameter sets, composing the sampler lemmas that hold without `Halts` ([kixel-ai/rind#1740](https://github.com/kixel-ai/rind/pull/1740), `proofs/Rind/X86_64/MlKemSample.lean`) for strict `✓`.
- Pin every axiom in `proofs/Rind/Armv7/Axioms.lean` (`#bv_axioms` and fresh Lean kernel replay), verify all armv7 CPU tiers (integer and NEON Keccak), update `proofs/README.md`, and record armv7 ML-KEM coverage in `benchmarks/verified.toml`.

## Required

- [keccak](/quest/m5/verified-armv7/keccak.md) - ARMv7 Keccak-f[1600], SHA-3, and SHAKE contracts

## Closes

- [#1378](https://github.com/kixel-ai/rind/issues/1378)
