# [L] armv7's NEON AES-GCM is composed in Lean

## Goal

`proofs/Rind/Armv7/AesGcm.lean` proves that `AesGcm::new` on an armv7 CPU with NEON (and without the crypto extension) keys `.Neon a` with `PartsFor` its `Arm<NeonKey, NeonTable>` and extends `RunsAesGcm` and `aes_gcm_new_spec` to that tier, and `gcm_init_neon` and `gcm_ghash_neon` have HOL Light `_SAFE` trace proofs.

Non-goal: standalone AES block/CTR and AES-CBC decryption (`NeonDecKey`), which remain in [neon-aes](/quest/m5/verified-armv7/neon-aes.md).

## Plan

Split from [neon-aes](/quest/m5/verified-armv7/neon-aes.md) after [kixel-ai/rind#1296](https://github.com/kixel-ai/rind/pull/1296) (decided 2026-12-02, maintainer, [comment](https://github.com/kixel-ai/rind/pull/1296#issuecomment-7331652643)).

- Add HOL Light `_SAFE` secret-independent trace theorems over the existing extractions in `proofs/hol-light/armv7/gcm_init_neon.ml` and `gcm_ghash_neon.ml` (following [the armv7 epic's conventions](/quest/m5/verified-armv7/README.md#aarch32-assembly-proofs)), and restate them beside `proofs/Rind/Armv7/GhashNeon.lean`'s functional axioms (`neon_new_ghashFor` already supplies `PartsFor`'s table field).
- Restate the functional and constant-time HOL Light theorems for `NeonKey::new`, `encrypt_block`, and `ctr32` (from `vpaes_encrypt.ml`, `vpaes_ctr32.ml`, and the three required quests) as Lean axioms and check them with `#bv_axioms` in `proofs/Rind/Armv7/Axioms.lean`.
- Prove `NeonKey::ctr32`'s split between bsaes (`bsaes_blocks`) and vpaes (`add32`) computes the run's CTR, then compose `NeonKey` + `NeonTable` into `RunsAesGcm` and `aes_gcm_new_spec`.
- Update `ALGORITHMS.md`, `proofs/README.md`, and `rind/src/low/arm/vpaes_armv7.rs`'s module doc. Add armv7's AES-GCM cells to `benchmarks/verified.toml` only once every armv7 tier AES-GCM represents (portable, NEON, and crypto extension) has both functional and constant-time proofs.

## Required

- [neon-aes-key-schedule](/quest/m5/verified-armv7/neon-aes-key-schedule.md) - `NeonKey::new`'s vpaes schedule and vpaes `_SAFE` traces
- [neon-aes-bsaes-convert](/quest/m5/verified-armv7/neon-aes-bsaes-convert.md) - `NeonKey::new`'s vpaes-to-bsaes conversion
- [neon-aes-bsaes-ctr](/quest/m5/verified-armv7/neon-aes-bsaes-ctr.md) - bitsliced `ctr32` for runs of 8+ blocks

## Related

- [aes-crypto-extension](/quest/m5/verified-armv7/aes-crypto-extension.md) - the crypto-extension tier also required before marking armv7 AES-GCM in `verified.toml`

## Closes

- [#1368](https://github.com/kixel-ai/rind/issues/1368)
