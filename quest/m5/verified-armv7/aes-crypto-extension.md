# [XL] armv7's crypto-extension AES and GHASH are proven

## Goal

The crypto-extension tier's AES and AES-GCM paths are proven against FIPS 197 and SP 800-38D, with the mode glue using the same contracts as the other tiers.

## Plan

- Prove the encrypt and decrypt key schedules and block calls in `low/arm/aesv8_armx.rs` for the supported key widths. Lift the block contracts to the CTR32 and CBC routines the Rust wrappers call, including in-place operation, tails handled by Rust, and public traces.
- Prove the GHASH table setup and update calls in `low/arm/ghashv8_armx.rs`, including the table's byte order and the PMULL representation of field multiplication. Restate the contracts as `GhashFor` and the AES equivalents for the hardware key types.
- Prove that `AesGcm::new` with the crypto extension constructs an `Hw` key with `PartsFor` its `Arm`. Extend `RunsAesGcm` and `aes_gcm_new_spec` in `Rind/Armv7/AesGcm.lean`. Check the extracted bytes and admitted axioms, and update verification entries when all tiers a row represents are proven.

## Related

- [armv7's NEON AES](/quest/m5/verified-armv7/neon-aes.md) covers the tier without the crypto extension.
