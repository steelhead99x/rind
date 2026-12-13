# [L] armv7's AES block, AES-CTR, and AES-CBC rows earn the ✓

## Goal

`benchmarks/verified.toml` carries armv7 entries for the AES block and AES-CTR row (`cipher::Aes`, `cipher::AesCtr`, and AES header protection) and the AES-CBC row, so the report's armv7 cells show the ✓: `cipher::Aes`, `AesCtr`, `AesCbcEncryptingKey`, and `AesCbcDecryptingKey` are proven on armv7 down to every tier's routines, as x86_64's and aarch64's `Rind/<Arch>/AesModesApi.lean` prove theirs.

## Plan

Found by [kixel-ai/rind#1856](https://github.com/kixel-ai/rind/pull/1856): an armv7 entry names no CPU feature (`admin/bench-report`'s `CPU_FEATURES` has none for armv7), so it needs every tier proven, and two pieces besides NEON's CBC decryption are missing.

- **The cipher API.** armv7's translation (`admin/prove`'s `extract_armv7`) starts at `mid::aes::Aes`, `low::arm::aes_ctr::apply`, and `low::arm::aes_cbc`, so nothing composes `AesCtr` or the CBC keys (padding included) over `Rind/Armv7/AesModes.lean`. `cipher::Aes` re-exports `mid::aes::Aes`, which `AesModes.lean`'s `aes_new` and `aes_encrypt_block` already prove on both assembly tiers, so it lacks only the portable tier below. Translate the rest for armv7 and write `Rind/Armv7/AesModesApi.lean` from x86_64's, as `admin/prove` already writes armv7's `AesGcmApi.lean`, over `AesModes.lean`'s `aes_ctr_apply_spec`, `aes_cbc_encrypt_spec`, and `aes_cbc_decrypt_spec`.
- **No NEON.** `low::portable::aes_ctr::apply`, `aes_cbc::encrypt` and `decrypt`, and `AesDecKey::decrypt_block` are opaque in `Rind/Armv7/FunsExternal.lean`. Prove them over the 32-bit `aes_nohw.rs` configuration, whose key schedule, encryption, and `ctr32` `Rind/Armv7/AesNohw*.lean` already prove; decryption's `decrypt_batch` (the inverse S-box circuit and InvMixColumns) is new. [x86-no-aesni](/quest/m3/verified/x86-no-aesni.md) proves the same Rust in x86_64's 128-bit configuration; share what carries over.
- Then widen `ModeKeyIs`, `ModeDecKeyIs`, and `RunsAesAsm` in `AesModes.lean` to the portable tier, as `Rind/Armv7/AesGcm.lean`'s `RunsAesGcm` covers all three, and add the two `verified.toml` entries with their proof strings and links.

## Required

- [NEON AES-CBC decryption](/quest/m3/verified-armv7/neon-aes.md) - the NEON tier's CBC decryption, which the AES-CBC cell needs

## Related

- [x86-no-aesni](/quest/m3/verified/x86-no-aesni.md) - the same portable modes in x86_64's configuration
