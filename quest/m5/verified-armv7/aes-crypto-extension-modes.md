# [L] armv7's crypto-extension AES block, AES-CTR, and AES-CBC APIs are proven

## Goal

On an armv7 CPU with the crypto extension, armv7's AES block (`mid::aes::Aes`, used by QUIC header protection), AES-CTR (`low::arm::aes_ctr::apply`), and AES-CBC (`low::arm::aes_cbc`, `AesHwDecKey`) APIs are proven against FIPS 197 and SP 800-38A in Lean over the crypto-extension HOL Light theorems.

Non-goal: the NEON tier's AES-CTR and AES-CBC modes, which remain in [neon-aes](/quest/m5/verified-armv7/neon-aes.md).

## Plan

Follow-up from [kixel-ai/rind#1294](https://github.com/kixel-ai/rind/pull/1294), which proves aws-lc's `aesv8-armx` and `ghashv8-armx` routines functionally in HOL Light (`proofs/hol-light/armv7/aes_hw_*.ml`, `gcm_{init,ghash}_v8.ml`) and composes the crypto-extension tier of `AesGcm` in Lean (`Rind/Armv7/AesHw.lean`, `GhashV8.lean`, `hw_partsFor`), leaving the block, CTR, and CBC API compositions unproven.

- Extend `extract_armv7` in `admin/prove` to reach the AES modes API (as `extract` does for x86_64's `AesModesApi`), and declare the `AesHwDecKey` and `AesHwKey::cbc_encrypt` wrappers in `proofs/Rind/Armv7/FunsExternal.lean`.
- Restate `AES_HW_SET_DECRYPT_KEY_SUBROUTINE_CORRECT`, `AES_HW_DECRYPT_SUBROUTINE_CORRECT`, and `AES_HW_CBC_{ENCRYPT,DECRYPT}_SUBROUTINE_CORRECT` (and the `_SAFE` trace theorems `AES_HW_SET_DECRYPT_KEY_SAFE`, `AES_HW_DECRYPT_SAFE`, and `AES_HW_CBC_ENCRYPT_SAFE`, which covers both directions) beside `proofs/Rind/Armv7/AesHw.lean`'s axioms, matching `Rind/X86_64/AesModesLow.lean`, and prove `aesv8_decrypt` over `aesv8_dec_key_schedule` equals Vale's inverse cipher (`Rind/Aes.lean`'s `eqInvRounds_foldl` and `invKeys_reverse`).
- Compose `low::generic::ctr::blocks` over `aes_hw_ctr32_vale` (checking counter wrap and tail handling at the Rust boundary) and compose the CBC wrappers (checking in-place operation and next-IV writeback) reusing `Rind/AesModesBytes.lean`'s `cbc_encrypt_chain` and `cbc_decrypt_chain`.
- Check extracted bytes, `#bv_axioms`, and fresh kernel replay. Mark rows in `benchmarks/verified.toml` only once every armv7 tier they represent (including NEON and constant-time proofs) is proven.

## Related

- [Crypto-extension traces](https://github.com/kixel-ai/rind/pull/1564) - proved the routines' `_SAFE` trace theorems; restate the decrypt-key, decrypt, and CBC ones in the module docs here
- [neon-aes](/quest/m5/verified-armv7/neon-aes.md) - covers the NEON tier's AES block, CTR, and CBC modes

## Closes

- [#1465](https://github.com/kixel-ai/rind/issues/1465)
