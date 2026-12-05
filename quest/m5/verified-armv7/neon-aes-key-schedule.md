# [L] armv7's vpaes key schedule and constant-time traces are proven

## Goal

`vpaes_set_encrypt_key` is proven on the AArch32 model to write `vpaes_schedule n (FIPS 197 key expansion of key)` for 128-, 192-, and 256-bit keys, and `vpaes_set_encrypt_key`, `vpaes_encrypt`, and `vpaes_ctr32_encrypt_blocks` each have a `_SAFE` theorem proving their control flow and memory accesses depend on no secret.

## Plan

Split from [neon-aes](/quest/m5/verified-armv7/neon-aes.md) after [kixel-ai/rind#1296](https://github.com/kixel-ai/rind/pull/1296) proved `vpaes_ctr32_encrypt_blocks` functionally (decided 2026-12-02, maintainer, [comment](https://github.com/kixel-ai/rind/pull/1296#issuecomment-7331652643)). Coordinate with open draft [kixel-ai/rind#1455](https://github.com/kixel-ai/rind/pull/1455), which has already started `vpaes_set_encrypt_key.ml` (AES-128 loop + trace and AES-192/256 expansion helpers) against `neon-aes.md`.

- Reuse `vpaes_ctr32_mc` (`_vpaes_consts..vpaes_ctr32_encrypt_blocks` in `proofs/hol-light/armv7/vpaes_ctr32.ml`), which already contains `vpaes_set_encrypt_key` and all its helpers (`_vpaes_key_preheat`, `_vpaes_schedule_core`, `_vpaes_schedule_192_smear`, `_vpaes_schedule_round`, `_vpaes_schedule_low_round`, `_vpaes_schedule_transform`, `_vpaes_schedule_mangle`). Cover all key lengths `NeonKey::new` (`rind/src/low/arm/vpaes_armv7.rs`) accepts (128, 192, 256 bits).
- Add an AES-192 key-expansion spec shared with x86_64/aarch64 unless [aes-crypto-extension](/quest/m5/verified-armv7/aes-crypto-extension.md) ([kixel-ai/rind#1294](https://github.com/kixel-ai/rind/pull/1294)) has already landed one (`aesv8_spec.ml`).
- Prove each round shape (`_vpaes_schedule_round` and its low variant) once using `vpaes_encrypt.ml`'s `vpaes_key` math and compose with `AARCH32_BIGSTEP_TAC`.
- Add secret-independent control-flow and memory-access theorems (`memaccess_inbounds` and `events`, following [the armv7 epic's conventions](/quest/m5/verified-armv7/README.md#aarch32-assembly-proofs)) for `vpaes_set_encrypt_key`, `vpaes_encrypt`, and `vpaes_ctr32_encrypt_blocks`.
- Replay `admin/prove hol-light armv7`.

## Related

- [neon-aes-gcm-lean](/quest/m5/verified-armv7/neon-aes-gcm-lean.md) - composes this proof with bsaes and NEON GHASH in Lean

## Closes

- [#1365](https://github.com/kixel-ai/rind/issues/1365)
