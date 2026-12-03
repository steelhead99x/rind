# [M] armv7's vpaes-to-bsaes key conversion is proven

## Goal

`vpaes_encrypt_key_to_bsaes` is proven on the AArch32 model to transform a schedule in `vpaes_schedule n ks` form into the round-key layout `bsaes_ctr32_encrypt_blocks` reads, with secret-independent control flow and memory accesses (`_SAFE`).

## Plan

Split from [neon-aes](/quest/m5/verified-armv7/neon-aes.md) after [kixel-ai/rind#1296](https://github.com/kixel-ai/rind/pull/1296) (decided 2026-12-02, maintainer, [comment](https://github.com/kixel-ai/rind/pull/1296#issuecomment-7331652643)).

- Reuse `vpaes_ctr32_mc` (`proofs/hol-light/armv7/vpaes_ctr32.ml`), which already contains `vpaes_encrypt_key_to_bsaes` and `_vpaes_convert_consts` (called once at setup by `NeonKey::new` in `rind/src/low/arm/vpaes_armv7.rs`).
- State the postcondition in terms of plain FIPS 197 round keys `ks` in the exact byte/word layout `_bsaes_key_convert` expects, so [neon-aes-bsaes-ctr](/quest/m5/verified-armv7/neon-aes-bsaes-ctr.md) assumes plain round keys rather than vpaes's transformed representation. Align that exact layout definition with `neon-aes-bsaes-ctr` before fixing either theorem.
- Prove secret-independent control flow and memory access (`memaccess_inbounds` and `events`, per [the armv7 epic's conventions](/quest/m5/verified-armv7/README.md#aarch32-assembly-proofs)), treating the key schedule as secret.
- Replay `admin/prove hol-light armv7`.

## Related

- [neon-aes-bsaes-ctr](/quest/m5/verified-armv7/neon-aes-bsaes-ctr.md) - agrees on the bsaes round-key schedule layout
- [neon-aes-gcm-lean](/quest/m5/verified-armv7/neon-aes-gcm-lean.md) - composes this proof in Lean

## Closes

- [#1366](https://github.com/kixel-ai/rind/issues/1366)
