# [XL] armv7's bitsliced AES-CTR is proven

## Goal

`bsaes_ctr32_encrypt_blocks` (with `_bsaes_key_convert` and `_bsaes_encrypt8_alt`) is proven on the AArch32 model against FIPS 197 and `aes_ctr32_block` (`proofs/hol-light/armv7/aes_ctr32_spec.ml`) for in-place runs of 8 or more blocks (as `NeonKey::ctr32` / `bsaes_blocks` calls it), with secret-independent control flow and memory accesses (`_SAFE`).

## Plan

Split from [neon-aes](/quest/m5/verified-armv7/neon-aes.md) after [kixel-ai/rind#1296](https://github.com/kixel-ai/rind/pull/1296) (decided 2026-12-02, maintainer, [comment](https://github.com/kixel-ai/rind/pull/1296#issuecomment-7331652643)).

- `proofs/hol-light/armv7/bsaes_ctr32.ml` extracts `_bsaes_decrypt8..bsaes_ctr32_encrypt_blocks`, and `BSAES_ENCRYPT8_CORE_CORRECT` proves `_bsaes_encrypt8_alt` from 0x7e0 to `bx lr` against `aes_fips_cipher` (`armv7/aes_cipher_spec.ml`). Its preconditions: `q0` to `q7` the blocks and `q9` round key 0 as `bsaes_round_key`, `q8 = .LREVM0SR`, `r5 = word (n + 1)`, `r6 = .LSR`, `r4` a frame `base` holding key r + 1's planes `EL j (bsaes_transpose (REPLICATE 8 (bsaes_keyd (EL (r + 1) ks))))` at `base + 128 * r + 16 * j` for r < n and `bsaes_last_key (EL (n + 1) ks)` at `base + 128 * n`. It returns `word_bytereverse (aes_fips_cipher n c_m ks)` in q0, q1, q4, q6, q3, q7, q2, q5.
- Prove `_bsaes_key_convert` (0xe30 to `bx lr`, entered with `r4` at the schedule, `r5 = word (n + 1)`, `r12` at the frame): it stores round key 0 as `word_bytereverse`, then n times the eight `vtst.8` planes of `bsaes_perm bsaes_m0 (word_bytereverse k)`, with `vmvn` on planes 0, 1, 5, and 6 (the xor with 0x63), and returns `q15 = word_bytereverse (EL (n + 1) ks)` and `q7` = 0x63 in each byte. A lemma per plane takes `simd16 aarch32_tst` to `EL j (bsaes_transpose (REPLICATE 8 x))`. For the growing frame, reuse `vpaes_blocks_num`, `VPAES_BLOCKS_SNOC`, and `VPAES_READ_BLOCKS`, moved from `vpaes_encrypt.ml` and `vpaes_ctr32.ml` to a shared file so `bsaes_ctr32.ml` need not load the vpaes proofs, and with them the lane lemmas both files now prove (`BSAES_WORD_EQ_BYTES`, `BSAES_USIMD16_LANES`, `BSAES_BYTEREVERSE_LANES`, `BSAES_FIPS_LANES`, and their `vpaes_encrypt.ml` twins `VPAES_WORD_EQ_BYTES`, `USIMD16_LANES`, `BYTEREVERSE_LANES`, and `FIPS_SHIFT_ROWS_LANES`, `FIPS_SUB_BYTES_LANES`, and `FIPS_MIX_COLUMNS_LANES`).
- Prove `bsaes_ctr32_encrypt_blocks` from 0x11b0: the frame at `r12 = r9 - 128 * (n + 1) + 96`, where `r9` is the 16-byte counter save below the prologue's 96 bytes of pushes (`r9 = entry sp - 112`), so the frame ends at `r9`; the last key's xor with `q7` (`bsaes_last_key`) and round key 0 put back in `bsaes_round_key` form; the batch loop's `vadd.i32` counters, in `bsaes_round_key` form, applying `BSAES_ENCRYPT8_CORE_CORRECT` with `AARCH32_BIGSTEP_TAC`; and the 1 to 7 block tail's compare chain.
- Take the round keys in `bsaes_schedule n ks` form (`proofs/hol-light/armv7/bsaes_schedule.ml`: FIPS 197 round key j at byte 16 * j as `bsaes_round_key`, each 32-bit word little-endian) and, as a separate precondition, `word (n + 1)` at byte 240, both of which `VPAES_ENCRYPT_KEY_TO_BSAES_FIPS197_SUBROUTINE_CORRECT` in `vpaes_encrypt_key_to_bsaes.ml` proves `NeonKey::new`'s conversion writes; `BSAES_ROUND_KEY_WORDS` gives each word.
- Prove secret-independent control flow and memory access (`memaccess_inbounds` and `events`, per [the armv7 epic's conventions](/quest/m5/verified-armv7/README.md#aarch32-assembly-proofs)), treating round keys, counter blocks, and plaintext as secret.
- Update `proofs/README.md`, `ALGORITHMS.md`, `AUDIT.md`, `AUDIT-SCOPE.md`, and `low::arm::vpaes_armv7`'s module doc, which now name only the eight-block core as proven.
- Replay `admin/prove hol-light armv7`.

## Related

- [neon-aes-gcm-lean](/quest/m5/verified-armv7/neon-aes-gcm-lean.md) - composes this proof in Lean

## Closes

- [#1367](https://github.com/kixel-ai/rind/issues/1367)
