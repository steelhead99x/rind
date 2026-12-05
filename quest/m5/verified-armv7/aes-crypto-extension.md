# [L] armv7's crypto-extension AES and GHASH routines are constant-time

## Goal

The crypto-extension tier's AES and GHASH routines have HOL Light theorems that their control flow and memory accesses depend on no secret, alongside the functional proofs that already compose into `aes_gcm_new_spec`.

## Plan

- State a `_SAFE` theorem for each routine with `aarch32/proofs/consttime.ml`'s tactics, as `proofs/hol-light/armv7/ct_compare_bytes.ml` and `ct_compare_16.ml` do: `aes_hw_set_encrypt_key` and `aes_hw_set_decrypt_key` (`aes_hw_set_key.ml`), `aes_hw_encrypt`, `aes_hw_decrypt`, `aes_hw_ctr32_encrypt_blocks`, `aes_hw_cbc_encrypt`, `gcm_init_v8`, and `gcm_ghash_v8`. Take each `_CORRECT` theorem's frame and nonoverlapping premises. The trace is a function of the public inputs alone: the addresses, the block count, the key length the round count stores, CBC's direction, SP, `pc`, and the return address. List the buffers, the key schedule, the IV, the table, the stack arguments, and the frame in `memaccess_inbounds`.
- The loops branch only on the block count and the round count. Follow the looping-routine pattern `vpaes_ctr32.ml`'s `VPAES_CTR_LOOP_SAFE` and `VPAES_CTR32_ENCRYPT_BLOCKS_SAFE` and `chacha_armv4.ml`'s round theorems set, and reuse the `_CORRECT` proofs' per-key-length split.
- Restate the trace theorems of the five routines AES-GCM calls beside `Rind/Armv7/AesHw.lean`'s and `GhashV8.lean`'s axioms (the decrypt-key, decrypt, and CBC ones go with [aes-crypto-extension-modes](/quest/m5/verified-armv7/aes-crypto-extension-modes.md)'s restatements), as [neon-aes-gcm-lean](/quest/m5/verified-armv7/neon-aes-gcm-lean.md) does for the NEON tier, and update `proofs/README.md` and the `aesv8_armx.rs` and `ghashv8_armx.rs` module docs.

## Related

- [armv7's NEON AES](/quest/m5/verified-armv7/neon-aes.md) covers the tier without the crypto extension.
