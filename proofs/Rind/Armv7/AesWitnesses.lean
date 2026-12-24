module
public import Rind.HypothesisWitness
public import Rind.Armv7.AesCtr128
@[expose] public section
open rind.armv7.aes rind.armv7.symmetric

open Aeneas Aeneas.Std Result rind.vale rind.simd
namespace rind.armv7.witness.aes
open low.arm.aesv8_armx (AesHwKey AesHwDecKey)

private abbrev block := Array.repeat 16#usize 0#u8
private abbrev bytes := block.to_slice
private abbrev key := bvs bytes.val
private abbrev words := seqNat8ToSeqNat32LE key
private abbrev nonce := Array.repeat 12#usize 0#u8
-- Enough blocks for the counter mode's minimum and for CBC's tail.
private abbrev blocks := (Array.repeat 8#usize block).to_slice
private theorem valid : KeyLen .AES_128 bytes.length := .inl ⟨rfl, rfl⟩
private abbrev counter := reverseBytesQuad32 (loadBytes block.val)
private theorem iv : loadBytes block.val = reverseBytesQuad32 counter :=
  (reverseBytesQuad32_involutive _).symm

abbrev Neon := ∃ t, low.arm.cpu.HaveNeon.check = ok (some t)
abbrev Crypto := ∃ t, low.arm.cpu.HaveCryptoExt.check = ok (some t)
abbrev Entry := ∃ e, low.entry.Entry.new_secret = ok e

theorem neonGhash (h : Neon) : hypotheses_of% neon_ghashFor := by
  obtain ⟨t, -⟩ := h
  obtain ⟨table, ht⟩ := WP.spec_exists (neon_table_new_spec block t)
  exact ⟨_, table, ht, block, blocks, by decide, trivial⟩

theorem neonNewGhash (h : Neon) : hypotheses_of% neon_new_ghashFor := by
  obtain ⟨t, -⟩ := h
  exact ⟨block, t, trivial⟩

theorem neonNew (h : Neon) : hypotheses_of% neon_key_new_spec := by
  obtain ⟨t, -⟩ := h
  exact ⟨bytes, t, .inl rfl, trivial⟩

theorem neonNewVale (h : Neon) : hypotheses_of% neon_key_new_vale := by
  obtain ⟨t, -⟩ := h
  exact ⟨.AES_128, bytes, valid, t, trivial⟩

private theorem neonKey (h : Neon) : ∃ k, NeonKeyed .AES_128 words k := by
  obtain ⟨t, -⟩ := h
  exact WP.spec_exists (neon_key_new_vale .AES_128 bytes valid t)

private theorem neonDecKey (h : Neon) : ∃ k, NeonDecKeyed .AES_128 words k := by
  obtain ⟨t, -⟩ := h
  exact WP.spec_exists (neon_dec_key_new_vale .AES_128 bytes valid t)

theorem neonEncrypt (h : Neon) : hypotheses_of% neon_encrypt_block_spec := by
  obtain ⟨k, ks, _, hv, _⟩ := neonKey h
  exact ⟨k, block, 9, ks, .inl rfl, hv, trivial⟩

theorem bsaesCtr (h : Neon) : hypotheses_of% neon_ctr32_bsaes_spec := by
  obtain ⟨k, ks, _, _, hb⟩ := neonKey h
  exact ⟨k, block, blocks, 9, ks, .inl rfl, hb, by decide, by decide, trivial⟩

theorem vpaesCtr (h : Neon) : hypotheses_of% neon_ctr32_vpaes_spec := by
  obtain ⟨k, ks, _, hv, _⟩ := neonKey h
  exact ⟨k, block, blocks, 9, ks, .inl rfl, hv, by decide, trivial⟩

theorem fipsCipher : hypotheses_of% aesFipsCipher_eq :=
  ⟨.AES_128, 0, keyToRoundKeys .AES_128 words, trivial⟩

theorem keyExpansion : hypotheses_of% fipsKeyExpansion_eq :=
  ⟨.AES_128, key, rfl, trivial⟩

theorem neonEncryptVale (h : Neon) : hypotheses_of% neon_encrypt_block_vale := by
  obtain ⟨k, hk⟩ := neonKey h
  exact ⟨.AES_128, words, k, hk, block, trivial⟩

theorem bsaesCtrVale (h : Neon) : hypotheses_of% neon_ctr32_bsaes_vale := by
  obtain ⟨k, hk⟩ := neonKey h
  exact ⟨.AES_128, words, k, hk, counter, block, iv, blocks, by decide, by decide, trivial⟩

theorem vpaesCtrVale (h : Neon) : hypotheses_of% neon_ctr32_vpaes_vale := by
  obtain ⟨k, hk⟩ := neonKey h
  exact ⟨.AES_128, words, k, hk, counter, block, iv, blocks, by decide, trivial⟩

theorem fipsDecKeys : hypotheses_of% aesFipsDecKeys_eq :=
  ⟨.AES_128, keyToRoundKeys .AES_128 words, trivial⟩

theorem neonDecrypt (h : Neon) : hypotheses_of% neon_decrypt_block_spec := by
  obtain ⟨k, ks, hl, _, hv, _⟩ := neonDecKey h
  exact ⟨k, block, 9, ks, .inl rfl, hl, hv, trivial⟩

theorem bsaesCbc (h : Neon) : hypotheses_of% neon_cbc_decrypt_bsaes_spec := by
  obtain ⟨k, ks, hl, _, _, hb⟩ := neonDecKey h
  exact ⟨k, block, blocks, 9, ks, .inl rfl, hl, hb, by decide, .inl rfl, by decide, trivial⟩

theorem neonDecryptVale (h : Neon) : hypotheses_of% neon_decrypt_block_vale := by
  obtain ⟨k, hk⟩ := neonDecKey h
  exact ⟨.AES_128, words, k, hk, block, trivial⟩

theorem bsaesCbcVale (h : Neon) : hypotheses_of% neon_cbc_decrypt_bsaes_vale := by
  obtain ⟨k, hk⟩ := neonDecKey h
  exact ⟨.AES_128, words, k, hk, block, blocks, by decide, .inl rfl, by decide, trivial⟩

theorem batchSize : hypotheses_of% bsaes_blocks_spec := ⟨8#usize, trivial⟩

theorem add32 : hypotheses_of% vpaes_add32_spec :=
  ⟨counter, block, (blockQ_load block).trans iv, 8#usize, trivial⟩

theorem neonParts (h : Neon) : hypotheses_of% neon_partsFor := by
  obtain ⟨t, -⟩ := h
  obtain ⟨a, ha⟩ := WP.spec_exists (neon_new_spec .AES_128 bytes valid t)
  exact ⟨.AES_128, words, a, ha, trivial⟩

theorem hwNew (h : Crypto) : hypotheses_of% aes_hw_key_new_spec := by
  obtain ⟨t, -⟩ := h
  exact ⟨bytes, t, .inl rfl, trivial⟩

theorem hwNewVale (h : Crypto) : hypotheses_of% aes_hw_key_new_vale := by
  obtain ⟨t, -⟩ := h
  exact ⟨.AES_128, bytes, valid, t, trivial⟩

-- The raw assembly contracts constrain only the number of round keys.
private abbrev raw : AesHwKey := ⟨Array.repeat 60#usize 0#u32, 10#u32⟩
private abbrev rawDec : AesHwDecKey := ⟨raw.rd_key, raw.rounds⟩

theorem hwEncrypt : hypotheses_of% aes_hw_encrypt_block_spec :=
  ⟨raw, block, .inl rfl, trivial⟩

theorem hwCtr : hypotheses_of% aes_hw_ctr32_spec :=
  ⟨raw, block, blocks, .inl rfl, by decide, trivial⟩

theorem hwDecrypt : hypotheses_of% aes_hw_decrypt_block_spec :=
  ⟨rawDec, block, .inl rfl, trivial⟩

theorem hwCbcEncrypt : hypotheses_of% aes_hw_cbc_encrypt_spec :=
  ⟨raw, block, blocks, .inl rfl, by decide, trivial⟩

theorem hwCbcDecrypt : hypotheses_of% aes_hw_cbc_decrypt_spec :=
  ⟨rawDec, block, blocks, .inl rfl, by decide, trivial⟩

theorem rounds : hypotheses_of% aesv8Encrypt_eq :=
  ⟨.AES_128, keyToRoundKeys .AES_128 words, length_keyToRoundKeys _ _, 0, trivial⟩

theorem decryptSchedule : hypotheses_of% aesv8Decrypt_schedule_eq :=
  ⟨.AES_128, key, rfl, 0, trivial⟩

theorem ctrBlock : hypotheses_of% aesCtr32Block_rev := ⟨0, 1, trivial⟩

-- Use the hardware constructors directly so mode witnesses need no NEON contracts.
private theorem hwKey (h : Crypto) : ∃ k, hwRoundKeys k = keyToRoundKeys .AES_128 words := by
  obtain ⟨t, -⟩ := h
  exact WP.spec_exists (aes_hw_key_new_vale .AES_128 bytes valid t)

private theorem hwDecKey (h : Crypto) :
    ∃ k, (hwDecRoundKeys k).reverse = eqInvRoundKeys .AES_128 (keyToRoundKeys .AES_128 words) := by
  obtain ⟨t, -⟩ := h
  exact WP.spec_exists (aes_hw_dec_key_new_vale .AES_128 bytes valid t)

theorem hwEncryptVale (h : Crypto) : hypotheses_of% aes_hw_encrypt_block_vale := by
  obtain ⟨k, hk⟩ := hwKey h
  exact ⟨.AES_128, words, k, hk, block, trivial⟩

theorem hwCtrVale (h : Crypto) : hypotheses_of% aes_hw_ctr32_vale := by
  obtain ⟨k, hk⟩ := hwKey h
  exact ⟨.AES_128, words, k, hk, counter, block, iv, blocks, by decide, trivial⟩

theorem hwDecryptVale (h : Crypto) : hypotheses_of% aes_hw_decrypt_block_vale := by
  obtain ⟨k, hk⟩ := hwDecKey h
  exact ⟨.AES_128, words, k, hk, block, trivial⟩

theorem hwGhash (h : Crypto) : hypotheses_of% hw_ghashFor := by
  obtain ⟨t, -⟩ := h
  obtain ⟨table, ht⟩ := WP.spec_exists (ghashv8_table_new_spec block t)
  exact ⟨_, table, ht, block, blocks, by decide, trivial⟩

theorem hwParts (h : Crypto) : hypotheses_of% hw_partsFor := by
  obtain ⟨t, -⟩ := h
  obtain ⟨a, ha⟩ := WP.spec_exists (hw_new_spec .AES_128 bytes valid t)
  exact ⟨.AES_128, words, a, ha, trivial⟩

theorem armParts (h : Crypto) : hypotheses_of% arm_partsFor := by
  obtain ⟨t, -⟩ := h
  obtain ⟨a, ha⟩ := WP.spec_exists (hw_new_spec .AES_128 bytes valid t)
  refine ⟨.AES_128, words, _, _, AesHwKey.Insts.RindMidAes_gcmBlocksKey,
    low.arm.ghashv8_armx.GhashTable.Insts.RindMidAes_gcmGhash, a,
    (hw_partsFor _ _ a ha).encrypt_block, ?_, hw_ghashFor _ a.table ha.2, trivial⟩
  intro J ivec hiv bs hlen
  apply WP.spec_mono (aes_hw_ctr32_vale _ _ a.key ha.1 J ivec (by rw [← blockQ_load, hiv]) bs hlen)
  rintro r ⟨hl, hr⟩
  refine ⟨hl, fun q hq m hm => ?_⟩
  rw [← byte_blockQ _ hm, ← byte_blockQ _ hm, blockQ_load, blockQ_load, hr q hq, byte_xor, ksByte,
    show (16 * q + m) / 16 = q by omega, show (16 * q + m) % 16 = m by omega]

theorem newKey (h : RunsAes) : hypotheses_of% aes_new :=
  ⟨h, .AES_128, cipher.AES_128, rfl, bytes, trivial⟩

theorem cipherBlock (he : Entry) (h : Crypto) : hypotheses_of% aes_encrypt_block := by
  obtain ⟨k, hk⟩ := hwKey h
  exact ⟨he, .AES_128, key, .Hw k, ⟨rfl, .inl ⟨k, rfl, hk⟩⟩, block, trivial⟩

theorem headerNew (h : RunsAes) : hypotheses_of% aes_header_new :=
  ⟨h, .AES_128, aead.quic.AES_128, .inl ⟨rfl, rfl⟩, bytes, trivial⟩

theorem modeNew (h : CpuChecked) : hypotheses_of% mode_key_new :=
  ⟨.AES_128, bytes, valid, h, trivial⟩

theorem expandDec (h : CpuChecked) : hypotheses_of% expand_dec_key_spec :=
  ⟨.AES_128, bytes, rfl, h, trivial⟩

theorem modeDecrypt (h : Crypto) : hypotheses_of% mode_decrypt_block := by
  obtain ⟨k, hk⟩ := hwDecKey h
  exact ⟨.AES_128, key, .Hw k, .inl ⟨k, rfl, hk⟩, block, trivial⟩

theorem ctrBlocks (h : Crypto) : hypotheses_of% ctr_blocks_spec := by
  obtain ⟨k, hk⟩ := hwKey h
  exact ⟨_, _, .AES_128, key, k, hw_ctr32Is _ _ k hk, nonce, 0#u32, bytes, by decide, trivial⟩

theorem ctr (h : Crypto) : hypotheses_of% aes_ctr_apply_spec := by
  obtain ⟨k, hk⟩ := hwKey h
  exact ⟨.AES_128, key, .Hw k, .inl ⟨k, rfl, hk⟩, nonce, 0#u32, bytes, by decide, trivial⟩

theorem neonCbcEncrypt (h : Neon) : hypotheses_of% neon_cbc_encrypt_vale := by
  obtain ⟨k, hk⟩ := neonKey h
  exact ⟨.AES_128, words, k, hk, block, blocks, trivial⟩

theorem cbcEncrypt (h : Crypto) : hypotheses_of% aes_cbc_encrypt_spec := by
  obtain ⟨k, hk⟩ := hwKey h
  exact ⟨.AES_128, key, .Hw k, .inl ⟨k, rfl, hk⟩, block, blocks, by decide, trivial⟩

theorem neonCbcDecrypt (h : Neon) : hypotheses_of% neon_cbc_decrypt_vale := by
  obtain ⟨k, hk⟩ := neonDecKey h
  exact ⟨.AES_128, words, k, hk, block, blocks, by decide, trivial⟩

theorem cbcDecrypt (h : Crypto) : hypotheses_of% aes_cbc_decrypt_spec := by
  obtain ⟨k, hk⟩ := hwDecKey h
  exact ⟨.AES_128, key, .Hw k, .inl ⟨k, rfl, hk⟩, block, blocks, by decide, trivial⟩

/-! The cipher API. -/

theorem ctrNew (h : RunsAes) : hypotheses_of% aes_ctr_new_spec :=
  ⟨h, .AES_128, cipher.AES_128, rfl, bytes, 32#u8, trivial⟩

theorem cbcNew (h : RunsAes) : hypotheses_of% aes_cbc_encrypting_key_new_spec :=
  ⟨h, .AES_128, cipher.AES_128, rfl, bytes, trivial⟩

theorem ctrApi (he : Entry) (h : Crypto) : hypotheses_of% aes_ctr_apply_keystream_spec := by
  obtain ⟨k, hk⟩ := hwKey h
  exact ⟨⟨he, .inl h⟩, .AES_128, key, 32, ⟨.Hw k, 4294967295#u128⟩,
    ⟨.inl ⟨k, rfl, hk⟩, by decide, rfl⟩, block, bytes, by decide, trivial⟩

theorem ctr128Api (he : Entry) (h : Crypto) : hypotheses_of% aes_ctr128_apply_keystream_spec := by
  obtain ⟨k, hk⟩ := hwKey h
  exact ⟨⟨he, .inl h⟩, .AES_128, key, ⟨.Hw k, 340282366920938463463374607431768211455#u128⟩,
    ⟨.inl ⟨k, rfl, hk⟩, by decide, rfl⟩, block, bytes, ⟨.inl ⟨rfl, rfl⟩, rfl, by decide⟩, trivial⟩

theorem cbcEncryptBlocks (he : Entry) (h : Crypto) : hypotheses_of% aes_cbc_encrypt_blocks_spec := by
  obtain ⟨k, hk⟩ := hwKey h
  exact ⟨⟨he, .inl h⟩, .AES_128, key, ⟨.Hw k, 16#usize⟩, .inl ⟨k, rfl, hk⟩, block, bytes, by decide, trivial⟩

theorem cbcDecryptBlocks (he : Entry) (h : Crypto) : hypotheses_of% aes_cbc_decrypt_blocks_spec := by
  obtain ⟨k, hk⟩ := hwDecKey h
  exact ⟨⟨he, .inl h⟩, .AES_128, key, ⟨.Hw k, 16#usize⟩, .inl ⟨k, rfl, hk⟩, block, bytes, by decide, trivial⟩

theorem cbcEncryptVec (he : Entry) (h : Crypto) : hypotheses_of% aes_cbc_encrypt_vec_spec := by
  obtain ⟨k, hk⟩ := hwKey h
  exact ⟨⟨he, .inl h⟩, .AES_128, key, ⟨.Hw k, 16#usize⟩, .inl ⟨k, rfl, hk⟩, block, alloc.vec.Vec.new U8,
    by simp [alloc.vec.Vec.new], trivial⟩

end rind.armv7.witness.aes
