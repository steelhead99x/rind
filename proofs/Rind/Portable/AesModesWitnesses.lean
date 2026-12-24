module
public import Rind.Portable.AesScheduleWitnesses
public import Rind.Portable.AesModesApi
@[expose] public section

/-!
Inputs that meet the hypotheses of the AES block, CTR and CBC theorems over the bitsliced keys.
`admin/prove` copies this module for the MCUs.
-/

open Aeneas Aeneas.Std Result rind.vale rind.simd
namespace rind.portable.aes.witness

private abbrev block := Array.repeat 16#usize 0#u8
private abbrev bytes := block.to_slice
private abbrev key := bvs bytes.val
private abbrev blocks := (Array.repeat 1#usize block).to_slice

private theorem bound : 16 ≤ Usize.max / 2 := by scalar_tac

private theorem encKey : ∃ k, AesIs .AES_128 key k := rind.portable.witness.schedule.zeroKey

private theorem decKey : ∃ k, AesDecIs .AES_128 key k := encKey

theorem expandKey (h : RunsAes) : hypotheses_of% expand_key_mode_spec :=
  ⟨h, .AES_128, bytes, by decide, trivial⟩

theorem decKeyNew (h : RunsAes) : hypotheses_of% dec_key_new_mode_spec := expandKey h

theorem aesNew (h : RunsAes) : hypotheses_of% aes_new :=
  ⟨h, .AES_128, cipher.AES_128, rfl, bytes, trivial⟩

theorem aesEncrypt (h : ∃ e, low.entry.Entry.new_secret = ok e) : hypotheses_of% aes_encrypt_block := by
  obtain ⟨k, hk⟩ := encKey
  exact ⟨h, .AES_128, key, k, hk, block, trivial⟩

theorem ctrApply : hypotheses_of% aes_ctr_apply_spec := by
  obtain ⟨k, hk⟩ := encKey
  exact ⟨.AES_128, key, k, hk, Array.repeat 12#usize 0#u8, 0#u32, bytes, trivial⟩

theorem cbcEncrypt : hypotheses_of% aes_cbc_encrypt_spec := by
  obtain ⟨k, hk⟩ := encKey
  exact ⟨.AES_128, key, k, hk, block, blocks, trivial⟩

theorem cbcDecrypt : hypotheses_of% aes_cbc_decrypt_spec := by
  obtain ⟨k, hk⟩ := decKey
  exact ⟨.AES_128, key, k, hk, block, blocks, trivial⟩

theorem ctrNew (h : RunsAes) : hypotheses_of% aes_ctr_new_spec :=
  ⟨h, .AES_128, cipher.AES_128, rfl, bytes, 32#u8, trivial⟩

theorem ctrApi (h : RunsAes) : hypotheses_of% aes_ctr_apply_keystream_spec := by
  obtain ⟨k, hk⟩ := encKey
  exact ⟨h, .AES_128, key, 32, ⟨k, 4294967295#u128⟩, ⟨hk, by decide, rfl⟩, block, bytes, trivial⟩

theorem cbcEncNew (h : RunsAes) : hypotheses_of% aes_cbc_encrypting_key_new_spec :=
  ⟨h, .AES_128, cipher.AES_128, rfl, bytes, trivial⟩

theorem cbcDecNew (h : RunsAes) : hypotheses_of% aes_cbc_decrypting_key_new_spec := cbcEncNew h

theorem cbcEncryptBlocks (h : RunsAes) : hypotheses_of% aes_cbc_encrypt_blocks_spec := by
  obtain ⟨k, hk⟩ := encKey
  exact ⟨h, .AES_128, key, ⟨k, 16#usize⟩, hk, block, bytes, bound, trivial⟩

theorem cbcDecryptBlocks (h : RunsAes) : hypotheses_of% aes_cbc_decrypt_blocks_spec := by
  obtain ⟨k, hk⟩ := decKey
  exact ⟨h, .AES_128, key, ⟨k, 16#usize⟩, hk, block, bytes, bound, trivial⟩

theorem cbcDecryptApi (h : RunsAes) : hypotheses_of% aes_cbc_decrypting_key_decrypt_spec := cbcDecryptBlocks h

theorem cbcEncryptVec (h : RunsAes) : hypotheses_of% aes_cbc_encrypt_vec_spec := by
  obtain ⟨k, hk⟩ := encKey
  exact ⟨h, .AES_128, key, ⟨k, 16#usize⟩, hk, block, alloc.vec.Vec.new U8,
    by have := bound; show (16 : Nat) ≤ _; omega, trivial⟩

end rind.portable.aes.witness
