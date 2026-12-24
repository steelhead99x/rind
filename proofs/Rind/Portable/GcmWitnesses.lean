module
public import Rind.Portable.AesScheduleWitnesses
public import Rind.Portable.AesQuic
public import Rind.Portable.GcmPanicFree
public import Rind.Portable.GcmSealer
@[expose] public section

/-!
Inputs that meet the hypotheses of the AES-GCM and AES header-protection
theorems over the bitsliced keys. `admin/prove` copies this module for the MCUs.
-/

open Aeneas Aeneas.Std Result rind.vale
namespace rind.portable.witness.gcm
open rind.portable.aes rind.portable.symmetric

private abbrev data := (Array.repeat 16#usize 0#u8).to_slice
private abbrev nonce : aead.Nonce := ⟨Array.repeat 12#usize 0#u8⟩
private abbrev tag : aead.Tag := ⟨Array.repeat 16#usize 0#u8⟩
private abbrev iv : aead.gcm.Iv := ⟨(Array.repeat 12#usize 0#u8).to_slice⟩
private abbrev key := bvs data.val
private abbrev buffer : alloc.vec.Vec U8 := ⟨data⟩
abbrev Entry := ∃ e, low.entry.Entry.new_secret = ok e
abbrev Held := low.entry.Entry.assert_held = ok ()

-- Shift the hash key directly, so sealing and opening witnesses assume nothing about the constructor.
private theorem ready : ∃ g, GcmReady .AES_128 (seqNat8ToSeqNat32LE key) g := by
  obtain ⟨k, hk⟩ := rind.portable.witness.schedule.zeroKey
  let h := skBV (reverseBytesQuad32 (aesEncrypt .AES_128 (seqNat8ToSeqNat32LE key) (mkfour 0 0 0 0)))
  refine ⟨.Portable { key := k, table := ⟨⟨(h >>> 64).setWidth 64⟩, ⟨h.setWidth 64⟩⟩ }, hk, ?_⟩
  show toPoly ((h >>> 64).setWidth 64 ++ h.setWidth 64) = _
  rw [halves_eq, toPoly_skBV]
  rfl

private theorem keyReady : ∃ k, KeyReady .AES_128 key k := by
  obtain ⟨g, hg⟩ := ready
  exact ⟨.AesGcm g, rfl, g, rfl, hg⟩

private theorem maxBuffer : 32 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> simp [h, U32.max_eq, U64.max_eq]

/-! `mid::aes_gcm`. -/

theorem gcmNew (h : RunsAesGcm) : hypotheses_of% aes_gcm_new_spec :=
  ⟨h, .AES_128, data, .inl ⟨rfl, rfl⟩, trivial⟩

theorem gcmEncrypt (h : Entry) : hypotheses_of% aes_gcm_encrypt_spec := by
  obtain ⟨g, hg⟩ := ready
  exact ⟨h, .AES_128, _, g, hg, nonce.bytes, data, data, tag.bytes, trivial⟩

theorem gcmDecrypt (h : Entry) (held : Held) : hypotheses_of% aes_gcm_decrypt_spec := by
  obtain ⟨g, hg⟩ := ready
  exact ⟨h, held, .AES_128, _, g, hg, nonce.bytes, data, data, tag.bytes, trivial⟩

theorem gcmEncryptAny (h : Entry) : hypotheses_of% aes_gcm_encrypt_any_spec := by
  obtain ⟨g, hg⟩ := ready
  exact ⟨h, .AES_128, _, g, hg, data, data, data, data, by decide, trivial⟩

theorem gcmDecryptAny (h : Entry) (held : Held) : hypotheses_of% aes_gcm_decrypt_any_spec := by
  obtain ⟨g, hg⟩ := ready
  exact ⟨h, held, .AES_128, _, g, hg, data, data, data, data, by decide, trivial⟩

/-! `aead::Key`. -/

theorem keyNew (h : RunsAesGcm) : hypotheses_of% aes_gcm_new :=
  ⟨h, .AES_128, aead.AES_128_GCM, .inl ⟨rfl, rfl⟩, data, trivial⟩

theorem keySealer (h : RunsAesGcm) : hypotheses_of% aes_gcm_sealer :=
  ⟨h, .AES_128, aead.AES_128_GCM, .inl ⟨rfl, rfl⟩, data, nonce, data, [data], trivial⟩

theorem keySeal (h : Entry) : hypotheses_of% aes_gcm_seal := by
  obtain ⟨k, hk⟩ := keyReady
  exact ⟨h, .AES_128, key, k, hk, nonce, data, data, trivial⟩

private theorem extendTag (ct tag : Slice U8) (hlen : ct.length = data.length) (htag : tag.length ≤ 16) :
    VecExtend.extend (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter U8) ⟨ct⟩ tag ⦃ _ => True ⦄ := by
  rw [vec_extend]
  unfold alloc.vec.Vec.extend_from_slice
  have hfit : (⟨ct⟩ : alloc.vec.Vec U8).length + tag.length ≤ Usize.max := by
    change ct.length + tag.length ≤ Usize.max
    rw [hlen]
    exact Nat.le_trans (Nat.add_le_add_left htag _) maxBuffer
  rw [dite_eq_left hfit]
  apply WP.spec_bind (List.clone_spec fun _ _ => rfl)
  intro _ _
  exact (WP.spec_ok _).2 trivial

theorem keyAppend (h : Entry) : hypotheses_of% aes_gcm_seal_append_tag := by
  obtain ⟨k, hk⟩ := keyReady
  refine ⟨h, .AES_128, key, k, hk, nonce, data, alloc.vec.Vec U8, VecAsMut, VecExtend,
    buffer, data, fun s => ⟨s⟩, vec_as_mut buffer, fun _ _ _ => True, ?_, trivial⟩
  intro ct tag hlen
  exact extendTag ct tag.to_slice hlen (by simp [Slice.length])

theorem keyAppendVec (h : Entry) : hypotheses_of% aes_gcm_seal_append_tag_vec := by
  obtain ⟨k, hk⟩ := keyReady
  exact ⟨h, .AES_128, key, k, hk, nonce, data, buffer,
    by have := maxBuffer; show (16 : Nat) + 16 ≤ _; omega, trivial⟩

theorem keyOpen (h : Entry) (held : Held) : hypotheses_of% aes_gcm_open_panic_free := by
  obtain ⟨k, hk⟩ := keyReady
  exact ⟨h, held, .AES_128, key, k, hk, nonce, data, data, trivial⟩

theorem keyOpenTag (h : Entry) (held : Held) : hypotheses_of% aes_gcm_open_separate_tag_panic_free := by
  obtain ⟨k, hk⟩ := keyReady
  exact ⟨h, held, .AES_128, key, k, hk, nonce, data, tag, data, trivial⟩

/-! `aead::gcm::Key`. -/

theorem customNew (h : RunsAesGcm) : hypotheses_of% gcm_key_new :=
  ⟨h, cipher.AES_128, .AES_128, .inl ⟨rfl, rfl⟩, .Full, data, trivial⟩

theorem customSeal (h : Entry) : hypotheses_of% gcm_key_seal := by
  obtain ⟨k, hk⟩ := keyReady
  exact ⟨h, .AES_128, key, ⟨k, .Full⟩, hk, iv, by decide, data, data, trivial⟩

theorem customAppend (h : Entry) : hypotheses_of% gcm_key_seal_append_tag := by
  obtain ⟨k, hk⟩ := keyReady
  refine ⟨h, .AES_128, key, ⟨k, .Full⟩, hk, iv, by decide, data, alloc.vec.Vec U8,
    VecAsMut, VecExtend, buffer, data, fun s => ⟨s⟩, vec_as_mut buffer,
    fun _ => True, fun _ => trivial, ?_, trivial⟩
  intro ct tag _ hlen _ htag
  refine extendTag ct tag hlen ?_
  have ht := congrArg List.length htag
  change (bvs tag.val).length = (List.take 16 _).length at ht
  rw [List.length_take] at ht
  simp only [bvs, List.length_map] at ht
  exact ht.trans_le (Nat.min_le_left ..)

theorem customOpen (h : Entry) (held : Held) : hypotheses_of% gcm_key_open_panic_free := by
  obtain ⟨k, hk⟩ := keyReady
  exact ⟨h, held, .AES_128, key, ⟨k, .Full⟩, hk, iv, by decide, data, data, trivial⟩

theorem customOpenTag (h : Entry) (held : Held) : hypotheses_of% gcm_key_open_separate_tag_panic_free := by
  obtain ⟨k, hk⟩ := keyReady
  exact ⟨h, held, .AES_128, key, ⟨k, .Full⟩, hk, iv, by decide, data, data, data, trivial⟩

/-! `aead::quic`. -/

theorem headerNew (h : RunsAes) : hypotheses_of% aes_header_new :=
  ⟨h, .AES_128, aead.quic.AES_128, .inl ⟨rfl, rfl⟩, data, trivial⟩

theorem headerMask (h : Entry) : hypotheses_of% aes_header_mask := by
  obtain ⟨k, hk⟩ := rind.portable.witness.schedule.zeroKey
  exact ⟨h, .AES_128, key, k, hk, Array.repeat 16#usize 0#u8, trivial⟩

end rind.portable.witness.gcm
