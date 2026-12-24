module
public import Rind.HypothesisWitness
public import Rind.X86_64.AesGcmApi
public import Rind.X86_64.GcmKey
public import Rind.X86_64.GcmSealer
@[expose] public section

open Aeneas Aeneas.Std Result rind.vale
namespace rind.x86_64.witness
open rind.x86_64.aes rind.x86_64.symmetric

private abbrev bytes (n : Usize) := (Array.repeat n 0#u8).to_slice
private abbrev key := bvs (bytes 16#usize).val
private abbrev nonce : aead.Nonce := ⟨Array.repeat 12#usize 0#u8⟩
private abbrev tag : aead.Tag := ⟨Array.repeat 16#usize 0#u8⟩
private abbrev iv : aead.gcm.Iv := ⟨bytes 12#usize⟩
private abbrev data : Slice U8 := bytes 16#usize
private abbrev buffer : alloc.vec.Vec U8 := ⟨data⟩

private theorem maxBuffer : 32 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> simp [h, U32.max_eq, U64.max_eq]

def runsVaes : Prop :=
  ∃ t, low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = ok (some t)

theorem vaesNew (h : runsVaes) : hypotheses_of% vaes_new_eq := by
  obtain ⟨t, _⟩ := h
  exact ⟨0#u128, .Avx2 t, trivial⟩

theorem vaesPowers (h : runsVaes) : hypotheses_of% low_powers_eq := by
  obtain ⟨t, _⟩ := h
  exact ⟨initialized 0#u128 (.Avx2 t), trivial⟩

theorem aesGcmNewSse2 (he : ∃ e, low.entry.Entry.new_secret = ok e) (hs : AesSse2Checks) :
    hypotheses_of% aes_gcm_new_sse2 :=
  ⟨he, hs, .AES_128, data, .inl ⟨rfl, rfl⟩, trivial⟩

theorem aesGcmNewSsse3 (he : ∃ e, low.entry.Entry.new_secret = ok e) (hs : AesSsse3Checks) :
    hypotheses_of% aes_gcm_new_ssse3 :=
  ⟨he, hs, .AES_128, data, .inl ⟨rfl, rfl⟩, trivial⟩

private theorem keyReady (h : RunsClmulAesGcm) : ∃ k, KeyReady .AES_128 key k := by
  obtain ⟨g, hk, t, hkey, hhk, hgt, ht⟩ := WP.spec_exists
    (aes_gcm_new_clmul_spec h .AES_128 data (.inl ⟨rfl, rfl⟩))
  exact ⟨.AesGcm g, by decide, g, rfl,
    .inl ⟨hk, t, hkey, hhk, .inl hgt, ht, fun _ h => by rw [hgt] at h; cases h⟩⟩

theorem aesGcmNew (h : RunsClmulAesGcm) : hypotheses_of% aes_gcm_new :=
  ⟨Or.inr (Or.inl h), .AES_128, aead.AES_128_GCM, Or.inl ⟨rfl, rfl⟩, bytes 16#usize, trivial⟩

theorem aesGcmSealer (h : RunsClmulAesGcm) : hypotheses_of% aes_gcm_sealer :=
  ⟨Or.inr (Or.inl h), .AES_128, aead.AES_128_GCM, Or.inl ⟨rfl, rfl⟩, bytes 16#usize, nonce, data, [data], trivial⟩

theorem aesGcmSeal (h : RunsClmulAesGcm) : hypotheses_of% aes_gcm_seal := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨h.1, .AES_128, key, k, hk, nonce, data, data, trivial⟩

theorem aesGcmSealVec (h : RunsClmulAesGcm) : hypotheses_of% aes_gcm_seal_append_tag_vec := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨h.1, .AES_128, key, k, hk, nonce, data, buffer, maxBuffer, trivial⟩

private theorem extendTag (ct tag : Slice U8) (hlen : ct.length = data.length) (htag : tag.length ≤ 16) :
    VecExtend.extend (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter U8) ⟨ct⟩ tag ⦃ _ => True ⦄ := by
  rw [vec_extend]
  unfold alloc.vec.Vec.extend_from_slice
  have hfit : (⟨ct⟩ : alloc.vec.Vec U8).length + tag.length ≤ Usize.max := by
    change ct.length + tag.length ≤ Usize.max
    rw [hlen]
    exact Nat.le_trans (Nat.add_le_add_left htag _) (maxBuffer)
  rw [dite_eq_left hfit]
  apply WP.spec_bind (List.clone_spec fun _ _ => rfl)
  intro _ _
  exact (WP.spec_ok _).2 trivial

theorem aesGcmAppend (h : RunsClmulAesGcm) : hypotheses_of% aes_gcm_seal_append_tag := by
  obtain ⟨k, hk⟩ := keyReady h
  refine ⟨h.1, .AES_128, key, k, hk, nonce, data, alloc.vec.Vec U8, VecAsMut, VecExtend,
    buffer, data, fun s => ⟨s⟩, vec_as_mut buffer, fun _ _ _ => True, ?_, trivial⟩
  intro ct tag hlen
  exact extendTag ct tag.to_slice hlen (by simp [Slice.length])

theorem aesGcmOpenTag (h : RunsClmulAesGcm) : hypotheses_of% aes_gcm_open_separate_tag := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨h.1, h.2.2.2.2.2.2, .AES_128, key, k, hk, nonce, data, tag, data, trivial⟩

theorem aesGcmOpen (h : RunsClmulAesGcm) : hypotheses_of% aes_gcm_open := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨h.1, h.2.2.2.2.2.2, .AES_128, key, k, hk, nonce, data, bytes 32#usize, trivial⟩

theorem gcmNew (h : RunsClmulAesGcm) : hypotheses_of% gcm_key_new :=
  ⟨Or.inr (Or.inl h), cipher.AES_128, .AES_128, Or.inl ⟨rfl, rfl⟩, .Full, bytes 16#usize, trivial⟩

theorem gcmSeal (h : RunsClmulAesGcm) : hypotheses_of% gcm_key_seal := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨h.1, .AES_128, key, ⟨k, .Full⟩, hk, iv, by decide, data, data, trivial⟩

theorem gcmAppend (h : RunsClmulAesGcm) : hypotheses_of% gcm_key_seal_append_tag := by
  obtain ⟨k, hk⟩ := keyReady h
  refine ⟨h.1, .AES_128, key, ⟨k, .Full⟩, hk, iv, by decide, data, alloc.vec.Vec U8,
    VecAsMut, VecExtend, buffer, data, fun s => ⟨s⟩, vec_as_mut buffer,
    fun _ => True, fun _ => trivial, ?_, trivial⟩
  intro ct tag _ hlen _ htag
  refine extendTag ct tag hlen ?_
  have ht := congrArg List.length htag
  change (bvs tag.val).length = (List.take 16 _).length at ht
  rw [List.length_take] at ht
  simp only [bvs, List.length_map] at ht
  exact ht.trans_le (Nat.min_le_left ..)

theorem gcmOpenTag (h : RunsClmulAesGcm) : hypotheses_of% gcm_key_open_separate_tag := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨h.1, h.2.2.2.2.2.2, .AES_128, key, ⟨k, .Full⟩, hk, iv, by decide, data, data, data, trivial⟩

theorem gcmOpen (h : RunsClmulAesGcm) : hypotheses_of% gcm_key_open := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨h.1, h.2.2.2.2.2.2, .AES_128, key, ⟨k, .Full⟩, hk, iv, by decide, data, bytes 32#usize, trivial⟩

end rind.x86_64.witness
