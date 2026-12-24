module
public import Rind.HypothesisWitness
public import Rind.Armv7.PanicFree
public import Rind.Armv7.AesQuicDispatch
public import Rind.Armv7.GcmSealer
@[expose] public section
open rind.armv7.symmetric rind.armv7.aes rind.armv7.chacha20

open Aeneas Aeneas.Std Result rind.vale
namespace rind.armv7.witness

private abbrev data := (Array.repeat 16#usize 0#u8).to_slice
private abbrev nonce : aead.Nonce := ⟨Array.repeat 12#usize 0#u8⟩
private abbrev tag : aead.Tag := ⟨Array.repeat 16#usize 0#u8⟩
private abbrev iv : aead.gcm.Iv := ⟨(Array.repeat 12#usize 0#u8).to_slice⟩
private abbrev key := bvs data.val
abbrev Held := low.entry.Entry.assert_held = ok ()

abbrev HwChecks := (∃ e, low.entry.Entry.new_secret = ok e) ∧
  ∃ t, low.arm.cpu.HaveCryptoExt.check = ok (some t)

-- One reachable hardware key suffices. Running the general constructor proof
-- would also assume the assembly contracts of the other dispatch paths.
private theorem keyReady (h : HwChecks) : ∃ k, KeyReady .AES_128 key k := by
  obtain ⟨t, -⟩ := h.2
  obtain ⟨a, ha⟩ := WP.spec_exists (hw_new_spec .AES_128 data (Or.inl ⟨rfl, rfl⟩) t)
  exact ⟨.AesGcm (.Hw a), rfl, .Hw a, rfl, hw_partsFor .AES_128 _ a ha⟩

private abbrev buffer : alloc.vec.Vec U8 := ⟨data⟩

private theorem maxBuffer : 32 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> simp [h, U32.max_eq, U64.max_eq]

theorem aesGcmNewSpec (h : RunsAesGcm) : hypotheses_of% aes_gcm_new_spec :=
  ⟨h, .AES_128, data, .inl ⟨rfl, rfl⟩, trivial⟩

theorem aesGcmEncrypt (h : HwChecks) : hypotheses_of% aes_gcm_encrypt_spec := by
  obtain ⟨_, _, g, _, hg⟩ := keyReady h
  exact ⟨h.1, .AES_128, _, g, hg, nonce.bytes, data, data, tag.bytes, by decide, trivial⟩

theorem aesGcmDecrypt (h : HwChecks) (held : Held) : hypotheses_of% aes_gcm_decrypt_spec := by
  obtain ⟨_, _, g, _, hg⟩ := keyReady h
  exact ⟨h.1, held, .AES_128, _, g, hg, nonce.bytes, data, data, tag.bytes, by decide, trivial⟩

theorem aesGcmEncryptAny (h : HwChecks) : hypotheses_of% aes_gcm_encrypt_any_spec := by
  obtain ⟨_, _, g, _, hg⟩ := keyReady h
  exact ⟨h.1, .AES_128, _, g, hg, data, data, data, data, by decide, by decide, by decide, trivial⟩

theorem aesGcmDecryptAny (h : HwChecks) (held : Held) : hypotheses_of% aes_gcm_decrypt_any_spec := by
  obtain ⟨_, _, g, _, hg⟩ := keyReady h
  exact ⟨h.1, held, .AES_128, _, g, hg, data, data, data, data, by decide, by decide, by decide, trivial⟩

theorem aesGcmNew (h : RunsAesGcm) : hypotheses_of% aes_gcm_new :=
  ⟨h, .AES_128, aead.AES_128_GCM, .inl ⟨rfl, rfl⟩, data, trivial⟩

theorem aesGcmSealer (h : RunsAesGcm) : hypotheses_of% aes_gcm_sealer :=
  ⟨h, .AES_128, aead.AES_128_GCM, .inl ⟨rfl, rfl⟩, data, nonce, data, by decide, [data], trivial⟩

theorem gcmNew (h : RunsAesGcm) : hypotheses_of% gcm_key_new :=
  ⟨h, cipher.AES_128, .AES_128, .inl ⟨rfl, rfl⟩, .Full, data, trivial⟩

theorem aesGcmSeal (h : HwChecks) : hypotheses_of% aes_gcm_seal := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨h.1, .AES_128, key, k, hk, nonce, data, data, by decide, trivial⟩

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

theorem aesGcmAppend (h : HwChecks) : hypotheses_of% aes_gcm_seal_append_tag := by
  obtain ⟨k, hk⟩ := keyReady h
  refine ⟨h.1, .AES_128, key, k, hk, nonce, data, by decide, alloc.vec.Vec U8, VecAsMut, VecExtend,
    buffer, data, fun s => ⟨s⟩, vec_as_mut buffer, fun _ _ _ => True, ?_, trivial⟩
  intro ct tag hlen
  exact extendTag ct tag.to_slice hlen (by simp [Slice.length])

theorem gcmSeal (h : HwChecks) : hypotheses_of% gcm_key_seal := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨h.1, .AES_128, key, ⟨k, .Full⟩, hk, iv, by decide, by decide, data, data, by decide, trivial⟩

theorem gcmAppend (h : HwChecks) : hypotheses_of% gcm_key_seal_append_tag := by
  obtain ⟨k, hk⟩ := keyReady h
  refine ⟨h.1, .AES_128, key, ⟨k, .Full⟩, hk, iv, by decide, by decide, data, by decide, alloc.vec.Vec U8,
    VecAsMut, VecExtend, buffer, data, fun s => ⟨s⟩, vec_as_mut buffer,
    fun _ => True, fun _ => trivial, ?_, trivial⟩
  intro ct tag _ hlen _ htag
  refine extendTag ct tag hlen ?_
  have ht := congrArg List.length htag
  change (bvs tag.val).length = (List.take 16 _).length at ht
  rw [List.length_take] at ht
  simp only [bvs, List.length_map] at ht
  exact ht.trans_le (Nat.min_le_left ..)

theorem aesGcmOpen (h : HwChecks) (held : Held) : hypotheses_of% aes_gcm_open_panic_free := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨h.1, held, .AES_128, key, k, hk, nonce, data, data, by decide, trivial⟩

theorem aesGcmOpenTag (h : HwChecks) (held : Held) :
    hypotheses_of% aes_gcm_open_separate_tag_panic_free := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨h.1, held, .AES_128, key, k, hk, nonce, data, by decide, tag, data, trivial⟩

theorem gcmOpen (h : HwChecks) (held : Held) : hypotheses_of% gcm_key_open_panic_free := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨h.1, held, .AES_128, key, ⟨k, .Full⟩, hk, iv, by decide, by decide, data, data, by decide, trivial⟩

theorem gcmOpenTag (h : HwChecks) (held : Held) :
    hypotheses_of% gcm_key_open_separate_tag_panic_free := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨h.1, held, .AES_128, key, ⟨k, .Full⟩, hk, iv, by decide, by decide, data, data, data, by decide, trivial⟩

abbrev Checks := (∃ e, low.entry.Entry.new_secret = ok e) ∧ Held ∧
  ∃ o, low.arm.cpu.HaveNeon.check = ok o

private abbrev chachaCipherKey : mid.chacha20poly1305.ChaCha20Poly1305 := ⟨Array.repeat 32#usize 0#u8⟩

private theorem live : chacha20poly1305.JointInputs data data := by
  refine ⟨0, 16, 32, ?_⟩
  unfold chacha20poly1305.disjoint
  decide

abbrev SealChecks := (∃ e, low.entry.Entry.new_secret = ok e) ∧
  ∃ o, low.arm.cpu.HaveNeon.check = ok o

private theorem keyHolds :
    chacha20poly1305.ChaChaKeyHolds (bvs chachaCipherKey.key.val) (.ChaCha20Poly1305 chachaCipherKey) :=
  ⟨chachaCipherKey, rfl, rfl⟩

theorem chachaSeal (h : SealChecks) : hypotheses_of% chacha20poly1305.chacha20_poly1305_seal := by
  obtain ⟨he, o, ho⟩ := h
  exact ⟨he, o, ho, _, _, keyHolds, nonce, data, data, live, trivial⟩

theorem chachaAppend (h : SealChecks) :
    hypotheses_of% chacha20poly1305.chacha20_poly1305_seal_append_tag := by
  obtain ⟨he, o, ho⟩ := h
  refine ⟨he, o, ho, _, _, keyHolds, nonce, data, alloc.vec.Vec U8, VecAsMut, VecExtend,
    buffer, data, fun s => ⟨s⟩, vec_as_mut buffer, live, fun _ => True, ?_, trivial⟩
  intro ct t hlen _
  exact extendTag ct t.to_slice hlen (by simp [Slice.length])

theorem randomAppend (h : SealChecks) (hf : getrandom.Returns 24#usize) :
    hypotheses_of% chacha20poly1305.randomized_nonce_key_seal_append_tag := by
  obtain ⟨he, o, ho⟩ := h
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  refine ⟨he, o, ho, ⟨⟨chachaCipherKey.key⟩⟩, data, alloc.vec.Vec U8, VecAsMut, VecExtend,
    buffer, data, fun s => ⟨s⟩, vec_as_mut buffer, live, r, out, getrandom.fill_length hr, hr,
    fun _ => True, fun _ => trivial, ?_, trivial⟩
  intro _ ct t _ _ hlen _
  exact extendTag ct t.to_slice hlen (by simp [Slice.length])

theorem randomAppendVec (h : SealChecks) (hf : getrandom.Returns 24#usize) :
    hypotheses_of% chacha20poly1305.randomized_nonce_key_seal_append_tag_vec := by
  obtain ⟨he, o, ho⟩ := h
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨he, o, ho, ⟨⟨chachaCipherKey.key⟩⟩, data, buffer, live, by decide, r, out, getrandom.fill_length hr, hr, trivial⟩

theorem chachaOpen (h : Checks) : hypotheses_of% chacha20_poly1305_open_panic_free := by
  obtain ⟨he, hh, o, ho⟩ := h
  exact ⟨he, hh, o, ho, _, _, keyHolds, nonce, data, data, live, trivial⟩

theorem chachaOpenTag (h : Checks) : hypotheses_of% chacha20_poly1305_open_separate_tag_panic_free := by
  obtain ⟨he, hh, o, ho⟩ := h
  exact ⟨he, hh, o, ho, _, _, keyHolds, nonce, data, tag, data, live, trivial⟩

theorem randomNonceOpen (h : Checks) : hypotheses_of% randomized_nonce_key_open_panic_free := by
  obtain ⟨he, hh, o, ho⟩ := h
  exact ⟨he, hh, o, ho, ⟨⟨chachaCipherKey.key⟩⟩, ⟨Array.repeat 24#usize 0#u8⟩, data, data, live, trivial⟩

end rind.armv7.witness
