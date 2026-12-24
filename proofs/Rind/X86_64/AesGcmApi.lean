module
public import Rind.X86_64.AesGcmAead
public import Rind.X86_64.AeadVec
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

/-!
# AES-GCM's AEAD API

`aead::Key`'s `new`, seal, and open for AES-128, AES-192, and AES-256 GCM,
over `AesGcm`'s, whose theorems take a `GcmReady` key. `admin/prove` copies
this file to each target whose `AesGcm` has those theorems under the same
names.
-/

namespace rind.x86_64
open rind.x86_64.aes rind.x86_64.symmetric

/-! ## The AEAD API -/

/-- An AEAD key holding AES-GCM for the key bytes `key` and `alg`. -/
def KeyReady (alg : Algorithm) (key : List (BitVec 8)) (k : aead.Key) : Prop :=
  key.length = 4 * nk alg ∧ ∃ g, k = .AesGcm g ∧ GcmReady alg (seqNat8ToSeqNat32LE key) g

/-- `Key::new` for AES-128, AES-192, or AES-256: a key of the algorithm's
length holds AES-GCM, and any other length is refused. -/
theorem aes_gcm_new (h : RunsAesGcm) (alg : Algorithm) (algorithm : aead.Algorithm)
    (halg : (algorithm = aead.AES_128_GCM ∧ alg = .AES_128) ∨ (algorithm = aead.AES_192_GCM ∧ alg = .AES_192) ∨
      (algorithm = aead.AES_256_GCM ∧ alg = .AES_256))
    (key : Slice U8) :
    aead.Key.new algorithm key ⦃ r =>
      if key.length = 4 * nk alg then ∃ k, r = .Ok k ∧ KeyReady alg (bvs key.val) k
      else r = .Err .WrongLength ⦄ := by
  have hlen : algorithm.key_len.val = 4 * nk alg := by
    rcases halg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  unfold aead.Key.new
  by_cases hk : key.length = 4 * nk alg
  · have hne : ¬ key.len ≠ algorithm.key_len := by
      intro hne; apply hne; scalar_tac
    rw [ite_eq_right hne]
    have hexp : algorithm.expand = aead.Expanded.expand mid.aes_gcm.AesGcm.Insts.RindAeadCipher := by
      rcases halg with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
    have hkl : KeyLen alg key.length := by
      rcases halg with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp_all [nk, KeyLen]
    have hx : aead.Expanded.expand mid.aes_gcm.AesGcm.Insts.RindAeadCipher key ⦃ i =>
        ∃ g, i = .AesGcm g ∧ GcmReady alg (seqNat8ToSeqNat32LE (bvs key.val)) g ⦄ := by
      unfold aead.Expanded.expand
      apply WP.spec_bind (aes_gcm_new_spec h alg key hkl)
      intro g hg
      exact (WP.spec_ok _).2 ⟨g, rfl, hg⟩
    rw [hexp]
    apply WP.spec_bind hx
    rintro _ ⟨g, rfl, hg⟩
    refine (WP.spec_ok _).2 ?_
    rw [ite_eq_left hk]
    exact ⟨_, rfl, by simp [hk, bvs], g, rfl, hg⟩
  · have hne : key.len ≠ algorithm.key_len := by intro he; apply hk; rw [← hlen, ← he]; simp
    rw [ite_eq_left hne]
    refine (WP.spec_ok _).2 ?_
    rw [ite_eq_right hk]

theorem key_bytes (alg : Algorithm) (key : List (BitVec 8)) (h : key.length = 4 * nk alg) :
    seqNat32ToSeqNat8LE (seqNat8ToSeqNat32LE key) = key :=
  seqNat32ToSeqNat8LE_seqNat8ToSeqNat32LE key (by omega)

/-- Sealing: AAD of 2^61 bytes or more, or a message past 2^36 - 32 bytes, is
refused, the message left as it is; otherwise the ciphertext in place and the
tag are Vale's `gcm_encrypt_LE` of the key, nonce, message, and AAD. -/
theorem aes_gcm_seal (he : ∃ e, low.entry.Entry.new_secret = ok e) (alg : Algorithm)
    (key : List (BitVec 8)) (k : aead.Key) (hk : KeyReady alg key k) (nonce : aead.Nonce) (aad in_out : Slice U8) /- armv7: (haad32 : aad.length < 2 ^ 32) -/ :
    k.seal_in_place_separate_tag nonce aad in_out ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < in_out.length then r.1 = .Err .WrongLength ∧ r.2 = in_out
      else
        ∃ tag, r.1 = .Ok tag ∧ r.2.length = in_out.length ∧
          (bvs r.2.val, bvs tag.bytes.val) =
            gcmEncrypt alg key (bvs nonce.bytes.val) (bvs in_out.val) (bvs aad.val) ⦄ := by
  obtain ⟨hkl, g, rfl, hg⟩ := hk
  unfold aead.Key.seal_in_place_separate_tag aead.Expanded.seal
  simp only [mid.aes_gcm.AesGcm.Insts.RindAeadCipher.seal]
  apply WP.spec_bind (aes_gcm_encrypt_spec he alg _ g hg nonce.bytes aad in_out _ /- armv7: haad32 -/)
  rintro ⟨r, out, tag⟩ hr
  dsimp only at hr
  split at hr
  · obtain ⟨rfl, rfl, rfl⟩ := hr
    refine (WP.spec_ok _).2 ?_
    rw [ite_eq_left (by assumption)]
    exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, hlen, hout⟩ := hr
    rw [key_bytes alg key hkl] at hout
    refine (WP.spec_ok _).2 ?_
    rw [ite_eq_right (by assumption)]
    exact ⟨⟨tag⟩, rfl, hlen, hout⟩

/-- Sealing through any buffer `InOut`: AAD of 2^61 bytes or more, or a view
past 2^36 - 32 bytes, is refused, leaving the view its `as_mut` gives as it
is. Otherwise the call returns what the buffer's `extend` makes of the view's
ciphertext, handed the tag, both Vale's `gcm_encrypt_LE` of the view. `Q` is
what that `extend` does with any bytes as long as the view and any tag. -/
theorem aes_gcm_seal_append_tag (he : ∃ e, low.entry.Entry.new_secret = ok e) (alg : Algorithm)
    (key : List (BitVec 8)) (k : aead.Key) (hk : KeyReady alg key k) (nonce : aead.Nonce) (aad : Slice U8) /- armv7: (haad32 : aad.length < 2 ^ 32) -/
    {InOut : Type} (AsMutInst : core.convert.AsMut InOut (Slice U8))
    (ExtendInst : core.iter.traits.collect.Extend InOut U8) (in_out : InOut) (view : Slice U8)
    (back : Slice U8 → InOut) (hview : AsMutInst.as_mut in_out = ok (view, back))
    (Q : Slice U8 → Std.Array U8 16#usize → InOut → Prop)
    (hext : ∀ (ct : Slice U8) (tag : Std.Array U8 16#usize), ct.length = view.length →
      ExtendInst.extend (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter U8) (back ct)
        tag.to_slice ⦃ out => Q ct tag out ⦄) :
    k.seal_in_place_append_tag AsMutInst ExtendInst nonce aad in_out ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < view.length then r = (.Err .WrongLength, back view)
      else ∃ ct tag, r.1 = .Ok () ∧ ct.length = view.length ∧ Q ct tag r.2 ∧
        (bvs ct.val, bvs tag.val) =
          gcmEncrypt alg key (bvs nonce.bytes.val) (bvs view.val) (bvs aad.val) ⦄ := by
  unfold aead.Key.seal_in_place_append_tag
  simp only [hview, bind_ok]
  apply WP.spec_bind (aes_gcm_seal he alg key k hk nonce aad view /- armv7: haad32 -/)
  rintro ⟨r, ct⟩ hr
  dsimp only at hr
  split at hr
  · obtain ⟨rfl, rfl⟩ := hr
    refine (WP.spec_ok _).2 ?_
    rw [ite_eq_left (by assumption)]
  · obtain ⟨tag, rfl, hlen, henc⟩ := hr
    refine WP.spec_bind (hext ct tag.bytes hlen) fun out h => (WP.spec_ok _).2 ?_
    rw [ite_eq_right (by assumption)]
    exact ⟨ct, tag.bytes, rfl, hlen, h, henc⟩

-- BEGIN vec seal
/-- Sealing a `Vec<u8>` with room for the tag: the vector becomes the
ciphertext followed by the tag, Vale's `gcm_encrypt_LE` of the message, or
AAD of 2^61 bytes or more or a vector past 2^36 - 32 bytes is refused, the
vector left as it is. -/
theorem aes_gcm_seal_append_tag_vec (he : ∃ e, low.entry.Entry.new_secret = ok e) (alg : Algorithm)
    (key : List (BitVec 8)) (k : aead.Key) (hk : KeyReady alg key k) (nonce : aead.Nonce) (aad : Slice U8) /- armv7: (haad32 : aad.length < 2 ^ 32) -/
    (in_out : alloc.vec.Vec U8) (hroom : in_out.length + 16 ≤ Usize.max) :
    k.seal_in_place_append_tag VecAsMut VecExtend nonce aad in_out ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < in_out.length then r.1 = .Err .WrongLength ∧ r.2 = in_out
      else
        r.1 = .Ok () ∧ r.2.length = in_out.length + 16 ∧
          (bvs (r.2.val.take in_out.length), bvs (r.2.val.drop in_out.length)) =
            gcmEncrypt alg key (bvs nonce.bytes.val) (bvs in_out.val) (bvs aad.val) ⦄ := by
  have hl : in_out.slice.length = in_out.length := rfl
  refine WP.spec_mono (aes_gcm_seal_append_tag he alg key k hk nonce aad /- armv7: haad32 -/ VecAsMut VecExtend in_out
    in_out.slice (fun s => ⟨s⟩) (vec_as_mut in_out) _
    fun ct tag hlen => vec_extend_tag ct tag in_out.length hlen hroom) fun r hr => ?_
  rw [hl] at hr
  split at hr
  · subst hr
    rw [ite_eq_left (by assumption)]
    exact ⟨rfl, rfl⟩
  · obtain ⟨ct, tag, hr, -, ⟨hlen, hct, htag⟩, henc⟩ := hr
    rw [ite_eq_right (by assumption)]
    exact ⟨hr, hlen, by rw [hct, htag]; exact henc⟩

-- END vec seal
/-- Opening against a separate tag: refused as sealing is, the message left as
it is; otherwise the call succeeds exactly when Vale's `gcm_decrypt_LE`
accepts the tag, leaving its plaintext in place, and otherwise fails, leaving
zeros. -/
theorem aes_gcm_open_separate_tag (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) (alg : Algorithm)
    (key : List (BitVec 8)) (k : aead.Key) (hk : KeyReady alg key k) (nonce : aead.Nonce) (aad : Slice U8) /- armv7: (haad32 : aad.length < 2 ^ 32) -/
    (tag : aead.Tag) (in_out : Slice U8) :
    k.open_in_place_separate_tag nonce aad tag in_out ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < in_out.length then r.1 = .Err .WrongLength ∧ r.2 = in_out
      else
        let out := gcmDecrypt alg key (bvs nonce.bytes.val) (bvs in_out.val) (bvs aad.val) (bvs tag.bytes.val)
        if out.2 then r.1 = .Ok r.2 ∧ bvs r.2.val = out.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate in_out.length 0#u8 ⦄ := by
  obtain ⟨hkl, g, rfl, hg⟩ := hk
  unfold aead.Key.open_in_place_separate_tag aead.Expanded.open
  simp only [mid.aes_gcm.AesGcm.Insts.RindAeadCipher.open]
  apply WP.spec_bind (aes_gcm_decrypt_spec he hheld alg _ g hg nonce.bytes aad in_out tag.bytes /- armv7: haad32 -/)
  rintro ⟨r, out⟩ hr
  rw [key_bytes alg key hkl] at hr
  dsimp only at hr
  split at hr
  · obtain ⟨rfl, rfl⟩ := hr
    refine (WP.spec_ok _).2 ?_
    simp_all
  · split at hr
    · obtain ⟨rfl, hout⟩ := hr
      refine (WP.spec_ok _).2 ?_
      simp_all
    · obtain ⟨rfl, hout⟩ := hr
      refine (WP.spec_ok _).2 ?_
      simp_all

/-- Opening the ciphertext followed by its tag: shorter than a tag is refused,
and otherwise the call opens the bytes before the tag against it, as
`aes_gcm_open_separate_tag` states. -/
theorem aes_gcm_open (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) (alg : Algorithm)
    (key : List (BitVec 8)) (k : aead.Key) (hk : KeyReady alg key k) (nonce : aead.Nonce) (aad in_out : Slice U8) /- armv7: (haad32 : aad.length < 2 ^ 32) -/ :
    k.open_in_place nonce aad in_out ⦃ r =>
      if in_out.length < 16 then r.1 = .Err .DecryptFailed else
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < in_out.length - 16 then
        r.1 = .Err .WrongLength ∧ r.2.val = in_out.val.take (in_out.length - 16)
      else
        let out := gcmDecrypt alg key (bvs nonce.bytes.val) (bvs (in_out.val.take (in_out.length - 16)))
          (bvs aad.val) (bvs (in_out.val.drop (in_out.length - 16)))
        if out.2 then r.1 = .Ok r.2 ∧ bvs r.2.val = out.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate (in_out.length - 16) 0#u8 ⦄ := by
  unfold aead.Key.open_in_place
  by_cases hs : in_out.length < 16
  · rw [ite_eq_left hs]
    exact (WP.spec_ok _).2 (by rw [ite_eq_left hs])
  · rw [ite_eq_right hs]
    have hd : (in_out.val.drop (in_out.length - 16)).length = 16 := by simp [Slice.length] at *; omega
    rw [dite_eq_left hd]
    apply WP.spec_mono (aes_gcm_open_separate_tag he hheld alg key k hk nonce aad /- armv7: haad32 -/ _ _)
    intro r hr
    rw [ite_eq_right hs]
    simp only [Slice.from_val, Std.Array.from_val] at hr
    have hl : ∀ h, (Slice.from (List.take (in_out.length - 16) in_out.val) h).length = in_out.length - 16 := by
      intro h; rw [Slice.length, Slice.from_val, List.length_take]; simp only [Slice.length] at *; omega
    rw [hl] at hr
    split at hr
    · rw [ite_eq_left (by assumption)]
      obtain ⟨h1, h2⟩ := hr
      exact ⟨h1, by rw [h2, Slice.from_val]⟩
    · rw [ite_eq_right (by assumption)]
      exact hr

end rind.x86_64
