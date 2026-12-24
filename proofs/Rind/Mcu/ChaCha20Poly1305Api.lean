module
public import Rind.Mcu.AeadVec
public import Rind.Mcu.ChaCha20Poly1305
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# The portable 32-bit AEAD API

The same dispatch and buffer models as armv7. The 26-bit Poly1305 has
no cumulative length counter, so the message slice alone bounds the
ChaCha20 counter. AAD and message need no joint length premise.
-/

namespace rind.mcu.chacha20poly1305
open rind.mcu.symmetric

/-- An AEAD key holding ChaCha20-Poly1305 for the key bytes `key`. -/
def ChaChaKeyHolds (key : List (BitVec 8)) (k : aead.Key) : Prop :=
  ∃ c : mid.chacha20poly1305.ChaCha20Poly1305, k = .ChaCha20Poly1305 c ∧ bvs c.key.val = key

/-- A ChaCha20-Poly1305 key is refused unless it is 32 bytes, and otherwise
holds them. -/
theorem chacha20_poly1305_new (key : Slice U8) :
    aead.Key.new aead.CHACHA20_POLY1305 key ⦃ r =>
      if key.length = 32 then ∃ k, r = .Ok k ∧ ChaChaKeyHolds (bvs key.val) k
      else r = .Err .WrongLength ⦄ := by
  have hlen : aead.CHACHA20_POLY1305.key_len.val = 32 := rfl
  unfold aead.Key.new
  by_cases hk : key.length = 32
  · have hne : ¬ key.len ≠ aead.CHACHA20_POLY1305.key_len := by
      intro hne; apply hne; scalar_tac
    rw [ite_eq_right hne]
    simp only [aead.CHACHA20_POLY1305, aead.Expanded.expand,
      mid.chacha20poly1305.ChaCha20Poly1305.Insts.RindAeadCipher.new,
      mid.chacha20poly1305.ChaCha20Poly1305.Insts.RindAeadCipher.inner,
      mid.chacha20poly1305.ChaCha20Poly1305.new, low.ct.secret_slice]
    step as ⟨x, hx⟩
    rcases x with a | e
    · obtain ⟨ha, -⟩ := hx
      simp only [core.result.Result.unwrap, Array.to_slice_mut,
        uncurry_apply_pair, Array.from_slice_self, bind_ok, lift]
      refine (WP.spec_ok _).2 ?_
      rw [ite_eq_left hk]
      exact ⟨_, rfl, _, rfl, by rw [ha]⟩
    · exact absurd hk hx
  · have hne : key.len ≠ aead.CHACHA20_POLY1305.key_len := by
      intro he; apply hk; rw [← hlen, ← he]; simp
    rw [ite_eq_left hne]
    refine (WP.spec_ok _).2 ?_
    rw [ite_eq_right hk]

/-- Sealing: the ciphertext in place and the tag are RFC 8439's. -/
theorem chacha20_poly1305_seal (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (key : List (BitVec 8)) (k : aead.Key)
    (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce) (aad in_out : Slice U8) (hfit : in_out.length < 2^32) :
    k.seal_in_place_separate_tag nonce aad in_out ⦃ r =>
      ∃ tag, r.1 = .Ok tag ∧ r.2.length = in_out.length ∧
        (bvs r.2.val, bvs tag.bytes.val) =
          chacha20poly1305.seal key (bvs nonce.bytes.val) (bvs aad.val) (bvs in_out.val) ⦄ := by
  obtain ⟨c, rfl, rfl⟩ := hk
  unfold aead.Key.seal_in_place_separate_tag aead.Expanded.seal
  simp only [mid.chacha20poly1305.ChaCha20Poly1305.Insts.RindAeadCipher.seal]
  apply WP.spec_bind (encrypt_spec he c nonce.bytes aad in_out _ hfit)
  rintro ⟨_, out, tag⟩ ⟨rfl, hlen, hout⟩
  exact (WP.spec_ok _).2 ⟨⟨tag⟩, rfl, hlen, hout⟩

/-- Sealing through any buffer `InOut`: for the view its `as_mut` gives, the
call returns what its `extend` makes of the buffer holding the view's
ciphertext, handed the tag, both RFC 8439's. -/
theorem chacha20_poly1305_seal_append_tag (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (key : List (BitVec 8)) (k : aead.Key)
    (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce) (aad : Slice U8)
    {InOut : Type} (AsMutInst : core.convert.AsMut InOut (Slice U8))
    (ExtendInst : core.iter.traits.collect.Extend InOut U8) (in_out : InOut) (view : Slice U8)
    (back : Slice U8 → InOut) (hview : AsMutInst.as_mut in_out = ok (view, back))
    (hfit : view.length < 2^32) (Q : (core.result.Result Unit error.Error) × InOut → Prop)
    (hext : ∀ (ct : Slice U8) (tag : Std.Array U8 16#usize), ct.length = view.length →
      (bvs ct.val, bvs tag.val) = chacha20poly1305.seal key (bvs nonce.bytes.val) (bvs aad.val) (bvs view.val) →
      ExtendInst.extend (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter U8) (back ct)
        tag.to_slice ⦃ out => Q (.Ok (), out) ⦄) :
    k.seal_in_place_append_tag AsMutInst ExtendInst nonce aad in_out ⦃ Q ⦄ := by
  unfold aead.Key.seal_in_place_append_tag
  simp only [hview, bind_ok]
  apply WP.spec_bind (chacha20_poly1305_seal he key k hk nonce aad view hfit)
  rintro ⟨r, ct⟩ ⟨tag, rfl, hlen, henc⟩
  exact WP.spec_bind (hext ct tag.bytes hlen henc) fun out h => (WP.spec_ok _).2 h

/-- Opening against a separate tag: the call succeeds exactly when RFC 8439's
tag is `tag`, leaving the plaintext in place, and otherwise fails, leaving
zeros. -/
theorem chacha20_poly1305_open_separate_tag (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ())
    (key : List (BitVec 8)) (k : aead.Key) (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce) (aad : Slice U8)
    (tag : aead.Tag) (in_out : Slice U8) (hfit : in_out.length < 2^32) :
    k.open_in_place_separate_tag nonce aad tag in_out ⦃ r =>
      let out := chacha20poly1305.open key (bvs nonce.bytes.val) (bvs aad.val) (bvs in_out.val)
        (bvs tag.bytes.val)
      if out.2 then r.1 = .Ok r.2 ∧ bvs r.2.val = out.1
      else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate in_out.length 0#u8 ⦄ := by
  obtain ⟨c, rfl, rfl⟩ := hk
  unfold aead.Key.open_in_place_separate_tag aead.Expanded.open
  simp only [mid.chacha20poly1305.ChaCha20Poly1305.Insts.RindAeadCipher.open]
  apply WP.spec_bind (decrypt_spec he hheld c nonce.bytes aad in_out tag.bytes hfit)
  rintro ⟨r, out⟩ hr
  dsimp only at hr
  split at hr
  · obtain ⟨rfl, hout⟩ := hr
    refine (WP.spec_ok _).2 ?_
    simp_all
  · obtain ⟨rfl, hout⟩ := hr
    refine (WP.spec_ok _).2 ?_
    simp_all

/-- Opening the ciphertext followed by its tag: shorter than a tag is
refused, and otherwise the call opens the bytes before the tag against it, as
`chacha20_poly1305_open_separate_tag` states. -/
theorem chacha20_poly1305_open (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ())
    (key : List (BitVec 8)) (k : aead.Key) (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce)
    (aad in_out : Slice U8) (hfit : in_out.length < 2^32) :
    k.open_in_place nonce aad in_out ⦃ r =>
      if in_out.length < 16 then r.1 = .Err .DecryptFailed else
        let out := chacha20poly1305.open key (bvs nonce.bytes.val) (bvs aad.val)
          (bvs (in_out.val.take (in_out.length - 16))) (bvs (in_out.val.drop (in_out.length - 16)))
        if out.2 then r.1 = .Ok r.2 ∧ bvs r.2.val = out.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate (in_out.length - 16) 0#u8 ⦄ := by
  unfold aead.Key.open_in_place
  by_cases hs : in_out.length < 16
  · rw [ite_eq_left hs]
    exact (WP.spec_ok _).2 (by rw [ite_eq_left hs])
  · rw [ite_eq_right hs]
    have hd : (in_out.val.drop (in_out.length - 16)).length = 16 := by simp [Slice.length] at *; omega
    rw [dite_eq_left hd]
    have hl : ∀ h, (Slice.from (List.take (in_out.length - 16) in_out.val) h).length = in_out.length - 16 := by
      intro h; rw [Slice.length, Slice.from_val, List.length_take]; simp only [Slice.length] at *; omega
    apply WP.spec_mono (chacha20_poly1305_open_separate_tag he hheld key k hk nonce aad _ _
      (by rw [hl]; omega))
    intro r hr
    rw [ite_eq_right hs]
    simp only [Slice.from_val, Std.Array.from_val] at hr
    rw [hl] at hr
    exact hr

/-! ## `RandomizedNonceKey`, XChaCha20-Poly1305 under a random nonce -/

/-- `RandomizedNonceKey::new` holds the key's bytes. -/
theorem randomized_nonce_key_new (key : Std.Array U8 32#usize) :
    aead.RandomizedNonceKey.new key ⦃ k => k.key.key = key ⦄ := by
  unfold aead.RandomizedNonceKey.new mid.xchacha20poly1305.XChaCha20Poly1305.new
  simp [low.ct.secret_slice, Array.to_slice_mut,
    uncurry_apply_pair, Array.from_slice_self, lift, WP.spec_ok]

/-- Sealing through any buffer `InOut`, when the system's random source fills
the nonce with `nonce`: the call fails if the source does, leaving the buffer,
and otherwise returns `nonce` with what the buffer's `extend` makes of the
buffer holding its `as_mut` view's ciphertext, handed the tag, both
draft-irtf-cfrg-xchacha-03's. -/
theorem randomized_nonce_key_seal_append_tag (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (k : aead.RandomizedNonceKey) (aad : Slice U8)
    {InOut : Type} (AsMutInst : core.convert.AsMut InOut (Slice U8))
    (ExtendInst : core.iter.traits.collect.Extend InOut U8) (in_out : InOut) (view : Slice U8)
    (back : Slice U8 → InOut) (hview : AsMutInst.as_mut in_out = ok (view, back))
    (hfit : view.length < 2^32)
    (rr : core.result.Result Unit getrandom.error.Error) (nonce : Slice U8) (hn : nonce.length = 24)
    (hfill : getrandom.fill (Std.Array.repeat 24#usize 0#u8).to_slice = ok (rr, nonce))
    (Q : (core.result.Result aead.RandomNonce error.Error) × InOut → Prop)
    (hrng : rr ≠ .Ok () → Q (.Err .RngFailed, in_out))
    (hext : ∀ (n : aead.RandomNonce) (ct : Slice U8) (tag : Std.Array U8 16#usize), rr = .Ok () →
      n.bytes.val = nonce.val → ct.length = view.length →
      (bvs ct.val, bvs tag.val) =
        chacha20poly1305.xseal (bvs k.key.key.val) (bvs nonce.val) (bvs aad.val) (bvs view.val) →
      ExtendInst.extend (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter U8) (back ct)
        tag.to_slice ⦃ out => Q (.Ok n, out) ⦄) :
    k.seal_in_place_append_tag AsMutInst ExtendInst aad in_out ⦃ Q ⦄ := by
  unfold aead.RandomizedNonceKey.seal_in_place_append_tag mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
  generalize Std.Array.repeat 24#usize 0#u8 = A at hfill ⊢
  generalize Std.Array.repeat 16#usize 0#u8 = T
  have hfrom : (A.from_slice nonce).val = nonce.val := by
    simp [Std.Array.from_slice, hn]
  step with Std.Array.to_slice_mut_spec as ⟨s, back', hs, hb⟩
  have hs' : s = A.to_slice := by
    apply Slice.ext; rw [hs]; simp [Std.Array.to_slice]
  subst hs' hb
  rcases rr with ⟨⟨⟩⟩ | e
  · rw [hfill]
    simp only [core.result.Result.map_err, hview, bind_ok]
    step*
    apply WP.spec_bind (xencrypt_spec he k.key _ aad view T hfit)
    rintro ⟨r, ct, tag⟩ ⟨rfl, hlen, henc⟩
    rw [hfrom] at henc
    exact WP.spec_bind (hext ⟨A.from_slice nonce⟩ ct tag rfl hfrom hlen henc) fun out h => (WP.spec_ok _).2 h
  · rw [hfill]
    simp only [core.result.Result.map_err,
      mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]
    step*

/-- `Vec<u8>`'s `extend` appends the tag to the ciphertext. -/
theorem vec_extend_tag (ct : Slice U8) (tag : Std.Array U8 16#usize) (n : Nat)
    (hct : ct.length = n) (hroom : n + 16 ≤ Usize.max) :
    VecExtend.extend (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter U8) ⟨ct⟩ tag.to_slice ⦃ out =>
      out.length = n + 16 ∧ out.val.take n = ct.val ∧ out.val.drop n = tag.val ⦄ := by
  have hct : ct.val.length = n := hct
  have htag : tag.to_slice.val = tag.val := by simp [Std.Array.to_slice]
  have htl : tag.val.length = 16 := by simp
  rw [vec_extend]
  unfold alloc.vec.Vec.extend_from_slice
  have hfit : (⟨ct⟩ : alloc.vec.Vec U8).length + tag.to_slice.length ≤ Usize.max := by
    change ct.val.length + tag.to_slice.val.length ≤ Usize.max
    rw [htag, htl, hct]; exact hroom
  rw [dite_eq_left hfit]
  apply WP.spec_bind (List.clone_spec fun _ _ => rfl)
  rintro s' ⟨hs', -⟩
  have hv : ∀ h, (alloc.vec.Vec.from ((⟨ct⟩ : alloc.vec.Vec U8).val ++ s'.val) h).val = ct.val ++ tag.val := by
    intro h; rw [alloc.vec.Vec.from_val, hs', htag]; rfl
  refine (WP.spec_ok _).2 ⟨?_, ?_, ?_⟩
  · rw [alloc.vec.Vec.length, hv, List.length_append, hct, htl]
  · rw [hv, List.take_left' hct]
  · rw [hv, List.drop_left' hct]

/-- Sealing a `Vec<u8>` of at most 2^30 - 16 bytes, when the system's random
source fills the nonce with `nonce`: the call fails if the source does,
leaving the vector, and otherwise returns `nonce` and makes the vector the
ciphertext followed by the tag, draft-irtf-cfrg-xchacha-03's.

The model of `Vec`'s `extend` tracks no capacity, and std's amortized growth
asks for the larger of twice the capacity and the new length, which panics
past `isize::MAX`, 2^31 - 1 on a 32-bit target. Growth happens only when the capacity
is below the new length, so at most 2^30 bytes after the append keeps that
request within 2^31 - 2 bytes whatever the capacity, and `extend` appends as
the model says. -/
theorem randomized_nonce_key_seal_append_tag_vec (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (k : aead.RandomizedNonceKey) (aad : Slice U8) (in_out : alloc.vec.Vec U8)
    (hroom : in_out.length + 16 ≤ 2 ^ 30)
    (rr : core.result.Result Unit getrandom.error.Error) (nonce : Slice U8) (hn : nonce.length = 24)
    (hfill : getrandom.fill (Std.Array.repeat 24#usize 0#u8).to_slice = ok (rr, nonce)) :
    k.seal_in_place_append_tag VecAsMut VecExtend aad in_out ⦃ r =>
      (rr = .Ok () →
        ∃ n : aead.RandomNonce, r.1 = .Ok n ∧ n.bytes.val = nonce.val ∧ r.2.length = in_out.length + 16 ∧
          (bvs (r.2.val.take in_out.length), bvs (r.2.val.drop in_out.length)) =
            chacha20poly1305.xseal (bvs k.key.key.val) (bvs nonce.val) (bvs aad.val) (bvs in_out.val)) ∧
      (rr ≠ .Ok () → r.1 = .Err .RngFailed ∧ r.2 = in_out) ⦄ := by
  have hl : in_out.slice.length = in_out.length := rfl
  have hmax : in_out.length + 16 ≤ Usize.max := by
    have : 2 ^ 32 - 1 ≤ Usize.max := by
      rcases System.Platform.numBits_eq with h | h <;>
        simp [Usize.max, Usize.numBits, h]
    omega
  apply randomized_nonce_key_seal_append_tag he k aad VecAsMut VecExtend in_out in_out.slice
    (fun s => ⟨s⟩) (vec_as_mut in_out) (by omega) rr nonce hn hfill
  · intro hrr
    exact ⟨fun h => absurd h hrr, fun _ => ⟨rfl, rfl⟩⟩
  · intro n ct tag hrr hnv hlen henc
    rw [hl] at hlen
    apply WP.spec_mono (vec_extend_tag ct tag in_out.length hlen hmax)
    rintro out ⟨hol, hot, hod⟩
    refine ⟨fun _ => ⟨n, rfl, hnv, hol, by rw [hot, hod]; exact henc⟩, fun hne => absurd hrr hne⟩

/-- Opening the ciphertext followed by its tag under the nonce sealing
returned: shorter than a tag is refused, and otherwise the call succeeds
exactly when draft-irtf-cfrg-xchacha-03's tag over the bytes before the tag is
the last 16, leaving the plaintext in place, and fails, leaving zeros. -/
theorem randomized_nonce_key_open (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ())
    (k : aead.RandomizedNonceKey)
    (nonce : aead.RandomNonce) (aad in_out : Slice U8) (hfit : in_out.length < 2^32) :
    k.open_in_place nonce aad in_out ⦃ r =>
      if in_out.length < 16 then r.1 = .Err .DecryptFailed else
        let out := chacha20poly1305.xopen (bvs k.key.key.val) (bvs nonce.bytes.val) (bvs aad.val)
          (bvs (in_out.val.take (in_out.length - 16))) (bvs (in_out.val.drop (in_out.length - 16)))
        if out.2 then r.1 = .Ok r.2 ∧ bvs r.2.val = out.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate (in_out.length - 16) 0#u8 ⦄ := by
  unfold aead.RandomizedNonceKey.open_in_place
  by_cases hs : in_out.length < 16
  · rw [ite_eq_left hs]
    exact (WP.spec_ok _).2 (by rw [ite_eq_left hs])
  · rw [ite_eq_right hs]
    have hd : (in_out.val.drop (in_out.length - 16)).length = 16 := by simp [Slice.length] at *; omega
    rw [dite_eq_left hd]
    have hl : ∀ h, (Slice.from (List.take (in_out.length - 16) in_out.val) h).length = in_out.length - 16 := by
      intro h; rw [Slice.length, Slice.from_val, List.length_take]; simp only [Slice.length] at *; omega
    apply WP.spec_bind (xdecrypt_spec he hheld k.key nonce.bytes aad _ _ (by rw [hl]; omega))
    rintro ⟨r, body⟩ hr
    simp only [Slice.from_val, Std.Array.from_val] at hr
    split at hr
    · obtain ⟨rfl, hout⟩ := hr
      refine (WP.spec_ok _).2 ?_
      rw [ite_eq_right hs, ite_eq_left (by assumption)]
      simp_all
    · obtain ⟨rfl, hout⟩ := hr
      refine (WP.spec_ok _).2 ?_
      rw [ite_eq_right hs, ite_eq_right (by assumption)]
      simp_all

end rind.mcu.chacha20poly1305
