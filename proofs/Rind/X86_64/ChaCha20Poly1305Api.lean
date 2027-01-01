module
public import Rind.X86_64.ChaCha20Poly1305Core
public import Rind.X86_64.AeadApi
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# ChaCha20-Poly1305 and XChaCha20-Poly1305 through the AEAD API

The `chacha20_poly1305_*` theorems state what `aead::Key<ChaCha20Poly1305>`
returns, and the `randomized_nonce_key_*` ones what `RandomizedNonceKey`'s
XChaCha20-Poly1305 does, against RFC 8439 and draft-irtf-cfrg-xchacha-03 as
`Rind.Exec.ChaCha` transliterates them. The associated data is the concatenation of
the parts the caller gives, `rind.joined`. HChaCha20 runs HACL*'s rounds,
proved in `ChaCha20Poly1305Core`.

Below rind's Rust, each theorem takes `SealsAad` or `OpensAad` for the supplied
AAD and message length. For one part or none, that is `Seals` or `Opens`: the
target's `seal` or `open` dispatch computes RFC 8439's AEAD for a message that
long. Each target's `ChaCha20Poly1305` proves them where a proof covers the one
pass. A target whose dispatch also runs the separate passes proves those in
`ChaCha20Poly1305Separate`. For more parts, it is `mid::chacha20poly1305`'s
separate passes, which `ChaChaSealer` proves. `admin/prove` writes the aarch64
and MCU copies of this file from the x86_64 one, as it does the other proofs the
targets share.
-/

namespace rind.x86_64
open rind.x86_64.symmetric rind.x86_64.chacha20

/-! ## Associated data in parts -/

/-- What `seal` runs for `aad`'s parts and a message of `len` bytes: the
target's dispatch for one part or none, and separate passes for more. -/
structure SealsAad (aad : Slice (Slice U8)) (len : Nat) : Prop where
  entry : ∃ e, low.entry.Entry.new_secret = ok e
  one : aad.val.length ≤ 1 →
    ∀ s : Slice U8, s.val = joined aad → Seals s len
  parts : 1 < aad.val.length →
    ∀ (g : mid.chacha20poly1305.ChaCha20Poly1305) (nonce : Std.Array U8 12#usize)
      (inout : Slice U8) (tag : Std.Array U8 16#usize), inout.length = len →
    mid.chacha20poly1305.seal_parts g nonce aad inout tag ⦃ CipherSeals (TooLong aad len)
      (chacha20poly1305.seal (bvs g.key.val) (bvs nonce.val) (bvs (joined aad)) (bvs inout.val)) inout ⦄

/-- What `open` runs, as `SealsAad` states for `seal`. -/
structure OpensAad (aad : Slice (Slice U8)) (len : Nat) : Prop where
  entry : ∃ e, low.entry.Entry.new_secret = ok e
  one : aad.val.length ≤ 1 →
    ∀ s : Slice U8, s.val = joined aad → Opens s len
  parts : 1 < aad.val.length →
    ∀ (g : mid.chacha20poly1305.ChaCha20Poly1305) (nonce : Std.Array U8 12#usize)
      (inout : Slice U8) (tag : Std.Array U8 16#usize), inout.length = len →
    mid.chacha20poly1305.open_parts g nonce aad inout tag ⦃ CipherOpens (TooLong aad len)
      (chacha20poly1305.open (bvs g.key.val) (bvs nonce.val) (bvs (joined aad)) (bvs inout.val) (bvs tag.val)) inout ⦄

/-- One part of associated data needs only what its bytes do. -/
theorem seals_one {s : Slice U8} {len : Nat} (h : Seals s len) {aad : Slice (Slice U8)} (ha : aad.val = [s]) :
    SealsAad aad len :=
  ⟨h.1, fun _ t ht => by rwa [show t = s from (Slice.eq_iff t s).2 (ht.trans (joined_one s aad ha))],
    fun hl => absurd hl (by simp [ha])⟩

/-- `OpensAad`, as `seals_one`. -/
theorem opens_one {s : Slice U8} {len : Nat} (h : Opens s len) {aad : Slice (Slice U8)} (ha : aad.val = [s]) :
    OpensAad aad len :=
  ⟨h.1, fun _ t ht => by rwa [show t = s from (Slice.eq_iff t s).2 (ht.trans (joined_one s aad ha))],
    fun hl => absurd hl (by simp [ha])⟩

/-- One part is one of the caller's slices, or none. -/
private theorem one_part {aad : Slice (Slice U8)} {s : Slice U8} (had : ∀ p ∈ aad.val, p.length < 2 ^ 63)
    (hs : s.val = joined aad) (hl : aad.val.length ≤ 1) :
    s.length < 2 ^ 63 ∧ ∀ len, TooLong aad len ↔ ¬ len ≤ 2 ^ 38 - 64 := by
  constructor
  · rw [Slice.length, hs, joined]
    match h : aad.val with
    | [] => simp
    | [p] => simpa using had p (by simp [h])
    | _ :: _ :: _ => simp [h] at hl
  · intro len
    have : s.val.length ≤ Usize.max := s.property
    rw [hs] at this
    unfold TooLong
    omega

/-- `ChaCha20Poly1305::seal`: past the limits it refuses, and otherwise the
ciphertext in place and the tag are RFC 8439's. -/
theorem chacha20_poly1305_cipher_seal (g : mid.chacha20poly1305.ChaCha20Poly1305) (nonce : Std.Array U8 12#usize)
    (aad : Slice (Slice U8)) (inout : Slice U8) (tag : Std.Array U8 16#usize) (h : SealsAad aad inout.length)
    (had : ∀ p ∈ aad.val, p.length < 2 ^ 63)
    :
    mid.chacha20poly1305.ChaCha20Poly1305.seal g nonce aad inout tag ⦃ CipherSeals (TooLong aad inout.length)
      (chacha20poly1305.seal (bvs g.key.val) (bvs nonce.val) (bvs (joined aad)) (bvs inout.val)) inout ⦄ := by
  unfold mid.chacha20poly1305.ChaCha20Poly1305.seal
  apply WP.spec_bind (sole_spec aad)
  rintro (_ | s) ⟨hnone, hsome⟩
  · exact h.parts (hnone rfl) g nonce inout tag rfl
  · obtain ⟨hs, hl⟩ := hsome s rfl
    obtain ⟨hs63, hR⟩ := one_part had hs hl
    apply WP.spec_mono (chacha20_poly1305_encrypt_spec g nonce s inout tag (h.one hl s hs) hs63)
    intro r hr
    rw [hs] at hr
    unfold CipherSeals
    split at hr
    · rw [ite_eq_right (by rw [hR]; simpa using ‹_›)]; exact hr
    · rw [ite_eq_left (by rwa [hR])]; exact hr

/-- `ChaCha20Poly1305::open`: past the limits it refuses, and otherwise it
succeeds exactly when RFC 8439's tag is `tag`, or leaves zeros. -/
theorem chacha20_poly1305_cipher_open (g : mid.chacha20poly1305.ChaCha20Poly1305) (nonce : Std.Array U8 12#usize)
    (aad : Slice (Slice U8)) (inout : Slice U8) (tag : Std.Array U8 16#usize) (h : OpensAad aad inout.length)
    (had : ∀ p ∈ aad.val, p.length < 2 ^ 63)
    :
    mid.chacha20poly1305.ChaCha20Poly1305.open g nonce aad inout tag ⦃ CipherOpens (TooLong aad inout.length)
      (chacha20poly1305.open (bvs g.key.val) (bvs nonce.val) (bvs (joined aad)) (bvs inout.val) (bvs tag.val)) inout ⦄ := by
  unfold mid.chacha20poly1305.ChaCha20Poly1305.open
  apply WP.spec_bind (sole_spec aad)
  rintro (_ | s) ⟨hnone, hsome⟩
  · exact h.parts (hnone rfl) g nonce inout tag rfl
  · obtain ⟨hs, hl⟩ := hsome s rfl
    obtain ⟨hs63, hR⟩ := one_part had hs hl
    apply WP.spec_mono (chacha20_poly1305_decrypt_spec g nonce s inout tag (h.one hl s hs) hs63)
    intro r hr
    rw [hs] at hr
    unfold CipherOpens
    split at hr
    · rw [ite_eq_right (by rw [hR]; simpa using ‹_›)]
      dsimp only at hr
      split at hr
      · rw [ite_eq_left (by assumption)]; exact ⟨hr.1, hr.2.2⟩
      · rw [ite_eq_right (by assumption)]; exact hr
    · rw [ite_eq_left (by rwa [hR])]; exact hr

/-! ## The AEAD API -/

/-- `ChaCha20Poly1305`'s implementation of `aead::Algorithm`. -/
abbrev ChaCha := aead.ChaCha20Poly1305.Insts.RindAeadAlgorithmArrayU832ChaCha20Poly1305State

/-- An AEAD key for ChaCha20-Poly1305. -/
abbrev ChaChaKey := aead.Key aead.ChaCha20Poly1305 (Std.Array U8 32#usize) mid.chacha20poly1305.ChaCha20Poly1305
  mid.chacha20poly1305.State

/-- An AEAD key holding ChaCha20-Poly1305 for the key bytes `key`. -/
def ChaChaKeyHolds (key : List (BitVec 8)) (k : ChaChaKey) : Prop :=
  bvs (show mid.chacha20poly1305.ChaCha20Poly1305 from k).key.val = key

/-- `Key::expand` holds the 32 bytes it is given. -/
theorem chacha20_poly1305_expand (key : Slice U8) (hk : key.length = 32) :
    aead.Key.expand ChaCha key ⦃ k => ChaChaKeyHolds (bvs key.val) k ⦄ := by
  unfold aead.Key.expand
  simp only [mid.chacha20poly1305.ChaCha20Poly1305.Insts.RindAeadSealedCipherState.new,
    mid.chacha20poly1305.ChaCha20Poly1305.new, low.ct.secret_slice, core.mem.manually_drop.ManuallyDrop.new]
  step as ⟨x, hx⟩
  rcases x with a | e
  · obtain ⟨ha, -⟩ := hx
    simp only [core.result.Result.unwrap, Array.to_slice_mut,
      uncurry_apply_pair, Array.from_slice_self, bind_ok, lift]
    exact (WP.spec_ok _).2 (by rw [ChaChaKeyHolds, ha])
  · exact absurd hk hx

/-- `Key::new` holds the key's bytes. -/
theorem chacha20_poly1305_new (key : Std.Array U8 32#usize) :
    aead.Key.new ChaCha key ⦃ k => ChaChaKeyHolds (bvs key.val) k ⦄ := by
  unfold aead.Key.new
  simp only [Array.Insts.CoreConvertAsRefSlice.as_ref, bind_ok]
  apply WP.spec_mono (chacha20_poly1305_expand key.to_slice (by simp [Slice.length, Std.Array.to_slice]))
  intro k hk
  rwa [Std.Array.val_to_slice] at hk

/-- Sealing: past the limits it refuses, the message left as it is, and
otherwise the ciphertext in place and the tag are RFC 8439's. -/
theorem chacha20_poly1305_seal (key : List (BitVec 8)) (k : ChaChaKey)
    (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce) (aad : Slice (Slice U8)) (in_out : Slice U8)
    (h : SealsAad aad in_out.length) (had : ∀ p ∈ aad.val, p.length < 2 ^ 63)
    :
    aead.Key.seal_in_place_separate_tag ChaCha k nonce aad in_out ⦃ r =>
      if TooLong aad in_out.length then r.1 = .Err .WrongLength ∧ r.2 = in_out
      else
        ∃ tag : aead.Tag, r.1 = .Ok tag ∧ r.2.length = in_out.length ∧
          (bvs r.2.val, bvs tag.val) =
            chacha20poly1305.seal key (bvs nonce.val) (bvs (joined aad)) (bvs in_out.val) ⦄ := by
  obtain rfl := hk
  exact key_seal ChaCha k nonce aad in_out (chacha20_poly1305_cipher_seal k nonce aad in_out _ h had)

/-- Sealing through any buffer `InOut`: past the limits it refuses before the
buffer grows. Otherwise the buffer grows by the tag's 16 bytes, and a buffer
that does not is refused. The view then holds the ciphertext and the tag, RFC
8439's of what it held. `Q` is what the buffer's own `extend` and `as_mut`
give. -/
theorem chacha20_poly1305_seal_append_tag (key : List (BitVec 8)) (k : ChaChaKey)
    (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce) (aad : Slice (Slice U8))
    {InOut : Type} (AsMutInst : core.convert.AsMut InOut (Slice U8))
    (ExtendInst : core.iter.traits.collect.Extend InOut U8) (in_out : InOut) (view : Slice U8)
    (back : Slice U8 → InOut) (hview : AsMutInst.as_mut in_out = ok (view, back)) (h : SealsAad aad view.length)
    (had : ∀ p ∈ aad.val, p.length < 2 ^ 63)
    (Q : Slice U8 → (Slice U8 → InOut) → Prop)
    (hgrow : ∀ zeros : Slice U8, zeros.val = List.replicate 16 0#u8 →
      ExtendInst.extend (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter U8) (back view) zeros ⦃ g =>
        ∃ grown back, AsMutInst.as_mut g = ok (grown, back) ∧ Q grown back ⦄) :
    aead.Key.seal_in_place_append_tag ChaCha AsMutInst ExtendInst k nonce aad in_out ⦃ r =>
      if TooLong aad view.length then r = (.Err .WrongLength, back view)
      else ∃ grown back, Q grown back ∧
        if grown.length = view.length + 16 then
          ∃ s : Slice U8, r = (.Ok (), back s) ∧ s.length = view.length + 16 ∧
            (bvs (s.val.take view.length), bvs (s.val.drop view.length)) =
              chacha20poly1305.seal key (bvs nonce.val) (bvs (joined aad)) (bvs (grown.val.take view.length))
        else r = (.Err .WrongLength, back grown) ⦄ := by
  obtain rfl := hk
  exact key_seal_append ChaCha (out := fun m => chacha20poly1305.seal _ (bvs nonce.val) (bvs (joined aad)) m)
    k nonce aad AsMutInst ExtendInst in_out view back hview
    (by rw [← Slice.len_val]; exact check_lengths_spec aad view.len)
    (fun m hm => by
      rw [← hm] at h ⊢
      exact chacha20_poly1305_cipher_seal k nonce aad m _ h had) Q hgrow

/-- Sealing a `Vec<u8>` with room for the tag: the vector becomes the
ciphertext followed by the tag, RFC 8439's, or past the limits is refused, left
as it is. -/
theorem chacha20_poly1305_seal_append_tag_vec (key : List (BitVec 8))
    (k : ChaChaKey) (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce) (aad : Slice (Slice U8))
    (in_out : alloc.vec.Vec U8) (h : SealsAad aad in_out.length) (had : ∀ p ∈ aad.val, p.length < 2 ^ 63)
    (hroom : in_out.length + 16 ≤ Usize.max) :
    aead.Key.seal_in_place_append_tag ChaCha VecAsMut VecExtend k nonce aad in_out ⦃ r =>
      if TooLong aad in_out.length then r.1 = .Err .WrongLength ∧ r.2 = in_out
      else
        r.1 = .Ok () ∧ r.2.length = in_out.length + 16 ∧
          (bvs (r.2.val.take in_out.length), bvs (r.2.val.drop in_out.length)) =
            chacha20poly1305.seal key (bvs nonce.val) (bvs (joined aad)) (bvs in_out.val) ⦄ := by
  have hl : in_out.slice.length = in_out.length := rfl
  refine WP.spec_mono (chacha20_poly1305_seal_append_tag key k hk nonce aad VecAsMut VecExtend in_out
    in_out.slice (fun s => ⟨s⟩) (vec_as_mut in_out) (by rw [hl]; exact h) had
    (fun g b => g.val = in_out.val ++ List.replicate 16 0#u8 ∧ ∀ s, b s = ⟨s⟩)
    fun z hz => by
      rw [← hz]
      exact vec_grow in_out z (by rw [show z.length = 16 by simp [Slice.length, hz]]; exact hroom)) fun r hr => ?_
  rw [hl] at hr
  exact vec_sealed (out := fun m => chacha20poly1305.seal key (bvs nonce.val) (bvs (joined aad)) m) (v := in_out) hr

/-- Opening against a separate tag: refused as sealing is, the message left as
it is; otherwise the call succeeds exactly when RFC 8439's tag is `tag`,
returning the plaintext in place, and otherwise fails, leaving zeros. `r.2`
gives the buffer back once the caller is done with what `r.1` lends. -/
theorem chacha20_poly1305_open_separate_tag (key : List (BitVec 8))
    (k : ChaChaKey) (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce) (aad : Slice (Slice U8)) (tag : aead.Tag)
    (in_out : Slice U8) (h : OpensAad aad in_out.length) (had : ∀ p ∈ aad.val, p.length < 2 ^ 63)
    :
    aead.Key.open_in_place_separate_tag ChaCha k nonce aad tag in_out ⦃ r =>
      if TooLong aad in_out.length then r.1 = .Err .WrongLength ∧ r.2 r.1 = in_out
      else
        let out := chacha20poly1305.open key (bvs nonce.val) (bvs (joined aad)) (bvs in_out.val) (bvs tag.val)
        if out.2 then ∃ p : Slice U8, r.1 = .Ok p ∧ bvs p.val = out.1 ∧ ∀ s, r.2 (.Ok s) = s
        else r.1 = .Err .DecryptFailed ∧ (r.2 r.1).val = List.replicate in_out.length 0#u8 ⦄ := by
  obtain rfl := hk
  exact key_open_separate ChaCha k nonce aad tag in_out (chacha20_poly1305_cipher_open k nonce aad in_out tag h had)

/-- Opening the ciphertext followed by its tag: shorter than a tag is refused,
and otherwise the call opens the bytes before the tag against it, as
`chacha20_poly1305_open_separate_tag` states, leaving the tag after them. -/
theorem chacha20_poly1305_open (key : List (BitVec 8)) (k : ChaChaKey)
    (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce) (aad : Slice (Slice U8)) (in_out : Slice U8)
    (h : OpensAad aad (in_out.length - 16)) (had : ∀ p ∈ aad.val, p.length < 2 ^ 63)
    :
    aead.Key.open_in_place ChaCha k nonce aad in_out ⦃ r =>
      let m := in_out.length - 16
      let out := chacha20poly1305.open key (bvs nonce.val) (bvs (joined aad)) (bvs (in_out.val.take m))
        (bvs (in_out.val.drop m))
      if in_out.length < 16 then r.1 = .Err .DecryptFailed ∧ r.2 r.1 = in_out
      else if TooLong aad m then r.1 = .Err .WrongLength ∧ (r.2 r.1).val = in_out.val
      else if out.2 then ∃ p : Slice U8, r.1 = .Ok p ∧ bvs p.val = out.1 ∧
        ∀ s : Slice U8, s.length = m → (r.2 (.Ok s)).val = s.val ++ in_out.val.drop m
      else r.1 = .Err .DecryptFailed ∧ (r.2 r.1).val = List.replicate m 0#u8 ++ in_out.val.drop m ⦄ := by
  obtain rfl := hk
  exact key_open ChaCha (out := fun m tag => chacha20poly1305.open _ (bvs nonce.val) (bvs (joined aad)) m tag)
    k nonce aad in_out fun m tag hm => by
      rw [← hm] at h ⊢
      exact chacha20_poly1305_cipher_open k nonce aad m tag h had

/-! ## `RandomizedNonceKey`, XChaCha20-Poly1305 under a random nonce -/

/-- `XChaCha20Poly1305::seal`, as `chacha20_poly1305_cipher_seal` for
draft-irtf-cfrg-xchacha-03. -/
theorem xchacha20_poly1305_cipher_seal (k : mid.xchacha20poly1305.XChaCha20Poly1305) (nonce : Std.Array U8 24#usize)
    (aad : Slice (Slice U8)) (inout : Slice U8) (tag : Std.Array U8 16#usize) (h : SealsAad aad inout.length)
    (had : ∀ p ∈ aad.val, p.length < 2 ^ 63)
    :
    mid.xchacha20poly1305.XChaCha20Poly1305.seal k nonce aad inout tag ⦃ CipherSeals (TooLong aad inout.length)
      (chacha20poly1305.xchacha chacha20poly1305.seal
        (bvs k.key.val) (bvs nonce.val) (bvs (joined aad)) (bvs inout.val)) inout ⦄ := by
  obtain ⟨e, he⟩ := h.entry
  unfold mid.xchacha20poly1305.XChaCha20Poly1305.seal
  apply WP.spec_bind (sole_spec aad)
  rintro (_ | s) ⟨hnone, hsome⟩
  · simp only [he, bind_ok]
    apply WP.spec_bind (check_lengths_spec aad inout.len)
    rintro _ rfl
    rw [Slice.len_val]
    by_cases hR : TooLong aad inout.length
    · simp only [hR, ite_true, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        bind_tc_ok, WP.spec_ok, CipherSeals]
      exact ⟨trivial, trivial⟩
    simp only [ite_eq_right hR, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind (subkey_spec k nonce)
    rintro ⟨sk, sn⟩ hsk
    simp only [mid.chacha20poly1305.ChaCha20Poly1305.new, low.ct.secret_slice, Array.to_slice_mut,
      uncurry_apply_pair, Array.from_slice_self, bind_ok, lift]
    rw [chacha20poly1305.xchacha, ← hsk.1, ← hsk.2]
    exact h.parts (hnone rfl) ⟨sk⟩ sn inout tag rfl
  · obtain ⟨hs, hl⟩ := hsome s rfl
    obtain ⟨hs63, hR⟩ := one_part had hs hl
    apply WP.spec_mono (xchacha20_poly1305_encrypt_spec k nonce s inout tag (h.one hl s hs) hs63)
    intro r hr
    rw [hs] at hr
    unfold CipherSeals
    split at hr
    · rw [ite_eq_right (by rw [hR]; simpa using ‹_›)]; exact hr
    · rw [ite_eq_left (by rwa [hR])]; exact hr

/-- `XChaCha20Poly1305::open`, as `chacha20_poly1305_cipher_open` for
draft-irtf-cfrg-xchacha-03. -/
theorem xchacha20_poly1305_cipher_open (k : mid.xchacha20poly1305.XChaCha20Poly1305) (nonce : Std.Array U8 24#usize)
    (aad : Slice (Slice U8)) (inout : Slice U8) (tag : Std.Array U8 16#usize) (h : OpensAad aad inout.length)
    (had : ∀ p ∈ aad.val, p.length < 2 ^ 63)
    :
    mid.xchacha20poly1305.XChaCha20Poly1305.open k nonce aad inout tag ⦃ CipherOpens (TooLong aad inout.length)
      (chacha20poly1305.xchacha chacha20poly1305.open
        (bvs k.key.val) (bvs nonce.val) (bvs (joined aad)) (bvs inout.val) (bvs tag.val)) inout ⦄ := by
  obtain ⟨e, he⟩ := h.entry
  unfold mid.xchacha20poly1305.XChaCha20Poly1305.open
  apply WP.spec_bind (sole_spec aad)
  rintro (_ | s) ⟨hnone, hsome⟩
  · simp only [he, bind_ok]
    apply WP.spec_bind (check_lengths_spec aad inout.len)
    rintro _ rfl
    rw [Slice.len_val]
    by_cases hR : TooLong aad inout.length
    · simp only [hR, ite_true, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        bind_tc_ok, WP.spec_ok, CipherOpens]
      exact ⟨trivial, trivial⟩
    simp only [ite_eq_right hR, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind (subkey_spec k nonce)
    rintro ⟨sk, sn⟩ hsk
    simp only [mid.chacha20poly1305.ChaCha20Poly1305.new, low.ct.secret_slice, Array.to_slice_mut,
      uncurry_apply_pair, Array.from_slice_self, bind_ok, lift]
    rw [chacha20poly1305.xchacha, ← hsk.1, ← hsk.2]
    exact h.parts (hnone rfl) ⟨sk⟩ sn inout tag rfl
  · obtain ⟨hs, hl⟩ := hsome s rfl
    obtain ⟨hs63, hR⟩ := one_part had hs hl
    apply WP.spec_mono (xchacha20_poly1305_decrypt_spec k nonce s inout tag (h.one hl s hs) hs63)
    intro r hr
    rw [hs] at hr
    unfold CipherOpens
    split at hr
    · rw [ite_eq_right (by rw [hR]; simpa using ‹_›)]
      dsimp only at hr
      split at hr
      · rw [ite_eq_left (by assumption)]; exact ⟨hr.1, hr.2.2⟩
      · rw [ite_eq_right (by assumption)]; exact hr
    · rw [ite_eq_left (by rwa [hR])]; exact hr

/-- The bytes a `RandomizedNonceKey` holds. -/
abbrev randomKey (k : aead.RandomizedNonceKey) : List (BitVec 8) :=
  bvs (show mid.xchacha20poly1305.XChaCha20Poly1305 from k).key.val

/-- `RandomizedNonceKey::new` holds the key's bytes. -/
theorem randomized_nonce_key_new (key : Std.Array U8 32#usize) :
    aead.RandomizedNonceKey.new key ⦃ k => randomKey k = bvs key.val ⦄ := by
  unfold aead.RandomizedNonceKey.new mid.xchacha20poly1305.XChaCha20Poly1305.new
  simp [low.ct.secret_slice, Array.to_slice_mut,
    uncurry_apply_pair, Array.from_slice_self, lift, WP.spec_ok]

/-- The system's random source fills the nonce, or its failure is `RngFailed`. -/
private theorem random_fill {rr : core.result.Result Unit getrandom.error.Error} {s nonce : Slice U8}
    (hfill : getrandom.fill s = ok (rr, nonce)) :
    mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill () s ⦃ r =>
      r.1 = (match (generalizing := false) rr with | .Ok _ => .Ok () | .Err _ => .Err .RngFailed) ∧ r.2.2 = nonce ⦄ := by
  unfold mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
  rw [hfill]
  rcases rr with ⟨⟨⟩⟩ | e
  · simp [core.result.Result.map_err, WP.spec_ok]
  · simp [core.result.Result.map_err, WP.spec_ok,
      mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]

/-- Sealing in place with a separate tag, when the system's random source fills
the nonce with `nonce`: past the limits it refuses, and it fails if the source
does, leaving the message either way. Otherwise it returns `nonce` with
draft-irtf-cfrg-xchacha-03's ciphertext and tag. -/
theorem randomized_nonce_key_seal_separate_tag (k : aead.RandomizedNonceKey) (aad : Slice (Slice U8))
    (in_out : Slice U8) (h : SealsAad aad in_out.length) (had : ∀ p ∈ aad.val, p.length < 2 ^ 63)
    (rr : core.result.Result Unit getrandom.error.Error) (nonce : Slice U8)
    (hfill : getrandom.fill (Std.Array.repeat 24#usize 0#u8).to_slice = ok (rr, nonce)) :
    aead.RandomizedNonceKey.seal_in_place_separate_tag k aad in_out ⦃ r =>
      if TooLong aad in_out.length then r = (.Err .WrongLength, in_out)
      else match (generalizing := false) rr with
        | .Err _ => r = (.Err .RngFailed, in_out)
        | .Ok _ => ∃ (n : aead.RandomNonce) (tag : aead.Tag), r.1 = .Ok (n, tag) ∧ n.val = nonce.val ∧
          r.2.length = in_out.length ∧ (bvs r.2.val, bvs tag.val) =
            chacha20poly1305.xchacha chacha20poly1305.seal
              (randomKey k) (bvs nonce.val) (bvs (joined aad)) (bvs in_out.val) ⦄ := by
  have hn : nonce.length = 24 := getrandom.fill_length hfill
  unfold aead.RandomizedNonceKey.seal_in_place_separate_tag
  apply WP.spec_bind (check_lengths_spec aad in_out.len)
  rintro _ rfl
  rw [Slice.len_val]
  by_cases hR : TooLong aad in_out.length
  · simp only [hR, ite_true, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok, WP.spec_ok]
  simp only [hR, ite_false, core.result.Result.Insts.CoreOpsTry.branch, lift, Std.Array.to_slice_mut, bind_ok,
    uncurry_apply_pair]
  apply WP.spec_bind (random_fill hfill)
  rintro ⟨r, u, s2⟩ ⟨hr, hs2⟩
  dsimp only at hr hs2
  subst hr hs2
  rcases rr with ⟨⟨⟩⟩ | e
  swap
  · simp only [uncurry_apply_pair, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok, WP.spec_ok]
  simp only [uncurry_apply_pair, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  apply WP.spec_bind (xchacha20_poly1305_cipher_seal k _ aad in_out _ h had)
  rintro ⟨r, ct, tag⟩ hr
  have hfrom : ((Std.Array.repeat 24#usize 0#u8).from_slice s2).val = s2.val :=
    Std.Array.from_slice_val _ _ hn
  simp only [CipherSeals] at hr
  simp only [hR, ite_false] at hr
  obtain ⟨rfl, hcl, henc⟩ := hr
  simp only [uncurry_apply_pair, bind_ok]
  rw [hfrom] at henc
  exact (WP.spec_ok _).2 ⟨_, _, rfl, hfrom, hcl, henc⟩

/-- Sealing through any buffer `InOut`, when the system's random source fills
the nonce with `nonce`: past the limits it refuses, and it fails if the source
does, before the buffer grows. Otherwise it returns `nonce`, and the buffer
grows by the tag, as `chacha20_poly1305_seal_append_tag` states, to hold
draft-irtf-cfrg-xchacha-03's ciphertext and tag. -/
theorem randomized_nonce_key_seal_append_tag (k : aead.RandomizedNonceKey) (aad : Slice (Slice U8))
    {InOut : Type} (AsMutInst : core.convert.AsMut InOut (Slice U8))
    (ExtendInst : core.iter.traits.collect.Extend InOut U8) (in_out : InOut) (view : Slice U8)
    (back : Slice U8 → InOut) (hview : AsMutInst.as_mut in_out = ok (view, back)) (h : SealsAad aad view.length)
    (had : ∀ p ∈ aad.val, p.length < 2 ^ 63)
    (rr : core.result.Result Unit getrandom.error.Error) (nonce : Slice U8)
    (hfill : getrandom.fill (Std.Array.repeat 24#usize 0#u8).to_slice = ok (rr, nonce))
    (Q : Slice U8 → (Slice U8 → InOut) → Prop)
    (hgrow : ∀ zeros : Slice U8, zeros.val = List.replicate 16 0#u8 →
      ExtendInst.extend (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter U8) (back view) zeros ⦃ g =>
        ∃ grown back, AsMutInst.as_mut g = ok (grown, back) ∧ Q grown back ⦄) :
    aead.RandomizedNonceKey.seal_in_place_append_tag AsMutInst ExtendInst k aad in_out ⦃ r =>
      if TooLong aad view.length then r = (.Err .WrongLength, back view)
      else match (generalizing := false) rr with
        | .Err _ => r = (.Err .RngFailed, back view)
        | .Ok _ => ∃ grown back, Q grown back ∧
          if grown.length = view.length + 16 then
            ∃ (n : aead.RandomNonce) (s : Slice U8), r = (.Ok n, back s) ∧ n.val = nonce.val ∧
              s.length = view.length + 16 ∧ (bvs (s.val.take view.length), bvs (s.val.drop view.length)) =
                chacha20poly1305.xchacha chacha20poly1305.seal
                  (randomKey k) (bvs nonce.val) (bvs (joined aad)) (bvs (grown.val.take view.length))
          else r = (.Err .WrongLength, back grown) ⦄ := by
  have hT : aead.TAG_LEN.val = 16 := by simp [aead.TAG_LEN]
  have hvl := Slice.len_val view
  have hn : nonce.length = 24 := getrandom.fill_length hfill
  unfold aead.RandomizedNonceKey.seal_in_place_append_tag
  simp only [hview, bind_ok, uncurry_apply_pair]
  apply WP.spec_bind (check_lengths_spec aad view.len)
  rintro _ rfl
  rw [hvl]
  by_cases hR : TooLong aad view.length
  · simp only [hR, ite_true, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok, WP.spec_ok]
  simp only [hR, ite_false, core.result.Result.Insts.CoreOpsTry.branch, lift, Std.Array.to_slice_mut, bind_ok]
  apply WP.spec_bind (random_fill hfill)
  rintro ⟨r, u, s2⟩ ⟨hr, hs2⟩
  dsimp only at hr hs2
  subst hr hs2
  rcases rr with ⟨⟨⟩⟩ | e
  swap
  · simp only [uncurry_apply_pair, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok, WP.spec_ok]
  simp only [uncurry_apply_pair, bind_ok]
  apply WP.spec_bind (append_tag_room_spec AsMutInst ExtendInst _ view.len aead.TAG_LEN (by omega) Q
    (fun z hz => hgrow z (by rw [hz, hT])))
  rintro ⟨o, room⟩ ⟨grown, back', hQ, hg⟩
  rw [hvl, hT] at hg
  dsimp only at hg ⊢
  by_cases hl : grown.length = view.length + 16
  swap
  · rw [ite_eq_right hl] at hg
    obtain ⟨rfl, hb⟩ := hg
    refine (WP.spec_ok _).2 ⟨grown, back', hQ, ?_⟩
    rw [ite_eq_right hl, hb]
  rw [ite_eq_left hl] at hg
  obtain ⟨rfl, hb⟩ := hg
  apply WP.spec_bind (split_room_spec grown view.len 16 (by omega))
  rintro ⟨⟨m, rest⟩, join⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4 ⊢
  have hml : m.length = view.length := by omega
  apply WP.spec_bind (xchacha20_poly1305_cipher_seal k _ aad m _ (by rw [hml]; exact h) had
   )
  rintro ⟨r, ct, tag⟩ hr
  rw [hml] at hr
  simp only [CipherSeals, hR, ite_false] at hr
  obtain ⟨rfl, hcl, henc⟩ := hr
  simp only [uncurry_apply_pair, bind_ok]
  have htl : tag.to_slice.length = 16 := by simp [Slice.length, Std.Array.to_slice]
  apply WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ rest tag.to_slice (by omega))
  rintro _ rfl
  have hj := h4 ct tag.to_slice (by omega) htl
  have hcl' : ct.val.length = view.length := by change ct.length = _; omega
  have hfrom : ((Std.Array.repeat 24#usize 0#u8).from_slice s2).val = s2.val :=
    Std.Array.from_slice_val _ _ hn
  refine (WP.spec_ok _).2 ⟨grown, back', hQ, ?_⟩
  rw [ite_eq_left hl]
  refine ⟨_, join (ct, tag.to_slice), by rw [hb], hfrom, ?_, ?_⟩
  · rw [Slice.length, hj, List.length_append, hcl']; exact congrArg _ htl
  · rw [hj, List.take_left' hcl', List.drop_left' hcl', Std.Array.val_to_slice, ← hvl, ← h2]
    rw [hfrom] at henc
    exact henc

/-- Sealing a `Vec<u8>` with room for the tag, when the system's random
source fills the nonce with `nonce`: the call fails if the source does,
leaving the vector, and otherwise returns `nonce` and makes the vector the
ciphertext followed by the tag, draft-irtf-cfrg-xchacha-03's. Past the limits
it refuses, leaving the vector as it is. -/
theorem randomized_nonce_key_seal_append_tag_vec (k : aead.RandomizedNonceKey)
    (aad : Slice (Slice U8)) (in_out : alloc.vec.Vec U8) (h : SealsAad aad in_out.length)
    (had : ∀ p ∈ aad.val, p.length < 2 ^ 63)
    (hroom : in_out.length + 16 ≤ Usize.max)
    (rr : core.result.Result Unit getrandom.error.Error) (nonce : Slice U8)
    (hfill : getrandom.fill (Std.Array.repeat 24#usize 0#u8).to_slice = ok (rr, nonce)) :
    aead.RandomizedNonceKey.seal_in_place_append_tag VecAsMut VecExtend k aad in_out ⦃ r =>
      if TooLong aad in_out.length then r.1 = .Err .WrongLength ∧ r.2 = in_out
      else match (generalizing := false) rr with
        | .Err _ => r.1 = .Err .RngFailed ∧ r.2 = in_out
        | .Ok _ => ∃ n : aead.RandomNonce, r.1 = .Ok n ∧ n.val = nonce.val ∧ r.2.length = in_out.length + 16 ∧
            (bvs (r.2.val.take in_out.length), bvs (r.2.val.drop in_out.length)) =
              chacha20poly1305.xchacha chacha20poly1305.seal
                (randomKey k) (bvs nonce.val) (bvs (joined aad)) (bvs in_out.val) ⦄ := by
  have hl : in_out.slice.length = in_out.length := rfl
  have hvl : in_out.val.length = in_out.length := rfl
  refine WP.spec_mono (randomized_nonce_key_seal_append_tag k aad VecAsMut VecExtend in_out
    in_out.slice (fun s => ⟨s⟩) (vec_as_mut in_out) (by rw [hl]; exact h) had rr nonce hfill
    (fun g b => g.val = in_out.val ++ List.replicate 16 0#u8 ∧ ∀ s, b s = ⟨s⟩)
    fun z hz => by
      rw [← hz]
      exact vec_grow in_out z (by rw [show z.length = 16 by simp [Slice.length, hz]]; exact hroom)) fun r hr => ?_
  rw [hl] at hr
  split at hr
  · rw [ite_eq_left (by assumption)]; subst hr; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right (by assumption)]
    rcases rr with ⟨⟨⟩⟩ | e
    · obtain ⟨grown, back, ⟨hg, hb⟩, hr⟩ := hr
      rw [ite_eq_left (by simp [Slice.length, hg])] at hr
      obtain ⟨n, s, rfl, hnv, hsl, henc⟩ := hr
      rw [hg, List.take_left' hvl] at henc
      dsimp only
      rw [hb]
      exact ⟨n, rfl, hnv, hsl, henc⟩
    · dsimp only at hr ⊢
      subst hr
      exact ⟨rfl, rfl⟩

/-- Opening against a separate tag under the nonce sealing returned, as
`chacha20_poly1305_open_separate_tag` for draft-irtf-cfrg-xchacha-03. -/
theorem randomized_nonce_key_open_separate_tag (k : aead.RandomizedNonceKey)
    (nonce : aead.RandomNonce) (aad : Slice (Slice U8)) (tag : aead.Tag) (in_out : Slice U8)
    (h : OpensAad aad in_out.length) (had : ∀ p ∈ aad.val, p.length < 2 ^ 63)
    :
    aead.RandomizedNonceKey.open_in_place_separate_tag k nonce aad tag in_out ⦃ r =>
      if TooLong aad in_out.length then r.1 = .Err .WrongLength ∧ r.2 r.1 = in_out
      else
        let out := chacha20poly1305.xchacha chacha20poly1305.open
          (randomKey k) (bvs nonce.val) (bvs (joined aad)) (bvs in_out.val) (bvs tag.val)
        if out.2 then ∃ p : Slice U8, r.1 = .Ok p ∧ bvs p.val = out.1 ∧ ∀ s, r.2 (.Ok s) = s
        else r.1 = .Err .DecryptFailed ∧ (r.2 r.1).val = List.replicate in_out.length 0#u8 ⦄ := by
  unfold aead.RandomizedNonceKey.open_in_place_separate_tag
  apply WP.spec_bind (xchacha20_poly1305_cipher_open k nonce aad in_out tag h had)
  rintro ⟨r, p⟩ hr
  have := opened_in_place hr
  rcases r with ⟨⟨⟩⟩ | e <;> exact this

/-- Opening the ciphertext followed by its tag under the nonce sealing
returned: shorter than a tag is refused, and otherwise the call opens the bytes
before the tag against it, as `randomized_nonce_key_open_separate_tag` states,
leaving the tag after them. -/
theorem randomized_nonce_key_open (k : aead.RandomizedNonceKey)
    (nonce : aead.RandomNonce) (aad : Slice (Slice U8)) (in_out : Slice U8) (h : OpensAad aad (in_out.length - 16))
    (had : ∀ p ∈ aad.val, p.length < 2 ^ 63)
    :
    aead.RandomizedNonceKey.open_in_place k nonce aad in_out ⦃ r =>
      let m := in_out.length - 16
      let out := chacha20poly1305.xchacha chacha20poly1305.open
        (randomKey k) (bvs nonce.val) (bvs (joined aad)) (bvs (in_out.val.take m)) (bvs (in_out.val.drop m))
      if in_out.length < 16 then r.1 = .Err .DecryptFailed ∧ r.2 r.1 = in_out
      else if TooLong aad m then r.1 = .Err .WrongLength ∧ (r.2 r.1).val = in_out.val
      else if out.2 then ∃ p : Slice U8, r.1 = .Ok p ∧ bvs p.val = out.1 ∧
        ∀ s : Slice U8, s.length = m → (r.2 (.Ok s)).val = s.val ++ in_out.val.drop m
      else r.1 = .Err .DecryptFailed ∧ (r.2 r.1).val = List.replicate m 0#u8 ++ in_out.val.drop m ⦄ :=
  open_split (out := fun m tag => chacha20poly1305.xchacha chacha20poly1305.open
      (randomKey k) (bvs nonce.val) (bvs (joined aad)) m tag)
    (aead.RandomizedNonceKey.open_in_place_separate_tag k nonce aad) in_out fun m tag hm => by
      rw [← hm] at h ⊢
      exact randomized_nonce_key_open_separate_tag k nonce aad tag m h had

end rind.x86_64
