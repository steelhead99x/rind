module
public import Rind.X86_64.AesGcmApi
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale

/-!
# AES-GCM's custom-IV key

`aead::gcm::Key` takes an IV of any length and makes tags of one `TagLength`,
over an `aead::Key` for a 96-bit IV and `mid::gcm_sealer`'s `seal_any` and
`open_any` for any other. Its tags are the first bytes of AES-GCM's.
-/

namespace rind.x86_64
open rind.x86_64.aes rind.x86_64.symmetric rind.gcm

/-- The bytes a `TagLength` names. -/
def tagBytes : aead.gcm.TagLength → Usize
  | .Full => 16#usize
  | .Truncated120 => 15#usize
  | .Truncated112 => 14#usize
  | .Truncated104 => 13#usize
  | .Truncated96 => 12#usize
  | .Truncated64 => 8#usize
  | .Truncated32 => 4#usize

theorem tag_length_bytes (t : aead.gcm.TagLength) : aead.gcm.TagLength.bytes t = ok (tagBytes t) := by
  cases t <;> rfl

/-- A key's tags are at most 16 bytes. -/
theorem tag_bytes_le (t : aead.gcm.TagLength) : (tagBytes t).val ≤ 16 := by
  cases t <;> decide

theorem bvs_take (l : List U8) (n : Nat) : bvs (l.take n) = (bvs l).take n := List.map_take ..

/-- Writing `s` at the front of `l` leaves `s` as its first bytes. -/
private theorem take_setSlice {α : Type} (l s : List α) (h : s.length ≤ l.length) :
    (l.setSlice! 0 s).take s.length = s := by
  simp [List.setSlice!, Nat.min_eq_left h]

variable {A : Type} {n : Usize} {J : aead.gcm.AesGcmAlgorithm A (Std.Array U8 n) mid.gcm_sealer.State}
  {alg : Algorithm}

/-- An algorithm `aead::gcm::Key` takes is one of AES-GCM's. -/
abbrev GcmKeyAlgorithm (J : aead.gcm.AesGcmAlgorithm A (Std.Array U8 n) mid.gcm_sealer.State) (alg : Algorithm) : Prop :=
  GcmAlgorithm J.AlgorithmSelfSelf_Clause0_KeyBytesAesGcmSelf_Clause0_Clause5_StateInst alg

/-- `Key::new` for AES-128, AES-192, or AES-256 holds AES-GCM under the key's
bytes, and the tag length. -/
theorem gcm_key_new (h : RunsAesGcm) (hJ : GcmKeyAlgorithm J alg) (key : Std.Array U8 n) (tag_len : aead.gcm.TagLength) :
    aead.gcm.Key.new J key tag_len ⦃ k => k.tag_len = tag_len ∧ KeyReady alg (bvs key.val) k.key ⦄ := by
  unfold aead.gcm.Key.new
  apply WP.spec_bind (aes_gcm_new_of h hJ key)
  intro k hk
  simp only [core.mem.manually_drop.ManuallyDrop.new, bind_ok]
  exact (WP.spec_ok _).2 ⟨rfl, hk⟩

/-- `Tag::as_ref` is the tag's first `len` bytes. -/
theorem gcm_tag_as_ref (tag : aead.gcm.Tag) (h : tag.len.val ≤ 16) :
    aead.gcm.Tag.Insts.CoreConvertAsRefSliceU8.as_ref tag ⦃ s =>
      s.val = tag.bytes.val.take tag.len.val ∧ s.length = tag.len.val ⦄ :=
  index_tag tag.bytes tag.len h

/-- Sealing under any IV: AAD past AES-GCM's limit, or a message past
2^36 - 32 bytes, is refused, the message left as it is; otherwise the
ciphertext in place is AES-GCM's, and the tag, of the key's length, the first
bytes of AES-GCM's. -/
theorem gcm_key_seal (he : ∃ e, low.entry.Entry.new_secret = ok e) (hJ : GcmKeyAlgorithm J alg)
    (key : List (BitVec 8)) (k : aead.gcm.Key A (Std.Array U8 n) mid.gcm_sealer.State) (hk : KeyReady alg key k.key)
    (iv : aead.gcm.Iv) (hiv : 0 < iv.length ∧ iv.length < 2 ^ 61)
    (aad : Slice (Slice U8)) (in_out : Slice U8) :
    aead.gcm.Key.seal_in_place_separate_tag J k iv aad in_out ⦃ r =>
      let out := gcmEncrypt alg key (bvs iv.val) (bvs in_out.val) (bvs (joined aad))
      if AadTooLong aad ∨ 2 ^ 36 - 32 < in_out.length then r.1 = .Err .WrongLength ∧ r.2 = in_out
      else
        ∃ tag, r.1 = .Ok tag ∧ tag.len = tagBytes k.tag_len ∧ r.2.length = in_out.length ∧
          bvs r.2.val = out.1 ∧ bvs (tag.bytes.val.take tag.len.val) = out.2.take tag.len.val ⦄ := by
  have hle := tag_bytes_le k.tag_len
  unfold aead.gcm.Key.seal_in_place_separate_tag aead.gcm.Key.impl.tag_len
  rw [tag_length_bytes]
  simp only [bind_ok]
  step as ⟨r, hr⟩
  cases r with
  | Ok nonce =>
    obtain ⟨hv, -⟩ := hr
    simp only [aead.Nonce.assume_unique_for_key, core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDeref.deref,
      bind_ok]
    apply WP.spec_bind (key_seal _ k.key nonce aad in_out (aes_gcm_cipher_seal he hJ hk nonce aad in_out _))
    rintro ⟨r, out⟩ hr
    by_cases hl : AadTooLong aad ∨ 2 ^ 36 - 32 < in_out.length
    · rw [ite_eq_left hl] at hr
      obtain ⟨rfl, rfl⟩ := hr
      simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok]
      refine (WP.spec_ok _).2 ?_
      dsimp only
      rw [ite_eq_left hl]
      exact ⟨rfl, rfl⟩
    · rw [ite_eq_right hl] at hr
      obtain ⟨tag, rfl, hlen, henc⟩ := hr
      rw [hv] at henc
      simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      apply WP.spec_bind (rind.spec.index_mut_from_spec tag (tagBytes k.tag_len) hle)
      rintro ⟨s, back⟩ ⟨hs, hback⟩
      apply WP.spec_bind (core.slice.Slice.fill.spec core.clone.CloneU8 s 0#u8 (by simp [WP.spec_ok]))
      rintro s1 ⟨hs1, -⟩
      refine (WP.spec_ok _).2 ?_
      dsimp only
      rw [ite_eq_right hl, ← henc]
      refine ⟨_, rfl, rfl, hlen, rfl, ?_⟩
      have ht : tag.val.length = 16 := tag.property
      dsimp only
      rw [hback s1 (by rw [← hs, ← hs1]), List.take_left' (by rw [List.length_take, ht]; exact Nat.min_eq_left hle)]
      exact bvs_take ..
  | Err e =>
    simp only [aead.gcm.Key.aes_gcm, core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDeref.deref, bind_ok]
    apply WP.spec_bind (Array.index_mut_SliceIndexRangeToUsizeSlice (Std.Array.repeat 16#usize 0#u8) _
      (by scalar_tac))
    rintro ⟨s, back⟩ ⟨-, hs2, hback⟩
    apply WP.spec_bind (aes.mid.gcm_sealer.seal_any_spec he hk.1 hk.2 iv aad in_out s
      (by rw [hs2]; exact hle))
    rintro ⟨r, out, s'⟩ hr
    simp only [show ¬ iv.length = 0 by omega, show ¬ 2 ^ 61 ≤ iv.length by omega, false_or] at hr
    by_cases hl : AadTooLong aad ∨ 2 ^ 36 - 32 < in_out.length
    · rw [ite_eq_left hl] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok]
      refine (WP.spec_ok _).2 ?_
      dsimp only
      rw [ite_eq_left hl]
      exact ⟨rfl, rfl⟩
    · rw [ite_eq_right hl] at hr
      obtain ⟨rfl, hlen, hsl, hout, htag⟩ := hr
      simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      refine (WP.spec_ok _).2 ?_
      dsimp only
      rw [ite_eq_right hl]
      refine ⟨_, rfl, rfl, hlen, hout, ?_⟩
      have hs' : s'.val.length = (tagBytes k.tag_len).val := by
        rw [show s'.val.length = s'.length from rfl, hsl, hs2]
      dsimp only at htag ⊢
      rw [hback, ← hs', take_setSlice _ _ (by have := (Std.Array.repeat 16#usize 0#u8).property; rw [hs', this]; exact hle),
        htag, hs2, hs']

/-- Sealing through any buffer `InOut` under any IV: as
`aes_gcm_seal_append_tag`, with a tag of the key's length. -/
theorem gcm_key_seal_append_tag (he : ∃ e, low.entry.Entry.new_secret = ok e) (hJ : GcmKeyAlgorithm J alg)
    (key : List (BitVec 8)) (k : aead.gcm.Key A (Std.Array U8 n) mid.gcm_sealer.State) (hk : KeyReady alg key k.key)
    (iv : aead.gcm.Iv) (hiv : 0 < iv.length ∧ iv.length < 2 ^ 61)
    (aad : Slice (Slice U8)) {InOut : Type} (AsMutInst : core.convert.AsMut InOut (Slice U8))
    (ExtendInst : core.iter.traits.collect.Extend InOut U8) (in_out : InOut) (view : Slice U8)
    (back : Slice U8 → InOut) (hview : AsMutInst.as_mut in_out = ok (view, back))
    (Q : Slice U8 → (Slice U8 → InOut) → Prop)
    (hgrow : ∀ zeros : Slice U8, zeros.val = List.replicate (tagBytes k.tag_len).val 0#u8 →
      ExtendInst.extend (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter U8) (back view) zeros ⦃ g =>
        ∃ grown back, AsMutInst.as_mut g = ok (grown, back) ∧ Q grown back ⦄) :
    aead.gcm.Key.seal_in_place_append_tag J AsMutInst ExtendInst k iv aad in_out ⦃ r =>
      let t := (tagBytes k.tag_len).val
      if AadTooLong aad ∨ 2 ^ 36 - 32 < view.length then r = (.Err .WrongLength, back view)
      else ∃ grown back, Q grown back ∧
        if grown.length = view.length + t then
          let out := gcmEncrypt alg key (bvs iv.val) (bvs (grown.val.take view.length)) (bvs (joined aad))
          ∃ s : Slice U8, r = (.Ok (), back s) ∧ s.length = view.length + t ∧
            bvs (s.val.take view.length) = out.1 ∧ bvs (s.val.drop view.length) = out.2.take t
        else r = (.Err .WrongLength, back grown) ⦄ := by
  have hvl := Slice.len_val view
  have hle := tag_bytes_le k.tag_len
  unfold aead.gcm.Key.seal_in_place_append_tag aead.gcm.Key.impl.tag_len
  simp only [hview, bind_ok, uncurry_apply_pair, tag_length_bytes]
  apply WP.spec_bind (aes_gcm_check_lengths aad view.len)
  rintro _ rfl
  rw [hvl]
  by_cases hR : AadTooLong aad ∨ 2 ^ 36 - 32 < view.length
  · simp only [hR, ite_true, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
  simp only [hR, ite_false, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind (append_tag_room_spec AsMutInst ExtendInst _ view.len _ hle Q hgrow)
  rintro ⟨o, room⟩ ⟨grown, back', hQ, hg⟩
  rw [hvl] at hg
  dsimp only at hg ⊢
  by_cases hl : grown.length = view.length + (tagBytes k.tag_len).val
  swap
  · rw [ite_eq_right hl] at hg
    obtain ⟨rfl, hb⟩ := hg
    refine (WP.spec_ok _).2 ⟨grown, back', hQ, ?_⟩
    rw [ite_eq_right hl, hb]
  rw [ite_eq_left hl] at hg
  obtain ⟨rfl, hb⟩ := hg
  apply WP.spec_bind (split_room_spec grown view.len (tagBytes k.tag_len).val (by rw [hvl]; exact hl))
  rintro ⟨⟨m, rest⟩, join⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4 ⊢
  have hm : m.length = view.length := by omega
  apply WP.spec_bind (gcm_key_seal he hJ key k hk iv hiv aad m)
  rintro ⟨r, ct⟩ hr
  rw [hm] at hr
  simp only [hR, ite_false] at hr
  obtain ⟨tag, rfl, htl, hcl, hct, htag⟩ := hr
  simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind (gcm_tag_as_ref tag (by rw [htl]; exact hle))
  rintro s1 ⟨hs1, hs1l⟩
  apply WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ rest s1 (by rw [hs1l, h3, htl]))
  rintro s2 hs2
  subst hs2
  have hj := h4 ct s2 (by omega) (by rw [hs1l, htl])
  have hcl' : ct.val.length = view.length := hcl
  refine (WP.spec_ok _).2 ⟨grown, back', hQ, ?_⟩
  rw [ite_eq_left hl]
  refine ⟨join (ct, s2), by rw [hb], ?_, ?_, ?_⟩
  · rw [Slice.length, hj, List.length_append, hcl', ← htl, ← hs1l]
  · rw [hj, List.take_left' hcl', hct, h2, hvl]
  · rw [hj, List.drop_left' hcl', hs1, htag, h2, hvl, htl]

/-- `Key::open` under any IV, for a tag of at most 16 bytes: refused, the
message left as it is, if the IV is empty or past 2^61 - 1 bytes, or as sealing
is; otherwise it succeeds exactly when the
tag is the first bytes of AES-GCM's, and otherwise fails, leaving zeros. -/
theorem gcm_key_open_chain (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ())
    (key : List (BitVec 8)) (k : aead.gcm.Key A (Std.Array U8 n) mid.gcm_sealer.State) (hk : KeyReady alg key k.key)
    (iv : Slice U8)
    (aad : Slice (Slice U8)) (tag in_out : Slice U8)
    (htl : tag.length ≤ 16) :
    aead.gcm.Key.open J k iv aad tag in_out ⦃
      CipherOpens (iv.length = 0 ∨ 2 ^ 61 ≤ iv.length ∨ AadTooLong aad ∨ 2 ^ 36 - 32 < in_out.length)
        (gcmDecryptTrunc alg key (bvs iv.val) (bvs in_out.val) (bvs (joined aad)) (bvs tag.val)) in_out ⦄ := by
  have hany : mid.gcm_sealer.open_any k.key iv aad in_out tag ⦃
      CipherOpens (iv.length = 0 ∨ 2 ^ 61 ≤ iv.length ∨ AadTooLong aad ∨ 2 ^ 36 - 32 < in_out.length)
        (gcmDecryptTrunc alg key (bvs iv.val) (bvs in_out.val) (bvs (joined aad)) (bvs tag.val)) in_out ⦄ := by
    apply WP.spec_mono (aes.mid.gcm_sealer.open_any_spec he hheld hk.1 hk.2 iv aad in_out tag htl
     )
    exact fun _ hr => hr
  unfold aead.gcm.Key.open
  simp only [aead.gcm.Key.aes_gcm, core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDeref.deref, bind_ok]
  by_cases h12 : iv.length = 12
  · obtain ⟨n, hn, hnv⟩ := try_from_len 12#usize iv h12
    by_cases h16 : tag.length = 16
    · obtain ⟨a, ha, hav⟩ := try_from_len 16#usize tag h16
      simp only [hn, ha, bind_ok]
      rw [gcmDecryptTrunc_full _ _ _ _ _ _ (by simpa [bvs] using h16), ← hav, ← hnv]
      apply WP.spec_mono (aes.mid.gcm_sealer.open_spec he hheld hk.1 hk.2 n aad in_out a)
      intro r hr
      simpa only [CipherOpens, show ¬ iv.length = 0 by omega, show ¬ 2 ^ 61 ≤ iv.length by omega, false_or] using hr
    · simp only [hn, try_from_ne 16#usize tag h16, bind_ok]
      exact hany
  · by_cases h16 : tag.length = 16
    · obtain ⟨a, ha, -⟩ := try_from_len 16#usize tag h16
      simp only [try_from_ne 12#usize iv h12, ha, bind_ok]
      exact hany
    · simp only [try_from_ne 12#usize iv h12, try_from_ne 16#usize tag h16, bind_ok]
      exact hany

/-- `Key::open_in_place_separate_tag` under any IV: a tag that is not the
key's length is refused, `in_out` left as it was, and so is an empty IV, one
past 2^61 - 1 bytes, or what sealing refuses; otherwise it succeeds exactly when the tag is the first bytes of
AES-GCM's, and otherwise fails, leaving zeros. -/
theorem gcm_key_open_separate_tag (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ())
    (key : List (BitVec 8)) (k : aead.gcm.Key A (Std.Array U8 n) mid.gcm_sealer.State) (hk : KeyReady alg key k.key)
    (iv : Slice U8)
    (aad : Slice (Slice U8)) (tag in_out : Slice U8) :
    aead.gcm.Key.open_in_place_separate_tag J k iv aad tag in_out ⦃ r =>
      let out := gcmDecryptTrunc alg key (bvs iv.val) (bvs in_out.val) (bvs (joined aad)) (bvs tag.val)
      if tag.length ≠ (tagBytes k.tag_len).val ∨ iv.length = 0 ∨ 2 ^ 61 ≤ iv.length ∨ AadTooLong aad ∨ 2 ^ 36 - 32 < in_out.length then
        r.1 = .Err .WrongLength ∧ r.2 r.1 = in_out
      else if out.2 then ∃ p : Slice U8, r.1 = .Ok p ∧ bvs p.val = out.1 ∧ ∀ s, r.2 (.Ok s) = s
      else r.1 = .Err .DecryptFailed ∧ (r.2 r.1).val = List.replicate in_out.length 0#u8 ⦄ := by
  have hv := Slice.len_val tag
  unfold aead.gcm.Key.open_in_place_separate_tag aead.gcm.Key.impl.tag_len
  rw [tag_length_bytes, bind_ok]
  by_cases hlen : tag.length = (tagBytes k.tag_len).val
  · have hne : (tag.len != tagBytes k.tag_len) = false := by
      rw [bne_eq_false_iff_eq]; exact UScalar.eq_of_val_eq (by omega)
    simp only [hne, Bool.false_eq_true, ite_false, hlen, ne_eq, not_true_eq_false, false_or]
    apply WP.spec_bind (gcm_key_open_chain he hheld key k hk iv aad tag in_out
      (by rw [hlen]; exact tag_bytes_le _))
    rintro ⟨r, p⟩ hr
    have := opened_in_place hr
    cases r <;> exact this
  · have hne : (tag.len != tagBytes k.tag_len) = true := by
      rw [bne_iff_ne]; intro h; apply hlen; rw [← hv, h]
    simp only [hne, ite_true, hlen, ne_eq, not_false_eq_true, true_or]
    exact (WP.spec_ok _).2 ⟨rfl, rfl⟩

/-- `Key::open_in_place` under any IV: it is refused if `in_out` is shorter
than the key's tag, and so is an empty IV, one past 2^61 - 1 bytes, or what
sealing refuses; otherwise it opens the
bytes before its last tag's length, which must be the first bytes of
AES-GCM's tag, leaving the tag after them. -/
theorem gcm_key_open (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ())
    (key : List (BitVec 8)) (k : aead.gcm.Key A (Std.Array U8 n) mid.gcm_sealer.State) (hk : KeyReady alg key k.key)
    (iv : Slice U8)
    (aad : Slice (Slice U8)) (in_out : Slice U8) :
    aead.gcm.Key.open_in_place J k iv aad in_out ⦃ r =>
      let m := in_out.length - (tagBytes k.tag_len).val
      let out := gcmDecryptTrunc alg key (bvs iv.val) (bvs (in_out.val.take m)) (bvs (joined aad))
        (bvs (in_out.val.drop m))
      if in_out.length < (tagBytes k.tag_len).val then r.1 = .Err .DecryptFailed ∧ r.2 r.1 = in_out
      else if iv.length = 0 ∨ 2 ^ 61 ≤ iv.length ∨ AadTooLong aad ∨ 2 ^ 36 - 32 < m then r.1 = .Err .WrongLength ∧ (r.2 r.1).val = in_out.val
      else if out.2 then ∃ p : Slice U8, r.1 = .Ok p ∧ bvs p.val = out.1 ∧
        ∀ s : Slice U8, s.length = m → (r.2 (.Ok s)).val = s.val ++ in_out.val.drop m
      else r.1 = .Err .DecryptFailed ∧ (r.2 r.1).val = List.replicate m 0#u8 ++ in_out.val.drop m ⦄ := by
  have hle := tag_bytes_le k.tag_len
  have hil := Slice.len_val in_out
  have hc := Usize.checked_sub_bv_spec in_out.len (tagBytes k.tag_len)
  unfold aead.gcm.Key.open_in_place aead.gcm.Key.impl.tag_len
  rw [tag_length_bytes, bind_ok]
  simp only [lift, bind_ok]
  cases ho : Usize.checked_sub in_out.len (tagBytes k.tag_len) with
  | none =>
    rw [ho] at hc
    have hlt : in_out.len.val < (tagBytes k.tag_len).val := hc
    refine (WP.spec_ok _).2 ?_
    dsimp only
    rw [ite_eq_left (by omega)]
    exact ⟨rfl, rfl⟩
  | some at_ =>
    rw [ho] at hc
    obtain ⟨hc1, hc2, -⟩ := hc
    have hn : at_.val = in_out.length - (tagBytes k.tag_len).val := by omega
    dsimp only
    apply WP.spec_bind (core.slice.Slice.split_at_mut.spec in_out at_ (by omega))
    rintro ⟨⟨body, tag⟩, join⟩ ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5 ⊢
    rw [hn] at h1 h3 h4
    have htl : tag.length = (tagBytes k.tag_len).val := by omega
    apply WP.spec_bind (gcm_key_open_chain he hheld key k hk iv aad tag body
      (by omega))
    rintro ⟨r, p⟩ hr
    have hj : ∀ s : Slice U8, s.length = in_out.length - (tagBytes k.tag_len).val →
        (join (s, tag)).val = s.val ++ in_out.val.drop (in_out.length - (tagBytes k.tag_len).val) :=
      fun s hs => by rw [(h5 s tag (by omega) h2).1, h4]
    have hlt : ¬ in_out.length < (tagBytes k.tag_len).val := by omega
    simp only [CipherOpens, h1, h3, h4] at hr
    by_cases hR : iv.length = 0 ∨ 2 ^ 61 ≤ iv.length ∨ AadTooLong aad ∨ 2 ^ 36 - 32 < in_out.length - (tagBytes k.tag_len).val
    · rw [ite_eq_left hR] at hr
      obtain ⟨rfl, rfl⟩ := hr
      refine (WP.spec_ok _).2 ?_
      dsimp only
      rw [ite_eq_right hlt, ite_eq_left hR]
      exact ⟨rfl, by rw [hj _ h1, h3, List.take_append_drop]⟩
    · rw [ite_eq_right hR] at hr
      split at hr
      · rename_i ho
        obtain ⟨rfl, hp⟩ := hr
        refine (WP.spec_ok _).2 ?_
        dsimp only
        rw [ite_eq_right hlt, ite_eq_right hR, ite_eq_left ho]
        exact ⟨p, rfl, hp, hj⟩
      · rename_i ho
        obtain ⟨rfl, hz⟩ := hr
        refine (WP.spec_ok _).2 ?_
        dsimp only
        rw [ite_eq_right hlt, ite_eq_right hR, ite_eq_right ho]
        exact ⟨rfl, by rw [hj p (by simp [Slice.length, hz]), hz]⟩

end rind.x86_64
