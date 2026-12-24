module
public import Rind.Slice
public import Rind.X86_64.ChaCha20
public import Rind.X86_64.CipherBytes
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! # ChaCha20-Poly1305, HChaCha20, and XChaCha20-Poly1305 -/

namespace rind.x86_64
open rind.x86_64.chacha20

/-- The entry guard passes, and the target's `seal` dispatch seals a message of
`len` bytes, as many as the 32-bit block counter covers from block 1, as RFC
8439 does, under any key and nonce with this AAD, if it is shorter than 2^63
bytes, as every Rust slice is: it leaves the ChaCha20 ciphertext in place and
returns the Poly1305 tag over the AAD and it. -/
def Seals (aad : Slice U8) (len : Nat) : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧ (aad.length < 2 ^ 63 →
  ∀ (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (inout : Slice U8),
    inout.length = len → len ≤ 2 ^ 38 - 64 →
    low.x86_64.chacha20poly1305.seal key nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧
      (bvs r.2.val, bvs r.1.val) =
        chacha20poly1305.seal (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val) ⦄)

/-- The entry guard passes, and the target's `open` dispatch opens a message of
`len` bytes, as many as the 32-bit block counter covers from block 1, as RFC
8439 does, under any key, nonce, and tag with this AAD, if it is shorter than
2^63 bytes, as every Rust slice is: it returns whether RFC 8439's tag over the
AAD and the ciphertext is `tag`, and if it is leaves the plaintext in place. -/
def Opens (aad : Slice U8) (len : Nat) : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧ (aad.length < 2 ^ 63 →
  ∀ (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (inout : Slice U8)
    (tag : Std.Array U8 16#usize), inout.length = len → len ≤ 2 ^ 38 - 64 →
    low.x86_64.chacha20poly1305.open key nonce aad inout tag ⦃ r =>
      let o := chacha20poly1305.open (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val)
        (bvs tag.val)
      r.2.length = inout.length ∧ r.1 = o.2 ∧ (o.2 → bvs r.2.val = o.1) ⦄)

/-! ## The length check, `mid::chacha20` -/

/-- From block 1, the 32-bit block counter covers 2^38 - 64 bytes. -/
theorem chacha20_check_counter_spec (len : Usize) :
    mid.chacha20.check_counter 1#u32 len ⦃ r =>
      r = if len.val ≤ 2 ^ 38 - 64 then .Ok () else .Err .WrongLength ⦄ := by
  unfold mid.chacha20.check_counter core.num.Usize.div_ceil
  simp only [lift, bind_ok, show ¬ (64#usize : Usize).val = 0 by decide, ↓reduceDIte]
  have h1 : (core.convert.num.FromU64U32.from 1#u32 : U64).val = 1 := rfl
  have hb : len.val < 2 ^ 64 := by
    have := len.hmax
    rcases System.Platform.numBits_eq with h | h
    · simp_all [UScalarTy.Usize_numBits_eq]; omega
    · simp_all [UScalarTy.Usize_numBits_eq]
  have hm : (len.val + 64 - 1) / 64 % 2 ^ UScalarTy.U64.numBits = (len.val + 63) / 64 := by
    rw [UScalarTy.U64_numBits_eq]; apply Nat.mod_eq_of_lt; omega
  step*
  all_goals simp only [h1, UScalar.cast_val_eq, UScalar.ofNatCore_val_eq] at *
  all_goals simp only [hm] at *
  all_goals first
    | scalar_tac
    | (have h4 : i4.val = 2 ^ 32 := by rw [i4_post]; simp [Nat.shiftLeft_eq, U64.size, U64.numBits]
       first
        | (rw [ite_eq_right (by intro; scalar_tac)])
        | (rw [ite_eq_left (by scalar_tac)]))

/-! ## `mid::chacha20poly1305` and `mid::xchacha20poly1305`, above the routine -/

/-- The one-pass seal's result as the `Continue` branch of both keys'
`encrypt` returns it. -/
theorem seal_tail_spec (key : Std.Array U8 32#usize)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (h : Seals aad inout.length)
    (had : aad.length < 2 ^ 63) (hl : inout.length ≤ 2 ^ 38 - 64) :
    (do
      let (tag_out1, cipher_inout1) ← low.x86_64.chacha20poly1305.seal key nonce aad inout
      let cipher_inout1 ← low.ct.public_slice cipher_inout1
      let (s, restore) ← lift (Std.Array.to_slice_mut tag_out1)
      let s ← low.ct.public_slice s
      ok ((core.result.Result.Ok () : core.result.Result Unit error.Error), cipher_inout1, restore s))
      ⦃ r => r.1 = .Ok () ∧ r.2.1.length = inout.length ∧
        (bvs r.2.1.val, bvs r.2.2.val) =
          chacha20poly1305.seal (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val) ⦄ := by
  apply WP.spec_bind (h.2 had key nonce inout rfl hl)
  rintro ⟨tag, ct⟩ ⟨hlen, hseal⟩
  simp only [low.ct.public_slice, Array.to_slice_mut,
    uncurry_apply_pair, Array.from_slice_self, lift, bind_ok]
  exact (WP.spec_ok _).2 ⟨rfl, hlen, hseal⟩

/-- The one-pass open's result as the `Continue` branch of both keys'
`decrypt` returns it. -/
theorem open_tail_spec (key : Std.Array U8 32#usize)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize)
    (h : Opens aad inout.length) (had : aad.length < 2 ^ 63) (hl : inout.length ≤ 2 ^ 38 - 64) :
    (do
      let (valid, cipher_inout1) ← low.x86_64.chacha20poly1305.open key nonce aad inout tag
      let b ← low.ct.into_public valid
      if b
      then
        let cipher_inout1 ← low.ct.public_slice cipher_inout1
        ok ((core.result.Result.Ok () : core.result.Result Unit error.Error), cipher_inout1)
      else
        let cipher_inout2 ← core.slice.Slice.fill core.clone.CloneU8 cipher_inout1 0#u8
        ok (core.result.Result.Err error.Error.DecryptFailed, cipher_inout2))
      ⦃ r =>
        let out := chacha20poly1305.open (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val)
          (bvs tag.val)
        if out.2 then r.1 = .Ok () ∧ r.2.length = inout.length ∧ bvs r.2.val = out.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate inout.length 0#u8 ⦄ := by
  apply WP.spec_bind (h.2 had key nonce inout tag rfl hl)
  rintro ⟨valid, pt⟩ ⟨hlen, hv, hpt⟩
  simp only [low.ct.into_public, bind_ok]
  subst hv
  by_cases ht : (chacha20poly1305.open (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val)
      (bvs tag.val)).2 = true
  · simp only [ht, ite_true, low.ct.public_slice, bind_ok]
    exact (WP.spec_ok _).2 ⟨rfl, hlen, hpt ht⟩
  · rw [Bool.not_eq_true] at ht
    simp only [ht, Bool.false_eq_true, ite_false]
    have hc : core.clone.CloneU8.clone 0#u8 ⦃ fun v' => v' = 0#u8 ⦄ := (WP.spec_ok _).2 rfl
    apply WP.spec_bind (core.slice.Slice.fill.spec core.clone.CloneU8 pt 0#u8 hc)
    rintro s ⟨-, hs⟩
    refine (WP.spec_ok _).2 ?_
    refine ⟨rfl, ?_⟩
    rw [hs, ← hlen]

/-- `ChaCha20Poly1305::encrypt`: a message past 2^38 - 64 bytes is refused,
left as it is, and otherwise the ciphertext in place and the tag are RFC
8439's. -/
theorem chacha20_poly1305_encrypt_spec (k : mid.chacha20poly1305.ChaCha20Poly1305)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize)
    (h : Seals aad inout.length) (had : aad.length < 2 ^ 63) :
    mid.chacha20poly1305.ChaCha20Poly1305.encrypt k nonce aad inout tag ⦃ r =>
      if inout.length ≤ 2 ^ 38 - 64 then
        r.1 = .Ok () ∧ r.2.1.length = inout.length ∧
        (bvs r.2.1.val, bvs r.2.2.val) =
          chacha20poly1305.seal (bvs k.key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val)
      else r.1 = .Err .WrongLength ∧ r.2.1 = inout ⦄ := by
  have he := h.1
  obtain ⟨e, he⟩ := he
  unfold mid.chacha20poly1305.ChaCha20Poly1305.encrypt
  rw [he, bind_ok]
  apply WP.spec_bind (chacha20_check_counter_spec _)
  rintro r rfl
  rw [Slice.len_val]
  by_cases hb : inout.length ≤ 2 ^ 38 - 64
  · simp only [Slice.length] at hb
    simp only [hb, ite_true, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact seal_tail_spec k.key nonce aad inout h had hb
  · simp only [Slice.length] at hb
    simp only [hb, ite_false, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨rfl, rfl⟩

/-- `ChaCha20Poly1305::decrypt`: a message past 2^38 - 64 bytes is refused,
left as it is; otherwise the call succeeds exactly when RFC 8439's tag is
`tag`, leaving the plaintext in place, and fails, leaving zeros. -/
theorem chacha20_poly1305_decrypt_spec (k : mid.chacha20poly1305.ChaCha20Poly1305)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize)
    (h : Opens aad inout.length) (had : aad.length < 2 ^ 63) :
    mid.chacha20poly1305.ChaCha20Poly1305.decrypt k nonce aad inout tag ⦃ r =>
      if inout.length ≤ 2 ^ 38 - 64 then
        let out := chacha20poly1305.open (bvs k.key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val)
          (bvs tag.val)
        if out.2 then r.1 = .Ok () ∧ r.2.length = inout.length ∧ bvs r.2.val = out.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate inout.length 0#u8
      else r.1 = .Err .WrongLength ∧ r.2 = inout ⦄ := by
  have he := h.1
  obtain ⟨e, he⟩ := he
  unfold mid.chacha20poly1305.ChaCha20Poly1305.decrypt
  rw [he, bind_ok]
  apply WP.spec_bind (chacha20_check_counter_spec _)
  rintro r rfl
  rw [Slice.len_val]
  by_cases hb : inout.length ≤ 2 ^ 38 - 64
  · simp only [Slice.length] at hb
    simp only [hb, ite_true, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact open_tail_spec k.key nonce aad inout tag h had hb
  · simp only [Slice.length] at hb
    simp only [hb, ite_false, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨rfl, rfl⟩

/-! ## HChaCha20 over HACL*'s rounds, `low::generic::chacha20` -/

/-- HChaCha20's output words: 0 to 3, then 12 to 15. -/
def hwords (st : Std.Array U32 16#usize) : List (BitVec 32) :=
  (st.val.map (·.bv)).take 4 ++ (st.val.map (·.bv)).drop 12

theorem hwords_length (st : Std.Array U32 16#usize) : (hwords st).length = 8 := by
  simp [hwords]

/-- Output word `i` is state word `i` below 4, and `i + 8` from there. -/
theorem hword_spec (st : Std.Array U32 16#usize) (i : Usize) (hi : i.val < 8) :
    (if i < 4#usize then Std.Array.index_usize st i
     else do
       let i1 ← i + 8#usize
       Std.Array.index_usize st i1) ⦃ w => (hwords st)[i.val]? = some w.bv ⦄ := by
  have hl : st.val.length = 16 := by simp
  split
  · step*
    have h4 : i.val < 4 := by scalar_tac
    rw [hwords, List.getElem?_append_left (by simp [hl]; omega)]
    simp [*]
  · step*
    have h4 : 4 ≤ i.val := by scalar_tac
    rw [hwords, List.getElem?_append_right (by simp [hl]; omega)]
    simp only [List.length_take, List.length_map, hl, List.getElem?_drop, List.getElem?_map]
    rw [show 12 + (i.val - min 4 16) = i1.val by scalar_tac]
    simp only [w_post]
    rw [List.getElem?_eq_getElem (by rw [hl]; scalar_tac)]
    rfl

theorem hchacha20_loop_spec (st : Std.Array U32 16#usize)
    (iter : core.ops.range.Range Usize) (out : Std.Array U8 32#usize) (hs : iter.start.val ≤ 8)
    (he : iter.end.val = 8)
    (ho : (out.val.map (·.bv)).take (4 * iter.start.val) =
      ((hwords st).take iter.start.val).flatMap BitVec.toLEBytes) :
    low.generic.chacha20.hchacha20_loop iter st out ⦃ r =>
      r.val.map (·.bv) = (hwords st).flatMap BitVec.toLEBytes ⦄ := by
  unfold low.generic.chacha20.hchacha20_loop
  apply loop.spec_decr_nat (fun x => 8 - x.1.start.val)
    (fun x => x.1.start.val ≤ 8 ∧ x.1.end.val = 8 ∧
      (x.2.val.map (·.bv)).take (4 * x.1.start.val) =
        ((hwords st).take x.1.start.val).flatMap BitVec.toLEBytes)
  · rintro ⟨it, out⟩ ⟨hs, he, ho⟩
    simp only at hs he ho ⊢
    unfold low.generic.chacha20.hchacha20_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho', hst, hen⟩
      subst ho'
      simp only
      step with hword_spec st it.start (by agrind) as ⟨w, hw⟩
      step*
      case h => simp [s_post1, s1_post, i3_post, i2_post, i1_post]; agrind
      refine ⟨by agrind, by agrind, ?_, by agrind⟩
      have ha : a.val.map (·.bv) = w.bv.toLEBytes := by
        rw [a_post, List.map_map]
        exact List.map_id _
      have ha4 : (a.val.map (·.bv)).length = 4 := by simp
      rw [s_post2, s2_post, s1_post, Array.val_to_slice, List.map_setSlice!, hst,
        show 4 * (it.start.val + 1) = i1.val + (a.val.map (·.bv)).length by rw [ha4, i1_post]; ring,
        take_setSlice! _ _ _ (by simp [i1_post]; agrind), i1_post, ho, ha, List.take_add_one,
        List.flatMap_append]
      congr 1
      simp [hw]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      have h8 : it.start.val = 8 := by agrind
      rw [h8, List.take_of_length_le (by simp), List.take_of_length_le (by rw [hwords_length])] at ho
      simpa using ho
  · exact ⟨hs, he, ho⟩

/-- HChaCha20, draft-irtf-cfrg-xchacha-03 section 2.2. -/
@[step]
theorem hchacha20_spec (key : Std.Array U8 32#usize) (nonce : Std.Array U8 16#usize) :
    low.generic.chacha20.hchacha20 key nonce ⦃ out =>
      bvs out.val = chacha20.hchacha20 (bvs key.val) (bvs nonce.val) ⦄ := by
  unfold low.generic.chacha20.hchacha20
  step*
  apply WP.spec_mono (hchacha20_loop_spec _ _ _ (by simp) (by simp) (by simp))
  intro out hout
  have hst : (to_slice_mut_back s1).val = s1.val := by
    rw [to_slice_mut_back_post]; simp [Std.Array.from_slice, s1_post]
  rw [bvs, hout, hwords, hst, s1_post1, s_post, st_post,
    chacha20.hchacha20, rind.exec.iterate_eq, rind.exec.bytesLE_eq]

/-! ## XChaCha20-Poly1305, `mid::xchacha20poly1305` -/

/-- The subkey and nonce are draft-irtf-cfrg-xchacha-03's. -/
theorem subkey_spec (k : mid.xchacha20poly1305.XChaCha20Poly1305) (nonce : Std.Array U8 24#usize) :
    mid.xchacha20poly1305.XChaCha20Poly1305.subkey k nonce ⦃ r =>
      (bvs r.1.val, bvs r.2.val) = chacha20poly1305.xKeyNonce (bvs k.key.val) (bvs nonce.val) ⦄ := by
  unfold mid.xchacha20poly1305.XChaCha20Poly1305.subkey
  step*
  simp only [core.array.TryFromSharedArraySlice.try_from]
  rw [dite_eq_left (by scalar_tac)]
  simp only [bind_ok, core.result.Result.unwrap]
  step*
  have hs : s.val = nonce.val := by rw [s_post]; simp [Std.Array.to_slice]
  have ht : tail.val.length = 8 := by
    have : tail.length = 8 := by rw [head_post1]; simp [s_post]
    exact this
  refine Prod.ext ?_ ?_
  · rw [chacha20poly1305.xKeyNonce]
    dsimp only
    rw [a1_post, Std.Array.from_val, head_post2, hs]
    simp [bvs, List.map_take]
  · rw [chacha20poly1305.xKeyNonce]
    dsimp only
    rw [s1_post2, s2_post, head_post3, hs]
    rw [head_post3, hs] at ht
    simp [bvs, Std.Array.repeat, List.setSlice!, ht, List.map_drop]

/-- `XChaCha20Poly1305::encrypt`: a message past 2^38 - 64 bytes is refused,
left as it is, and otherwise the ciphertext in place and the tag are
draft-irtf-cfrg-xchacha-03's. -/
theorem xchacha20_poly1305_encrypt_spec
    (k : mid.xchacha20poly1305.XChaCha20Poly1305) (nonce : Std.Array U8 24#usize) (aad inout : Slice U8)
    (tag : Std.Array U8 16#usize) (h : Seals aad inout.length) (had : aad.length < 2 ^ 63) :
    mid.xchacha20poly1305.XChaCha20Poly1305.encrypt k nonce aad inout tag ⦃ r =>
      if inout.length ≤ 2 ^ 38 - 64 then
        r.1 = .Ok () ∧ r.2.1.length = inout.length ∧
        (bvs r.2.1.val, bvs r.2.2.val) =
          chacha20poly1305.xseal (bvs k.key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val)
      else r.1 = .Err .WrongLength ∧ r.2.1 = inout ⦄ := by
  obtain ⟨e, he⟩ := h.1
  unfold mid.xchacha20poly1305.XChaCha20Poly1305.encrypt
  rw [he, bind_ok]
  apply WP.spec_bind (chacha20_check_counter_spec _)
  rintro r rfl
  rw [Slice.len_val]
  by_cases hb : inout.length ≤ 2 ^ 38 - 64
  · simp only [hb, ite_true, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind (subkey_spec k nonce)
    rintro ⟨sk, sn⟩ hsk
    rw [chacha20poly1305.xseal, ← hsk]
    exact seal_tail_spec sk sn aad inout h had hb
  · simp only [hb, ite_false, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨rfl, rfl⟩

/-- `XChaCha20Poly1305::decrypt`: a message past 2^38 - 64 bytes is refused,
left as it is; otherwise the call succeeds exactly when
draft-irtf-cfrg-xchacha-03's tag is `tag`, leaving the plaintext in place, and
fails, leaving zeros. -/
theorem xchacha20_poly1305_decrypt_spec
    (k : mid.xchacha20poly1305.XChaCha20Poly1305) (nonce : Std.Array U8 24#usize) (aad inout : Slice U8)
    (tag : Std.Array U8 16#usize) (h : Opens aad inout.length) (had : aad.length < 2 ^ 63) :
    mid.xchacha20poly1305.XChaCha20Poly1305.decrypt k nonce aad inout tag ⦃ r =>
      if inout.length ≤ 2 ^ 38 - 64 then
        let out := chacha20poly1305.xopen (bvs k.key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val)
          (bvs tag.val)
        if out.2 then r.1 = .Ok () ∧ r.2.length = inout.length ∧ bvs r.2.val = out.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate inout.length 0#u8
      else r.1 = .Err .WrongLength ∧ r.2 = inout ⦄ := by
  obtain ⟨e, he⟩ := h.1
  unfold mid.xchacha20poly1305.XChaCha20Poly1305.decrypt
  rw [he, bind_ok]
  apply WP.spec_bind (chacha20_check_counter_spec _)
  rintro r rfl
  rw [Slice.len_val]
  by_cases hb : inout.length ≤ 2 ^ 38 - 64
  · simp only [hb, ite_true, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind (subkey_spec k nonce)
    rintro ⟨sk, sn⟩ hsk
    rw [chacha20poly1305.xopen, ← hsk]
    exact open_tail_spec sk sn aad inout tag h had hb
  · simp only [hb, ite_false, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨rfl, rfl⟩

end rind.x86_64
