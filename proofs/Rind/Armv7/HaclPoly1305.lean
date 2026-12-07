module
public import Rind.Armv7.HaclPoly1305Block
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# HACL*'s streaming Poly1305, `low::portable::mac_poly1305` and `low::portable::poly1305`

The streaming layer buffers up to one block in `state_t.buf` and passes each
completed block to `Rind.Armv7.HaclPoly1305Block`'s `poly1305_update`.
`StateFor key msg` ties a state to the bytes absorbed so far: the block state
holds RFC 8439's accumulator over the committed prefix (`committed`), and the
buffer holds the rest, which `Rind.Armv7.HaclPoly1305Buffer`'s `pending`
counts. `reset`, `update`, and `digest` preserve it, and `digest` returns
RFC 8439's tag. The `Hacl` theorems lift these to rind's one-state wrapper.
-/

namespace rind.armv7.hacl
open rind.armv7.poly1305 (Limbs)
open low.portable.mac_poly1305

/-- A default state, so that `state.val[0]!` is defined. -/
instance : Inhabited state_t :=
  ⟨⟨Array.repeat 25#usize 0#u64, Array.repeat 16#usize 0#u8, 0#u64, Array.repeat 32#usize 0#u8⟩⟩

/-- RFC 8439's clamped `r` for a 32-byte key. -/
def rOf (key : List U8) : Nat :=
  rind.spec.poly1305.clamp (rind.spec.poly1305.leNum ((key.take 16).map U8.bv))

/-- The bytes of `msg` the block function has already absorbed. -/
def committed (msg : List U8) : List U8 := msg.take (msg.length - pending msg.length)

/-- A HACL* streaming state that has absorbed `msg` under `key`. -/
structure StateFor (key msg : List U8) (st : state_t) : Prop where
  key_len : key.length = 32
  fits : msg.length ≤ U32.max
  total : st.total_len.val = msg.length
  p_key : st.p_key.val = key
  keyed : Keyed (st.block_state.val.drop 5) (rOf key)
  bounded : (limbs st.block_state.val 0).Bounded 27
  acc : (limbs st.block_state.val 0).value ≡
    accumulate (rOf key) 0 ((committed msg).map U8.bv) [MOD rind.spec.poly1305.p]
  buf : st.buf.val.take (pending msg.length) = msg.drop (msg.length - pending msg.length)

/-- `u64::wrapping_rem` by 16. -/
theorem rem16_spec (t : U64) :
    core.num.U64.wrapping_rem t (UScalar.cast .U64 16#u32) ⦃ z => z.val = t.val % 16 ⦄ := by
  unfold core.num.U64.wrapping_rem
  step*

/-- The pending-byte count HACL* recomputes from a total length. -/
theorem pending_ite (t z : U64) (hz : z.val = t.val % 16) (ht : t.val < 2 ^ 32) :
    (if z = 0#u64 then
      if t > 0#u64 then ok 16#u32
      else do
        let i ← core.num.U64.wrapping_rem t (UScalar.cast .U64 16#u32)
        ok (UScalar.cast .U32 i)
    else do
      let i ← core.num.U64.wrapping_rem t (UScalar.cast .U64 16#u32)
      ok (UScalar.cast .U32 i)) ⦃ sz => sz.val = pending t.val ⦄ := by
  unfold pending
  split
  · rename_i h0
    have h0' : t.val % 16 = 0 := by rw [← hz, h0]; rfl
    split
    · rename_i hp
      simp only [WP.spec_ok]
      have : 0 < t.val := by scalar_tac
      simp [this, h0']
    · rename_i hp
      have : t.val = 0 := by scalar_tac
      step with rem16_spec t as ⟨i, hi⟩
      simp only [UScalar.cast_val_eq, hi, this]
      simp
  · rename_i h0
    have h0' : t.val % 16 ≠ 0 := by
      intro h; apply h0; rw [← hz] at h; exact UScalar.eq_of_val_eq h
    step with rem16_spec t as ⟨i, hi⟩
    simp only [UScalar.cast_val_eq, hi, h0', false_and, ↓reduceIte]
    simp only [UScalarTy.numBits]
    omega

attribute [local step] poly1305_init_spec

/-- `reset` starts an empty stream under the first 32 bytes of `key`. -/
theorem reset_spec (state : Slice state_t) (key : Slice U8) (hs : state.length = 1)
    (hk : key.length = 32) :
    reset state key ⦃ state' => state'.length = 1 ∧ StateFor key.val [] state'.val[0]! ⦄ := by
  unfold reset
  simp only [lift, bind_ok, Array.to_slice_mut]
  step*
  have hs' : state.val.length = 1 := hs
  have hk' : key.val.length = 32 := hk
  have hset (x : state_t) : ((state.set 0#usize x).val)[0]! = x := by
    rw [Slice.set_val_eq]
    match state.val, hs' with
    | [_], _ => rfl
  rw [index_mut_back_post]
  refine ⟨by simp [Slice.length, Slice.set_val_eq, hs'], ?_⟩
  rw [hset]
  have hb : (state0.block_state.from_slice block_state1).val = block_state1.val :=
    Array.from_slice_val _ _ block_state1_post
  have hp : (index_mut_back1 s2).val = key.val := by
    rw [s_post2, s2_post, s1_post, List.slice, List.drop_zero, Nat.sub_zero, List.take_of_length_le (by omega),
      rind.spec.setSlice!_zero _ _ (by simp [hk'])]
    simp [hk']
  refine ⟨hk', by simp [U32.max_eq], by simp, hp, ?_, ?_, ?_, ?_⟩
  · rw [hb]; exact block_state1_post2
  · rw [hb, block_state1_post1]; simp [Limbs.Bounded]
  · rw [hb, block_state1_post1]; simp [Limbs.value, committed, pending, Nat.ModEq]
  · simp [pending]

/-- `u32::wrapping_rem` by 16. -/
theorem rem16_u32_spec (x : U32) : core.num.U32.wrapping_rem x 16#u32 ⦃ z => z.val = x.val % 16 ⦄ := by
  unfold core.num.U32.wrapping_rem
  step*

attribute [local step] poly1305_update_spec poly1305_finish_spec

/-- `digest` returns RFC 8439's tag over everything absorbed. -/
theorem digest_spec (state : Slice state_t) (output : Slice U8) (key msg : List U8)
    (hs : state.length = 1) (hst : StateFor key msg state.val[0]!) (ho : output.length = 16) :
    digest state output ⦃ out => out.length = 16 ∧
      out.val.map U8.bv = rind.spec.poly1305.mac (key.map U8.bv) (msg.map U8.bv) ⦄ := by
  unfold digest
  simp only [lift, bind_ok, Array.to_slice_mut]
  have hs' : state.val.length = 1 := hs
  have h0 : state.val[0]! = state.val[0] := by simp [getElem!_pos, hs']
  step as ⟨st, hst0⟩
  rw [← h0] at hst0
  subst hst0
  have hmsg : msg.length < 2 ^ 32 := by have := hst.fits; simp [U32.max_eq] at this; omega
  step with rem16_spec as ⟨i1, hi1⟩
  step with pending_ite _ _ hi1 (by rw [hst.total]; exact hmsg) as ⟨r, hr⟩
  rw [hst.total] at hr
  step as ⟨z0, sbuf, _, _, _, hsbuf⟩
  step*
  step with rem16_u32_spec as ⟨i2, hi2⟩
  have hr16 : r.val ≤ 16 := by rw [hr]; unfold pending; split <;> omega
  have hite : (if i2 = 0#u32 then if r > 0#u32 then ok (index_mut_back s3, 16#u32)
      else ok (index_mut_back s3, i2) else ok (index_mut_back s3, i2) : Result (Slice U64 × U32)) =
      ok (index_mut_back s3, r) := by
    split_ifs with hz hp
    · have : r.val = 16 := by
        have hz' : r.val % 16 = 0 := by rw [← hi2, hz]; rfl
        scalar_tac
      rw [show (16#u32 : U32) = r from UScalar.eq_of_val_eq (by rw [this]; rfl)]
    · have : r.val = 0 := by scalar_tac
      rw [show i2 = r from UScalar.eq_of_val_eq (by rw [hi2, this])]
    · have hz' : i2.val ≠ 0 := fun h => hz (UScalar.eq_of_val_eq (by rw [h]; rfl))
      rw [show i2 = r from UScalar.eq_of_val_eq (by rw [hi2]; omega)]
  simp only [hite, bind_ok]
  have hsub : (UScalar.cast UScalarTy.Usize (core.num.U32.wrapping_sub r r)).val = 0 := by
    have : r.val ≤ UScalar.size UScalarTy.U32 := by have := r.hBounds; simp only [UScalar.size] at *; omega
    simp only [UScalar.cast_val_eq, core.num.U32.wrapping_sub_val_eq, Nat.add_sub_cancel' this, Nat.mod_self,
      Nat.zero_mod]
  have hbs : (state.val[0]!).block_state.val.length = 25 := by simp
  have htmp : (index_mut_back s3).val = (state.val[0]!).block_state.val := by
    rw [s1_post2, Slice.setSlice!_val, s3_post, s2_post, Array.val_to_slice, List.slice, List.drop_zero,
      Nat.sub_zero, List.take_of_length_le (by simp), rind.spec.setSlice!_zero _ _ (by simp)]
    simp
  step as ⟨s5, s6, h5l, h6l, h5, h6⟩
  rw [hsub] at h5l h5 h6
  step with poly1305_update_spec (index_mut_back s3) 0#u32 s5 (rOf key) (by rw [Slice.length, htmp, hbs])
    (by rw [htmp]; exact hst.keyed) (by rw [htmp]; exact hst.bounded) (by simp) as ⟨t2, ht2l, ht2k, ht2b, ht2v⟩
  have hbuf : s6.val = (state.val[0]!).buf.val := by
    rw [h6, List.drop_zero, __post3, List.drop_zero, hsbuf, List.drop_zero, Array.val_to_slice]
  have hlenbuf : s6.length = 16 := by simp [Slice.length, hbuf]
  step with poly1305_update_spec t2 r s6 (rOf key) ht2l (by rw [ht2k, htmp]; exact hst.keyed) ht2b
    (by rw [hlenbuf]; exact hr16) as ⟨t3, ht3l, ht3k, ht3b, ht3v⟩
  have ht3l' : t3.val.length = 25 := ht3l
  step as ⟨s7, index_mut_back1, s7_post, s7_post1, s7_post2⟩
  step as ⟨s8, s8_post, s8_post1⟩
  step as ⟨s9, s9_post⟩
  have hfin : (index_mut_back1 s9).to_slice.val = t3.val := by
    rw [Array.val_to_slice, s7_post2, s9_post, s8_post, List.slice, List.drop_zero, Nat.sub_zero,
      List.take_of_length_le (by omega), rind.spec.setSlice!_zero _ _ (by simp [ht3l'])]
    simp [ht3l']
  step with poly1305_finish_spec output (state.val[0]!).p_key.to_slice (index_mut_back1 s9).to_slice ho
    (by simp) (by simp [Slice.length, hfin, ht3l']) (by rw [hfin]; exact ht3b) as ⟨out, _, hout, hval⟩
  refine ⟨hout, ?_⟩
  rw [hval, hfin]
  have hp0 : 0 < rind.spec.poly1305.p := by unfold rind.spec.poly1305.p; omega
  have hcl : (committed msg).length % 16 = 0 := by
    simp only [committed, List.length_take]
    rw [min_eq_left (Nat.sub_le _ _)]
    exact committed_aligned _
  have hsplit : msg.map U8.bv = (committed msg).map U8.bv ++
      (msg.drop (msg.length - pending msg.length)).map U8.bv := by
    rw [← List.map_append, committed, List.take_append_drop]
  rw [hsplit, mac_after_blocks _ _ _ (by simpa using hcl)]
  dsimp only
  have hr' : rind.spec.poly1305.clamp (rind.spec.poly1305.leNum ((key.map U8.bv).take 16)) = rOf key := by
    rw [rOf, List.map_take]
  have hB : (s6.val.map U8.bv).take r.val = (msg.drop (msg.length - pending msg.length)).map U8.bv := by
    rw [hr, hbuf, ← List.map_take, hst.buf]
  have hv : (limbs t3.val 0).value ≡
      accumulate (rOf key) (accumulate (rOf key) 0 ((committed msg).map U8.bv))
        ((msg.drop (msg.length - pending msg.length)).map U8.bv) [MOD rind.spec.poly1305.p] := by
    rw [← hB]
    refine ht3v.trans (accumulate_modEq _ _ (ht2v.trans ?_))
    rw [List.take_zero, accumulate_nil, htmp]
    exact hst.acc
  have hlt := accumulate_lt (rOf key) ((msg.drop (msg.length - pending msg.length)).map U8.bv)
    (accumulate_lt (rOf key) ((committed msg).map U8.bv) hp0)
  rw [hr', hv, Nat.mod_eq_of_lt hlt, Array.val_to_slice, hst.p_key]
  simp only [List.map_drop]

/-- A `u32` always fits a `usize`. -/
theorem cast_usize (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; scalar_tac

/-- A `u32` always fits a `u64`. -/
theorem cast_u64 (x : U32) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; scalar_tac

/-- A chunk that fits the buffer leaves the absorbed blocks alone. -/
theorem parts_fits (msg chunk : List U8) (h : chunk.length ≤ 16 - pending msg.length) :
    pending (msg ++ chunk).length = pending msg.length + chunk.length ∧
    committed (msg ++ chunk) = committed msg ∧
    (msg ++ chunk).drop ((msg ++ chunk).length - pending (msg ++ chunk).length) =
      msg.drop (msg.length - pending msg.length) ++ chunk := by
  have hp : pending (msg ++ chunk).length = pending msg.length + chunk.length := by
    rw [List.length_append]; exact update_fits h
  have hk : (msg ++ chunk).length - pending (msg ++ chunk).length = msg.length - pending msg.length := by
    rw [hp, List.length_append]; omega
  refine ⟨hp, ?_, ?_⟩
  · rw [committed, committed, hk, List.take_append_of_le_length (by omega)]
  · rw [hk, List.drop_append_of_le_length (by omega)]

/-- A chunk that overflows a partly filled buffer completes that block, then
submits whole blocks and keeps the rest. -/
theorem parts_flush (msg chunk : List U8) (hl : 16 - pending msg.length < chunk.length) :
    pending (msg ++ chunk).length = pending (chunk.length - (16 - pending msg.length)) ∧
    committed (msg ++ chunk) = committed msg ++
      (msg.drop (msg.length - pending msg.length) ++ chunk.take (16 - pending msg.length)) ++
      (chunk.drop (16 - pending msg.length)).take ((chunk.length - (16 - pending msg.length)) -
        pending (chunk.length - (16 - pending msg.length))) ∧
    (msg ++ chunk).drop ((msg ++ chunk).length - pending (msg ++ chunk).length) =
      (chunk.drop (16 - pending msg.length)).drop ((chunk.length - (16 - pending msg.length)) -
        pending (chunk.length - (16 - pending msg.length))) := by
  have hp : pending (msg ++ chunk).length = pending (chunk.length - (16 - pending msg.length)) := by
    rw [List.length_append]; exact (update_flush hl).2
  have hpl : pending msg.length ≤ msg.length := by unfold pending; split <;> omega
  have hp16 : pending msg.length ≤ 16 := by unfold pending; split <;> omega
  generalize hf : 16 - pending msg.length = fill at hl hp ⊢
  generalize hr : chunk.length - fill = rest at hp ⊢
  have hrl : pending rest ≤ rest := by unfold pending; split <;> omega
  have hn : (msg ++ chunk).length - pending (msg ++ chunk).length = msg.length + (fill + (rest - pending rest)) := by
    rw [hp, List.length_append]; omega
  refine ⟨hp, ?_, ?_⟩
  · rw [committed, committed, hn, List.take_append, List.take_of_length_le (by omega),
      show msg.length + (fill + (rest - pending rest)) - msg.length = fill + (rest - pending rest) by omega,
      List.take_add, List.append_assoc, List.append_assoc, ← List.append_assoc (List.take _ msg),
      List.take_append_drop]
  · rw [hn, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      show msg.length + (fill + (rest - pending rest)) - msg.length = fill + (rest - pending rest) by omega,
      List.drop_drop]

/-- Writing the only element of a one-element slice. -/
theorem set0 (state : Slice state_t) (hs : state.val.length = 1) (x : state_t) :
    (state.set 0#usize x).length = 1 ∧ (state.set 0#usize x).val[0]! = x := by
  rw [Slice.length, Slice.set_val_eq]
  match state.val, hs with
  | [_], _ => exact ⟨rfl, rfl⟩

/-- `u32::wrapping_div` by 16. -/
theorem div16_u32_spec (x : U32) : core.num.U32.wrapping_div x 16#u32 ⦃ z => z.val = x.val / 16 ⦄ := by
  unfold core.num.U32.wrapping_div
  step*

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
/-- `update` absorbs a chunk while the stream stays within HACL*'s 32-bit
length limit. -/
theorem update_spec (state : Slice state_t) (chunk : Slice U8) (len : U32) (key msg : List U8)
    (hs : state.length = 1) (hst : StateFor key msg state.val[0]!) (hlen : len.val = chunk.length)
    (hfit : msg.length + chunk.length ≤ U32.max) :
    update state chunk len ⦃ r => r.1 = .Success ∧ r.2.length = 1 ∧
      StateFor key (msg ++ chunk.val) r.2.val[0]! ⦄ := by
  unfold update
  simp only [lift, bind_ok, Array.to_slice_mut]
  have hs' : state.val.length = 1 := hs
  have h0 : state.val[0]! = state.val[0] := by simp [getElem!_pos, hs']
  step as ⟨st, back, hst0, hback⟩
  rw [← h0] at hst0
  subst hst0
  have hcl : chunk.val.length = chunk.length := rfl
  have hmax : msg.length + chunk.length < 2 ^ 32 := by
    have := hfit; rw [U32.max_eq] at this; omega
  have htot := hst.total
  have hnot : ¬ (UScalar.cast .U64 len > core.num.U64.wrapping_sub 4294967295#u64 (state.val[0]!).total_len) := by
    have : (core.num.U64.wrapping_sub 4294967295#u64 (state.val[0]!).total_len).val =
        4294967295 - msg.length := by
      rw [core.num.U64.wrapping_sub_val_eq, htot]
      simp only [UScalar.size, UScalarTy.numBits, show (4294967295#u64 : U64).val = 4294967295 from rfl]
      omega
    have h2 : (UScalar.cast .U64 len).val = len.val := by
      rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; scalar_tac
    intro h
    have := (UScalar.lt_equiv _ _).mp h
    omega
  simp only [hnot, ↓reduceIte]
  step with rem16_spec as ⟨i3, hi3⟩
  step with pending_ite _ _ hi3 (by rw [htot]; omega) as ⟨sz, hsz⟩
  rw [htot] at hsz
  have hp16 : pending msg.length ≤ 16 := by unfold pending; split <;> omega
  split
  · rename_i hA
    have hA' : len.val ≤ 16 - pending msg.length := by
      have := (UScalar.le_equiv _ _).mp hA
      rw [core.num.U32.wrapping_sub_val_eq, hsz] at this
      simp only [UScalar.size, UScalarTy.numBits, show (16#u32 : U32).val = 16 from rfl] at this
      omega
    step with rem16_spec as ⟨i6, hi6⟩
    step with pending_ite _ _ hi6 (by rw [htot]; omega) as ⟨sz1, hsz1⟩
    rw [htot] at hsz1
    step*
    have hc1 : (UScalar.cast UScalarTy.Usize sz1).val = pending msg.length := by
      rw [UScalar.cast_val_eq, hsz1]; apply Nat.mod_eq_of_lt; scalar_tac
    have hcl' : (UScalar.cast UScalarTy.Usize len).val = chunk.length := by
      rw [UScalar.cast_val_eq, hlen]; apply Nat.mod_eq_of_lt; scalar_tac
    have hB : (state.val[0]!).buf.val.length = 16 := by simp
    have hs4 : s4.val = chunk.val := by
      rw [s4_post, s3_post, hcl', List.slice, List.drop_zero, Nat.sub_zero, List.take_of_length_le (by omega)]
    obtain ⟨hv, -⟩ := s_post4 s (index_mut_back1 s4) s_post (by
      simp only [Slice.length, s2_post2, Slice.setSlice!_val, List.length_setSlice!] at *; omega)
    have hbuf : (split_at_mut_back (s, index_mut_back1 s4)).val =
        (state.val[0]!).buf.val.take (pending msg.length) ++ chunk.val ++
          ((state.val[0]!).buf.val.drop (pending msg.length)).drop chunk.length := by
      rw [hv, s2_post2, Slice.setSlice!_val, hs4, s_post2, s_post3, hc1, Array.val_to_slice,
        rind.spec.setSlice!_zero _ _ (by simp; omega), List.append_assoc, hcl]
    have hbl : (split_at_mut_back (s, index_mut_back1 s4)).val.length = 16 := by
      rw [hbuf]; simp; omega
    obtain ⟨hpf, hcf, hdf⟩ := parts_fits msg chunk.val (by rw [hcl]; omega)
    rw [hback]
    obtain ⟨hl1, hx⟩ := set0 state hs' _
    refine ⟨hl1, ?_⟩
    rw [hx]
    have hbs : ((state.val[0]!).block_state.from_slice (state.val[0]!).block_state.to_slice).val =
        (state.val[0]!).block_state.val :=
      (Array.from_slice_val _ _ (by rw [Array.val_to_slice]; exact (state.val[0]!).block_state.property)).trans
        (Array.val_to_slice _)
    refine ⟨hst.key_len, ?_, ?_, hst.p_key, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, U32.max_eq]; omega
    · have hc : (UScalar.cast UScalarTy.U64 len).val = chunk.length := by
        have hb := len.hBounds
        simp only [UScalarTy.numBits] at hb
        rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega), hlen]
      rw [core.num.U64.wrapping_add_val_eq, htot, hc, List.length_append, hcl]
      exact Nat.mod_eq_of_lt (by simp only [UScalar.size, UScalarTy.numBits]; omega)
    · rw [hbs]; exact hst.keyed
    · rw [hbs]; exact hst.bounded
    · rw [hbs, hcf]; exact hst.acc
    · rw [Array.from_slice_val _ _ hbl, hbuf, hdf, hpf, ← hst.buf]
      exact List.take_left' (by simp; omega)
  · rename_i hA
    split
    · rename_i hB
      have hm0 : msg = [] := by
        have h1 : pending msg.length = 0 := by rw [← hsz, hB]; rfl
        have h2 : msg.length = 0 := by unfold pending at h1; split at h1 <;> omega
        exact List.length_eq_zero_iff.mp h2
      subst hm0
      have hc32 : chunk.length < 2 ^ 32 := by simpa using hmax
      step with rem16_spec as ⟨i6, hi6⟩
      step with pending_ite _ _ hi6 (by rw [htot]; omega) as ⟨sz1, hsz1⟩
      rw [htot] at hsz1
      have hz1 : sz1 = 0#u32 := UScalar.eq_of_val_eq (by rw [hsz1]; rfl)
      simp only [hz1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
      have hcu : (UScalar.cast .U64 len).val = chunk.length := by rw [cast_u64, hlen]
      step with rem16_spec as ⟨i9, hi9⟩
      step with pending_ite _ _ hi9 (by rw [hcu]; omega) as ⟨pc, hpc⟩
      rw [hcu] at hpc
      step with div16_u32_spec as ⟨nb, hnb⟩
      have hpcl : pending chunk.length ≤ chunk.length := by unfold pending; split <;> omega
      have hal := committed_aligned chunk.length
      have hsub : (core.num.U32.wrapping_sub len pc).val = chunk.length - pending chunk.length := by
        rw [core.num.U32.wrapping_sub_val_eq, hpc, hlen]
        simp only [UScalar.size, UScalarTy.numBits]
        omega
      have hd1 : (core.num.U32.wrapping_mul nb 16#u32).val = chunk.length - pending chunk.length := by
        rw [core.num.U32.wrapping_mul_val_eq, hnb, hsub]
        simp only [UScalar.size, UScalarTy.numBits, show (16#u32 : U32).val = 16 from rfl]
        omega
      have hcd1 : (UScalar.cast .Usize (core.num.U32.wrapping_mul nb 16#u32)).val =
          chunk.length - pending chunk.length := by
        rw [cast_usize, hd1]
      step as ⟨z0, sc, _, hscl, _, hsc⟩
      step as ⟨s1, s2, hs1l, hs2l, hs1, hs2⟩
      rw [hcd1] at hs1l hs2l hs1 hs2
      rw [List.drop_zero] at hsc
      have hbs : (state.val[0]!).block_state.to_slice.val = (state.val[0]!).block_state.val := Array.val_to_slice _
      step with poly1305_update_spec (state.val[0]!).block_state.to_slice _ s1 (rOf key)
        (by simp [Slice.length]) (by rw [hbs]; exact hst.keyed) (by rw [hbs]; exact hst.bounded)
        (by rw [hd1, hs1l]) as ⟨b2, hb2l, hb2k, hb2b, hb2v⟩
      have hd2' : (core.num.U32.wrapping_sub len (core.num.U32.wrapping_mul nb 16#u32)).val =
          pending chunk.length := by
        rw [core.num.U32.wrapping_sub_val_eq, hd1, hlen]
        simp only [UScalar.size, UScalarTy.numBits]
        omega
      have hd2 : (UScalar.cast .Usize (core.num.U32.wrapping_sub len (core.num.U32.wrapping_mul nb 16#u32))).val =
          pending chunk.length := by
        rw [cast_usize, hd2']
      have h16 : (state.val[0]!).buf.to_slice.length = 16 := by simp [Slice.length]
      have hp16c : pending chunk.length ≤ 16 := by unfold pending; split <;> omega
      step*
      all_goals try (first | (dsimp only; rw [hd2, s3_post1, h16]) | (dsimp only; rw [hd2, hs2l, hscl]; omega))
      have hB16 : (state.val[0]!).buf.val.length = 16 := by simp
      have hs7 : s7.val = chunk.val.drop (chunk.length - pending chunk.length) := by
        rw [s7_post, s6_post, hd2, hs2, hsc, List.slice, List.drop_zero, Nat.sub_zero,
          List.take_of_length_le (by rw [List.length_drop, hcl]; omega)]
      have hs7l : s7.val.length = pending chunk.length := by rw [hs7, List.length_drop, hcl]; omega
      obtain ⟨hv, -⟩ := s3_post4 s3 (index_mut_back1 s7) s3_post (by
        simp only [Slice.length, s5_post2, Slice.setSlice!_val, List.length_setSlice!]
        simp only [Slice.length] at s3_post1; exact s3_post1)
      have hbuf : (split_at_mut_back (s3, index_mut_back1 s7)).val =
          chunk.val.drop (chunk.length - pending chunk.length) ++
            (state.val[0]!).buf.val.drop (pending chunk.length) := by
        rw [hv, s5_post2, Slice.setSlice!_val, s3_post2, s3_post3, Array.val_to_slice, List.take_zero,
          List.drop_zero, List.nil_append, rind.spec.setSlice!_zero _ _ (by rw [hs7l]; omega), hs7l, hs7]
      have hbl : (split_at_mut_back (s3, index_mut_back1 s7)).val.length = 16 := by
        rw [hbuf, List.length_append, List.length_drop, List.length_drop, hcl, hB16]; omega
      rw [hback]
      obtain ⟨hl1, hx⟩ := set0 state hs' _
      refine ⟨hl1, ?_⟩
      rw [hx, List.nil_append]
      have hbs2 : ((state.val[0]!).block_state.from_slice b2).val = b2.val :=
        Array.from_slice_val _ _ hb2l
      refine ⟨hst.key_len, ?_, ?_, hst.p_key, ?_, ?_, ?_, ?_⟩
      · rw [U32.max_eq]; omega
      · rw [core.num.U64.wrapping_add_val_eq, htot, hcu, List.length_nil, Nat.zero_add, hcl]
        exact Nat.mod_eq_of_lt (by simp only [UScalar.size, UScalarTy.numBits]; omega)
      · rw [hbs2, hb2k, hbs]; exact hst.keyed
      · rw [hbs2]; exact hb2b
      · rw [hbs2]
        refine hb2v.trans ?_
        have hc0 := hst.acc
        simp only [committed, List.length_nil, pending, Nat.lt_irrefl, and_false, ↓reduceIte, Nat.zero_mod,
          Nat.sub_zero, List.take_nil, List.map_nil, accumulate_nil] at hc0
        rw [hbs, hd1, List.take_of_length_le (by simp [hs1l])]
        refine accumulate_modEq _ _ hc0 |>.trans ?_
        rw [hs1, hsc, committed, hcl]
      · rw [Array.from_slice_val _ _ hbl, hbuf, hcl]
        exact List.take_left' (by rw [List.length_drop, hcl]; omega)
    · rename_i hB
      have hp0 : pending msg.length ≠ 0 := fun h => hB (UScalar.eq_of_val_eq (by rw [hsz, h]; rfl))
      have hfl : 16 - pending msg.length < chunk.length := by
        have : ¬ len.val ≤ (core.num.U32.wrapping_sub 16#u32 sz).val := fun h => hA ((UScalar.le_equiv _ _).mpr h)
        rw [core.num.U32.wrapping_sub_val_eq, hsz] at this
        simp only [UScalar.size, UScalarTy.numBits, show (16#u32 : U32).val = 16 from rfl] at this
        omega
      have hdiff : (core.num.U32.wrapping_sub 16#u32 sz).val = 16 - pending msg.length := by
        rw [core.num.U32.wrapping_sub_val_eq, hsz]
        simp only [UScalar.size, UScalarTy.numBits, show (16#u32 : U32).val = 16 from rfl]
        omega
      have hcd : (UScalar.cast .Usize (core.num.U32.wrapping_sub 16#u32 sz)).val = 16 - pending msg.length := by
        rw [cast_usize, hdiff]
      step as ⟨z0, sc, _, hscl, _, hsc⟩
      rw [List.drop_zero] at hsc
      step as ⟨s1, s2, hs1l, hs2l, hs1, hs2⟩
      rw [hcd] at hs1l hs2l hs1 hs2
      step with rem16_spec as ⟨i7, hi7⟩
      step with pending_ite _ _ hi7 (by rw [htot]; omega) as ⟨sz1, hsz1⟩
      rw [htot] at hsz1
      have hc1 : (UScalar.cast .Usize sz1).val = pending msg.length := by rw [cast_usize, hsz1]
      step as ⟨s3, s4, back1, hs3l, hs4l, hs3, hs4, hback1⟩
      rw [hc1] at hs3l hs4l hs3 hs4
      have hB16 : (state.val[0]!).buf.val.length = 16 := by simp
      have hpl : pending msg.length ≤ msg.length := by unfold pending; split <;> omega
      have h16 : (state.val[0]!).buf.to_slice.length = 16 := by simp [Slice.length]
      step as ⟨s5, imb1, hs5, hs5l, hs5b⟩
      step as ⟨s6, hs6, hs6l⟩
      step with core.slice.Slice.copy_from_slice.step_spec _ s5 s6 (by rw [hs5l, hs6l]) as ⟨s7, hs7⟩
      have hs7v : s7.val = chunk.val.take (16 - pending msg.length) := by
        rw [hs7, hs6, hcd, hs1, hsc, List.slice, List.drop_zero, Nat.sub_zero,
          List.take_of_length_le (by rw [List.length_take]; omega)]
      have hs7l : s7.val.length = 16 - pending msg.length := by
        rw [hs7v, List.length_take, hcl]; omega
      obtain ⟨hv, -⟩ := hback1 s3 (imb1 s7) (hs3l.trans hc1.symm) (by
        simp only [Slice.length, hs5b, Slice.setSlice!_val, List.length_setSlice!]
        simp only [Slice.length] at hs4l; rw [hc1]; exact hs4l)
      have hbuf1 : (back1 (s3, imb1 s7)).val =
          (state.val[0]!).buf.val.take (pending msg.length) ++ chunk.val.take (16 - pending msg.length) := by
        rw [hv, hs5b, Slice.setSlice!_val, hs3, hs4, Array.val_to_slice,
          rind.spec.setSlice!_zero _ _ (by rw [hs7l, List.length_drop, hB16]), hs7l, hs7v,
          List.drop_drop, List.drop_eq_nil_of_le (by rw [hB16]; omega), List.append_nil]
      have hbl1 : (back1 (s3, imb1 s7)).val.length = 16 := by
        rw [hbuf1, List.length_append, List.length_take, List.length_take, hB16, hcl]; omega
      have hbuf0 : ((state.val[0]!).buf.from_slice (back1 (s3, imb1 s7))).to_slice.val =
          (state.val[0]!).buf.val.take (pending msg.length) ++ chunk.val.take (16 - pending msg.length) := by
        rw [Array.val_to_slice, Array.from_slice_val _ _ hbl1, hbuf1]
      have hcf : (UScalar.cast .U64 (core.num.U32.wrapping_sub 16#u32 sz)).val = 16 - pending msg.length := by
        rw [cast_u64, hdiff]
      have ht2 : (core.num.U64.wrapping_add (state.val[0]!).total_len
          (UScalar.cast .U64 (core.num.U32.wrapping_sub 16#u32 sz))).val = msg.length + (16 - pending msg.length) := by
        rw [core.num.U64.wrapping_add_val_eq, htot, hcf]
        exact Nat.mod_eq_of_lt (by simp only [UScalar.size, UScalarTy.numBits]; omega)
      step with rem16_spec as ⟨i13, hi13⟩
      step with pending_ite _ _ hi13 (by rw [ht2]; omega) as ⟨sz10, hsz10⟩
      rw [ht2, (update_flush hfl).1] at hsz10
      have hz10 : sz10 = 16#u32 := UScalar.eq_of_val_eq (by rw [hsz10]; rfl)
      simp only [hz10, show (16#u32 != 0#u32) = true from rfl, ↓reduceIte]
      have hbs : (state.val[0]!).block_state.to_slice.val = (state.val[0]!).block_state.val := Array.val_to_slice _
      step with poly1305_update_spec (state.val[0]!).block_state.to_slice 16#u32
        ((state.val[0]!).buf.from_slice (back1 (s3, imb1 s7))).to_slice (rOf key)
        (by rw [Slice.length, hbs]; exact (state.val[0]!).block_state.property) (by rw [hbs]; exact hst.keyed) (by rw [hbs]; exact hst.bounded)
        (by rw [show (16#u32 : U32).val = 16 from rfl, Slice.length, hbuf0, List.length_append, List.length_take,
          List.length_take, hB16, hcl]; omega)
        as ⟨b1, hb1l, hb1k, hb1b, hb1v⟩
      rw [hbs] at hb1v
      have hrv : (core.num.U32.wrapping_sub len (core.num.U32.wrapping_sub 16#u32 sz)).val = (chunk.length - (16 - pending msg.length)) := by
        rw [core.num.U32.wrapping_sub_val_eq, hdiff, hlen]
        simp only [UScalar.size, UScalarTy.numBits]
        omega
      have hru : (UScalar.cast .U64 (core.num.U32.wrapping_sub len (core.num.U32.wrapping_sub 16#u32 sz))).val = (chunk.length - (16 - pending msg.length)) := by rw [cast_u64, hrv]
      have hprl := (pending_bounds (chunk.length - (16 - pending msg.length))).1
      have hpr16 := (pending_bounds (chunk.length - (16 - pending msg.length))).2.1
      have hal2 := committed_aligned (chunk.length - (16 - pending msg.length))
      step with rem16_spec as ⟨i17, hi17⟩
      step with pending_ite _ _ hi17 (by rw [hru]; omega) as ⟨pc, hpc⟩
      rw [hru] at hpc
      step with div16_u32_spec as ⟨nb, hnb⟩
      have hsub : (core.num.U32.wrapping_sub (core.num.U32.wrapping_sub len (core.num.U32.wrapping_sub 16#u32 sz)) pc).val = (chunk.length - (16 - pending msg.length)) - pending (chunk.length - (16 - pending msg.length)) := by
        rw [core.num.U32.wrapping_sub_val_eq, hpc, hrv]
        simp only [UScalar.size, UScalarTy.numBits]
        omega
      have hd1 : (core.num.U32.wrapping_mul nb 16#u32).val = (chunk.length - (16 - pending msg.length)) - pending (chunk.length - (16 - pending msg.length)) := by
        rw [core.num.U32.wrapping_mul_val_eq, hnb, hsub]
        simp only [UScalar.size, UScalarTy.numBits, show (16#u32 : U32).val = 16 from rfl]
        omega
      have hcd1 : (UScalar.cast .Usize (core.num.U32.wrapping_mul nb 16#u32)).val = (chunk.length - (16 - pending msg.length)) - pending (chunk.length - (16 - pending msg.length)) := by
        rw [cast_usize, hd1]
      step as ⟨z1, s9, _, hs9l, _, hs9⟩
      rw [List.drop_zero] at hs9
      step with core.slice.Slice.split_at.spec s9 (UScalar.cast .Usize (core.num.U32.wrapping_mul nb 16#u32))
        (by rw [hcd1, hs9l, hs2l, hscl]; omega) as ⟨s10, s11, hs10l, hs11l, hs10, hs11⟩
      rw [hcd1] at hs10l hs11l hs10 hs11
      step with poly1305_update_spec b1 _ s10 (rOf key) hb1l (by rw [hb1k, hbs]; exact hst.keyed) hb1b
        (by rw [hd1, hs10l]) as ⟨b2, hb2l, hb2k, hb2b, hb2v⟩
      have hd2' : (core.num.U32.wrapping_sub (core.num.U32.wrapping_sub len (core.num.U32.wrapping_sub 16#u32 sz)) (core.num.U32.wrapping_mul nb 16#u32)).val = pending (chunk.length - (16 - pending msg.length)) := by
        rw [core.num.U32.wrapping_sub_val_eq, hd1, hrv]
        simp only [UScalar.size, UScalarTy.numBits]
        omega
      have hd2 : (UScalar.cast .Usize (core.num.U32.wrapping_sub (core.num.U32.wrapping_sub len (core.num.U32.wrapping_sub 16#u32 sz)) (core.num.U32.wrapping_mul nb 16#u32))).val = pending (chunk.length - (16 - pending msg.length)) := by
        rw [cast_usize, hd2']
      have h16' : ((state.val[0]!).buf.from_slice (back1 (s3, imb1 s7))).to_slice.length = 16 := by
        rw [Slice.length, Array.val_to_slice]; exact ((state.val[0]!).buf.from_slice (back1 (s3, imb1 s7))).property
      have h16'' : ((state.val[0]!).buf.from_slice (back1 (s3, imb1 s7))).to_slice.val.length = 16 := h16'
      step as ⟨s12, s13, back2, hs12l, hs13l, hs12, hs13, hback2⟩
      step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
        { start := 0#usize, «end» := (UScalar.cast .Usize (core.num.U32.wrapping_sub (core.num.U32.wrapping_sub len (core.num.U32.wrapping_sub 16#u32 sz)) (core.num.U32.wrapping_mul nb 16#u32))) } s13
        (by dsimp only; rw [UScalar.le_equiv]; exact Nat.zero_le _)
        (by dsimp only; rw [hd2, hs13l, h16']; omega) as ⟨s14, imb2, hs14, hs14l, hs14b⟩
      step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := 0#usize, «end» := (UScalar.cast .Usize (core.num.U32.wrapping_sub (core.num.U32.wrapping_sub len (core.num.U32.wrapping_sub 16#u32 sz)) (core.num.U32.wrapping_mul nb 16#u32))) } s11
        (by dsimp only; rw [UScalar.le_equiv]; exact Nat.zero_le _)
        (by dsimp only; rw [hd2, hs11l, hs9l, hs2l, hscl]; omega) as ⟨s15, hs15, hs15l⟩
      step with core.slice.Slice.copy_from_slice.step_spec _ s14 s15 (by rw [hs14l, hs15l]) as ⟨s16, hs16⟩
      rw [hd2] at hs14 hs14l hs15 hs15l
      have hs16v : s16.val = (chunk.val.drop (16 - pending msg.length)).drop ((chunk.length - (16 - pending msg.length)) - pending (chunk.length - (16 - pending msg.length))) := by
        rw [hs16, hs15, hs11, hs9, hs2, hsc, List.slice, List.drop_zero, Nat.sub_zero,
          List.take_of_length_le (by rw [List.length_drop, List.length_drop, hcl]; omega)]
      have hs16l : s16.val.length = pending (chunk.length - (16 - pending msg.length)) := by
        rw [hs16v, List.length_drop, List.length_drop, hcl]; omega
      obtain ⟨hv2, -⟩ := hback2 s12 (imb2 s16) hs12l (by
        simp only [Slice.length, hs14b, Slice.setSlice!_val, List.length_setSlice!]
        simp only [Slice.length] at hs13l; exact hs13l)
      have hbuf : (back2 (s12, imb2 s16)).val = s16.val ++ ((state.val[0]!).buf.from_slice (back1 (s3, imb1 s7))).to_slice.val.drop (pending (chunk.length - (16 - pending msg.length))) := by
        rw [hv2, hs14b, Slice.setSlice!_val, hs12, hs13, List.take_zero, List.drop_zero, List.nil_append,
          rind.spec.setSlice!_zero _ _ (by rw [hs16l, h16'']; omega), hs16l]
      have hbl2 : (back2 (s12, imb2 s16)).val.length = 16 := by
        rw [hbuf, List.length_append, List.length_drop, hs16l, h16'']; omega
      rw [hback]
      obtain ⟨hl1, hx⟩ := set0 state hs' _
      refine ⟨hl1, ?_⟩
      rw [hx]
      have hbs2 : ((state.val[0]!).block_state.from_slice b2).val = b2.val := Array.from_slice_val _ _ hb2l
      obtain ⟨hpf, hcf2, hdf⟩ := parts_flush msg chunk.val (by rw [hcl]; exact hfl)
      rw [hcl] at hpf hcf2 hdf
      have hcm : (committed msg).length = msg.length - pending msg.length := by
        rw [committed, List.length_take]; omega
      have hal := committed_aligned msg.length
      have hAl : (msg.drop (msg.length - pending msg.length)).length = pending msg.length := by
        rw [List.length_drop]; omega
      have hBl : (chunk.val.take (16 - pending msg.length)).length = (16 - pending msg.length) := by rw [List.length_take, hcl]; omega
      refine ⟨hst.key_len, ?_, ?_, hst.p_key, ?_, ?_, ?_, ?_⟩
      · rw [List.length_append, U32.max_eq]; omega
      · rw [core.num.U64.wrapping_add_val_eq, ht2, hru, List.length_append, Nat.mod_eq_of_lt]
        · omega
        · simp only [UScalar.size, UScalarTy.numBits]; omega
      · rw [hbs2, hb2k, hb1k, hbs]; exact hst.keyed
      · rw [hbs2]; exact hb2b
      · have e1 := accumulate_append (rOf key) 0 ((committed msg).map U8.bv ++
            ((msg.drop (msg.length - pending msg.length)).map U8.bv ++ (chunk.val.take (16 - pending msg.length)).map U8.bv))
            (((chunk.val.drop (16 - pending msg.length)).take ((chunk.length - (16 - pending msg.length)) - pending (chunk.length - (16 - pending msg.length)))).map U8.bv)
            (by simp only [List.length_append, List.length_map, hcm, hAl, hBl]; omega)
        have e2 := accumulate_append (rOf key) 0 ((committed msg).map U8.bv)
            ((msg.drop (msg.length - pending msg.length)).map U8.bv ++ (chunk.val.take (16 - pending msg.length)).map U8.bv)
            (by rw [List.length_map, hcm]; exact hal)
        have hY : List.take 16 (List.map U8.bv ((state.val[0]!).buf.from_slice (back1 (s3, imb1 s7))).to_slice.val) =
            (msg.drop (msg.length - pending msg.length)).map U8.bv ++ (chunk.val.take (16 - pending msg.length)).map U8.bv := by
          rw [hbuf0, hst.buf, ← List.map_append]
          exact List.take_of_length_le (by rw [List.length_map, List.length_append, hAl, hBl]; omega)
        have hX : List.take (core.num.U32.wrapping_mul nb 16#u32).val (List.map U8.bv s10.val) =
            ((chunk.val.drop (16 - pending msg.length)).take ((chunk.length - (16 - pending msg.length)) - pending (chunk.length - (16 - pending msg.length)))).map U8.bv := by
          rw [hd1, hs10, hs9, hs2, hsc, ← List.map_take, List.take_take, Nat.min_self]
        rw [hbs2, hcf2]
        simp only [List.map_append]
        rw [e1, e2]
        refine hb2v.trans ?_
        refine (accumulate_modEq _ _ hb1v).trans ?_
        refine (accumulate_modEq _ _ (accumulate_modEq _ _ hst.acc)).trans ?_
        rw [hY, hX]
      · rw [Array.from_slice_val _ _ hbl2, hdf, hpf, hbuf, hs16v]
        exact List.take_left' (by rw [List.length_drop, List.length_drop, hcl]; omega)

/-- A one-state `Hacl` handle that has absorbed `msg` under `key`. -/
def HaclFor (key msg : List U8) (h : low.portable.poly1305.Hacl) : Prop := StateFor key msg h.val[0]!

/-- `Hacl::new` starts an empty stream under the key. -/
theorem new_spec (key : Std.Array U8 32#usize) :
    low.portable.poly1305.Hacl.new key ⦃ h => HaclFor key.val [] h ⦄ := by
  unfold low.portable.poly1305.Hacl.new
  simp only [lift, bind_ok, Array.to_slice_mut]
  refine WP.spec_bind (reset_spec _ key.to_slice ?_ (by simp [Slice.length])) ?_
  · simp [Slice.length]
  rintro s2 ⟨hl, hs⟩
  rw [Array.val_to_slice] at hs
  simp only [WP.spec_ok, HaclFor]
  rw [Array.from_slice_val _ _ hl]
  exact hs

/-- `Hacl::add_bytes` absorbs a chunk while the stream stays within HACL*'s
32-bit length limit. -/
theorem add_bytes_spec (h : low.portable.poly1305.Hacl) (bytes : Slice U8) (key msg : List U8)
    (hh : HaclFor key msg h) (hfit : msg.length + bytes.length ≤ U32.max) :
    low.portable.poly1305.Hacl.add_bytes h bytes ⦃ h' => HaclFor key (msg ++ bytes.val) h' ⦄ := by
  unfold low.portable.poly1305.Hacl.add_bytes
  simp only [lift, bind_ok, Array.to_slice_mut]
  have hb : (Slice.len bytes).val ≤ U32.max := by rw [Slice.len_val]; omega
  step as ⟨r, hr1, _⟩
  obtain ⟨x, rfl, hx⟩ := hr1 hb
  simp only [core.result.Result.expect, bind_ok]
  step with update_spec h.to_slice bytes x key msg (by simp [Slice.length])
    (by rw [Array.val_to_slice]; exact hh) (by rw [hx, Slice.len_val]) hfit as ⟨res, s1, hres, hl, hs⟩
  subst hres
  step*
  simp only [HaclFor]
  rw [Array.from_slice_val _ _ hl]
  exact hs

/-- `Hacl::finish` returns RFC 8439's tag over everything absorbed. -/
theorem finish_spec (h : low.portable.poly1305.Hacl) (key msg : List U8) (hh : HaclFor key msg h) :
    low.portable.poly1305.Hacl.finish h ⦃ tag =>
      tag.val.map U8.bv = rind.spec.poly1305.mac (key.map U8.bv) (msg.map U8.bv) ⦄ := by
  unfold low.portable.poly1305.Hacl.finish
  simp only [lift, bind_ok, Array.to_slice_mut]
  refine WP.spec_bind (digest_spec h.to_slice _ key msg (by simp [Slice.length])
    (by rw [Array.val_to_slice]; exact hh) ?_) ?_
  · simp [Slice.length]
  rintro out ⟨hl, hv⟩
  simp only [WP.spec_ok]
  rw [Array.from_slice_val _ _ hl]
  exact hv

end rind.armv7.hacl
