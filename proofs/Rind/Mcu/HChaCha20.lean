module
public import Rind.Mcu.ChaCha20
public import Rind.VgCurve25519
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# Rolled HChaCha20 on 32-bit portable targets

The loop counts double rounds. The output loop takes the same eight
words as the unrolled path, without adding the original state back.
-/

namespace rind.mcu.chacha

/-- A step of a `Range<i32>`. -/
theorem next_i32_spec (r : core.ops.range.Range I32) :
    core.iter.range.IteratorRange.next core.iter.range.StepI32 r ⦃ (o : Option I32) (r' : core.ops.range.Range I32) =>
      (if r.start.val < r.end.val then o = some r.start ∧ r'.start.val = r.start.val + 1
       else o = none ∧ r'.start = r.start) ∧ r'.end = r.end ⦄ := by
  unfold core.iter.range.IteratorRange.next
  simp only [core.iter.range.StepI32, core.iter.range.IScalarStep]
  simp [liftFun2, liftFun1, core.cmp.impls.PartialOrdI32.lt, core.clone.impls.CloneI32.clone,
    core.iter.range.IScalarStep.forward_checked]
  by_cases h : r.start.val < r.end.val
  · have hm : r.start.val + 1 ≤ I32.max := by scalar_tac
    simp [h, hm, IScalar.ofInt_val_eq]
  · simp only [h, ↓reduceIte, WP.spec_ok]; simp

/-- Each successful step advances the range and applies one RFC 8439 inner block. -/
@[step]
theorem rolled_rounds_spec (st : Slice U32) (hl : st.length = 16) :
    low.generic.chacha20.hchacha20_rounds st ⦃ out =>
      out.length = 16 ∧ out.val.map (·.bv) = chacha20.innerBlock^[10] (st.val.map (·.bv)) ⦄ := by
  unfold low.generic.chacha20.hchacha20_rounds low.generic.chacha20.hchacha20_rounds_loop
  apply loop.spec_decr_nat (fun x => (10 - x.1.start.val).toNat)
    (fun x : core.ops.range.Range I32 × Slice U32 =>
      x.1.end.val = 10 ∧ 0 ≤ x.1.start.val ∧ x.1.start.val ≤ 10 ∧ x.2.length = 16 ∧
        x.2.val.map (·.bv) = chacha20.innerBlock^[x.1.start.val.toNat] (st.val.map (·.bv)))
  · rintro ⟨it, v⟩ ⟨he, hs, hle, hlen, hv⟩
    simp only at he hs hle hlen hv ⊢
    unfold low.generic.chacha20.hchacha20_rounds_loop.body
    step with next_i32_spec it as ⟨op, iter, hop, hend⟩
    by_cases hlt : it.start.val < it.end.val
    · simp only [hlt, ↓reduceIte] at hop
      obtain ⟨rfl, hst⟩ := hop
      simp only [low.generic.chacha20.hchacha20_double_round]
      step with double_round_spec v hlen as ⟨w, hw, hw'⟩
      refine ⟨by rw [hend, he], by omega, by omega, hw, ?_, by omega⟩
      rw [hw', hv, hst, show (it.start.val + 1).toNat = it.start.val.toNat + 1 by omega,
        Function.iterate_succ_apply']
    · simp only [hlt, ↓reduceIte] at hop
      rw [hop.1]
      rw [show it.start.val = 10 by omega] at hv
      exact (WP.spec_ok _).mpr ⟨hlen, hv⟩
  · exact ⟨rfl, le_rfl, by change (0 : Int) ≤ 10; decide, hl, rfl⟩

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

theorem hchacha20_out_loop_spec (st : Std.Array U32 16#usize)
    (iter : core.ops.range.Range Usize) (out : Std.Array U8 32#usize) (hs : iter.start.val ≤ 8)
    (he : iter.end.val = 8)
    (ho : (out.val.map (·.bv)).take (4 * iter.start.val) =
      ((hwords st).take iter.start.val).flatMap BitVec.toLEBytes) :
    low.generic.chacha20.hchacha20_out_loop iter st out ⦃ r =>
      r.val.map (·.bv) = (hwords st).flatMap BitVec.toLEBytes ⦄ := by
  unfold low.generic.chacha20.hchacha20_out_loop
  apply loop.spec_decr_nat (fun x => 8 - x.1.start.val)
    (fun x => x.1.start.val ≤ 8 ∧ x.1.end.val = 8 ∧
      (x.2.val.map (·.bv)).take (4 * x.1.start.val) =
        ((hwords st).take x.1.start.val).flatMap BitVec.toLEBytes)
  · rintro ⟨it, out⟩ ⟨hs, he, ho⟩
    simp only at hs he ho ⊢
    unfold low.generic.chacha20.hchacha20_out_loop.body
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
theorem hchacha20_spec (key : Std.Array U8 32#usize) (nonce : Std.Array U8 16#usize) :
    low.generic.chacha20.hchacha20 key nonce ⦃ out =>
      bvs out.val = chacha20.hchacha20 (bvs key.val) (bvs nonce.val) ⦄ := by
  unfold low.generic.chacha20.hchacha20 low.generic.chacha20.hchacha20_rolled
    low.generic.chacha20.hchacha20_out
  step*
  apply WP.spec_mono (hchacha20_out_loop_spec _ _ _ (by simp) (by simp) (by simp))
  intro out hout
  have hst : (to_slice_mut_back s1).val = s1.val := by
    rw [to_slice_mut_back_post]; simp [Std.Array.from_slice, s1_post]
  rw [bvs, hout, hwords, hst, s1_post1, s_post, st_post]
  rfl

end rind.mcu.chacha

namespace rind.mcu.chacha20poly1305

/-- The subkey and nonce are draft-irtf-cfrg-xchacha-03's. -/
theorem subkey_spec (k : mid.xchacha20poly1305.XChaCha20Poly1305) (nonce : Std.Array U8 24#usize) :
    mid.xchacha20poly1305.XChaCha20Poly1305.subkey k nonce ⦃ r =>
      (bvs r.1.val, bvs r.2.val) = chacha20poly1305.xKeyNonce (bvs k.key.val) (bvs nonce.val) ⦄ := by
  unfold mid.xchacha20poly1305.XChaCha20Poly1305.subkey
  step*
  simp only [core.array.TryFromSharedArraySlice.try_from]
  rw [dite_eq_left (by scalar_tac)]
  simp only [bind_ok, core.result.Result.unwrap]
  step with chacha.hchacha20_spec as ⟨a1, a1_post⟩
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

end rind.mcu.chacha20poly1305
