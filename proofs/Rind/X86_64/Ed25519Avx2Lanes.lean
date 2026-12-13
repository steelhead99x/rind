module
public import Rind.X86_64.Funs
public import Rind.X86_64.Ed25519Avx2Points
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd rind.spec rind.spec.Avx2 rind.edwards

/-!
# The AVX2 multiplication's translated field operations

`low::x86_64::edwards25519_msm_avx2`'s `Fe4` holds four field elements in
five vectors. Its `add`, `blend`, and `shuffle` loop over the five, applying
one intrinsic to each; these prove each returns the five vectors that
intrinsic gives, as `Rind.X86_64.Ed25519Avx2Vec` models it. Then each
translated operation returns, as `vecs`, its model in
`Rind.X86_64.Ed25519Avx2Field` or `Rind.X86_64.Ed25519Avx2Points`: `Fe4`'s
`add`, `blend`, `shuffle`, `negate_lazy`, `diff_sum`, `reduce`, `neg`,
`unpack`, `reduce64`, `mul`, `square_and_negate_d`, and `mul_small`, the
helper `sum`, and the point operations `Extended::double` and `add` and
`Cached::from` and `neg`. The last section joins those to the point models'
theorems: each point operation keeps its limbs within the bound the next call
accepts and computes the double, the sum, the cached point, or the negation.
-/

namespace rind.x86_64

namespace Avx2Lanes

open low.x86_64.edwards25519_msm_avx2 Avx2Vec

/-- A loop over vectors `start` to 4 of `out` that replaces each with `f` of
it and the same vector of `other`. -/
def mapped (f : BitVec 256 → BitVec 256 → BitVec 256) (out other : Std.Array (BitVec 256) 5#usize)
    (lo hi j : Nat) : BitVec 256 :=
  if lo ≤ j ∧ j < hi then f out.val[j]! other.val[j]! else out.val[j]!

theorem mapped_succ (f : BitVec 256 → BitVec 256 → BitVec 256) (out other : Std.Array (BitVec 256) 5#usize)
    (cur : Std.Array (BitVec 256) 5#usize) (lo k : Nat) (hlo : lo ≤ k) (hk : k < 5)
    (h : ∀ j < 5, cur.val[j]! = mapped f out other lo k j) :
    ∀ j < 5, (cur.val.set k (f cur.val[k]! other.val[k]!))[j]! = mapped f out other lo (k + 1) j := by
  intro j hj
  have hlen : cur.val.length = 5 := cur.property
  have hset : (cur.val.set k (f cur.val[k]! other.val[k]!))[j]! =
      if k = j then f cur.val[k]! other.val[k]! else cur.val[j]! := by
    simp only [getElem!_def, List.getElem?_set, hlen]
    split_ifs <;> simp_all
  rw [hset]
  by_cases hjk : k = j
  · subst hjk
    simp only [↓reduceIte]
    rw [h k hk]
    simp [mapped, hlo]
  · simp only [hjk, ↓reduceIte]
    rw [h j hj]
    simp only [mapped]
    congr 1
    apply propext
    omega

/-- `_mm256_add_epi32`'s lanes. -/

theorem add_loop_spec (it : core.ops.range.Range Usize) (other out : Std.Array (BitVec 256) 5#usize)
    (hle : it.start.val ≤ 5) (hend : it.end.val = 5) :
    Fe4.add_loop it other out ⦃ r => ∀ j < 5, r.val[j]! = mapped add32 out other it.start.val 5 j ⦄ := by
  unfold Fe4.add_loop
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x => it.start.val ≤ x.1.start.val ∧ x.1.start.val ≤ 5 ∧ x.1.end.val = 5 ∧ x.2.1 = other ∧
      ∀ j < 5, x.2.2.val[j]! = mapped add32 out other it.start.val x.1.start.val j)
  · rintro ⟨it1, other1, out1⟩ ⟨h0, h1, h2, h3, h4⟩
    simp only at h0 h1 h2 h3 h4 ⊢
    subst h3
    unfold Fe4.add_loop.body
    by_cases hlt : it1.start.val < it1.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      simp only [core.core_arch.x86.avx2._mm256_add_epi32]
      step*
      have hk : it1.start.val < 5 := by omega
      refine ⟨by omega, by omega, by rw [hen]; exact h2, ?_, by rw [hen]; omega⟩
      rw [hst, a_post, mi_post, mi1_post]
      intro j hj
      rw [← mapped_succ add32 out other1 out1 it.start.val it1.start.val h0 hk h4 j hj]
      have hl1 : out1.val.length = 5 := out1.property
      have hl2 : other1.val.length = 5 := other1.property
      simp only [Std.Array.set_val_eq, add32, ← getElem!_pos out1.val it1.start.val (by omega),
        ← getElem!_pos other1.val it1.start.val (by omega)]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      simp only [WP.spec_ok]
      intro j hj
      rw [h4 j hj, show it1.start.val = 5 by omega]
  · exact ⟨le_refl _, hle, hend, rfl, fun j hj => by simp [mapped]⟩

/-- `_mm256_blend_epi32::<LANES>`'s lanes. -/
theorem blend_loop_spec (LANES : Std.I32) (it : core.ops.range.Range Usize) (other out : Std.Array (BitVec 256) 5#usize)
    (hle : it.start.val ≤ 5) (hend : it.end.val = 5) :
    Fe4.blend_loop LANES it other out ⦃ r => ∀ j < 5, r.val[j]! = mapped (blend32 LANES) out other it.start.val 5 j ⦄ := by
  unfold Fe4.blend_loop
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x => it.start.val ≤ x.1.start.val ∧ x.1.start.val ≤ 5 ∧ x.1.end.val = 5 ∧ x.2.1 = other ∧
      ∀ j < 5, x.2.2.val[j]! = mapped (blend32 LANES) out other it.start.val x.1.start.val j)
  · rintro ⟨it1, other1, out1⟩ ⟨h0, h1, h2, h3, h4⟩
    simp only at h0 h1 h2 h3 h4 ⊢
    subst h3
    unfold Fe4.blend_loop.body
    by_cases hlt : it1.start.val < it1.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      simp only [core.core_arch.x86.avx2._mm256_blend_epi32]
      step*
      have hk : it1.start.val < 5 := by omega
      refine ⟨by omega, by omega, by rw [hen]; exact h2, ?_, by rw [hen]; omega⟩
      rw [hst, a_post, mi_post, mi1_post]
      intro j hj
      rw [← mapped_succ (blend32 LANES) out other1 out1 it.start.val it1.start.val h0 hk h4 j hj]
      have hl1 : out1.val.length = 5 := out1.property
      have hl2 : other1.val.length = 5 := other1.property
      simp only [Std.Array.set_val_eq, blend32, ← getElem!_pos out1.val it1.start.val (by omega),
        ← getElem!_pos other1.val it1.start.val (by omega)]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      simp only [WP.spec_ok]
      intro j hj
      rw [h4 j hj, show it1.start.val = 5 by omega]
  · exact ⟨le_refl _, hle, hend, rfl, fun j hj => by simp [mapped]⟩

/-- `_mm256_permutevar8x32_epi32`'s lanes, by `c`. -/
theorem shuffle_loop_spec (c : BitVec 256) (it : core.ops.range.Range Usize) (out : Std.Array (BitVec 256) 5#usize)
    (hle : it.start.val ≤ 5) (hend : it.end.val = 5) :
    Fe4.shuffle_loop it c out ⦃ r => ∀ j < 5, r.val[j]! = mapped (fun x _ => perm32 x c) out out it.start.val 5 j ⦄ := by
  unfold Fe4.shuffle_loop
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x => it.start.val ≤ x.1.start.val ∧ x.1.start.val ≤ 5 ∧ x.1.end.val = 5 ∧
      ∀ j < 5, x.2.val[j]! = mapped (fun x _ => perm32 x c) out out it.start.val x.1.start.val j)
  · rintro ⟨it1, out1⟩ ⟨h0, h1, h2, h4⟩
    simp only at h0 h1 h2 h4 ⊢
    unfold Fe4.shuffle_loop.body
    by_cases hlt : it1.start.val < it1.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      simp only [core.core_arch.x86.avx2._mm256_permutevar8x32_epi32]
      step*
      have hk : it1.start.val < 5 := by omega
      refine ⟨by omega, by omega, by rw [hen]; exact h2, ?_, by rw [hen]; omega⟩
      rw [hst, a_post, mi_post]
      intro j hj
      rw [← mapped_succ (fun x _ => perm32 x c) out out out1 it.start.val it1.start.val h0 hk h4 j hj]
      have hl1 : out1.val.length = 5 := out1.property
      simp only [Std.Array.set_val_eq, perm32, ← getElem!_pos out1.val it1.start.val (by omega)]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      simp only [WP.spec_ok]
      intro j hj
      rw [h4 j hj, show it1.start.val = 5 by omega]
  · exact ⟨le_refl _, hle, hend, fun j hj => by simp [mapped]⟩

/-! ## The operations -/

@[step]
theorem add_spec (x y : Fe4) :
    Fe4.add x y ⦃ r => ∀ j < 5, r.val[j]! = add32 x.val[j]! y.val[j]! ⦄ := by
  unfold Fe4.add
  have h := add_loop_spec ⟨0#usize, 5#usize⟩ y x (by simp) (by simp)
  simp only [Std.bind_pure]
  apply WP.spec_mono h
  intro r hr j hj
  rw [hr j hj]
  simp [mapped, hj]

@[step]
theorem blend_spec (LANES : Std.I32) (x y : Fe4) :
    Fe4.blend LANES x y ⦃ r => ∀ j < 5, r.val[j]! = blend32 LANES x.val[j]! y.val[j]! ⦄ := by
  unfold Fe4.blend
  have h := blend_loop_spec LANES ⟨0#usize, 5#usize⟩ y x (by simp) (by simp)
  simp only [Std.bind_pure]
  apply WP.spec_mono h
  intro r hr j hj
  rw [hr j hj]
  simp [mapped, hj]

end Avx2Lanes

/-! ## The operations as models -/

namespace Avx2Lanes

open low.x86_64.edwards25519_msm_avx2 Avx2Vec Avx2Field Avx2Points

/-- An `Fe4`'s vectors. -/
def vecs (x : Fe4) : Vecs := fun j => x.val[j]!

theorem vecs_ge (x : Fe4) {j : Nat} (hj : 5 ≤ j) : vecs x j = 0 := by
  have hl : x.val.length = 5 := x.property
  simp only [vecs, getElem!_def, List.getElem?_eq_none (by omega : x.val.length ≤ j)]
  rfl

theorem vecs_eq_trunc {x : Fe4} {v : Vecs} (h : ∀ j < 5, x.val[j]! = v j) : vecs x = trunc v := by
  funext j
  simp only [trunc]
  split_ifs with hj
  · exact h j hj
  · exact vecs_ge x (by omega)

theorem add_vecs (x y : Fe4) : Fe4.add x y ⦃ r => vecs r = trunc (addF (vecs x) (vecs y)) ⦄ :=
  WP.spec_mono (add_spec x y) fun _ hr => vecs_eq_trunc hr

theorem blend_vecs (LANES : Std.I32) (x y : Fe4) :
    Fe4.blend LANES x y ⦃ r => vecs r = trunc (blendF LANES (vecs x) (vecs y)) ⦄ :=
  WP.spec_mono (blend_spec LANES x y) fun _ hr => vecs_eq_trunc hr

theorem shuffle_vecs (x : Fe4) (c : Std.Array Std.I32 8#usize) :
    Fe4.shuffle x c ⦃ r => vecs r = trunc (shuffleF (setr c.val[0]! c.val[1]! c.val[2]! c.val[3]! c.val[4]!
      c.val[5]! c.val[6]! c.val[7]!) (vecs x)) ⦄ := by
  have hl : c.val.length = 8 := c.property
  unfold Fe4.shuffle
  simp only [setr_eq]
  step*
  simp only [Std.bind_pure]
  apply WP.spec_mono (shuffle_loop_spec _ ⟨0#usize, 5#usize⟩ x (by simp) (by simp))
  intro r hr
  apply vecs_eq_trunc
  intro j hj
  rw [hr j hj]
  subst i_post i1_post i2_post i3_post i4_post i5_post i6_post i7_post
  simp [mapped, hj, shuffleF, vecs, getElem!_pos, hl]

/-- `2p`'s and `16p`'s limbs. -/
theorem P_TIMES_2_LO_eq : P_TIMES_2_LO = ok (pTimes 2 0) := by
  unfold P_TIMES_2_LO
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft]
  simp +decide only [v, ↓reduceIte, Std.bind_ok, Result.ok.injEq]

theorem P_TIMES_2_HI_eq : P_TIMES_2_HI = ok (pTimes 2 1) := by
  unfold P_TIMES_2_HI
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft]
  simp +decide only [v, ↓reduceIte, Std.bind_ok, Result.ok.injEq]

theorem P_TIMES_16_LO_eq : P_TIMES_16_LO = ok (pTimes 16 0) := by
  unfold P_TIMES_16_LO
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft]
  simp +decide only [v, ↓reduceIte, Std.bind_ok, Result.ok.injEq]

theorem P_TIMES_16_HI_eq : P_TIMES_16_HI = ok (pTimes 16 1) := by
  unfold P_TIMES_16_HI
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft]
  simp +decide only [v, ↓reduceIte, Std.bind_ok, Result.ok.injEq]

/-- Vectors 1 to 4 hold the same limbs of `cp`. -/
theorem pTimes_hi (c : Nat) {j : Nat} (h1 : 1 ≤ j) : pTimes c j = pTimes c 1 := by
  simp only [pTimes]
  congr 1
  funext ln
  congr 2
  simp only [pLimb, limbWidth]
  split_ifs <;> first | omega | (congr 2; omega)

theorem negate_lazy_vecs (x : Fe4) : Fe4.negate_lazy x ⦃ r => vecs r = trunc (negLazyF (vecs x)) ⦄ := by
  have hl : x.val.length = 5 := x.property
  unfold Fe4.negate_lazy
  simp only [P_TIMES_2_LO_eq, P_TIMES_2_HI_eq, sub_epi32_eq]
  step*
  apply vecs_eq_trunc
  intro j hj
  subst_vars
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
    simp [negLazyF, vecs, getElem!_pos, hl, pTimes_hi]

/-- `Fe4::shuffle` by a control whose vector is `ctl l`. -/
theorem shuffle_ctl (x : Fe4) (c : Std.Array Std.I32 8#usize) (l : List Nat)
    (h : setr c.val[0]! c.val[1]! c.val[2]! c.val[3]! c.val[4]! c.val[5]! c.val[6]! c.val[7]! = ctl l) :
    Fe4.shuffle x c ⦃ r => vecs r = trunc (shuffleF (ctl l) (vecs x)) ⦄ :=
  WP.spec_mono (shuffle_vecs x c) fun _ hr => by rw [hr, h]

theorem shuffle_BADC (x : Fe4) :
    Fe4.shuffle x low.x86_64.edwards25519_msm_avx2.BADC ⦃ r => vecs r = trunc (shuffleF (ctl Avx2Points.BADC) (vecs x)) ⦄ :=
  shuffle_ctl x _ _ (by unfold low.x86_64.edwards25519_msm_avx2.BADC; decide +kernel)

theorem shuffle_BACD (x : Fe4) :
    Fe4.shuffle x low.x86_64.edwards25519_msm_avx2.BACD ⦃ r => vecs r = trunc (shuffleF (ctl Avx2Points.BACD) (vecs x)) ⦄ :=
  shuffle_ctl x _ _ (by unfold low.x86_64.edwards25519_msm_avx2.BACD; decide +kernel)

theorem diff_sum_vecs (x : Fe4) : Fe4.diff_sum x ⦃ r => vecs r = diffSumF (vecs x) ⦄ := by
  unfold Fe4.diff_sum
  apply WP.spec_bind (shuffle_BADC x); intro t1 h1
  apply WP.spec_bind (negate_lazy_vecs x); intro f hf
  apply WP.spec_bind (blend_vecs 85#i32 x f); intro t2 h2
  apply WP.spec_mono (add_vecs t1 t2); intro r hr
  rw [hr, h1, h2, hf]
  rfl

theorem cached_neg_vecs (x : Cached) : Cached.neg x ⦃ r => vecs r = cnegF (vecs x) ⦄ := by
  unfold Cached.neg
  apply WP.spec_bind (shuffle_BACD x); intro s hs
  apply WP.spec_bind (negate_lazy_vecs s); intro f hf
  simp only [Std.bind_pure]
  apply WP.spec_mono (blend_vecs 160#i32 s f); intro r hr
  show vecs r = cnegF (vecs x)
  rw [hr, hf, hs]
  rfl

/-- An `Fe4`'s five vectors. -/
theorem fe4_val (x : Fe4) : ∃ a0 a1 a2 a3 a4, x.val = [a0, a1, a2, a3, a4] := by
  have h := x.property
  generalize x.val = l at h ⊢
  match l, h with
  | [a0, a1, a2, a3, a4], _ => exact ⟨a0, a1, a2, a3, a4, rfl⟩

theorem reduce_vecs (x : Fe4) : Fe4.reduce x ⦃ r => vecs r = trunc (reduceF (vecs x)) ⦄ := by
  unfold Fe4.reduce Fe4.reduce.closure.Insts.CoreOpsFunctionFnTuple__m256i__m256i.call
    Fe4.reduce.closure_1.Insts.CoreOpsFunctionFnPair__m256i__m256i__m256i.call
  simp only [setr_eq, srlv_epi32_eq, shuffle_epi32_eq, blend_epi32_eq, and_si256_eq, setzero_eq, add_epi32_eq,
    set1_epi64x_eq, mul_epu32_eq]
  step*
  have hi : i.val = 2 ^ 26 := by rw [i_post]; norm_num [I32.size, I32.numBits, Int.bmod, Int.shiftLeft_eq]
  have hi3 : i3.val = 2 ^ 25 := by rw [i3_post]; norm_num [I32.size, I32.numBits, Int.bmod, Int.shiftLeft_eq]
  have e26 : ∀ k : I32, k.val = i.val - 1 → k = 67108863#i32 := fun k hk =>
    IScalar.eq_of_val_eq (by rw [hk, hi]; decide)
  have e25 : ∀ k : I32, k.val = i3.val - 1 → k = 33554431#i32 := fun k hk =>
    IScalar.eq_of_val_eq (by rw [hk, hi3]; decide)
  have hm : setr 67108863#i32 67108863#i32 33554431#i32 33554431#i32 67108863#i32 67108863#i32 33554431#i32
      33554431#i32 = masks := by decide +kernel
  have hw : setr 26#i32 26#i32 25#i32 25#i32 26#i32 26#i32 25#i32 25#i32 = widths := by decide +kernel
  rw [e26 i1 i1_post, e26 i2 i2_post, e25 i4 i4_post, e25 i5 i5_post, e26 i6 i6_post, e26 i7 i7_post,
    e25 i8 i8_post, e25 i9 i9_post, hm, hw] at v_post v1_post v2_post v3_post v4_post
  rw [hw] at v5_post
  obtain ⟨a0, a1, a2, a3, a4, hx⟩ := fe4_val x
  simp [hx] at mi_post
  subst mi_post
  simp [v_post, hx] at mi5_post
  subst mi5_post
  simp [v1_post, v_post, hx] at mi9_post
  subst mi9_post
  simp [v2_post, v1_post, v_post, hx] at mi13_post
  subst mi13_post
  simp [v3_post, v2_post, v1_post, v_post, hx] at mi17_post
  subst mi17_post
  simp [v4_post, v3_post, v2_post, v1_post, v_post, hx] at mi22_post
  subst mi22_post
  apply vecs_eq_trunc
  intro j hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
    simp [v5_post, v4_post, v3_post, v2_post, v1_post, v_post, hx, vecs, reduceF]

theorem neg_vecs (x : Fe4) : Fe4.neg x ⦃ r => vecs r = negF (vecs x) ⦄ := by
  have hl : x.val.length = 5 := x.property
  unfold Fe4.neg
  simp only [P_TIMES_16_LO_eq, P_TIMES_16_HI_eq, sub_epi32_eq]
  step*
  apply WP.spec_mono (reduce_vecs _)
  intro r hr
  rw [hr, negF]
  congr 2
  apply vecs_eq_trunc
  intro j hj
  subst_vars
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
    simp [vecs, getElem!_pos, hl, pTimes_hi]

/-! ## `unpack`, `reduce64`, `sum`, `mul`, `mul_small`, and `square_and_negate_d` -/

/-- An array's vectors. -/
def vecsA {n : Usize} (z : Std.Array (BitVec 256) n) : Vecs := fun j => z.val[j]!

theorem vecsA_set {n : Usize} (z : Std.Array (BitVec 256) n) (i : Usize) (x : BitVec 256) (hi : i.val < n.val) :
    vecsA (z.set i x) = fun j => if j = i.val then x else vecsA z j := by
  have hl : z.val.length = n.val := z.property
  funext j
  simp only [vecsA, Std.Array.set_val_eq, getElem!_def, List.getElem?_set]
  by_cases h : j = i.val
  · subst h; simp [hl, hi]
  · simp [h, Ne.symm h]

theorem getElem_vecsA {n : Usize} (z : Std.Array (BitVec 256) n) (i : Nat) (hi : i < z.val.length) :
    z.val[i] = vecsA z i := by simp [vecsA, getElem!_def, List.getElem?_eq_getElem hi]

theorem getElem_vecsA' {n : Usize} (z : Std.Array (BitVec 256) n) (i : Nat) (h : i < z.val.length) :
    z.val[i]'h = vecsA z i := getElem_vecsA z i h

theorem carry_set (z : Std.Array (BitVec 256) 10#usize) (i i1 : Usize) (hi : i.val < 9) (h1 : i1.val = i.val + 1)
    (s : Std.I32) (m : Std.I64) (hs : s = if i.val % 2 = 0 then 26#i32 else 25#i32)
    (hm : m = if i.val % 2 = 0 then low26 else low25) :
    vecsA ((z.set i1 (add64 z.val[i1.val]! (srli64 s z.val[i.val]!))).set i
      ((z.set i1 (add64 z.val[i1.val]! (srli64 s z.val[i.val]!))).val[i.val]! &&& set1x64 m)) =
      carryV (vecsA z) i.val := by
  rw [vecsA_set _ _ _ (by simp; omega), vecsA_set _ _ _ (by simp; omega)]
  funext j
  simp only [carryV, ← h1]
  have e : (z.set i1 (add64 z.val[i1.val]! (srli64 s z.val[i.val]!))).val[i.val]! = vecsA z i.val := by
    show vecsA _ i.val = _
    rw [vecsA_set _ _ _ (by simp; omega)]
    beta_reduce
    split_ifs <;> first | omega | rfl
  rw [e]
  subst hs hm
  split_ifs <;> first | omega | rfl

@[step]
theorem carry_call_spec (m26 m25 : BitVec 256) (h26 : m26 = set1x64 low26) (h25 : m25 = set1x64 low25)
    (z : Std.Array (BitVec 256) 10#usize) (i : Usize) (hi : i.val < 9) :
    Fe4.reduce64.closure.Insts.CoreOpsFunctionFnPairMut2Array__m256i10UsizeTuple.call
      (m26, m25) (z, i) ⦃ r => vecsA r = carryV (vecsA z) i.val ⦄ := by
  have hl : z.val.length = 10 := z.property
  unfold Fe4.reduce64.closure.Insts.CoreOpsFunctionFnPairMut2Array__m256i10UsizeTuple.call
  simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, bind_ok, srli_epi64_eq, add_epi64_eq,
    and_si256_eq]
  step*
  · subst_vars
    have hp : i.val % 2 = 0 := by simpa using ‹(i.val % (2#usize).val == 0) = true›
    rw [← getElem!_pos (z.set i1 _).val i.val (by simp; omega), ← getElem!_pos z.val i1.val (by omega),
      ← getElem!_pos z.val i.val (by omega)]
    exact carry_set z i i1 hi i1_post _ _ (by simp [hp]) (by simp [hp])
  · subst_vars
    have hp : i.val % 2 = 1 := by
      have := ‹¬(i.val % (2#usize).val == 0) = true›
      simp at this; omega
    rw [← getElem!_pos (z.set i1 _).val i.val (by simp; omega), ← getElem!_pos z.val i1.val (by omega),
      ← getElem!_pos z.val i.val (by omega)]
    exact carry_set z i i1 hi i1_post _ _ (by simp [hp]) (by simp [hp])

@[step]
theorem repack_call_spec (x y : BitVec 256) :
    Fe4.reduce64.closure_1.Insts.CoreOpsFunctionFnPair__m256i__m256i__m256i.call () (x, y) ⦃ r => r = repack x y ⦄ := by
  unfold Fe4.reduce64.closure_1.Insts.CoreOpsFunctionFnPair__m256i__m256i__m256i.call
  simp only [shuffle_epi32_eq, blend_epi32_eq, bind_ok]
  exact (WP.spec_ok _).2 rfl

theorem fold_step (z10 z11 z12 z13 : Std.Array (BitVec 256) 10#usize) (mi mi4 mi6 : BitVec 256)
    (h : mi = vecsA z10 9) (h11 : z11 = z10.set 9#usize (mi &&& set1x64 low25)) (h4 : mi4 = vecsA z11 0)
    (h12 : z12 = z11.set 0#usize (add64 mi4 (mulu (srli64 25#i32 mi &&& set1x64 low26) (set1x64 19#i64))))
    (h6 : mi6 = vecsA z12 1)
    (h13 : z13 = z12.set 1#usize (add64 mi6 (mulu (srli64 26#i32 (srli64 25#i32 mi)) (set1x64 19#i64)))) :
    vecsA z13 = foldV (vecsA z10) := by
  have e11 : vecsA z11 = fun j => if j = 9 then mi &&& set1x64 low25 else vecsA z10 j := by
    rw [h11, vecsA_set _ _ _ (by simp)]; rfl
  have e12 : vecsA z12 = fun j => if j = 0 then add64 mi4 (mulu (srli64 25#i32 mi &&& set1x64 low26) (set1x64 19#i64))
      else vecsA z11 j := by
    rw [h12, vecsA_set _ _ _ (by simp)]; rfl
  have e13 : vecsA z13 = fun j => if j = 1 then add64 mi6 (mulu (srli64 26#i32 (srli64 25#i32 mi)) (set1x64 19#i64))
      else vecsA z12 j := by
    rw [h13, vecsA_set _ _ _ (by simp)]; rfl
  rw [e13, h6, e12, h4, e11, h]
  funext j
  simp only [foldV]
  split_ifs <;> first | omega | contradiction | rfl

theorem reduce64_vecs (z : Std.Array (BitVec 256) 10#usize) :
    Fe4.reduce64 z ⦃ r => vecs r = trunc (reduce64F (vecsA z)) ⦄ := by
  unfold Fe4.reduce64
  simp only [set1_epi64x_eq, srli_epi64_eq, and_si256_eq, mul_epu32_eq, add_epi64_eq]
  step
  step
  step
  step
  have h25 : set1x64 i1 = set1x64 low25 := by
    congr 1; apply IScalar.eq_of_val_eq; rw [i1_post, i_post]; norm_num [I64.size, I64.numBits, Int.bmod, Int.shiftLeft_eq, low25]
  have h26 : set1x64 i3 = set1x64 low26 := by
    congr 1; apply IScalar.eq_of_val_eq; rw [i3_post, i2_post]; norm_num [I64.size, I64.numBits, Int.bmod, Int.shiftLeft_eq, low26]
  step*
  rw [h25, h26] at *
  rw [fold_step z10 z11 z12 z13 mi mi4 mi6 (by rw [mi_post, getElem_vecsA']) z11_post
    (by rw [mi4_post, getElem_vecsA']) z12_post (by rw [mi6_post, getElem_vecsA']) z13_post] at z14_post
  have hu : vecsA z14 = carryV (foldV (carryV (carryV (carryV (carryV (carryV (carryV (carryV (carryV (carryV
      (carryV (vecsA z) 0) 4) 1) 5) 2) 6) 3) 7) 4) 8)) 0 := by
    rw [z14_post, z10_post, z9_post, z8_post, z7_post, z6_post, z5_post, z4_post, z3_post, z2_post, z1_post]
  apply vecs_eq_trunc
  intro j hj
  simp only [reduce64F, ← hu]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
    simp [mi22_post, mi21_post, mi20_post, mi19_post, mi18_post, mi17_post, mi16_post, mi15_post, mi14_post,
      mi13_post, mi12_post, mi11_post, mi10_post, mi9_post, mi8_post, getElem_vecsA']

/-- `unpack`'s output after vectors below `k` of `x`. -/
def unpackedTo (x : Vecs) (k j : Nat) : BitVec 256 := if j < 2 * k then unpackF x j else 0

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem unpack_loop_spec (x : Fe4) (it : core.ops.range.Range Usize) (out : Std.Array (BitVec 256) 10#usize)
    (hle : it.start.val ≤ 5) (hend : it.end.val = 5) (hout : ∀ j < 10, out.val[j]! = unpackedTo (vecs x) it.start.val j) :
    Fe4.unpack_loop it x 0 out ⦃ r => ∀ j < 10, r.val[j]! = unpackF (vecs x) j ⦄ := by
  unfold Fe4.unpack_loop
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun y => y.1.start.val ≤ 5 ∧ y.1.end.val = 5 ∧ y.2.1 = x ∧
      ∀ j < 10, y.2.2.val[j]! = unpackedTo (vecs x) y.1.start.val j)
  · rintro ⟨it1, x1, cur⟩ ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4 ⊢
    subst h3
    unfold Fe4.unpack_loop.body
    by_cases hlt : it1.start.val < it1.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      simp only [unpacklo_eq, unpackhi_eq]
      step*
      have hk : it1.start.val < 5 := by omega
      refine ⟨by omega, by rw [hen]; exact h2, ?_, by rw [hen]; omega⟩
      have hl : out1.val.length = 10 := out1.property
      intro j hj
      have h4j := h4 j hj
      change vecsA cur j = _ at h4j
      change vecsA a j = _
      have hm : mi = vecs x1 it1.start.val := by rw [mi_post]; exact getElem_vecsA' x1 _ _
      rw [a_post, vecsA_set _ _ _ (by simp; omega), out1_post, vecsA_set _ _ _ (by simp; omega), i2_post, i1_post,
        hm, hst]
      beta_reduce
      rw [unpackedTo] at h4j ⊢
      split_ifs at h4j ⊢ <;> first | omega | exact h4j | (rw [unpackF]; split_ifs <;> first | omega | (congr 2; omega))
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      simp only [WP.spec_ok]
      intro j hj
      rw [h4 j hj, show it1.start.val = 5 by omega]
      simp [unpackedTo, hj]
  · exact ⟨hle, hend, rfl, hout⟩

theorem unpack_spec (x : Fe4) : Fe4.unpack x ⦃ r => ∀ j < 10, r.val[j]! = unpackF (vecs x) j ⦄ := by
  unfold Fe4.unpack
  simp only [setzero_eq, bind_ok]
  apply unpack_loop_spec x _ _ (by simp) (by simp)
  intro j hj
  simp only [Std.Array.repeat_val, unpackedTo]
  interval_cases j <;> rfl

theorem sumL_append (l : List (BitVec 256)) (b : BitVec 256) (h : l ≠ []) : sumL (l ++ [b]) = add64 (sumL l) b := by
  match l, h with
  | a :: rest, _ => simp [sumL, List.foldl_append]

theorem sumL_take_succ (l : List (BitVec 256)) {i : Nat} (h1 : 1 ≤ i) (hi : i < l.length) :
    sumL (l.take (i + 1)) = add64 (sumL (l.take i)) l[i] := by
  rw [List.take_succ_eq_append_getElem hi, sumL_append _ _ (by intro h; have := congrArg List.length h; rw [List.length_take, List.length_nil] at this; omega)]

theorem sum_spec {N : Usize} (terms : Std.Array (BitVec 256) N) (hN : 0 < N.val) :
    sum terms ⦃ r => r = sumL terms.val ⦄ := by
  have hl : terms.val.length = N.val := terms.property
  unfold sum sum_loop
  step*
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun y => 1 ≤ y.1.start.val ∧ y.1.start.val ≤ N.val ∧ y.1.end = N ∧ y.2 = sumL (terms.val.take y.1.start.val))
  · rintro ⟨it1, acc⟩ ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4 ⊢
    unfold sum_loop.body
    by_cases hlt : it1.start.val < it1.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      simp only [add_epi64_eq]
      step*
      subst h3
      refine ⟨by omega, by omega, hen, ?_, by rw [hen]; omega⟩
      rw [hst, sumL_take_succ _ h1 (by omega), h4, mi_post]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho' h3
      simp only [WP.spec_ok]
      rw [h4, show it1.start.val = terms.val.length by omega, List.take_length]
  · refine ⟨by simp, by simp; omega, rfl, ?_⟩
    simp only
    rw [acc_post, show (1#usize : Usize).val = 0 + 1 from rfl, List.take_succ_eq_append_getElem (by omega)]
    rfl

/-- Two vectors' first ten vectors agree. -/
def Agree10 (z z' : Vecs) : Prop := ∀ j < 10, z j = z' j

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem Agree10.carryV {z z' : Vecs} (h : Agree10 z z') {i : Nat} (hi : i < 9) :
    Agree10 (carryV z i) (carryV z' i) := by
  intro j hj
  simp only [Avx2Field.carryV]
  split_ifs <;> first | omega | (rw [h _ (by omega), h _ (by omega)]) | (rw [h _ (by omega)]) | exact h j hj

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem Agree10.foldV {z z' : Vecs} (h : Agree10 z z') : Agree10 (foldV z) (foldV z') := by
  intro j hj
  simp only [Avx2Field.foldV]
  split_ifs <;> first | (rw [h _ (by omega), h _ (by omega)]) | (rw [h _ (by omega)]) | exact h j hj

theorem trunc_reduce64F_congr {z z' : Vecs} (h : Agree10 z z') : trunc (reduce64F z) = trunc (reduce64F z') := by
  have hu := ((((((((((h.carryV (i := 0) (by omega)).carryV (i := 4) (by omega)).carryV (i := 1) (by omega)).carryV
    (i := 5) (by omega)).carryV (i := 2) (by omega)).carryV (i := 6) (by omega)).carryV (i := 3) (by omega)).carryV
    (i := 7) (by omega)).carryV (i := 4) (by omega)).carryV (i := 8) (by omega)).foldV.carryV (i := 0) (by omega)
  funext j
  simp only [trunc, reduce64F]
  split_ifs with hj
  · rw [hu (2 * j) (by omega), hu (2 * j + 1) (by omega)]
  · rfl

theorem vecsA_make {n : Usize} (l : List (BitVec 256)) (hl : l.length = n.val) (j : Nat) :
    vecsA (Std.Array.make n l hl) j = l[j]! := by
  show (Std.Array.make n l hl).val[j]! = _
  rw [Std.Array.make_val]

@[step]
theorem mul_closure_spec (x y : BitVec 256) :
    Fe4.mul.closure.Insts.CoreOpsFunctionFnPair__m256i__m256i__m256i.call () (x, y) ⦃ r => r = mulu x y ⦄ := by
  unfold Fe4.mul.closure.Insts.CoreOpsFunctionFnPair__m256i__m256i__m256i.call
  simp only [mul_epu32_eq]
  exact (WP.spec_ok _).2 rfl

attribute [local step] unpack_spec sum_spec reduce64_vecs

theorem unpack_get (x : Fe4) (a : Std.Array (BitVec 256) 10#usize) (ha : ∀ j < 10, a.val[j]! = unpackF (vecs x) j)
    (j : Nat) (h : j < a.val.length) : a.val[j] = unpackF (vecs x) j := by
  rw [← ha j (by have : a.val.length = 10 := a.property; omega), getElem!_pos]

theorem set1_epi64x_spec (a : Std.I64) : core.core_arch.x86.avx._mm256_set1_epi64x a ⦃ r => r = set1x64 a ⦄ :=
  (WP.spec_ok _).2 rfl
theorem add_epi32_spec (a b : BitVec 256) : core.core_arch.x86.avx2._mm256_add_epi32 a b ⦃ r => r = add32 a b ⦄ :=
  (WP.spec_ok _).2 rfl

attribute [local step] set1_epi64x_spec add_epi32_spec

theorem index_unpack (a : Std.Array (BitVec 256) 10#usize) (f : Vecs) (ha : ∀ j < 10, a.val[j]! = f j)
    (k : Usize) (hk : k.val < 10) : a.index_usize k = ok (f k.val) := by
  have hl : a.val.length = 10 := a.property
  rw [← ha k.val hk]
  unfold Std.Array.index_usize
  rw [show a[k]? = a.val[k.val]? from rfl, List.getElem?_eq_getElem (by omega)]
  simp [getElem!_def, List.getElem?_eq_getElem (show k.val < a.val.length by omega)]

theorem mul_closure_eq (x y : BitVec 256) :
    Fe4.mul.closure.Insts.CoreOpsFunctionFnPair__m256i__m256i__m256i.call () (x, y) = ok (mulu x y) := rfl

set_option maxRecDepth 100000 in
theorem mul_vecs (x y : Fe4) : Fe4.mul x y ⦃ r => vecs r = trunc (mulF (vecs x) (vecs y)) ⦄ := by
  unfold Fe4.mul
  simp only [mul_closure_eq, set1_epi64x_eq, add_epi32_eq, bind_ok]
  apply WP.spec_bind (unpack_spec x); intro a ha
  simp (disch := simp) only [index_unpack a _ ha, bind_ok]
  apply WP.spec_bind (unpack_spec y); intro a1 ha1
  simp (disch := simp) only [index_unpack a1 _ ha1, bind_ok]
  rw [mulF]
  generalize unpackF (vecs x) = xs
  generalize unpackF (vecs y) = ys
  step*
  rw [‹vecs _ = _›]
  apply trunc_reduce64F_congr
  intro j hj
  rw [vecsA_make]
  interval_cases j <;> subst_vars <;> simp [mulTerms]

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem mul_small_loop_spec (c : BitVec 256) (z0 : Std.Array (BitVec 256) 10#usize) (it : core.ops.range.Range Usize)
    (z : Std.Array (BitVec 256) 10#usize) (hle : it.start.val ≤ 10) (hend : it.end.val = 10)
    (hz : ∀ j < 10, vecsA z j = if j < it.start.val then mulu (vecsA z0 j) c else vecsA z0 j) :
    Fe4.mul_small_loop it c z ⦃ r => ∀ j < 10, vecsA r j = mulu (vecsA z0 j) c ⦄ := by
  unfold Fe4.mul_small_loop
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun y => y.1.start.val ≤ 10 ∧ y.1.end.val = 10 ∧
      ∀ j < 10, vecsA y.2 j = if j < y.1.start.val then mulu (vecsA z0 j) c else vecsA z0 j)
  · rintro ⟨it1, cur⟩ ⟨h1, h2, h4⟩
    simp only at h1 h2 h4 ⊢
    unfold Fe4.mul_small_loop.body
    by_cases hlt : it1.start.val < it1.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      simp only [mul_epu32_eq]
      step*
      refine ⟨by omega, by rw [hen]; exact h2, ?_, by rw [hen]; omega⟩
      intro j hj
      have h4j := h4 j hj
      have hm : mi = vecsA cur it1.start.val := by rw [mi_post]; exact getElem_vecsA' cur _ _
      rw [a_post, vecsA_set _ _ _ (by simp; omega), hm, hst]
      beta_reduce
      split_ifs at h4j ⊢ <;> first | omega | exact h4j | (subst_vars; rw [h4 _ (by omega)]; simp only [show ¬ it1.start.val < it1.start.val by omega, ↓reduceIte])
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      simp only [WP.spec_ok]
      intro j hj
      rw [h4 j hj]; simp only [show j < it1.start.val by omega, ↓reduceIte]
  · exact ⟨hle, hend, hz⟩

theorem mul_small_vecs (x : Fe4) (a b c d : Std.I32) :
    Fe4.mul_small x a b c d ⦃ r => vecs r = trunc (mulSmallF (vecs x) a b c d) ⦄ := by
  unfold Fe4.mul_small
  simp only [setr_eq, bind_ok]
  apply WP.spec_bind (unpack_spec x); intro z hz
  apply WP.spec_bind (mul_small_loop_spec _ z ⟨0#usize, 10#usize⟩ z (by simp) (by simp) (fun j _ => by simp))
  intro z1 hz1
  apply WP.spec_mono (reduce64_vecs z1); intro r hr
  rw [hr, mulSmallF]
  apply trunc_reduce64F_congr
  intro j hj
  rw [hz1 j hj]
  show mulu (z.val[j]!) _ = _
  rw [hz j hj]

theorem sq_closure_eq (x y : BitVec 256) :
    Fe4.square_and_negate_d.closure.Insts.CoreOpsFunctionFnPair__m256i__m256i__m256i.call () (x, y) = ok (mulu x y) :=
  rfl
theorem dbl_closure_eq (x : BitVec 256) :
    Fe4.square_and_negate_d.closure_1.Insts.CoreOpsFunctionFnTuple__m256i__m256i.call () x = ok (slli64 1#i32 x) := rfl
theorem negd_closure_eq (x p : BitVec 256) :
    Fe4.square_and_negate_d.closure_2.Insts.CoreOpsFunctionFnPair__m256i__m256i__m256i.call () (x, p) =
      ok (blend32 192#i32 x (sub64 p x)) := by
  unfold Fe4.square_and_negate_d.closure_2.Insts.CoreOpsFunctionFnPair__m256i__m256i__m256i.call
  show Std.bind (core.core_arch.x86.avx2._mm256_sub_epi64 p x)
    (fun mi => core.core_arch.x86.avx2._mm256_blend_epi32 192#i32 x mi) = _
  rw [sub_epi64_eq, bind_ok, blend_epi32_eq]

set_option maxRecDepth 100000 in
theorem square_vecs (x : Fe4) : Fe4.square_and_negate_d x ⦃ r => vecs r = trunc (squareF (vecs x)) ⦄ := by
  unfold Fe4.square_and_negate_d
  simp only [sq_closure_eq, dbl_closure_eq, negd_closure_eq, set1_epi64x_eq, slli_epi32_eq, bind_ok]
  apply WP.spec_bind (unpack_spec x); intro a ha
  simp (disch := simp) only [index_unpack a _ ha, bind_ok]
  rw [squareF]
  generalize unpackF (vecs x) = xs
  step*
  have e0 : i = p37 0 := by
    apply IScalar.eq_of_val_eq; rw [i_post]; norm_num [I64.size, I64.numBits, Int.bmod, Int.shiftLeft_eq, p37]
  have e1 : i1 = p37 2 := by
    apply IScalar.eq_of_val_eq; rw [i1_post]; norm_num [I64.size, I64.numBits, Int.bmod, Int.shiftLeft_eq, p37]
  have e2 : i2 = p37 1 := by
    apply IScalar.eq_of_val_eq; rw [i2_post]; norm_num [I64.size, I64.numBits, Int.bmod, Int.shiftLeft_eq, p37]
  rw [r_post]
  apply trunc_reduce64F_congr
  intro j hj
  rw [vecsA_make]
  interval_cases j <;> subst_vars <;> simp [sqSums, p37]

theorem shuffle_ABAB (x : Fe4) :
    Fe4.shuffle x low.x86_64.edwards25519_msm_avx2.ABAB ⦃ r => vecs r = trunc (shuffleF (ctl Avx2Points.ABAB) (vecs x)) ⦄ :=
  shuffle_ctl x _ _ (by unfold low.x86_64.edwards25519_msm_avx2.ABAB; decide +kernel)
theorem shuffle_AAAA (x : Fe4) :
    Fe4.shuffle x low.x86_64.edwards25519_msm_avx2.AAAA ⦃ r => vecs r = trunc (shuffleF (ctl Avx2Points.AAAA) (vecs x)) ⦄ :=
  shuffle_ctl x _ _ (by unfold low.x86_64.edwards25519_msm_avx2.AAAA; decide +kernel)
theorem shuffle_BBBB (x : Fe4) :
    Fe4.shuffle x low.x86_64.edwards25519_msm_avx2.BBBB ⦃ r => vecs r = trunc (shuffleF (ctl Avx2Points.BBBB) (vecs x)) ⦄ :=
  shuffle_ctl x _ _ (by unfold low.x86_64.edwards25519_msm_avx2.BBBB; decide +kernel)
theorem shuffle_CACA (x : Fe4) :
    Fe4.shuffle x low.x86_64.edwards25519_msm_avx2.CACA ⦃ r => vecs r = trunc (shuffleF (ctl Avx2Points.CACA) (vecs x)) ⦄ :=
  shuffle_ctl x _ _ (by unfold low.x86_64.edwards25519_msm_avx2.CACA; decide +kernel)
theorem shuffle_DBBD (x : Fe4) :
    Fe4.shuffle x low.x86_64.edwards25519_msm_avx2.DBBD ⦃ r => vecs r = trunc (shuffleF (ctl Avx2Points.DBBD) (vecs x)) ⦄ :=
  shuffle_ctl x _ _ (by unfold low.x86_64.edwards25519_msm_avx2.DBBD; decide +kernel)
theorem shuffle_ADDA (x : Fe4) :
    Fe4.shuffle x low.x86_64.edwards25519_msm_avx2.ADDA ⦃ r => vecs r = trunc (shuffleF (ctl Avx2Points.ADDA) (vecs x)) ⦄ :=
  shuffle_ctl x _ _ (by unfold low.x86_64.edwards25519_msm_avx2.ADDA; decide +kernel)
theorem shuffle_CBCB (x : Fe4) :
    Fe4.shuffle x low.x86_64.edwards25519_msm_avx2.CBCB ⦃ r => vecs r = trunc (shuffleF (ctl Avx2Points.CBCB) (vecs x)) ⦄ :=
  shuffle_ctl x _ _ (by unfold low.x86_64.edwards25519_msm_avx2.CBCB; decide +kernel)
theorem shuffle_ABDC (x : Fe4) :
    Fe4.shuffle x low.x86_64.edwards25519_msm_avx2.ABDC ⦃ r => vecs r = trunc (shuffleF (ctl Avx2Points.ABDC) (vecs x)) ⦄ :=
  shuffle_ctl x _ _ (by unfold low.x86_64.edwards25519_msm_avx2.ABDC; decide +kernel)

theorem ZERO_vecs : low.x86_64.edwards25519_msm_avx2.ZERO ⦃ a => vecs a = zeroF ⦄ := by
  unfold low.x86_64.edwards25519_msm_avx2.ZERO
  simp only [v, bind_ok, WP.spec_ok]
  funext j
  simp only [vecs, zeroF, Std.Array.repeat_val]
  have h0 : (rind.simd.ofLanes32x8 fun i => ((List.replicate (8#usize : Usize).val 0#u32)[i]!).bv) = 0 := by
    decide +kernel
  rw [h0]
  rcases Nat.lt_or_ge j 5 with hj | hj
  · simp only [UScalar.ofNatCore_val_eq] at *
    interval_cases j <;> rfl
  · simp [show ¬ j < 5 by omega]; rfl

theorem double_vecs (x : Extended) : Extended.double x ⦃ r => vecs r = doubleF (vecs x) ⦄ := by
  unfold Extended.double
  apply WP.spec_bind (shuffle_ABAB x); intro t0 h0
  apply WP.spec_bind (shuffle_BADC t0); intro t1 h1
  apply WP.spec_bind (add_vecs t0 t1); intro f hf
  apply WP.spec_bind (blend_vecs 160#i32 x f); intro t01 h01
  apply WP.spec_bind (square_vecs t01); intro t11 h11
  apply WP.spec_bind ZERO_vecs; intro a ha
  apply WP.spec_bind (shuffle_AAAA t11); intro s1 hs1
  apply WP.spec_bind (shuffle_BBBB t11); intro s2 hs2
  apply WP.spec_bind (add_vecs t11 t11); intro f1 hf1
  apply WP.spec_bind (blend_vecs 80#i32 a f1); intro t02 h02
  apply WP.spec_bind (blend_vecs 160#i32 t02 t11); intro t03 h03
  apply WP.spec_bind (add_vecs t03 s1); intro t04 h04
  apply WP.spec_bind (blend_vecs 165#i32 a s2); intro f2 hf2
  apply WP.spec_bind (add_vecs t04 f2); intro t05 h05
  apply WP.spec_bind (negate_lazy_vecs s2); intro f3 hf3
  apply WP.spec_bind (blend_vecs 90#i32 a f3); intro f4 hf4
  apply WP.spec_bind (add_vecs t05 f4); intro t06 h06
  apply WP.spec_bind (shuffle_DBBD t06); intro t12 h12
  apply WP.spec_bind (shuffle_CACA t06); intro t07 h07
  apply WP.spec_bind (mul_vecs t07 t12); intro f5 hf5
  simp only [WP.spec_ok]
  rw [hf5, h07, h12, h06, hf4, hf3, h05, hf2, h04, h03, h02, hf1, hs2, hs1, ha, h11, h01, hf, h1, h0]
  rfl

theorem add_point_vecs (x : Extended) (c : Cached) : Extended.add x c ⦃ r => vecs r = addPF (vecs x) (vecs c) ⦄ := by
  unfold Extended.add
  apply WP.spec_bind (diff_sum_vecs x); intro f hf
  apply WP.spec_bind (blend_vecs 15#i32 x f); intro t ht
  apply WP.spec_bind (mul_vecs t c); intro t1 ht1
  apply WP.spec_bind (shuffle_ABDC t1); intro t2 ht2
  apply WP.spec_bind (diff_sum_vecs t2); intro t3 ht3
  apply WP.spec_bind (shuffle_ADDA t3); intro u0 hu0
  apply WP.spec_bind (shuffle_CBCB t3); intro u1 hu1
  apply WP.spec_bind (mul_vecs u0 u1); intro f1 hf1
  simp only [WP.spec_ok]
  rw [hf1, hu0, hu1, ht3, ht2, ht1, ht, hf]
  rfl

theorem from_vecs (x : Extended) : Cached.from x ⦃ r => vecs r = fromF (vecs x) ⦄ := by
  unfold Cached.from
  apply WP.spec_bind (diff_sum_vecs x); intro f hf
  apply WP.spec_bind (blend_vecs 15#i32 x f); intro t ht
  step
  step
  have e1 : i = 243332#i32 := IScalar.eq_of_val_eq (by rw [i_post]; decide)
  have e2 : i1 = 243330#i32 := IScalar.eq_of_val_eq (by rw [i1_post]; decide)
  subst e1 e2
  apply WP.spec_bind (mul_small_vecs t _ _ _ _); intro x1 hx1
  apply WP.spec_bind (neg_vecs x1); intro f1 hf1
  apply WP.spec_bind (blend_vecs 160#i32 x1 f1); intro x2 hx2
  simp only [WP.spec_ok]
  rw [hx2, hf1, hx1, ht, hf]
  rfl

/-! ## The point operations -/

/-- `Extended::double` doubles its point and keeps every limb within `R`. -/
theorem double_spec (x : Extended) (hx : Bnd (vecs x) (fun _ i => R i)) :
    Extended.double x ⦃ r => Bnd (vecs r) (fun _ i => R i) ∧
      ∀ {P : Point dF}, IsExtended P (valOf (vecs x) 0) (valOf (vecs x) 1) (valOf (vecs x) 2) (valOf (vecs x) 3) →
        IsExtended (P + P) (valOf (vecs r) 0) (valOf (vecs r) 1) (valOf (vecs r) 2) (valOf (vecs r) 3) ⦄ :=
  WP.spec_mono (double_vecs x) fun _ hr => by rw [hr]; exact doubleF_spec hx

/-- `Extended::add` adds a cached point and keeps every limb within `R`. -/
theorem add_point_spec (x : Extended) (c : Cached) (hx : Bnd (vecs x) (fun _ i => R i))
    (hc : Bnd (vecs c) (fun _ i => 2 * pLimb i)) :
    Extended.add x c ⦃ r => Bnd (vecs r) (fun _ i => R i) ∧
      ∀ {P Q : Point dF}, IsExtended P (valOf (vecs x) 0) (valOf (vecs x) 1) (valOf (vecs x) 2) (valOf (vecs x) 3) →
        IsCached Q (valOf (vecs c) 0) (valOf (vecs c) 1) (valOf (vecs c) 2) (valOf (vecs c) 3) →
        IsExtended (P + Q) (valOf (vecs r) 0) (valOf (vecs r) 1) (valOf (vecs r) 2) (valOf (vecs r) 3) ⦄ :=
  WP.spec_mono (add_point_vecs x c) fun _ hr => by rw [hr]; exact addPF_spec hx hc

/-- `Cached::from` caches its point, every limb within `2p`'s. -/
theorem from_spec (x : Extended) (hx : Bnd (vecs x) (fun _ i => R i)) :
    Cached.from x ⦃ r => Bnd (vecs r) (fun _ i => 2 * pLimb i) ∧
      ∀ {P : Point dF}, IsExtended P (valOf (vecs x) 0) (valOf (vecs x) 1) (valOf (vecs x) 2) (valOf (vecs x) 3) →
        IsCached P (valOf (vecs r) 0) (valOf (vecs r) 1) (valOf (vecs r) 2) (valOf (vecs r) 3) ⦄ :=
  WP.spec_mono (from_vecs x) fun _ hr => by rw [hr]; exact fromF_spec hx

/-- `Cached::neg` negates its point, every limb within `2p`'s. -/
theorem cached_neg_spec (x : Cached) (hx : Bnd (vecs x) (fun _ i => 2 * pLimb i)) :
    Cached.neg x ⦃ r => Bnd (vecs r) (fun _ i => 2 * pLimb i) ∧
      ∀ {P : Point dF}, IsCached P (valOf (vecs x) 0) (valOf (vecs x) 1) (valOf (vecs x) 2) (valOf (vecs x) 3) →
        IsCached (-P) (valOf (vecs r) 0) (valOf (vecs r) 1) (valOf (vecs r) 2) (valOf (vecs r) 3) ⦄ :=
  WP.spec_mono (cached_neg_vecs x) fun _ hr => by rw [hr]; exact cnegF_spec hx

end Avx2Lanes
