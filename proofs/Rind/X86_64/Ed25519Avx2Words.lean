module
public import Rind.X86_64.Ed25519Avx2Loop
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd rind.spec rind.spec.Avx2 rind.edwards

/-!
# The AVX2 multiplication's word conversions

`low::x86_64::edwards25519_msm_avx2`'s `Fe4::new` packs four points'
coordinates, given as four 64-bit words each, into ten 25/26-bit limbs per
lane: `new_spec` proves each limb holds its bits of the words, discharging
`NewSpec`. `reduce_to_words` turns five 51-bit-radix limbs below `2^59`
into the four words of their value mod `p` (`reduce_to_words_spec`), and
`Fe4::split` reads each lane's ten limbs into such five-limb values and
reduces them, so `split_spec` proves each output holds its lane's value
mod `p`, discharging `SplitSpec`.
-/

namespace rind.x86_64.Avx2Lanes
open low.x86_64.edwards25519_msm_avx2 Avx2Vec Avx2Field Avx2Points Avx2Table

/-- An array's values. -/
def nv {n : Usize} (a : Std.Array U64 n) : Nat → Nat := fun j => (a.val[j]!).val

theorem nv_set {n : Usize} (a : Std.Array U64 n) (i : Usize) (x : U64) (hi : i.val < n.val) (j : Nat) :
    nv (a.set i x) j = if j = i.val then x.val else nv a j := by
  have hl : a.val.length = n.val := a.property
  simp only [nv, Std.Array.set_val_eq, getElem!_def, List.getElem?_set]
  by_cases h : j = i.val
  · subst h; simp [hl, hi]
  · simp [h, Ne.symm h]

theorem getElem_nv {n : Usize} (a : Std.Array U64 n) (i : Nat) (h : i < a.val.length) :
    (a.val[i]'h).val = nv a i := by simp [nv, getElem!_def, List.getElem?_eq_getElem h]

theorem size64 : UScalar.size UScalarTy.U64 = 2 ^ 64 := by
  simp [U64.size_def, U64.numBits]

theorem ite_t {p : Prop} [Decidable p] (h : p) {α : Type} (a b : α) : (if p then a else b) = a := by simp [h]
theorem ite_f {p : Prop} [Decidable p] (h : ¬p) {α : Type} (a b : α) : (if p then a else b) = b := by simp [h]

theorem loop0_spec (c l : Std.Array U64 5#usize) (it : core.ops.range.Range Usize)
    (h1 : 1 ≤ it.start.val) (hle : it.start.val ≤ 5) (hend : it.end.val = 5) :
    reduce_to_words_loop0 it c l ⦃ r => ∀ j < 5, nv r j =
      if it.start.val ≤ j then (nv l j + nv c (j - 1)) % 2 ^ 64 else nv l j ⦄ := by
  unfold reduce_to_words_loop0
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun y => it.start.val ≤ y.1.start.val ∧ y.1.start.val ≤ 5 ∧ y.1.end.val = 5 ∧
      ∀ j < 5, nv y.2 j = if it.start.val ≤ j ∧ j < y.1.start.val then (nv l j + nv c (j - 1)) % 2 ^ 64 else nv l j)
  · rintro ⟨it1, cur⟩ ⟨h0, h1', h2, h4⟩
    simp only at h0 h1' h2 h4 ⊢
    unfold reduce_to_words_loop0.body
    by_cases hlt : it1.start.val < it1.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      step*
      refine ⟨by omega, by omega, by rw [hen]; omega, ?_, by rw [hen]; omega⟩
      intro j hj
      rw [a_post, nv_set _ _ _ (by simp; omega), i4_post, core.num.U64.wrapping_add_val_eq, i1_post, i3_post,
        getElem_nv, getElem_nv]
      simp only [i2_post]
      rw [h4 _ (by omega), h4 j hj, size64, hst]
      split_ifs <;> first | omega | (subst_vars; rfl)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      simp only [WP.spec_ok]
      intro j hj
      rw [h4 j hj]
      split_ifs <;> first | rfl | omega
  · refine ⟨le_refl _, hle, hend, fun j hj => ?_⟩
    simp only
    split_ifs <;> first | rfl | omega

/-- `reduce_to_words`' second loop: the carry `q` through limbs `s` to 4. -/
def qf (f : Nat → Nat) (s q : Nat) : Nat :=
  if s < 5 then qf f (s + 1) ((f s + q) % 2 ^ 64 / 2 ^ 51) else q
termination_by 5 - s

theorem loop1_spec (l : Std.Array U64 5#usize) (it : core.ops.range.Range Usize) (q : U64)
    (hle : it.start.val ≤ 5) (hend : it.end.val = 5) :
    reduce_to_words_loop1 it l q ⦃ r => r.val = qf (nv l) it.start.val q.val ⦄ := by
  unfold reduce_to_words_loop1
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun y => y.1.start.val ≤ 5 ∧ y.1.end.val = 5 ∧ qf (nv l) y.1.start.val y.2.val = qf (nv l) it.start.val q.val)
  · rintro ⟨it1, cur⟩ ⟨h1', h2, h4⟩
    simp only at h1' h2 h4 ⊢
    unfold reduce_to_words_loop1.body
    by_cases hlt : it1.start.val < it1.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      step*
      refine ⟨by omega, by rw [hen]; omega, ?_, by rw [hen]; omega⟩
      rw [← h4, qf.eq_def (s := it1.start.val), ite_t (show it1.start.val < 5 by omega), hst, q1_post, i2_post,
        core.num.U64.wrapping_add_val_eq, size64, i1_post, getElem_nv, Nat.shiftRight_eq_div_pow]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      simp only [WP.spec_ok]
      rw [← h4, qf.eq_def, ite_f (show ¬ it1.start.val < 5 by omega)]
  · exact ⟨hle, hend, rfl⟩

/-- One carry of `reduce_to_words`' third loop. -/
def cstep (f : Nat → Nat) (i : Nat) : Nat → Nat := fun j =>
  if j = i then f i % 2 ^ 51 else if j = i + 1 then (f (i + 1) + f i / 2 ^ 51) % 2 ^ 64 else f j

/-- `reduce_to_words`' third loop: the carries from limb `s` to 3. -/
def cfrom (f : Nat → Nat) (s : Nat) : Nat → Nat :=
  if s < 4 then cfrom (cstep f s) (s + 1) else f
termination_by 4 - s

theorem nv_set' {n : Usize} (a : Std.Array U64 n) (i : Usize) (x : U64) (hi : i.val < n.val) :
    nv (a.set i x) = fun j => if j = i.val then x.val else nv a j := funext (nv_set a i x hi)

theorem loop2_spec (m : U64) (hm : m.val = 2 ^ 51 - 1) (l : Std.Array U64 5#usize)
    (it : core.ops.range.Range Usize) (hle : it.start.val ≤ 4) (hend : it.end.val = 4) :
    reduce_to_words_loop2 m it l ⦃ r => nv r = cfrom (nv l) it.start.val ⦄ := by
  unfold reduce_to_words_loop2
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun y => y.1.start.val ≤ 4 ∧ y.1.end.val = 4 ∧ cfrom (nv y.2) y.1.start.val = cfrom (nv l) it.start.val)
  · rintro ⟨it1, cur⟩ ⟨h1', h2, h4⟩
    simp only at h1' h2 h4 ⊢
    unfold reduce_to_words_loop2.body
    by_cases hlt : it1.start.val < it1.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      step*
      refine ⟨by omega, by rw [hen]; omega, ?_, by rw [hen]; omega⟩
      rw [← h4, cfrom.eq_def (s := it1.start.val), ite_t (show it1.start.val < 4 by omega), hst]
      congr 1
      have e7 : i7.val = nv cur it1.start.val := by
        rw [i7_post, getElem_nv, l1_post, nv_set _ _ _ (by simp; omega)]
        simp only [i2_post]
        split_ifs <;> omega
      have e8 : i8.val = nv cur it1.start.val % 2 ^ 51 := by
        rw [i8_post, UScalar.val_and, e7, hm, Nat.and_two_pow_sub_one_eq_mod]
      have e6 : i6.val = (nv cur (it1.start.val + 1) + nv cur it1.start.val / 2 ^ 51) % 2 ^ 64 := by
        rw [i6_post, core.num.U64.wrapping_add_val_eq, size64, i3_post, getElem_nv, i5_post, i4_post, getElem_nv,
          Nat.shiftRight_eq_div_pow]
        simp only [i2_post]
      funext j
      rw [a_post, nv_set _ _ _ (by simp; omega), l1_post, nv_set _ _ _ (by simp; omega)]
      simp only [cstep, e8, e6, i2_post]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      simp only [WP.spec_ok]
      rw [← h4, cfrom.eq_def, ite_f (show ¬ it1.start.val < 4 by omega)]
  · exact ⟨hle, hend, rfl⟩

theorem mask_spec : reduce_to_words.MASK ⦃ r => r.val = 2 ^ 51 - 1 ⦄ := by
  unfold reduce_to_words.MASK
  step*

attribute [local step] mask_spec


theorem loop0_spec' (c l : Std.Array U64 5#usize) :
    reduce_to_words_loop0 ⟨1#usize, 5#usize⟩ c l ⦃ r => ∀ j < 5, nv r j =
      if 1 ≤ j then (nv l j + nv c (j - 1)) % 2 ^ 64 else nv l j ⦄ :=
  loop0_spec c l _ (by simp) (by simp) (by simp)

theorem loop1_spec' (l : Std.Array U64 5#usize) (q : U64) :
    reduce_to_words_loop1 ⟨1#usize, 5#usize⟩ l q ⦃ r => r.val = qf (nv l) 1 q.val ⦄ :=
  loop1_spec l _ q (by simp) (by simp)

theorem loop2_spec' (m : U64) (hm : m.val = 2 ^ 51 - 1) (l : Std.Array U64 5#usize) :
    reduce_to_words_loop2 m ⟨0#usize, 4#usize⟩ l ⦃ r => nv r = cfrom (nv l) 0 ⦄ :=
  loop2_spec m hm l _ (by simp) (by simp)

attribute [local step] loop0_spec' loop1_spec' loop2_spec'

theorem dc (S L N : Nat) (hN : 0 < N) : (S + L * N) / (N * 2 ^ 51) = (S / N + L) / 2 ^ 51 := by
  rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hN]

theorem rc_V (x0 x1 x2 x3 x4 : Nat) :
    x0 + x1 * 2 ^ 51 + x2 * 2 ^ 102 + x3 * 2 ^ 153 + x4 * 2 ^ 204 =
      ((x0 % 2 ^ 51 + x4 / 2 ^ 51 * 19) + (x1 % 2 ^ 51 + x0 / 2 ^ 51) * 2 ^ 51 +
        (x2 % 2 ^ 51 + x1 / 2 ^ 51) * 2 ^ 102 + (x3 % 2 ^ 51 + x2 / 2 ^ 51) * 2 ^ 153 +
        (x4 % 2 ^ 51 + x3 / 2 ^ 51) * 2 ^ 204) + x4 / 2 ^ 51 * p25519 := by
  have e0 := Nat.div_add_mod x0 (2 ^ 51)
  have e1 := Nat.div_add_mod x1 (2 ^ 51)
  have e2 := Nat.div_add_mod x2 (2 ^ 51)
  have e3 := Nat.div_add_mod x3 (2 ^ 51)
  have e4 := Nat.div_add_mod x4 (2 ^ 51)
  generalize x0 / 2 ^ 51 = c0 at *
  generalize x1 / 2 ^ 51 = c1 at *
  generalize x2 / 2 ^ 51 = c2 at *
  generalize x3 / 2 ^ 51 = c3 at *
  generalize x4 / 2 ^ 51 = c4 at *
  generalize x0 % 2 ^ 51 = m0 at *
  generalize x1 % 2 ^ 51 = m1 at *
  generalize x2 % 2 ^ 51 = m2 at *
  generalize x3 % 2 ^ 51 = m3 at *
  generalize x4 % 2 ^ 51 = m4 at *
  subst e0 e1 e2 e3 e4
  simp only [p25519]
  omega

theorem rc_carry (L0 L1 L2 L3 L4 q a0 b1 b2 b3 b4 : Nat) (ha0 : a0 = L0 + q * 19) (hb1 : b1 = L1 + a0 / 2 ^ 51)
    (hb2 : b2 = L2 + b1 / 2 ^ 51) (hb3 : b3 = L3 + b2 / 2 ^ 51) (hb4 : b4 = L4 + b3 / 2 ^ 51) :
    (a0 % 2 ^ 51 + b1 % 2 ^ 51 * 2 ^ 51 + b2 % 2 ^ 51 * 2 ^ 102 + b3 % 2 ^ 51 * 2 ^ 153 +
      b4 % 2 ^ 51 * 2 ^ 204) + b4 / 2 ^ 51 * 2 ^ 255 =
      (L0 + L1 * 2 ^ 51 + L2 * 2 ^ 102 + L3 * 2 ^ 153 + L4 * 2 ^ 204) + 19 * q := by
  have e0 := Nat.div_add_mod a0 (2 ^ 51)
  have e1 := Nat.div_add_mod b1 (2 ^ 51)
  have e2 := Nat.div_add_mod b2 (2 ^ 51)
  have e3 := Nat.div_add_mod b3 (2 ^ 51)
  have e4 := Nat.div_add_mod b4 (2 ^ 51)
  generalize a0 / 2 ^ 51 = d0 at *
  generalize b1 / 2 ^ 51 = d1 at *
  generalize b2 / 2 ^ 51 = d2 at *
  generalize b3 / 2 ^ 51 = d3 at *
  generalize b4 / 2 ^ 51 = d4 at *
  generalize a0 % 2 ^ 51 = f0 at *
  generalize b1 % 2 ^ 51 = f1 at *
  generalize b2 % 2 ^ 51 = f2 at *
  generalize b3 % 2 ^ 51 = f3 at *
  generalize b4 % 2 ^ 51 = f4 at *
  omega

theorem rc_words (f0 f1 f2 f3 f4 : Nat) (h1 : f1 < 2 ^ 51) (h2 : f2 < 2 ^ 51) (h3 : f3 < 2 ^ 51)
    (h4 : f4 < 2 ^ 51) :
    (f0 + f1 % 2 ^ 13 * 2 ^ 51) + 2 ^ 64 * ((f1 / 2 ^ 13 + f2 % 2 ^ 26 * 2 ^ 38) +
      2 ^ 64 * ((f2 / 2 ^ 26 + f3 % 2 ^ 39 * 2 ^ 25) + 2 ^ 64 * (f3 / 2 ^ 39 + f4 % 2 ^ 52 * 2 ^ 12))) =
      f0 + f1 * 2 ^ 51 + f2 * 2 ^ 102 + f3 * 2 ^ 153 + f4 * 2 ^ 204 := by
  have e1 := Nat.div_add_mod f1 (2 ^ 13)
  have e2 := Nat.div_add_mod f2 (2 ^ 26)
  have e3 := Nat.div_add_mod f3 (2 ^ 39)
  rw [Nat.mod_eq_of_lt (show f4 < 2 ^ 52 by omega)]
  generalize f1 / 2 ^ 13 = u1 at *
  generalize f2 / 2 ^ 26 = u2 at *
  generalize f3 / 2 ^ 39 = u3 at *
  generalize f1 % 2 ^ 13 = v1 at *
  generalize f2 % 2 ^ 26 = v2 at *
  generalize f3 % 2 ^ 39 = v3 at *
  subst e1 e2 e3
  ring

theorem rc_final (V E q d c : Nat) (hVb : V < 2 ^ 255 + 2 ^ 218) (hq : q = (V + 19) / 2 ^ 255)
    (hE : E + d * 2 ^ 255 = V + 19 * q) (hEb : E < 2 ^ 255) : E = (V + c * p25519) % p25519 := by
  rcases (by omega : q = 0 ∨ q = 1) with hq' | hq'
  · have hE' : E = V := by omega
    rw [← hE', Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by simp only [p25519]; omega)]
  · have hE' : V = E + p25519 := by simp only [p25519]; omega
    rw [hE', add_assoc, show p25519 + c * p25519 = (c + 1) * p25519 by ring, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by simp only [p25519]; omega)]

theorem rtw_core (x0 x1 x2 x3 x4 L0 L1 L2 L3 L4 q0 q1 q2 q3 q a0 b1 b2 b3 b4 : Nat)
    (h0 : x0 < 2 ^ 59) (h1 : x1 < 2 ^ 59) (h2 : x2 < 2 ^ 59) (h3 : x3 < 2 ^ 59) (h4 : x4 < 2 ^ 59)
    (hL0 : L0 = x0 % 2 ^ 51 + x4 / 2 ^ 51 * 19) (hL1 : L1 = x1 % 2 ^ 51 + x0 / 2 ^ 51)
    (hL2 : L2 = x2 % 2 ^ 51 + x1 / 2 ^ 51) (hL3 : L3 = x3 % 2 ^ 51 + x2 / 2 ^ 51)
    (hL4 : L4 = x4 % 2 ^ 51 + x3 / 2 ^ 51)
    (hq0 : q0 = (L0 + 19) / 2 ^ 51) (hq1 : q1 = (L1 + q0) / 2 ^ 51) (hq2 : q2 = (L2 + q1) / 2 ^ 51)
    (hq3 : q3 = (L3 + q2) / 2 ^ 51) (hq : q = (L4 + q3) / 2 ^ 51)
    (ha0 : a0 = L0 + q * 19) (hb1 : b1 = L1 + a0 / 2 ^ 51) (hb2 : b2 = L2 + b1 / 2 ^ 51)
    (hb3 : b3 = L3 + b2 / 2 ^ 51) (hb4 : b4 = L4 + b3 / 2 ^ 51) :
    (a0 % 2 ^ 51 + b1 % 2 ^ 51 % 2 ^ 13 * 2 ^ 51) + 2 ^ 64 * ((b1 % 2 ^ 51 / 2 ^ 13 + b2 % 2 ^ 51 % 2 ^ 26 * 2 ^ 38) +
      2 ^ 64 * ((b2 % 2 ^ 51 / 2 ^ 26 + b3 % 2 ^ 51 % 2 ^ 39 * 2 ^ 25) +
      2 ^ 64 * (b3 % 2 ^ 51 / 2 ^ 39 + b4 % 2 ^ 51 % 2 ^ 52 * 2 ^ 12))) =
      (x0 + x1 * 2 ^ 51 + x2 * 2 ^ 102 + x3 * 2 ^ 153 + x4 * 2 ^ 204) % p25519 := by
  have e1 : q1 = (L0 + 19 + L1 * 2 ^ 51) / 2 ^ 102 := by
    have := dc (L0 + 19) L1 (2 ^ 51) (by positivity)
    rw [← hq0] at this
    rw [hq1, add_comm L1, ← this]; norm_num
  have e2 : q2 = (L0 + 19 + L1 * 2 ^ 51 + L2 * 2 ^ 102) / 2 ^ 153 := by
    have := dc (L0 + 19 + L1 * 2 ^ 51) L2 (2 ^ 102) (by positivity)
    rw [← e1] at this
    rw [hq2, add_comm L2, ← this]; norm_num
  have e3 : q3 = (L0 + 19 + L1 * 2 ^ 51 + L2 * 2 ^ 102 + L3 * 2 ^ 153) / 2 ^ 204 := by
    have := dc (L0 + 19 + L1 * 2 ^ 51 + L2 * 2 ^ 102) L3 (2 ^ 153) (by positivity)
    rw [← e2] at this
    rw [hq3, add_comm L3, ← this]; norm_num
  have e4 : q = (L0 + 19 + L1 * 2 ^ 51 + L2 * 2 ^ 102 + L3 * 2 ^ 153 + L4 * 2 ^ 204) / 2 ^ 255 := by
    have := dc (L0 + 19 + L1 * 2 ^ 51 + L2 * 2 ^ 102 + L3 * 2 ^ 153) L4 (2 ^ 204) (by positivity)
    rw [← e3] at this
    rw [hq, add_comm L4, ← this]; norm_num
  have hV := rc_V x0 x1 x2 x3 x4
  rw [← hL0, ← hL1, ← hL2, ← hL3, ← hL4] at hV
  have hC := rc_carry L0 L1 L2 L3 L4 q a0 b1 b2 b3 b4 ha0 hb1 hb2 hb3 hb4
  have lb0 : L0 < 2 ^ 51 + 2 ^ 13 := by clear * - hL0 h4; omega
  have lb1 : L1 < 2 ^ 51 + 2 ^ 13 := by clear * - hL1 h0; omega
  have lb2 : L2 < 2 ^ 51 + 2 ^ 13 := by clear * - hL2 h1; omega
  have lb3 : L3 < 2 ^ 51 + 2 ^ 13 := by clear * - hL3 h2; omega
  have lb4 : L4 < 2 ^ 51 + 2 ^ 13 := by clear * - hL4 h3; omega
  rw [rc_words _ _ _ _ _ (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
    (Nat.mod_lt _ (by norm_num)), hV]
  have e4' : q = (L0 + L1 * 2 ^ 51 + L2 * 2 ^ 102 + L3 * 2 ^ 153 + L4 * 2 ^ 204 + 19) / 2 ^ 255 := by
    rw [e4]; congr 1; ring
  clear hV hL0 hL1 hL2 hL3 hL4 hq0 hq1 hq2 hq3 hq e1 e2 e3 e4 ha0 hb1 hb2 hb3 hb4
  generalize hVd : L0 + L1 * 2 ^ 51 + L2 * 2 ^ 102 + L3 * 2 ^ 153 + L4 * 2 ^ 204 = V at e4' hC ⊢
  have hVb : V < 2 ^ 255 + 2 ^ 218 := by
    clear * - lb0 lb1 lb2 lb3 lb4 hVd
    omega
  exact rc_final V _ q (b4 / 2 ^ 51) (x4 / 2 ^ 51) hVb e4' hC (by clear * -; omega)

theorem qf_succ (f : Nat → Nat) (s s' q : Nat) (h : s < 5) (hs : s' = s + 1) :
    qf f s q = qf f s' ((f s + q) % 2 ^ 64 / 2 ^ 51) := by
  rw [qf.eq_def, ite_t h, hs]

theorem qf_five (f : Nat → Nat) (q : Nat) : qf f 5 q = q := by
  rw [qf.eq_def, ite_f (by omega)]

theorem cfrom_succ (f : Nat → Nat) (s s' : Nat) (h : s < 4) (hs : s' = s + 1) :
    cfrom f s = cfrom (cstep f s) s' := by
  rw [cfrom.eq_def, ite_t h, hs]

theorem cfrom_four (f : Nat → Nat) : cfrom f 4 = f := by
  rw [cfrom.eq_def, ite_f (by omega)]

theorem cfrom_zero (f : Nat → Nat) : cfrom f 0 = cstep (cstep (cstep (cstep f 0) 1) 2) 3 := by
  rw [cfrom_succ f 0 1 (by omega) rfl, cfrom_succ _ 1 2 (by omega) rfl, cfrom_succ _ 2 3 (by omega) rfl,
    cfrom_succ _ 3 4 (by omega) rfl, cfrom_four]

theorem cfrom_lt (f : Nat → Nat) {j : Nat} (hj : j < 4) : cfrom f 0 j < 2 ^ 51 := by
  rw [cfrom_zero]
  interval_cases j <;> simp [cstep] <;> omega

theorem rtw_math (x0 x1 x2 x3 x4 : Nat)
    (h0 : x0 < 2 ^ 59) (h1 : x1 < 2 ^ 59) (h2 : x2 < 2 ^ 59) (h3 : x3 < 2 ^ 59) (h4 : x4 < 2 ^ 59)
    (L g e : Nat → Nat)
    (hL0 : L 0 = (x0 % 2 ^ 51 + x4 / 2 ^ 51 * 19 % 2 ^ 64) % 2 ^ 64)
    (hL1 : L 1 = (x1 % 2 ^ 51 + x0 / 2 ^ 51) % 2 ^ 64)
    (hL2 : L 2 = (x2 % 2 ^ 51 + x1 / 2 ^ 51) % 2 ^ 64)
    (hL3 : L 3 = (x3 % 2 ^ 51 + x2 / 2 ^ 51) % 2 ^ 64)
    (hL4 : L 4 = (x4 % 2 ^ 51 + x3 / 2 ^ 51) % 2 ^ 64)
    (hg0 : g 0 = (L 0 + qf L 1 ((L 0 + 19) % 2 ^ 64 / 2 ^ 51) * 19 % 2 ^ 64) % 2 ^ 64)
    (hg : ∀ j, j ≠ 0 → g j = L j) (he : e = cfrom g 0) :
    (e 0 + e 1 % 2 ^ 13 * 2 ^ 51) + 2 ^ 64 * ((e 1 / 2 ^ 13 + e 2 % 2 ^ 26 * 2 ^ 38) +
      2 ^ 64 * ((e 2 / 2 ^ 26 + e 3 % 2 ^ 39 * 2 ^ 25) +
      2 ^ 64 * (e 3 / 2 ^ 39 + e 4 % 2 ^ 51 % 2 ^ 52 * 2 ^ 12))) =
      (x0 + x1 * 2 ^ 51 + x2 * 2 ^ 102 + x3 * 2 ^ 153 + x4 * 2 ^ 204) % p25519 := by
  rw [qf_succ L 1 2 _ (by omega) rfl, qf_succ L 2 3 _ (by omega) rfl, qf_succ L 3 4 _ (by omega) rfl,
    qf_succ L 4 5 _ (by omega) rfl, qf_five] at hg0
  have cL0 : L 0 = x0 % 2 ^ 51 + x4 / 2 ^ 51 * 19 := by rw [hL0]; clear * - h4; omega
  have cL1 : L 1 = x1 % 2 ^ 51 + x0 / 2 ^ 51 := by rw [hL1]; clear * - h0; omega
  have cL2 : L 2 = x2 % 2 ^ 51 + x1 / 2 ^ 51 := by rw [hL2]; clear * - h1; omega
  have cL3 : L 3 = x3 % 2 ^ 51 + x2 / 2 ^ 51 := by rw [hL3]; clear * - h2; omega
  have cL4 : L 4 = x4 % 2 ^ 51 + x3 / 2 ^ 51 := by rw [hL4]; clear * - h3; omega
  have hg1 := hg 1 (by omega)
  have hg2 := hg 2 (by omega)
  have hg3 := hg 3 (by omega)
  have hg4 := hg 4 (by omega)
  have E0 : e 0 = g 0 % 2 ^ 51 := by rw [he, cfrom_zero]; simp [cstep]
  have E1 : e 1 = (g 1 + g 0 / 2 ^ 51) % 2 ^ 64 % 2 ^ 51 := by rw [he, cfrom_zero]; simp [cstep]
  have E2 : e 2 = (g 2 + (g 1 + g 0 / 2 ^ 51) % 2 ^ 64 / 2 ^ 51) % 2 ^ 64 % 2 ^ 51 := by
    rw [he, cfrom_zero]; simp [cstep]
  have E3 : e 3 = (g 3 + (g 2 + (g 1 + g 0 / 2 ^ 51) % 2 ^ 64 / 2 ^ 51) % 2 ^ 64 / 2 ^ 51) % 2 ^ 64 % 2 ^ 51 := by
    rw [he, cfrom_zero]; simp [cstep]
  have E4 : e 4 = (g 4 + (g 3 + (g 2 + (g 1 + g 0 / 2 ^ 51) % 2 ^ 64 / 2 ^ 51) % 2 ^ 64 / 2 ^ 51) % 2 ^ 64 / 2 ^ 51)
      % 2 ^ 64 := by
    rw [he, cfrom_zero]; simp [cstep]
  rw [E0, E1, E2, E3, E4, hg1, hg2, hg3, hg4]
  clear E0 E1 E2 E3 E4 hg he hL0 hL1 hL2 hL3 hL4 hg1 hg2 hg3 hg4
  generalize hq0 : (L 0 + 19) % 2 ^ 64 / 2 ^ 51 = q0 at hg0
  generalize hq1 : (L 1 + q0) % 2 ^ 64 / 2 ^ 51 = q1 at hg0
  generalize hq2 : (L 2 + q1) % 2 ^ 64 / 2 ^ 51 = q2 at hg0
  generalize hq3 : (L 3 + q2) % 2 ^ 64 / 2 ^ 51 = q3 at hg0
  generalize hq : (L 4 + q3) % 2 ^ 64 / 2 ^ 51 = q at hg0
  generalize hb1 : (L 1 + g 0 / 2 ^ 51) % 2 ^ 64 = b1
  generalize hb2 : (L 2 + b1 / 2 ^ 51) % 2 ^ 64 = b2
  generalize hb3 : (L 3 + b2 / 2 ^ 51) % 2 ^ 64 = b3
  generalize hb4 : (L 4 + b3 / 2 ^ 51) % 2 ^ 64 = b4
  have lb0 : L 0 < 2 ^ 51 + 2 ^ 13 := by rw [cL0]; clear * - h4; omega
  have lb1 : L 1 < 2 ^ 51 + 2 ^ 13 := by rw [cL1]; clear * - h0; omega
  have lb2 : L 2 < 2 ^ 51 + 2 ^ 13 := by rw [cL2]; clear * - h1; omega
  have lb3 : L 3 < 2 ^ 51 + 2 ^ 13 := by rw [cL3]; clear * - h2; omega
  have lb4 : L 4 < 2 ^ 51 + 2 ^ 13 := by rw [cL4]; clear * - h3; omega
  have qb0 : q0 ≤ 1 := by rw [← hq0]; clear * - lb0; omega
  have qb1 : q1 ≤ 1 := by rw [← hq1]; clear * - lb1 qb0; omega
  have qb2 : q2 ≤ 1 := by rw [← hq2]; clear * - lb2 qb1; omega
  have qb3 : q3 ≤ 1 := by rw [← hq3]; clear * - lb3 qb2; omega
  have qb : q ≤ 1 := by rw [← hq]; clear * - lb4 qb3; omega
  have ga : g 0 = L 0 + q * 19 := by rw [hg0]; clear * - lb0 qb; omega
  have gb : g 0 < 2 ^ 52 := by clear * - ga lb0 qb; omega
  have bb1 : b1 = L 1 + g 0 / 2 ^ 51 := by rw [← hb1]; clear * - lb1 gb; omega
  have b1b : b1 < 2 ^ 52 := by clear * - bb1 lb1 gb; omega
  have bb2 : b2 = L 2 + b1 / 2 ^ 51 := by rw [← hb2]; clear * - lb2 b1b; omega
  have b2b : b2 < 2 ^ 52 := by clear * - bb2 lb2 b1b; omega
  have bb3 : b3 = L 3 + b2 / 2 ^ 51 := by rw [← hb3]; clear * - lb3 b2b; omega
  have b3b : b3 < 2 ^ 52 := by clear * - bb3 lb3 b2b; omega
  have bb4 : b4 = L 4 + b3 / 2 ^ 51 := by rw [← hb4]; clear * - lb4 b3b; omega
  exact rtw_core x0 x1 x2 x3 x4 (L 0) (L 1) (L 2) (L 3) (L 4) q0 q1 q2 q3 q (g 0) b1 b2 b3 b4 h0 h1 h2 h3 h4
    cL0 cL1 cL2 cL3 cL4 (by rw [← hq0]; clear * - lb0; omega) (by rw [← hq1]; clear * - lb1 qb0; omega)
    (by rw [← hq2]; clear * - lb2 qb1; omega) (by rw [← hq3]; clear * - lb3 qb2; omega)
    (by rw [← hq]; clear * - lb4 qb3; omega) ga bb1 bb2 bb3 bb4

theorem or_shl (a b k m : Nat) (hm : m + k = 64) (ha : a < 2 ^ k) :
    a ||| (b <<< k) % 2 ^ 64 = a + b % 2 ^ m * 2 ^ k := by
  have h : (b <<< k) % 2 ^ 64 = (b % 2 ^ m) <<< k := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, ← hm, pow_add, Nat.mul_mod_mul_right]
  rw [h, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq]
  ring

theorem wordsNat4 (a b c d : U64) :
    wordsNat [a, b, c, d] = a.val + 2 ^ 64 * (b.val + 2 ^ 64 * (c.val + 2 ^ 64 * d.val)) := by
  simp only [wordsNat, List.map_cons, List.map_nil, Nat.ofDigits_cons, Nat.ofDigits_nil]
  ring

theorem reduce_to_words_spec (x : Std.Array U64 5#usize) (hx : ∀ i < 5, (x.val[i]!).val < 2 ^ 59) :
    reduce_to_words x ⦃ r => wordsNat r.val = ((x.val[0]!).val + (x.val[1]!).val * 2 ^ 51 +
      (x.val[2]!).val * 2 ^ 102 + (x.val[3]!).val * 2 ^ 153 + (x.val[4]!).val * 2 ^ 204) % p25519 ⦄ := by
  unfold reduce_to_words
  step*
  have U64size : U64.size = 2 ^ 64 := by simp [U64.size_def, U64.numBits]
  have v0 : i.val = nv x 0 := by rw [i_post, getElem_nv]
  have v2 : i2.val = nv x 1 := by rw [i2_post, getElem_nv]
  have v4 : i4.val = nv x 2 := by rw [i4_post, getElem_nv]
  have v6 : i6.val = nv x 3 := by rw [i6_post, getElem_nv]
  have v8 : i8.val = nv x 4 := by rw [i8_post, getElem_nv]
  have c0 : i1.val = nv x 0 / 2 ^ 51 := by rw [i1_post, Nat.shiftRight_eq_div_pow, v0]
  have c4 : i9.val = nv x 4 / 2 ^ 51 := by rw [i9_post, Nat.shiftRight_eq_div_pow, v8]
  have c1 : i3.val = nv x 1 / 2 ^ 51 := by rw [i3_post, Nat.shiftRight_eq_div_pow, v2]
  have c2 : i5.val = nv x 2 / 2 ^ 51 := by rw [i5_post, Nat.shiftRight_eq_div_pow, v4]
  have c3 : i7.val = nv x 3 / 2 ^ 51 := by rw [i7_post, Nat.shiftRight_eq_div_pow, v6]
  have m0 : i11.val = nv x 0 % 2 ^ 51 := by
    rw [i11_post, UScalar.val_and, i10_post, Nat.and_two_pow_sub_one_eq_mod, v0]
  have m1 : i12.val = nv x 1 % 2 ^ 51 := by
    rw [i12_post, UScalar.val_and, i10_post, Nat.and_two_pow_sub_one_eq_mod, v2]
  have m2 : i13.val = nv x 2 % 2 ^ 51 := by
    rw [i13_post, UScalar.val_and, i10_post, Nat.and_two_pow_sub_one_eq_mod, v4]
  have m3 : i14.val = nv x 3 % 2 ^ 51 := by
    rw [i14_post, UScalar.val_and, i10_post, Nat.and_two_pow_sub_one_eq_mod, v6]
  have m4 : i15.val = nv x 4 % 2 ^ 51 := by
    rw [i15_post, UScalar.val_and, i10_post, Nat.and_two_pow_sub_one_eq_mod, v8]
  have h16 : i16 = i11 := by rw [i16_post]; rfl
  have h17 : i17 = i9 := by rw [i17_post]; rfl
  have v19 : i19.val = (nv x 0 % 2 ^ 51 + nv x 4 / 2 ^ 51 * 19 % 2 ^ 64) % 2 ^ 64 := by
    rw [i19_post, core.num.U64.wrapping_add_val_eq, size64, h16, m0, i18_post, core.num.U64.wrapping_mul_val_eq,
      size64, h17, c4]
    rfl
  have A0 : nv a 0 = i19.val := by rw [a_post, nv_set _ _ _ (by simp), ite_t (by simp)]
  have A1 : nv a 1 = i12.val := by rw [a_post, nv_set _ _ _ (by simp), ite_f (by simp)]; rfl
  have A2 : nv a 2 = i13.val := by rw [a_post, nv_set _ _ _ (by simp), ite_f (by simp)]; rfl
  have A3 : nv a 3 = i14.val := by rw [a_post, nv_set _ _ _ (by simp), ite_f (by simp)]; rfl
  have A4 : nv a 4 = i15.val := by rw [a_post, nv_set _ _ _ (by simp), ite_f (by simp)]; rfl
  have L0 : nv l 0 = (nv x 0 % 2 ^ 51 + nv x 4 / 2 ^ 51 * 19 % 2 ^ 64) % 2 ^ 64 := by
    rw [l_post 0 (by norm_num), ite_f (by norm_num), A0, v19]
  have L1 : nv l 1 = (nv x 1 % 2 ^ 51 + nv x 0 / 2 ^ 51) % 2 ^ 64 := by
    rw [l_post 1 (by norm_num), ite_t (by norm_num), A1, m1, ← c0]; rfl
  have L2 : nv l 2 = (nv x 2 % 2 ^ 51 + nv x 1 / 2 ^ 51) % 2 ^ 64 := by
    rw [l_post 2 (by norm_num), ite_t (by norm_num), A2, m2, ← c1]; rfl
  have L3 : nv l 3 = (nv x 3 % 2 ^ 51 + nv x 2 / 2 ^ 51) % 2 ^ 64 := by
    rw [l_post 3 (by norm_num), ite_t (by norm_num), A3, m3, ← c2]; rfl
  have L4 : nv l 4 = (nv x 4 % 2 ^ 51 + nv x 3 / 2 ^ 51) % 2 ^ 64 := by
    rw [l_post 4 (by norm_num), ite_t (by norm_num), A4, m4, ← c3]; rfl
  have vq : q.val = (nv l 0 + 19) % 2 ^ 64 / 2 ^ 51 := by
    rw [q_post, Nat.shiftRight_eq_div_pow, i21_post, core.num.U64.wrapping_add_val_eq, size64, i20_post, getElem_nv]
    rfl
  have v24 : i24.val = (nv l 0 + qf (nv l) 1 ((nv l 0 + 19) % 2 ^ 64 / 2 ^ 51) * 19 % 2 ^ 64) % 2 ^ 64 := by
    rw [i24_post, core.num.U64.wrapping_add_val_eq, size64, i22_post, getElem_nv, i23_post,
      core.num.U64.wrapping_mul_val_eq, size64, q1_post, vq]
    rfl
  have g0 : nv a1 0 = (nv l 0 + qf (nv l) 1 ((nv l 0 + 19) % 2 ^ 64 / 2 ^ 51) * 19 % 2 ^ 64) % 2 ^ 64 := by
    rw [a1_post, nv_set _ _ _ (by simp), ite_t (by simp), v24]
  have gj : ∀ j, j ≠ 0 → nv a1 j = nv l j := by
    intro j hj
    rw [a1_post, nv_set _ _ _ (by simp), ite_f (by simpa using hj)]
  have w27 : i27.val = nv l1 0 := by rw [i27_post, getElem_nv, l2_post, nv_set _ _ _ (by simp), ite_f (by simp)]
  have w28 : i28.val = nv l1 1 := by rw [i28_post, getElem_nv, l2_post, nv_set _ _ _ (by simp), ite_f (by simp)]
  have w32 : i32.val = nv l1 2 := by rw [i32_post, getElem_nv, l2_post, nv_set _ _ _ (by simp), ite_f (by simp)]
  have w36 : i36.val = nv l1 3 := by rw [i36_post, getElem_nv, l2_post, nv_set _ _ _ (by simp), ite_f (by simp)]
  have w40 : i40.val = nv l1 4 % 2 ^ 51 := by
    rw [i40_post, getElem_nv, l2_post, nv_set _ _ _ (by simp), ite_t (by simp), i26_post, UScalar.val_and, i25_post,
      getElem_nv, i10_post, Nat.and_two_pow_sub_one_eq_mod]
  have hb : ∀ j < 4, nv l1 j < 2 ^ 51 := by intro j hj; rw [l1_post]; exact cfrom_lt _ hj
  have hb0 := hb 0 (by norm_num)
  have hb1 := hb 1 (by norm_num)
  have hb2 := hb 2 (by norm_num)
  have hb3 := hb 3 (by norm_num)
  have W30 : i30.val = nv l1 0 + nv l1 1 % 2 ^ 13 * 2 ^ 51 := by
    rw [i30_post, UScalar.val_or, i29_post, w27, w28, U64size, or_shl _ _ 51 13 (by norm_num) hb0]
  have W34 : i34.val = nv l1 1 / 2 ^ 13 + nv l1 2 % 2 ^ 26 * 2 ^ 38 := by
    rw [i34_post, UScalar.val_or, i31_post, i33_post, w28, w32, U64size, Nat.shiftRight_eq_div_pow,
      or_shl _ _ 38 26 (by norm_num) (by clear * - hb1; omega)]
  have W38 : i38.val = nv l1 2 / 2 ^ 26 + nv l1 3 % 2 ^ 39 * 2 ^ 25 := by
    rw [i38_post, UScalar.val_or, i35_post, i37_post, w32, w36, U64size, Nat.shiftRight_eq_div_pow,
      or_shl _ _ 25 39 (by norm_num) (by clear * - hb2; omega)]
  have W42 : i42.val = nv l1 3 / 2 ^ 39 + nv l1 4 % 2 ^ 51 % 2 ^ 52 * 2 ^ 12 := by
    rw [i42_post, UScalar.val_or, i39_post, i41_post, w36, w40, U64size, Nat.shiftRight_eq_div_pow,
      or_shl _ _ 12 52 (by norm_num) (by clear * - hb3; omega)]
  show wordsNat [i30, i34, i38, i42] = _
  rw [wordsNat4, W30, W34, W38, W42]
  exact rtw_math (nv x 0) (nv x 1) (nv x 2) (nv x 3) (nv x 4) (hx 0 (by norm_num)) (hx 1 (by norm_num))
    (hx 2 (by norm_num)) (hx 3 (by norm_num)) (hx 4 (by norm_num)) (nv l) (nv a1) (nv l1) L0 L1 L2 L3 L4 g0 gj l1_post

attribute [local step] reduce_to_words_spec

/-- Two-level array values. -/
def nv2 (out : Std.Array (Std.Array U64 5#usize) 4#usize) (k i : Nat) : Nat := ((out.val[k]!).val[i]!).val

theorem nv2_set (out : Std.Array (Std.Array U64 5#usize) 4#usize) (k0 : Usize) (w : Std.Array U64 5#usize)
    (hk : k0.val < 4) (k i : Nat) :
    nv2 (out.set k0 w) k i = if k = k0.val then nv w i else nv2 out k i := by
  have hl : out.val.length = 4 := out.property
  simp only [nv2, nv, Std.Array.set_val_eq, getElem!_def, List.getElem?_set]
  by_cases h : k = k0.val
  · subst h; simp [hl, hk]
  · simp [h, Ne.symm h]

theorem getElem_nv2 (out : Std.Array (Std.Array U64 5#usize) 4#usize) (k : Nat) (h : k < out.val.length) (i : Nat) :
    nv (out.val[k]'h) i = nv2 out k i := by simp [nv, nv2, getElem!_def, List.getElem?_eq_getElem h]

/-- The first lane of field element `k`. -/
def lane0 (k : Nat) : Nat := [0, 1, 4, 5][k]!

/-- `split`'s radix 2^51 limb `i` of lane `k`. -/
def sp (x : Fe4) (k i : Nat) : Nat := L32 (vecs x i) (lane0 k) + L32 (vecs x i) (lane0 k + 2) * 2 ^ 26

theorem comb (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : (a + (b <<< 26) % 2 ^ 64) % 2 ^ 64 = a + b * 2 ^ 26 := by
  rw [Nat.shiftLeft_eq]; omega

theorem lanes_spec' (m : BitVec 256) :
    lanes m ⦃ r => r = Std.Array.make 8#usize ((List.range 8).map fun i => ⟨rind.simd.lane32x8 m i⟩) (by simp) ⦄ :=
  (WP.spec_ok _).2 rfl

attribute [local step] lanes_spec'

theorem from32_spec (a : U32) : lift (core.convert.num.FromU64U32.from a) ⦃ r => r.val = a.val ⦄ := by
  simp only [lift, WP.spec_ok]
  exact core.convert.num.FromU64U32.from_val_eq a

attribute [local step] from32_spec

theorem split_loop_spec (x : Fe4) (it : core.ops.range.Range Usize) (out : Std.Array (Std.Array U64 5#usize) 4#usize)
    (hle : it.start.val ≤ 5) (hend : it.end.val = 5) (hout : ∀ k < 4, ∀ i < it.start.val, nv2 out k i = sp x k i) :
    Fe4.split_loop it x out ⦃ r => ∀ k < 4, ∀ i < 5, nv2 r k i = sp x k i ⦄ := by
  unfold Fe4.split_loop
  apply loop.spec_decr_nat (fun y => y.1.end.val - y.1.start.val)
    (fun y => y.1.start.val ≤ 5 ∧ y.1.end.val = 5 ∧ y.2.1 = x ∧
      ∀ k < 4, ∀ i < y.1.start.val, nv2 y.2.2 k i = sp x k i)
  · rintro ⟨it1, x1, cur⟩ ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4 ⊢
    subst h3
    unfold Fe4.split_loop.body
    by_cases hlt : it1.start.val < it1.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      step*
      have U64size : U64.size = 2 ^ 64 := by simp [U64.size_def, U64.numBits]
      have hm : mi = vecs x1 it1.start.val := by
        rw [mi_post]; simp only [vecs]; rw [getElem!_pos]
      have e1 : i1.val = L32 mi 0 := by rw [i1_post, l_post]; rfl
      have e3 : i3.val = L32 mi 2 := by rw [i3_post, l_post]; rfl
      have e7 : i7.val = L32 mi 1 := by rw [i7_post, l_post]; rfl
      have e9 : i9.val = L32 mi 3 := by rw [i9_post, l_post]; rfl
      have e13 : i13.val = L32 mi 4 := by rw [i13_post, l_post]; rfl
      have e15 : i15.val = L32 mi 6 := by rw [i15_post, l_post]; rfl
      have e19 : i19.val = L32 mi 5 := by rw [i19_post, l_post]; rfl
      have e21 : i21.val = L32 mi 7 := by rw [i21_post, l_post]; rfl
      have v6 : i6.val = sp x1 0 it1.start.val := by
        rw [i6_post, core.num.U64.wrapping_add_val_eq, size64, i2_post, i5_post, i4_post, U64size, e1, e3,
          comb _ _ (L32_lt _ _) (L32_lt _ _), hm]; rfl
      have v12 : i12.val = sp x1 1 it1.start.val := by
        rw [i12_post, core.num.U64.wrapping_add_val_eq, size64, i8_post, i11_post, i10_post, U64size, e7, e9,
          comb _ _ (L32_lt _ _) (L32_lt _ _), hm]; rfl
      have v18 : i18.val = sp x1 2 it1.start.val := by
        rw [i18_post, core.num.U64.wrapping_add_val_eq, size64, i14_post, i17_post, i16_post, U64size, e13, e15,
          comb _ _ (L32_lt _ _) (L32_lt _ _), hm]; rfl
      have v24 : i24.val = sp x1 3 it1.start.val := by
        rw [i24_post, core.num.U64.wrapping_add_val_eq, size64, i20_post, i23_post, i22_post, U64size, e19, e21,
          comb _ _ (L32_lt _ _) (L32_lt _ _), hm]; rfl
      refine ⟨by omega, by rw [hen]; omega, ?_, by rw [hen]; omega⟩
      intro k hk j hj
      have hs5 : it1.start.val < (5#usize).val := by simp; omega
      have n0 : (0#usize).val < 4 := by simp
      have n1 : (1#usize).val < 4 := by simp
      have n2 : (2#usize).val < 4 := by simp
      have n3 : (3#usize).val < 4 := by simp
      have z0 : (0#usize).val = 0 := by simp
      have z1 : (1#usize).val = 1 := by simp
      have z2 : (2#usize).val = 2 := by simp
      have z3 : (3#usize).val = 3 := by simp
      simp only [index_mut_back3_post, index_mut_back2_post, index_mut_back1_post, index_mut_back_post, a7_post,
        a6_post, a5_post, a4_post, a3_post, a2_post, a1_post, a_post, nv2_set _ _ _ n0, nv2_set _ _ _ n1,
        nv2_set _ _ _ n2, nv2_set _ _ _ n3, nv_set _ _ _ hs5, getElem_nv2, z0, z1, z2, z3]
      rw [hst] at hj
      interval_cases k <;> by_cases hjs : j = it1.start.val <;> simp only [hjs, ↓reduceIte] <;>
        first | assumption | exact h4 _ (by omega) _ (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      simp only [WP.spec_ok]
      intro k hk i hi
      exact h4 k hk i (by omega)
  · exact ⟨hle, hend, rfl, hout⟩

theorem split_loop_spec' (x : Fe4) (out : Std.Array (Std.Array U64 5#usize) 4#usize) :
    Fe4.split_loop ⟨0#usize, 5#usize⟩ x out ⦃ r => ∀ k < 4, ∀ i < 5, nv2 r k i = sp x k i ⦄ :=
  split_loop_spec x _ out (by simp) (by simp) (by intro k hk i hi; simp at hi)

attribute [local step] split_loop_spec'

theorem sp_lt (x : Fe4) (k i : Nat) : sp x k i < 2 ^ 59 := by
  have := L32_lt (vecs x i) (lane0 k)
  have := L32_lt (vecs x i) (lane0 k + 2)
  simp only [sp]; omega

theorem split_val (x : Fe4) (out1 : Std.Array (Std.Array U64 5#usize) 4#usize)
    (h : ∀ k < 4, ∀ i < 5, nv2 out1 k i = sp x k i) (a : Std.Array U64 5#usize) (k : Nat) (hk : k < 4)
    (hl : k < out1.val.length) (ha : a = out1.val[k]) : ∀ i < 5, (a.val[i]!).val = sp x k i := by
  intro i hi; subst ha; exact (getElem_nv2 _ _ _ i).trans (h k hk i hi)

theorem sp_val10 (x : Fe4) {k : Nat} (hk : k < 4) :
    sp x k 0 + sp x k 1 * 2 ^ 51 + sp x k 2 * 2 ^ 102 + sp x k 3 * 2 ^ 153 + sp x k 4 * 2 ^ 204 =
      val10 (limb (vecs x) k) := by
  interval_cases k <;> simp only [sp, lane0, val10, limb, limbLane] <;> norm_num <;> ring

theorem split_spec (x : Fe4) :
    Fe4.split x ⦃ r => ∀ k < 4, wordsNat (r.val[k]!).val = val10 (limb (vecs x) k) % p25519 ⦄ := by
  unfold Fe4.split
  step*
  all_goals try (intro i hi; subst_vars; first
    | exact (split_val x out1 out1_post _ 0 (by norm_num) _ rfl i hi) ▸ sp_lt x 0 i
    | exact (split_val x out1 out1_post _ 1 (by norm_num) _ rfl i hi) ▸ sp_lt x 1 i
    | exact (split_val x out1 out1_post _ 2 (by norm_num) _ rfl i hi) ▸ sp_lt x 2 i
    | exact (split_val x out1 out1_post _ 3 (by norm_num) _ rfl i hi) ▸ sp_lt x 3 i)
  intro k hk
  have s1 := split_val x out1 out1_post a1 0 (by norm_num) _ a1_post
  have s3 := split_val x out1 out1_post a3 1 (by norm_num) _ a3_post
  have s5 := split_val x out1 out1_post a5 2 (by norm_num) _ a5_post
  have s7 := split_val x out1 out1_post a7 3 (by norm_num) _ a7_post
  interval_cases k
  · show wordsNat a2.val = _
    rw [a2_post, s1 0 (by norm_num), s1 1 (by norm_num), s1 2 (by norm_num), s1 3 (by norm_num), s1 4 (by norm_num),
      sp_val10 x (by norm_num)]
  · show wordsNat a4.val = _
    rw [a4_post, s3 0 (by norm_num), s3 1 (by norm_num), s3 2 (by norm_num), s3 3 (by norm_num), s3 4 (by norm_num),
      sp_val10 x (by norm_num)]
  · show wordsNat a6.val = _
    rw [a6_post, s5 0 (by norm_num), s5 1 (by norm_num), s5 2 (by norm_num), s5 3 (by norm_num), s5 4 (by norm_num),
      sp_val10 x (by norm_num)]
  · show wordsNat a8.val = _
    rw [a8_post, s7 0 (by norm_num), s7 1 (by norm_num), s7 2 (by norm_num), s7 3 (by norm_num), s7 4 (by norm_num),
      sp_val10 x (by norm_num)]

theorem limb_offsets_val (j : Nat) (hj : j < 10) (h : j < LIMB_OFFSETS.val.length) :
    (LIMB_OFFSETS.val[j]'h).val = limbOffset j := by
  interval_cases j <;> (unfold LIMB_OFFSETS; rfl)

theorem usize_ge4 : 4 ≤ 2 ^ UScalarTy.Usize.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]

theorem cross (f : Nat → Nat) (hf : ∀ j < 4, f j < 2 ^ 64) (n : Nat) (hn : n < 10)
    (hc : limbOffset n % 64 + limbWidth n > 64) :
    (f (limbOffset n / 64) / 2 ^ (limbOffset n % 64) +
      f (limbOffset n / 64 + 1) % 2 ^ (limbOffset n % 64) * 2 ^ (64 - limbOffset n % 64)) % 2 ^ limbWidth n % 2 ^ 32 =
      (f 0 + 2 ^ 64 * (f 1 + 2 ^ 64 * (f 2 + 2 ^ 64 * f 3))) / 2 ^ limbOffset n % 2 ^ limbWidth n := by
  have h0 := hf 0 (by norm_num)
  have h1 := hf 1 (by norm_num)
  have h2 := hf 2 (by norm_num)
  have h3 := hf 3 (by norm_num)
  clear hf
  interval_cases n <;> simp only [limbOffset, limbWidth] at hc ⊢ <;> norm_num <;> omega

theorem nocross (f : Nat → Nat) (hf : ∀ j < 4, f j < 2 ^ 64) (n : Nat) (hn : n < 10)
    (hc : ¬ limbOffset n % 64 + limbWidth n > 64) :
    f (limbOffset n / 64) / 2 ^ (limbOffset n % 64) % 2 ^ limbWidth n % 2 ^ 32 =
      (f 0 + 2 ^ 64 * (f 1 + 2 ^ 64 * (f 2 + 2 ^ 64 * f 3))) / 2 ^ limbOffset n % 2 ^ limbWidth n := by
  have h0 := hf 0 (by norm_num)
  have h1 := hf 1 (by norm_num)
  have h2 := hf 2 (by norm_num)
  have h3 := hf 3 (by norm_num)
  clear hf
  interval_cases n <;> simp only [limbOffset, limbWidth] at hc ⊢ <;> norm_num <;> omega

theorem wordsNat_nv (xs : Std.Array U64 4#usize) :
    wordsNat xs.val = nv xs 0 + 2 ^ 64 * (nv xs 1 + 2 ^ 64 * (nv xs 2 + 2 ^ 64 * nv xs 3)) := by
  have h := xs.property
  simp only [nv]
  generalize xs.val = l at h ⊢
  match l, h with
  | [a0, a1, a2, a3], _ => exact wordsNat4 a0 a1 a2 a3

theorem nv_lt {n : Usize} (xs : Std.Array U64 n) (j : Nat) : nv xs j < 2 ^ 64 := (xs.val[j]!).bv.isLt

theorem limb_call_spec (xs : Std.Array U64 4#usize) (i : Usize) (hi : i.val < 10) :
    Fe4.new.closure.Insts.CoreOpsFunctionFnPairShared1ArrayU644UsizeI32.call () (xs, i) ⦃ r =>
      r.bv.toNat = wordsNat xs.val / 2 ^ limbOffset i.val % 2 ^ limbWidth i.val ⦄ := by
  have U64size : U64.size = 2 ^ 64 := by simp [U64.size_def, U64.numBits]
  unfold Fe4.new.closure.Insts.CoreOpsFunctionFnPairShared1ArrayU644UsizeI32.call
  step*
  · have ho : offset.val = limbOffset i.val := by rw [offset_post]; exact limb_offsets_val _ hi _
    have hw : word.val = i3.val := by
      rw [word_post, UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      have := usize_ge4
      rw [i3_post, ho]; simp only [limbOffset]; omega
    rw [hw, i3_post, ho]; simp only [limbOffset]; simp; omega
  · have ho : offset.val = limbOffset i.val := by rw [offset_post]; exact limb_offsets_val _ hi _
    have hw : word.val = limbOffset i.val / 64 := by
      rw [word_post, UScalar.cast_val_eq]
      rw [Nat.mod_eq_of_lt]
      · rw [i3_post, ho]
      · have := usize_ge4
        rw [i3_post, ho]; simp only [limbOffset]; omega
    have h1 : i1.val = i.val := by
      rw [i1_post, UScalar.cast_val_eq]; simp; omega
    have hb : bits.val = limbWidth i.val := by
      rw [bits_post, i2_post, UScalar.val_and, h1]; simp [limbWidth, Nat.and_one_is_mod]
    have hs : shift.val = limbOffset i.val % 64 := by rw [shift_post, ho]
    have hxl : xs.length = 4 := by simp
    have hbl : bits.val < 64 := by rw [hb]; simp only [limbWidth]; omega
    split
    · rename_i hgt
      have hgt' : limbOffset i.val % 64 + limbWidth i.val > 64 := by
        have : i5.val > 64 := hgt
        omega
      step as ⟨j1, hj1⟩
      have hbnd : j1.val < xs.length := by
        rw [hxl, hj1, hw]; simp only [limbOffset, limbWidth] at hgt' ⊢; omega
      step as ⟨j2, hj2⟩
      step as ⟨j3, hj3, hj3'⟩
      have hj3l : j3.val < 64 := by rw [hj3, hs]; simp only [limbOffset, limbWidth] at hgt' ⊢; omega
      step as ⟨j4, hj4, hj4'⟩
      step as ⟨j6, hj6, hj6'⟩
      have h6 : j6.val = 2 ^ limbWidth i.val := by
        rw [hj6, Nat.shiftLeft_eq, one_mul, U64size, ← hb]
        exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hbl)
      have h6' : 1 ≤ j6.val := by rw [h6]; exact Nat.one_le_two_pow
      step*
      have h4 : i4.val < 2 ^ 64 := i4.bv.isLt
      have hor : (v ||| j4).val = i4.val / 2 ^ shift.val + j2.val % 2 ^ shift.val * 2 ^ j3.val := by
        rw [UScalar.val_or, v_post, hj4, U64size, Nat.shiftRight_eq_div_pow, or_shl _ _ j3.val shift.val (by omega)]
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, show j3.val + shift.val = 64 by omega]
        exact h4
      change (UScalar.hcast IScalarTy.I32 i8).bv.toNat = _
      rw [UScalar.hcast_bv_eq, BitVec.toNat_setWidth]
      change i8.val % 2 ^ 32 = _
      rw [i8_post, UScalar.val_and, hor, i7_post, h6, Nat.and_two_pow_sub_one_eq_mod, i4_post, hj2, getElem_nv,
        getElem_nv, wordsNat_nv]
      simp only [hj1, hw, hj3, hs]
      exact cross (nv xs) (fun j _ => nv_lt xs j) i.val hi hgt'
    · rename_i hgt
      have hgt' : ¬ limbOffset i.val % 64 + limbWidth i.val > 64 := by
        intro h; apply hgt
        show i5.val > 64
        omega
      have h1le : ∀ j6 : U64, j6.val = 1 <<< bits.val % U64.size → 1 ≤ j6.val := by
        intro j6 hj6
        rw [hj6, Nat.shiftLeft_eq, one_mul, U64size, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hbl)]
        exact Nat.one_le_two_pow
      step*
      · exact h1le _ i6_post
      · have h6 : i6.val = 2 ^ limbWidth i.val := by
          rw [i6_post, Nat.shiftLeft_eq, one_mul, U64size, ← hb]
          exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hbl)
        change (UScalar.hcast IScalarTy.I32 i8).bv.toNat = _
        rw [UScalar.hcast_bv_eq, BitVec.toNat_setWidth]
        change i8.val % 2 ^ 32 = _
        rw [i8_post, UScalar.val_and, i7_post, h6, Nat.and_two_pow_sub_one_eq_mod, v_post, Nat.shiftRight_eq_div_pow,
          i4_post, getElem_nv, wordsNat_nv]
        simp only [hw, hs]
        exact nocross (nv xs) (fun j _ => nv_lt xs j) i.val hi hgt'

attribute [local step] limb_call_spec

/-- `new`'s limb `t` of word array `k`. -/
def nmodel (x : Std.Array (Std.Array U64 4#usize) 4#usize) (k t : Nat) : Nat :=
  wordsNat (x.val[k]!).val / 2 ^ limbOffset t % 2 ^ limbWidth t

theorem new_loop_spec (x : Std.Array (Std.Array U64 4#usize) 4#usize) (it : core.ops.range.Range Usize)
    (out : Std.Array core.core_arch.x86.__m256i 5#usize) (hle : it.start.val ≤ 5) (hend : it.end.val = 5)
    (hout : ∀ k < 4, ∀ t < 10, t / 2 < it.start.val → L32 (vecsA out (t / 2)) (limbLane k t) = nmodel x k t) :
    Fe4.new_loop it x out ⦃ r => ∀ k < 4, ∀ t < 10, L32 (vecsA r (t / 2)) (limbLane k t) = nmodel x k t ⦄ := by
  unfold Fe4.new_loop
  apply loop.spec_decr_nat (fun y => y.1.end.val - y.1.start.val)
    (fun y => y.1.start.val ≤ 5 ∧ y.1.end.val = 5 ∧
      ∀ k < 4, ∀ t < 10, t / 2 < y.1.start.val → L32 (vecsA y.2 (t / 2)) (limbLane k t) = nmodel x k t)
  · rintro ⟨it1, cur⟩ ⟨h1, h2, h4⟩
    simp only at h1 h2 h4 ⊢
    unfold Fe4.new_loop.body
    by_cases hlt : it1.start.val < it1.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      simp only [setr_eq]
      step*
      refine ⟨by omega, by rw [hen]; omega, ?_, by rw [hen]; omega⟩
      have hxl : x.val.length = 4 := x.property
      intro k hk t ht hts
      rw [a4_post, vecsA_set _ _ _ (by simp; omega)]
      by_cases hj : t / 2 = it1.start.val
      · simp only [hj, ↓reduceIte]
        rw [L32_setr _ _ _ _ _ _ _ _ (limbLane_lt hk t)]
        unfold nmodel
        rcases (by omega : t % 2 = 0 ∨ t % 2 = 1) with hp | hp
        · have hl : lo.val = t := by omega
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
            simp [limbLane, hp, i1_post, i2_post, i5_post, i6_post, a_post, a1_post, a2_post, a3_post, hl, hxl,
              getElem!_pos]
        · have hl : hi.val = t := by omega
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
            simp [limbLane, hp, i3_post, i4_post, i7_post, i8_post, a_post, a1_post, a2_post, a3_post, hl, hxl,
              getElem!_pos]
      · simp only [hj, ↓reduceIte]
        exact h4 k hk t ht (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      simp only [WP.spec_ok]
      intro k hk t ht
      exact h4 k hk t ht (by omega)
  · exact ⟨hle, hend, hout⟩


theorem zero_spec : low.x86_64.edwards25519_msm_avx2.ZERO ⦃ _ => True ⦄ := by
  unfold low.x86_64.edwards25519_msm_avx2.ZERO
  apply WP.spec_bind (v_spec _)
  intro _ _
  exact (WP.spec_ok _).2 trivial

theorem new_spec (x : Std.Array (Std.Array U64 4#usize) 4#usize) :
    Fe4.new x ⦃ r => ∀ k < 4, ∀ i < 10, limb (vecs r) k i = wordsNat (x.val[k]!).val / 2 ^ limbOffset i % 2 ^ limbWidth i ⦄ := by
  unfold Fe4.new
  apply WP.spec_bind zero_spec
  intro out _
  simp only [Std.bind_pure]
  apply WP.spec_mono (new_loop_spec x _ out (by simp) (by simp) (by intro k hk t ht h; simp at h))
  intro r hr k hk i hi
  exact hr k hk i hi

end rind.x86_64.Avx2Lanes
