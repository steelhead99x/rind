module
public import Rind.X86_64.Ed25519Avx2Words
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd rind.spec rind.spec.Avx2 rind.edwards

/-!
# The AVX2 `edwards25519_msm` wrapper

`low::x86_64::edwards25519_msm_avx2::edwards25519_msm` reads each point's
16 words into four coordinates (`coordinates_spec`), asserts both scalars'
top bits clear, calls `msm`, and copies its three projective coordinates
into the 12-word output (`out_copy_spec`). `edwards25519_msm_spec` proves the
output holds reduced projective coordinates `X, Y, Z` with `Z ≠ 0` of
`[b]B + [s0]P0 + [s1]P1`, for points given as reduced extended coordinates,
given `Mcdt::enter` returning (`Mcdt::enter` is opaque).
-/

namespace rind.x86_64.Avx2Lanes
open low.x86_64.edwards25519_msm_avx2 Avx2Vec Avx2Field Avx2Points Avx2Table
open rind.x86_64.Naf (nafVal nafDigit)

theorem getElem!_set' {α : Type} [Inhabited α] (l : List α) (i j : Nat) (x : α) :
    (l.set i x)[j]! = if i = j ∧ i < l.length then x else l[j]! := by
  simp only [getElem!_def, List.getElem?_set]
  split_ifs <;> first | omega | simp_all

/-- `coordinates`' output after row `i`'s words below `s`. -/
def cg (p : Std.Array U64 16#usize) (i s k j : Nat) : U64 :=
  if k < i ∨ (k = i ∧ j < s) then p.val[4 * k + j]! else 0#u64

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem coords_inner_spec (p : Std.Array U64 16#usize) (i : Usize) (hi : i.val < 4)
    (it : core.ops.range.Range Usize) (out : Std.Array (Std.Array U64 4#usize) 4#usize)
    (hle : it.start.val ≤ 4) (hend : it.end.val = 4)
    (h : ∀ k < 4, ∀ j < 4, (out.val[k]!).val[j]! = cg p i.val it.start.val k j) :
    coordinates_loop0_loop0 it p out i ⦃ r => ∀ k < 4, ∀ j < 4, (r.val[k]!).val[j]! = cg p (i.val + 1) 0 k j ⦄ := by
  unfold coordinates_loop0_loop0
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x => x.1.start.val ≤ 4 ∧ x.1.end.val = 4 ∧
      ∀ k < 4, ∀ j < 4, (x.2.val[k]!).val[j]! = cg p i.val x.1.start.val k j)
  · rintro ⟨it1, out1⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3 ⊢
    unfold coordinates_loop0_loop0.body
    by_cases hlt : it1.start.val < it1.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      step*
      refine ⟨by omega, by rw [hen]; exact h2, ?_, by rw [hen]; omega⟩
      intro k hk j hj
      have hl : out1.val.length = 4 := out1.property
      have hal : a.val.length = 4 := a.property
      rw [index_mut_back_post, a1_post, Std.Array.set_val_eq, getElem!_set', hl]
      split_ifs with hc
      · obtain ⟨rfl, -⟩ := hc
        rw [Std.Array.set_val_eq, getElem!_set', hal, a_post, ← getElem!_pos out1.val i.val (by omega)]
        split_ifs with hc2
        · rw [i3_post, ← getElem!_pos p.val i2.val (by have : p.val.length = 16 := p.property; omega), i2_post, i1_post, hc2.1]
          unfold cg
          split_ifs with hc3 <;> first | rfl | omega
        · rw [h3 _ hk j hj]
          unfold cg
          congr 1
          apply propext
          omega
      · rw [h3 k hk j hj]
        unfold cg
        congr 1
        apply propext
        omega
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      simp only [WP.spec_ok]
      intro k hk j hj
      rw [h3 k hk j hj, show it1.start.val = 4 by omega]
      simp only [cg]
      congr 1
      apply propext
      omega
  · exact ⟨hle, hend, h⟩

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem coords_outer_spec (p : Std.Array U64 16#usize)
    (it : core.ops.range.Range Usize) (out : Std.Array (Std.Array U64 4#usize) 4#usize)
    (hle : it.start.val ≤ 4) (hend : it.end.val = 4)
    (h : ∀ k < 4, ∀ j < 4, (out.val[k]!).val[j]! = cg p it.start.val 0 k j) :
    coordinates_loop0 it p out ⦃ r => ∀ k < 4, ∀ j < 4, (r.val[k]!).val[j]! = cg p 4 0 k j ⦄ := by
  unfold coordinates_loop0
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x => x.1.start.val ≤ 4 ∧ x.1.end.val = 4 ∧
      ∀ k < 4, ∀ j < 4, (x.2.val[k]!).val[j]! = cg p x.1.start.val 0 k j)
  · rintro ⟨it1, out1⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3 ⊢
    unfold coordinates_loop0.body
    by_cases hlt : it1.start.val < it1.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      apply WP.spec_bind (coords_inner_spec p it1.start (by omega) { start := 0#usize, «end» := 4#usize } out1 (by simp) (by simp) h3)
      intro out2 h4
      simp only [WP.spec_ok]
      refine ⟨by omega, by rw [hen]; exact h2, ?_, by rw [hen]; omega⟩
      rw [hst]
      exact h4
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      simp only [WP.spec_ok]
      intro k hk j hj
      rw [h3 k hk j hj, show it1.start.val = 4 by omega]
  · exact ⟨hle, hend, h⟩

theorem coordinates_spec (p : Std.Array U64 16#usize) :
    coordinates p ⦃ r => ∀ k < 4, (r.val[k]!).val = (p.val.drop (4 * k)).take 4 ⦄ := by
  unfold coordinates
  apply WP.spec_mono (coords_outer_spec p _ _ (by simp) (by simp) ?_)
  · intro r hr k hk
    have hpl : p.val.length = 16 := p.property
    have hrl : (r.val[k]!).val.length = 4 := (r.val[k]!).property
    apply List.ext_getElem (by simp [hpl]; omega)
    intro j h1 h2
    rw [← getElem!_pos (r.val[k]!).val j h1, hr k hk j (by omega), List.getElem_take, List.getElem_drop,
      ← getElem!_pos p.val (4 * k + j) (by omega)]
    simp only [cg]
    split_ifs with hc <;> first | rfl | omega
  · intro k hk j hj
    simp only [Std.Array.repeat_val, cg]
    interval_cases k <;> interval_cases j <;> rfl

/-- `edwards25519_msm`'s output after row `i`'s words below `s`. -/
def og (q : Std.Array (Std.Array U64 4#usize) 3#usize) (res : Std.Array U64 12#usize) (i s m : Nat) : U64 :=
  if m < 4 * i + s then (q.val[m / 4]!).val[m % 4]! else res.val[m]!

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem out_inner_spec (q : Std.Array (Std.Array U64 4#usize) 3#usize) (res0 : Std.Array U64 12#usize)
    (i : Usize) (hi : i.val < 3)
    (it : core.ops.range.Range Usize) (res : Std.Array U64 12#usize)
    (hle : it.start.val ≤ 4) (hend : it.end.val = 4)
    (h : ∀ m < 12, res.val[m]! = og q res0 i.val it.start.val m) :
    edwards25519_msm_loop0_loop0 it res q i ⦃ r => ∀ m < 12, r.val[m]! = og q res0 (i.val + 1) 0 m ⦄ := by
  unfold edwards25519_msm_loop0_loop0
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x => x.1.start.val ≤ 4 ∧ x.1.end.val = 4 ∧
      ∀ m < 12, x.2.val[m]! = og q res0 i.val x.1.start.val m)
  · rintro ⟨it1, res1⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3 ⊢
    unfold edwards25519_msm_loop0_loop0.body
    by_cases hlt : it1.start.val < it1.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      step*
      refine ⟨by omega, by rw [hen]; exact h2, ?_, by rw [hen]; omega⟩
      intro m hm
      have hl : res1.val.length = 12 := res1.property
      rw [a1_post, Std.Array.set_val_eq, getElem!_set', hl]
      split_ifs with hc
      · obtain ⟨hc1, -⟩ := hc
        subst hc1
        rw [i1_post, a_post]
        simp only [← getElem!_pos]
        unfold og
        split_ifs with hc2
        · rw [i3_post, i2_post, show (4 * i.val + it1.start.val) / 4 = i.val by omega,
            show (4 * i.val + it1.start.val) % 4 = it1.start.val by omega]
        · omega
      · rw [h3 m hm]
        unfold og
        split_ifs <;> first | rfl | omega
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      simp only [WP.spec_ok]
      intro m hm
      rw [h3 m hm, show it1.start.val = 4 by omega]
      unfold og
      split_ifs <;> first | rfl | omega
  · exact ⟨hle, hend, h⟩

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem out_outer_spec (q : Std.Array (Std.Array U64 4#usize) 3#usize) (res0 : Std.Array U64 12#usize)
    (it : core.ops.range.Range Usize) (res : Std.Array U64 12#usize)
    (hle : it.start.val ≤ 3) (hend : it.end.val = 3)
    (h : ∀ m < 12, res.val[m]! = og q res0 it.start.val 0 m) :
    edwards25519_msm_loop0 it res q ⦃ r => ∀ m < 12, r.val[m]! = og q res0 3 0 m ⦄ := by
  unfold edwards25519_msm_loop0
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x => x.1.start.val ≤ 3 ∧ x.1.end.val = 3 ∧
      ∀ m < 12, x.2.val[m]! = og q res0 x.1.start.val 0 m)
  · rintro ⟨it1, res1⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3 ⊢
    unfold edwards25519_msm_loop0.body
    by_cases hlt : it1.start.val < it1.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      apply WP.spec_bind (out_inner_spec q res0 it1.start (by omega) { start := 0#usize, «end» := 4#usize } res1
        (by simp) (by simp) h3)
      intro res2 h4
      simp only [WP.spec_ok]
      refine ⟨by omega, by rw [hen]; exact h2, ?_, by rw [hen]; omega⟩
      rw [hst]
      exact h4
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      simp only [WP.spec_ok]
      intro m hm
      rw [h3 m hm, show it1.start.val = 3 by omega]
  · exact ⟨hle, hend, h⟩

/-- The output copy: `res`'s three 4-word chunks are `q`'s rows. -/
theorem out_copy_spec (q : Std.Array (Std.Array U64 4#usize) 3#usize) (res : Std.Array U64 12#usize) :
    edwards25519_msm_loop0 { start := 0#usize, «end» := 3#usize } res q ⦃ r =>
      ∀ c < 3, (r.val.drop (4 * c)).take 4 = (q.val[c]!).val ⦄ := by
  apply WP.spec_mono (out_outer_spec q res _ res (by simp) (by simp) ?_)
  · intro r hr c hc
    have hrl : r.val.length = 12 := r.property
    have hql : (q.val[c]!).val.length = 4 := (q.val[c]!).property
    apply List.ext_getElem (by simp [hrl]; omega)
    intro j h1 h2
    rw [List.getElem_take, List.getElem_drop, ← getElem!_pos r.val (4 * c + j) (by omega),
      hr _ (by omega), ← getElem!_pos (q.val[c]!).val j h2]
    unfold og
    split_ifs with hc2
    · rw [show (4 * c + j) / 4 = c by omega, show (4 * c + j) % 4 = j by omega]
    · omega
  · intro m hm
    unfold og
    split_ifs with hc
    · exfalso
      revert hc
      simp
    · rfl

/-- The output copy, as one list. -/
theorem out_copy_spec' (q : Std.Array (Std.Array U64 4#usize) 3#usize) (res : Std.Array U64 12#usize) :
    edwards25519_msm_loop0 { start := 0#usize, «end» := 3#usize } res q ⦃ r =>
      r.val = (q.val[0]!).val ++ (q.val[1]!).val ++ (q.val[2]!).val ⦄ := by
  apply WP.spec_mono (out_copy_spec q res)
  intro r hr
  have hrl : r.val.length = 12 := r.property
  rw [← hr 0 (by omega), ← hr 1 (by omega), ← hr 2 (by omega)]
  have e3 : (r.val.drop 8).take 4 = r.val.drop 8 := List.take_of_length_le (by simp [hrl])
  simp only [Nat.mul_zero, Nat.mul_one, show 4 * 2 = 8 from rfl, List.drop_zero, e3, List.append_assoc]
  rw [show r.val.drop 8 = (r.val.drop 4).drop 4 by rw [List.drop_drop], List.take_append_drop,
    List.take_append_drop]

/-- The number in words `4 * c` to `4 * c + 3` of `l`: a point's `c`-th coordinate. -/
def chunkNat (l : List U64) (c : Nat) : Nat := wordsNat ((l.drop (4 * c)).take 4)

theorem coords_of (p : Std.Array U64 16#usize) (x : Std.Array (Std.Array U64 4#usize) 4#usize) (P : Point dF)
    (hx : ∀ k < 4, (x.val[k]!).val = (p.val.drop (4 * k)).take 4)
    (hb : ∀ c < 4, chunkNat p.val c < 2 ^ 255)
    (he : IsExtended P (chunkNat p.val 0) (chunkNat p.val 1) (chunkNat p.val 2) (chunkNat p.val 3)) :
    Coords x P := by
  refine ⟨fun k hk => by rw [hx k hk]; exact hb k hk, ?_⟩
  rw [hx 0 (by omega), hx 1 (by omega), hx 2 (by omega), hx 3 (by omega)]
  exact he

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem edwards25519_msm_spec (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (res : Std.Array U64 12#usize) (base : Std.Array U64 4#usize)
    (scalars : Std.Array (Std.Array U64 4#usize) 2#usize) (points : Std.Array (Std.Array U64 16#usize) 2#usize)
    (token : low.x86_64.cpu.HaveAvx2) (P0 P1 : Point dF)
    (hs0 : ((scalars.val[0]!).val[3]!).val < 2 ^ 63) (hs1 : ((scalars.val[1]!).val[3]!).val < 2 ^ 63)
    (hb0 : ∀ c < 4, chunkNat (points.val[0]!).val c < 2 ^ 255)
    (he0 : IsExtended P0 (chunkNat (points.val[0]!).val 0) (chunkNat (points.val[0]!).val 1)
      (chunkNat (points.val[0]!).val 2) (chunkNat (points.val[0]!).val 3))
    (hb1 : ∀ c < 4, chunkNat (points.val[1]!).val c < 2 ^ 255)
    (he1 : IsExtended P1 (chunkNat (points.val[1]!).val 0) (chunkNat (points.val[1]!).val 1)
      (chunkNat (points.val[1]!).val 2) (chunkNat (points.val[1]!).val 3)) :
    low.x86_64.edwards25519_msm_avx2.edwards25519_msm res base scalars points token ⦃ r =>
      let Q := (wordsNat (base.val.take 2) : Int) • basePoint +
        (wordsNat (base.val.drop 2) : Int) • ((2 ^ 128 : Nat) • basePoint) +
        (wordsNat (scalars.val[0]!).val : Int) • P0 + (wordsNat (scalars.val[1]!).val : Int) • P1
      (∀ c < 3, chunkNat r.val c < p25519) ∧ (chunkNat r.val 2 : Fp) ≠ 0 ∧
        (chunkNat r.val 0 : Fp) = chunkNat r.val 2 * Q.1.1 ∧
        (chunkNat r.val 1 : Fp) = chunkNat r.val 2 * Q.1.2 ⦄ := by
  unfold low.x86_64.edwards25519_msm_avx2.edwards25519_msm
  have hsh : ∀ x : U64, x.val < 2 ^ 63 → x >>> 63#i32 ⦃ y => y = 0#u64 ⦄ := by
    intro x hx
    step as ⟨y, hy, hy1⟩
    apply UScalar.eq_of_val_eq
    rw [hy, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hx]
    rfl
  step as ⟨a, ha⟩
  step as ⟨i, hi⟩
  rw [← getElem!_pos] at ha
  subst ha
  rw [← getElem!_pos] at hi
  subst hi
  step with hsh _ hs0 as ⟨i1, hi1⟩
  step
  step as ⟨a1, ha1⟩
  step as ⟨i2, hi2⟩
  rw [← getElem!_pos] at ha1
  subst ha1
  rw [← getElem!_pos] at hi2
  subst hi2
  step with hsh _ hs1 as ⟨i3, hi3⟩
  step
  step as ⟨a2, ha2⟩
  rw [← getElem!_pos] at ha2
  subst ha2
  step with coordinates_spec as ⟨a3, h3⟩
  step as ⟨a4, ha4⟩
  rw [← getElem!_pos] at ha4
  subst ha4
  step with coordinates_spec as ⟨a5, h5⟩
  apply WP.spec_bind (msm_spec new_spec split_spec hmcdt base scalars (Std.Array.make 2#usize [a3, a5] rfl) P0 P1
    (by simpa only [Std.Array.make_val, List.getElem!_cons_zero] using coords_of _ a3 P0 h3 hb0 he0)
    (by simpa only [Std.Array.make_val, List.getElem!_cons_succ, List.getElem!_cons_zero] using
      coords_of _ a5 P1 h5 hb1 he1))
  intro q hq
  apply WP.spec_mono (out_copy_spec q res)
  intro r hr
  obtain ⟨hlt, hz, hx, hy⟩ := hq
  unfold chunkNat
  refine ⟨fun c hc => by rw [hr c hc]; exact hlt c hc, ?_⟩
  rw [hr 0 (by omega), hr 1 (by omega), hr 2 (by omega)]
  exact ⟨hz, hx, hy⟩

end rind.x86_64.Avx2Lanes
