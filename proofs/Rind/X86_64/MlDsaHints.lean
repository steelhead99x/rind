module
public import Rind.X86_64.MlDsaPack
public import Rind.MlDsaHints
@[expose] public section

/-!
# ML-DSA's hints on x86_64

`hints_valid` accepts just the encodings `HintBitUnpack` does (`HintsOk`,
`hints_valid_spec`), and `unpack_hints` then reads polynomial `i` of the hints
it returns (`hintVec`, `unpack_hints_spec`).
-/

open Aeneas Aeneas.Std Result VG.Spec.MlDsa rind.spec rind.spec.mldsa

namespace rind.x86_64

namespace MlDsaHints

open MlKemCoding MlDsaRoutines MlDsaPack

/-- A counted loop whose start may pass its end, which then stops at once. -/
theorem range_loop_gen {σ τ : Type} (e : ℕ) (inv : ℕ → σ → Prop) (post : τ → Prop)
    (body : core.ops.range.Range Usize × σ → Result (ControlFlow (core.ops.range.Range Usize × σ) τ))
    (hbody : ∀ (it : core.ops.range.Range Usize) (s : σ), it.end.val = e → inv it.start.val s →
      body (it, s) ⦃ r => match r with
        | .done y => post y
        | .cont x => x.1.end.val = e ∧ x.1.start.val = it.start.val + 1 ∧ it.start.val < e ∧
            inv x.1.start.val x.2 ⦄)
    (it : core.ops.range.Range Usize) (s : σ) (he : it.end.val = e) (hinv : inv it.start.val s) :
    loop body (it, s) ⦃ y => post y ⦄ := by
  apply loop.spec_decr_nat (fun x => e - x.1.start.val)
    (fun x => x.1.end.val = e ∧ inv x.1.start.val x.2)
  · rintro ⟨it, s⟩ ⟨he, hinv⟩
    apply WP.spec_mono (hbody it s he hinv)
    rintro (x | y) h
    · obtain ⟨h1, h2, h3, h4⟩ := h
      exact ⟨⟨h1, h4⟩, by simp only; omega⟩
    · exact h
  · exact ⟨he, hinv⟩

/-- A hint byte, as FIPS 204 reads it. -/
theorem bv_getD (l : List U8) (t : ℕ) : ((bv l).getD t 0).toNat = (l[t]!).val := by
  unfold bv
  by_cases ht : t < l.length
  · rw [List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map, getElem!_pos l t ht]
    rfl
  · rw [List.getD_eq_default _ _ (by simpa using ht), List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_none (by omega)]
    rfl

theorem hcnt_eq (l : List U8) (ω i : ℕ) : hcnt (bv l) ω i = (l[ω + i]!).val := bv_getD l (ω + i)

/-- `hints_valid`'s inner loop clears `valid` at an index that does not
increase. -/
theorem inner_spec (hints : Slice U8) (old new : ℕ) (iter : core.ops.range.Range Usize) (valid : Bool)
    (hs : iter.start.val = old + 1) (he : iter.end.val = new) (hn : new ≤ hints.length) :
    mid.mldsa.hints_valid_loop0_loop0 iter hints valid ⦃ v => v = true ↔ (valid = true ∧
      ∀ u, old < u → u < new → (hints.val[u - 1]!).val < (hints.val[u]!).val) ⦄ := by
  unfold mid.mldsa.hints_valid_loop0_loop0
  apply range_loop_gen new (fun j (v : Bool) => old + 1 ≤ j ∧ (v = true ↔ (valid = true ∧
      ∀ u, old < u → u < j → u < new → (hints.val[u - 1]!).val < (hints.val[u]!).val))) _ _ _ iter valid he
    ⟨by omega, by rw [hs]; constructor <;> intro h <;> simp_all⟩
  rintro it v he' ⟨hj, hinv⟩
  unfold mid.mldsa.hints_valid_loop0_loop0.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hlen : hints.val.length = hints.length := rfl
    step*
    all_goals rename_i hge
    all_goals have e1 : i1.val = (hints.val[it.start.val - 1]!).val := (by
        rw [i1_post, ← getElem!_pos hints.val _ (by omega), i_post])
    all_goals have e2 : i2.val = (hints.val[it.start.val]!).val := (by
        rw [i2_post, ← getElem!_pos hints.val _ (by omega)])
    · refine ⟨by rw [he1]; exact he', hst, by omega, by omega, ?_⟩
      simp only [Bool.false_eq_true, false_iff, not_and, not_forall, not_lt]
      intro _
      exact ⟨it.start.val, by omega, by omega, by omega, by rw [← e1, ← e2]; exact hge⟩
    · refine ⟨by rw [he1]; exact he', hst, by omega, by omega, ?_⟩
      rw [hinv, hst]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun u hu1 hu2 hu3 => ?_⟩
        by_cases hu : u = it.start.val
        · subst hu; rw [← e1, ← e2]; simpa using hge
        · exact h2 u hu1 (by omega) hu3
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun u hu1 hu2 hu3 => h2 u hu1 (by omega) hu3⟩
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    rw [hinv]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun u hu1 hu2 => h2 u hu1 (by omega) hu2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun u hu1 _ hu3 => h2 u hu1 hu3⟩

theorem increasing_iff (l : List U8) (ω i : ℕ) : Increasing (bv l) ω i ↔
    ∀ u, hprev (bv l) ω i < u → u < hcnt (bv l) ω i → (l[u - 1]!).val < (l[u]!).val := by
  unfold Increasing
  simp only [bv_getD]

/-- `hints_valid`'s first loop: each count checked, and each polynomial's
indices, until a count fails. -/
theorem outer_spec {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (OM : Usize)
    (hO : P.OMEGA = ok OM) (hints : Slice U8) (k : ℕ) (hlen : hints.length = OM.val + k)
    (iter : core.ops.range.Range Usize) (he : iter.end.val = k) (hs : iter.start.val = 0) :
    mid.mldsa.hints_valid_loop0 P iter hints true 0#usize ⦃ r =>
      (r.1 = true ↔ ∀ i < k, CountsOk (bv hints.val) OM.val i ∧ Increasing (bv hints.val) OM.val i) ∧
      (r.1 = true → r.2.val = hprev (bv hints.val) OM.val k) ⦄ := by
  unfold mid.mldsa.hints_valid_loop0
  have hloop := range_loop' (σ := Bool × Usize) k
    (fun a s => s.2.val = hprev (bv hints.val) OM.val a ∧
      (s.1 = true ↔ ∀ i < a, Increasing (bv hints.val) OM.val i) ∧
      ∀ i < a, CountsOk (bv hints.val) OM.val i)
    (fun (r : Bool × Usize) =>
      (r.1 = true ↔ ∀ i < k, CountsOk (bv hints.val) OM.val i ∧ Increasing (bv hints.val) OM.val i) ∧
      (r.1 = true → r.2.val = hprev (bv hints.val) OM.val k))
    (fun x => mid.mldsa.hints_valid_loop0.body P hints x.1 x.2.1 x.2.2) ?_ iter (true, 0#usize) he
    (by omega) ⟨by rw [hs]; rfl, by rw [hs]; simp, by rw [hs]; intro i hi; omega⟩
  · apply WP.spec_mono hloop
    intro r hr
    exact hr
  · rintro it ⟨valid, old⟩ he' hs' ⟨h1, h2, h3⟩
    simp only at h1 h2 h3 ⊢
    unfold mid.mldsa.hints_valid_loop0.body
    step as ⟨o', it1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      have hl : hints.val.length = hints.length := rfl
      simp only [hO, bind_ok]
      step*
      have hc : hcnt (bv hints.val) OM.val it.start.val = i3.val := by
        rw [hcnt_eq, i3_post, ← getElem!_pos hints.val _ (by omega), i2_post]
      have hnew : (core.convert.num.FromUsizeU8.from i3).val = i3.val :=
        core.convert.num.FromUsizeU8.from_val_eq i3
      simp only [lift, bind_ok]
      split_ifs with hlt1 hgt
      · simp only [WP.spec_ok]
        refine ⟨?_, fun h => by cases h⟩
        simp only [Bool.false_eq_true, false_iff, not_forall, not_and]
        exact ⟨it.start.val, by omega, fun hc' => by
          unfold CountsOk at hc'; rw [hc] at hc'; rw [← h1] at hc'
          have : (core.convert.num.FromUsizeU8.from i3).val < old.val := hlt1
          omega⟩
      · simp only [WP.spec_ok]
        refine ⟨?_, fun h => by cases h⟩
        simp only [Bool.false_eq_true, false_iff, not_forall, not_and]
        exact ⟨it.start.val, by omega, fun hc' => by
          unfold CountsOk at hc'; rw [hc] at hc'
          have : (core.convert.num.FromUsizeU8.from i3).val > OM.val := hgt
          omega⟩
      · have hle1 : old.val ≤ i3.val := by
          have : ¬ (core.convert.num.FromUsizeU8.from i3).val < old.val := hlt1
          omega
        have hle2 : i3.val ≤ OM.val := by
          have : ¬ (core.convert.num.FromUsizeU8.from i3).val > OM.val := hgt
          omega
        step as ⟨i4, hi4⟩
        step with inner_spec hints old.val i3.val { start := i4, «end» := core.convert.num.FromUsizeU8.from i3 } valid
          hi4 hnew (by omega) as ⟨valid1, hv1⟩
        refine ⟨by rw [he1]; exact he', hst, by omega, by rw [hst, hnew]; exact hc.symm, ?_, ?_⟩
        · rw [hst, hv1, h2]
          constructor
          · rintro ⟨g1, g2⟩ i hi
            by_cases hia : i = it.start.val
            · subst hia
              rw [increasing_iff]
              intro u hu1 hu2
              rw [h1] at g2
              exact g2 u hu1 (by rw [hc] at hu2; exact hu2)
            · exact g1 i (by omega)
          · intro g
            refine ⟨fun i hi => g i (by omega), fun u hu1 hu2 => ?_⟩
            have := (increasing_iff _ _ _).1 (g it.start.val (by omega)) u (by rw [← h1]; exact hu1)
              (by rw [hc]; exact hu2)
            exact this
        · rw [hst]
          intro i hi
          by_cases hia : i = it.start.val
          · subst hia
            unfold CountsOk
            rw [hc, ← h1]
            exact ⟨hle1, hle2⟩
          · exact h3 i (by omega)
    · obtain ⟨rfl, hst⟩ := ho
      simp only [WP.spec_ok]
      have : it.start.val = k := by omega
      rw [this] at h1 h2 h3
      exact ⟨by rw [h2]; exact ⟨fun h i hi => ⟨h3 i hi, h i hi⟩, fun h i hi => (h i hi).2⟩, fun _ => h1⟩

/-- `hints_valid`'s second loop clears `valid` at a nonzero padding byte. -/
theorem pad_spec (hints : Slice U8) (old e : ℕ) (iter : core.ops.range.Range Usize) (valid : Bool)
    (hs : iter.start.val = old) (he : iter.end.val = e) (hn : e ≤ hints.length) :
    mid.mldsa.hints_valid_loop1 iter hints valid ⦃ v => v = true ↔ (valid = true ∧
      ∀ t, old ≤ t → t < e → (hints.val[t]!).val = 0) ⦄ := by
  unfold mid.mldsa.hints_valid_loop1
  apply range_loop_gen e (fun j (v : Bool) => old ≤ j ∧ (v = true ↔ (valid = true ∧
      ∀ t, old ≤ t → t < j → t < e → (hints.val[t]!).val = 0))) _ _ _ iter valid he
    ⟨by omega, by rw [hs]; constructor <;> intro h <;> simp_all⟩
  rintro it v he' ⟨hj, hinv⟩
  unfold mid.mldsa.hints_valid_loop1.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hlen : hints.val.length = hints.length := rfl
    step*
    all_goals rename_i hne
    all_goals have e1 : i.val = (hints.val[it.start.val]!).val := (by
        rw [i_post, ← getElem!_pos hints.val _ (by omega)])
    · refine ⟨by rw [he1]; exact he', hst, by omega, by omega, ?_⟩
      simp only [Bool.false_eq_true, false_iff, not_and, not_forall]
      intro _
      refine ⟨it.start.val, by omega, by omega, by omega, ?_⟩
      rw [← e1]
      simp only [bne_iff_ne, ne_eq] at hne
      exact fun h0 => hne (UScalar.eq_of_val_eq (by rw [h0]; rfl))
    · refine ⟨by rw [he1]; exact he', hst, by omega, by omega, ?_⟩
      rw [hinv, hst]
      have hz : i.val = 0 := by
        simp only [bne_iff_ne, ne_eq, not_not] at hne; rw [hne]; rfl
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun t ht1 ht2 ht3 => ?_⟩
        by_cases ht : t = it.start.val
        · rw [ht, ← e1]; exact hz
        · exact h2 t ht1 (by omega) ht3
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun t ht1 ht2 ht3 => h2 t ht1 (by omega) ht3⟩
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    rw [hinv]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun t ht1 ht2 => h2 t ht1 (by omega) ht2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun t ht1 _ ht3 => h2 t ht1 ht3⟩

theorem bv_getD_eq_zero (l : List U8) (t : ℕ) : (bv l).getD t 0 = 0 ↔ (l[t]!).val = 0 := by
  rw [← bv_getD l t]
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact BitVec.eq_of_toNat_eq (by rw [h]; rfl)

/-- `hints_valid` accepts just the encodings FIPS 204's `HintBitUnpack` does. -/
theorem hints_valid_spec {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (K OM : Usize)
    (hK : P.K = ok K) (hO : P.OMEGA = ok OM) (hints : Slice U8) (hlen : hints.length = OM.val + K.val) :
    mid.mldsa.hints_valid P hints ⦃ v => v = true ↔ HintsOk (bv hints.val) OM.val K.val ⦄ := by
  unfold mid.mldsa.hints_valid
  simp only [hK, bind_ok]
  step with outer_spec P OM hO hints K.val hlen { start := 0#usize, «end» := K } rfl rfl
    as ⟨valid, old, hv, hold⟩
  split
  · rename_i hvt
    simp only [hO, bind_ok]
    have hold' := hold hvt
    step with pad_spec hints old.val OM.val { start := old, «end» := OM } valid rfl rfl (by omega)
      as ⟨v, hv'⟩
    rw [hv', hold', HintsOk, ← hv]
    simp only [hvt, true_and, bv_getD_eq_zero]
  · rename_i hvf
    simp only [WP.spec_ok]
    constructor
    · intro h; exact absurd h hvf
    · intro hk; exact absurd (hv.2 hk.1) hvf

theorem lists_succ (y : List Byte) (a b j : ℕ) (hab : a ≤ b) :
    lists y a (b + 1) j = (lists y a b j || (y.getD b 0).toNat == j) := by
  simp only [lists, show b + 1 - a = (b - a) + 1 by omega, List.range'_concat, List.any_append,
    show a + 1 * (b - a) = b by omega]
  simp

theorem zero_get (j : ℕ) (hj : j < 256) : low.generic.mldsa_poly.MldsaPoly.ZERO.val[j]! = 0#i32 := by
  unfold low.generic.mldsa_poly.MldsaPoly.ZERO
  rw [Std.Array.repeat_val, getElem!_pos _ _ (by rw [List.length_replicate]; exact hj),
    List.getElem_replicate]

/-- `unpack_hints`' loop sets a 1 at each index listed from `old` to before `new`. -/
theorem unpack_loop_spec (hints : Slice U8) (old new : Usize) (h : low.generic.mldsa_poly.MldsaPoly)
    (hn : new.val ≤ hints.length) (hon : old.val ≤ new.val) (hh : ∀ j < 256, h.val[j]! = 0#i32) :
    mid.mldsa.unpack_hints_loop { start := old, «end» := new } hints h ⦃ r => ∀ j < 256,
      r.val[j]! = if lists (bv hints.val) old.val new.val j then 1#i32 else 0#i32 ⦄ := by
  unfold mid.mldsa.unpack_hints_loop
  apply range_loop' (σ := low.generic.mldsa_poly.MldsaPoly) new.val
    (fun t (g : low.generic.mldsa_poly.MldsaPoly) => old.val ≤ t ∧
      ∀ j < 256, g.val[j]! = if lists (bv hints.val) old.val t j then 1#i32 else 0#i32) _ _ _
    { start := old, «end» := new } h rfl hon
    ⟨le_rfl, fun j hj => by simp [lists, hh j hj]⟩
  rintro it g he' hs' ⟨hj, hinv⟩
  unfold mid.mldsa.unpack_hints_loop.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hlen : hints.val.length = hints.length := rfl
    step as ⟨i, i_post⟩
    simp only [lift, bind_ok]
    have hi1 : (core.convert.num.FromUsizeU8.from i).val = i.val := core.convert.num.FromUsizeU8.from_val_eq i
    step as ⟨a, a_post⟩
    refine ⟨by rw [he1]; exact he', hst, by omega, by omega, fun j hj' => ?_⟩
    have e1 : i.val = (hints.val[it.start.val]!).val := by
      rw [i_post, ← getElem!_pos hints.val _ (by omega)]
    rw [hst, lists_succ _ _ _ _ hj, bv_getD, ← e1, a_post, Std.Array.set_val_eq, hi1]
    by_cases hji : i.val = j
    · rw [hji, getElem!_set_self _ _ _ (by simp; omega)]
      simp
    · rw [getElem!_set_ne _ _ _ _ hji, hinv j hj']
      simp [hji]
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = new.val := by omega
    rw [this] at hinv
    exact hinv

/-- `unpack_hints` reads polynomial `i` of the hints, as `HintBitUnpack` does. -/
theorem unpack_hints_spec {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (OM : Usize)
    (hO : P.OMEGA = ok OM) (hints : Slice U8) (k : ℕ) (hlen : hints.length = OM.val + k)
    (i : Usize) (hi : i.val < k) (hc : CountsOk (bv hints.val) OM.val i.val) :
    mid.mldsa.unpack_hints P hints i ⦃ r => ∀ j : Fin 256,
      unsigned r j = ((hintVec (bv hints.val) OM.val i.val)[j.val]!).toNat ⦄ := by
  unfold mid.mldsa.unpack_hints
  have hlen' : hints.val.length = hints.length := rfl
  split
  on_goal 1 =>
    rename_i hi0
    simp only [hO, bind_ok]
    have hov : (0#usize).val = hprev (bv hints.val) OM.val i.val := by rw [hi0]; rfl
  on_goal 2 =>
    rename_i hi0
    have hi0' : i.val ≠ 0 := hi0
    simp only [hO, bind_ok]
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    have hov : (core.convert.num.FromUsizeU8.from i4).val = hprev (bv hints.val) OM.val i.val := by
      obtain ⟨i', hi'⟩ : ∃ i', i.val = i' + 1 := ⟨i.val - 1, by omega⟩
      have hi3' : i3.val = OM.val + i' := by omega
      have hb : i3.val < hints.val.length := by omega
      rw [core.convert.num.FromUsizeU8.from_val_eq, hi']
      show _ = hcnt _ _ i'
      rw [hcnt_eq, hi4, ← getElem!_pos hints.val i3.val hb, hi3']
  all_goals
    step as ⟨j2, hj2⟩
    step as ⟨j3, hj3⟩
    simp only [lift, bind_ok]
    have hnew := core.convert.num.FromUsizeU8.from_val_eq j3
    have hb : j2.val < hints.val.length := by omega
    have e3 : j3.val = hcnt (bv hints.val) OM.val i.val := by
      rw [hcnt_eq, hj3, ← getElem!_pos hints.val j2.val hb, hj2]
    obtain ⟨hc1, hc2⟩ := hc
    refine WP.spec_mono (unpack_loop_spec hints _ _ _ (by omega) (by omega) zero_get) ?_
    intro r hr j
    unfold unsigned hintVec
    rw [hr j.val j.isLt, getElem!_pos _ j.val j.isLt, Vector.getElem_ofFn, hov, hnew, e3]
    cases lists (bv hints.val) (hprev (bv hints.val) OM.val i.val) (hcnt (bv hints.val) OM.val i.val) j.val <;>
      rfl

end MlDsaHints

end rind.x86_64
