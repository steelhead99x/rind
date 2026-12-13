module
public import Rind.X86_64.MlDsaExpand
@[expose] public section

/-!
# ML-DSA's `ExpandS` on x86_64

`expand_s` computes FIPS 204's `ExpandS` (Algorithm 33) whenever each
`RejBoundedPoly` finishes within the bytes of SHAKE256 output a bound allows.
rind squeezes two 136-byte blocks per lane and reads the first one (`η = 2`) or
both (`η = 4`) through s2n-bignum's rejection sampling (`rejEta2_axiom`,
`rejEta4_axiom`), then further blocks through the portable loop, until every
lane has 256 coefficients; each keeps `etaAccepted`'s first 256
(`rind.spec.mldsa.rejBoundedLoop_take`).
-/

open Aeneas Aeneas.Std Result VG.Spec.MlDsa rind.spec rind.spec.mldsa

namespace rind.x86_64

namespace MlDsaExpandS

open MlKemCoding MlDsaRoutines MlDsaPack MlDsaBall MlDsaExpand

/-- `r` holds the first `ctr` of `W`, all of them up to 256. -/
def FilledZ (W : List ℤ) (r : Coeffs) (ctr : ℕ) : Prop :=
  ctr = min 256 W.length ∧ ∀ k < ctr, (r.val[k]!).val = W[k]!

theorem filledZ_push (W : List ℤ) (r : Coeffs) (ctr : Usize) (x : ℤ) (v : I32) (hv : v.val = x)
    (h : FilledZ W r ctr.val) (hc : ctr.val < 256) :
    FilledZ (W ++ [x]) (r.set ctr v) (ctr.val + 1) := by
  obtain ⟨h1, h2⟩ := h
  have hW : W.length = ctr.val := by omega
  have hr : r.val.length = 256 := r.property
  refine ⟨by simp; omega, fun k hk => ?_⟩
  rw [Std.Array.set_val_eq, list_set_getElem! _ _ _ (by omega)]
  by_cases hkc : ctr.val = k
  · rw [ite_eq_left hkc, hv, getElem!_pos (W ++ [x]) k (by simp; omega)]
    simp [List.getElem_append_right (show W.length ≤ k by omega), show k - W.length = 0 by omega]
  · rw [ite_eq_right hkc, h2 k (by omega), getElem!_pos W k (by omega), getElem!_pos (W ++ [x]) k (by simp; omega),
      List.getElem_append_left]

theorem filledZ_full (W K : List ℤ) (r : Coeffs) (ctr : ℕ) (h : FilledZ W r ctr) (hc : 256 ≤ ctr) :
    FilledZ (W ++ K) r ctr := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simp; omega, fun k hk => ?_⟩
  rw [h2 k hk, getElem!_pos W k (by omega), getElem!_pos (W ++ K) k (by simp; omega),
    List.getElem_append_left]

/-- The nibbles `RejBoundedPoly` accepts for `η`: below 15 for 2, below 9 for 4. -/
def etaBound (η : ℕ) : ℕ := if η = 2 then 15 else 9

/-- `CoeffFromHalfByte`'s coefficient for an accepted nibble `t`. -/
def etaVal (η t : ℕ) : ℤ := if η = 2 then 2 - ((t % 5 : ℕ) : ℤ) else 4 - (t : ℤ)

theorem half_eta (η b : ℕ) (hη : η = 2 ∨ η = 4) :
    (coeffFromHalfByte η b).toList = if b < etaBound η then [etaVal η b] else [] := by
  rcases hη with rfl | rfl
  · by_cases h : b < 15
    · simp [coeffFromHalfByte, etaBound, etaVal, h]
    · simp [coeffFromHalfByte, etaBound, h]
  · by_cases h : b < 9
    · simp [coeffFromHalfByte, etaBound, etaVal, h]
    · simp [coeffFromHalfByte, etaBound, h]

theorem eta_map_spec (ETA t : U32) (hη : ETA.val = 2 ∨ ETA.val = 4) (ht : t.val < etaBound ETA.val) :
    low.generic.mldsa_poly.eta_map ETA t ⦃ v => v.val = etaVal ETA.val t.val ⦄ := by
  unfold low.generic.mldsa_poly.eta_map
  rcases hη with h2 | h4
  · have e : ETA = 2#u32 := UScalar.eq_of_val_eq (by rw [h2]; rfl)
    rw [ite_eq_left e]
    simp only [etaBound, etaVal, h2, ite_true] at ht ⊢
    simp only [lift, bind_ok]
    step*
    have hsz : UScalar.size .U32 = 4294967296 := by simp [UScalarTy.numBits, U32.size, U32.numBits]
    have hm : (core.num.U32.wrapping_mul 205#u32 t).val = 205 * t.val := by
      rw [core.num.U32.wrapping_mul_val_eq, hsz]
      have : (205#u32 : U32).val = 205 := rfl
      rw [this]; omega
    have hdiv : ∀ a < 15, 205 * a / 1024 = a / 5 := by decide
    have hi1 : i1.val = t.val / 5 := by
      rw [i1_post, hm, Nat.shiftRight_eq_div_pow, ← hdiv _ ht]
    have hm2 : (core.num.U32.wrapping_mul i1 5#u32).val = i1.val * 5 := by
      rw [core.num.U32.wrapping_mul_val_eq, hsz]
      have : (5#u32 : U32).val = 5 := rfl
      rw [this]; omega
    have hs : (core.num.U32.wrapping_sub t (core.num.U32.wrapping_mul i1 5#u32)).val = t.val % 5 := by
      rw [core.num.U32.wrapping_sub_val_eq, hm2, hi1, hsz]; omega
    rw [core.num.I32.wrapping_sub_val_eq, UScalar.hcast_val_eq, hs]
    have : (2#i32 : I32).val = 2 := rfl
    rw [this]
    simp only [IScalarTy.numBits, Int.bmod_def]
    split_ifs <;> omega
  · have e : ¬ ETA = 2#u32 := fun he => by rw [he] at h4; simp at h4
    rw [ite_eq_right e]
    simp only [etaBound, etaVal, h4, show ¬ (4 : ℕ) = 2 by decide, ite_false] at ht ⊢
    simp only [lift, bind_ok, WP.spec_ok]
    rw [core.num.I32.wrapping_sub_val_eq, UScalar.hcast_val_eq]
    have : (4#i32 : I32).val = 4 := rfl
    rw [this]
    simp only [IScalarTy.numBits, Int.bmod_def]
    split_ifs <;> omega

/-- Each byte's low nibble, then its high one. -/
theorem nibbles_cons (b : U8) (rest : List U8) :
    nibbles (b :: rest) = b.val % 16 :: b.val / 16 :: nibbles rest := by
  have hb : b.val < 256 := b.hBounds
  have hl : leNat (b :: rest) = b.val + 256 * leNat rest := by simp [leNat, Nat.ofDigits_cons]
  unfold nibbles
  rw [List.length_cons, show 2 * (rest.length + 1) = 2 * rest.length + 1 + 1 by ring, wordsOfNum_succ,
    wordsOfNum_succ, hl]
  have e1 : (b.val + 256 * leNat rest) % 2 ^ 4 = b.val % 16 := by omega
  have e2 : (b.val + 256 * leNat rest) / 2 ^ 4 % 2 ^ 4 = b.val / 16 := by omega
  have e3 : (b.val + 256 * leNat rest) / 2 ^ 4 / 2 ^ 4 = leNat rest := by omega
  rw [e1, e2, e3]

/-- The nibbles the routines accept, mapped to coefficients, are
`RejBoundedPoly`'s. -/
theorem nibbles_eta (η : ℕ) (hη : η = 2 ∨ η = 4) :
    ∀ bytes : List U8, ((nibbles bytes).filter (· < etaBound η)).map (etaVal η) = etaAccepted η (bv bytes)
  | [] => by simp [nibbles, s2n.wordsOfNum, etaAccepted, bv]
  | b :: rest => by
    have hb : b.val < 256 := b.hBounds
    rw [nibbles_cons, show bv (b :: rest) = b.bv :: bv rest from rfl, etaAccepted_cons, ← nibbles_eta η hη rest,
      half_eta _ _ hη, half_eta _ _ hη]
    simp only [UScalar.bv_toNat]
    by_cases h0 : b.val % 16 < etaBound η <;> by_cases h1 : b.val / 16 < etaBound η <;>
      simp [h0, h1]

theorem rejEta2Out_eq (bytes : List U8) : rejEta2Out bytes = (etaAccepted 2 (bv bytes)).take 256 := by
  rw [← nibbles_eta 2 (Or.inl rfl)]
  rfl

theorem rejEta4Out_eq (bytes : List U8) : rejEta4Out bytes = (etaAccepted 4 (bv bytes)).take 256 := by
  rw [← nibbles_eta 4 (Or.inr rfl)]
  have hb : etaBound 4 = 9 := by simp [etaBound]
  have hv : etaVal 4 = fun x : ℕ => 4 - (x : ℤ) := by funext x; simp [etaVal]
  rw [hb, hv]
  unfold rejEta4Out
  congr 1
  simp only [List.bind_eq_flatMap, List.pure_def]
  have e : ∀ l : List ℕ, List.flatMap (fun a : ℕ => [(Nat.cast a : ℤ)]) l =
      List.map (fun a : ℕ => (Nat.cast a : ℤ)) l := by
    intro l; induction l <;> simp [*]
  rw [e, List.map_map]
  rfl

theorem take_succ_bv (l : List U8) (i : ℕ) (h : i < l.length) :
    bv (l.take (i + 1)) = bv (l.take i) ++ [(l[i]!).bv] := by
  rw [getElem!_pos l i h]
  show (l.take (i + 1)).map (·.bv) = (l.take i).map (·.bv) ++ [l[i].bv]
  rw [List.take_add_one, getElem?_pos l i h]
  simp only [List.map_append, Option.toList_some, List.map_cons, List.map_nil]

theorem etaAccepted_byte (η : ℕ) (z : U8) :
    etaAccepted η [z.bv] = (coeffFromHalfByte η (z.val % 16)).toList ++ (coeffFromHalfByte η (z.val / 16)).toList := by
  simp [etaAccepted]

/-- `below t b` is 1 if `t < b` and 0 otherwise, for both below `2^31`:
the sign of `t - b` behind the barrier the proofs model as the identity. -/
theorem mldsa_below_spec (t b : U32) (ht : t.val < 2 ^ 31) (hb : b.val < 2 ^ 31) :
    low.generic.mldsa_poly.below t b ⦃ r => r.val = if t.val < b.val then 1 else 0 ⦄ := by
  unfold low.generic.mldsa_poly.below
  simp only [lift, bind_ok, low.ct.opaque, U32.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u32]
  step as ⟨r, hr, _⟩
  rw [hr, Nat.shiftRight_eq_div_pow, core.num.U32.wrapping_sub_val_eq]
  simp only [UScalar.size, UScalarTy.numBits]
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show t.val + (2 ^ 32 - b.val) = (t.val - b.val) + 2 ^ 32 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega

/-- `mldsa_below_spec` as an equation, for `simp` to rewrite with. -/
theorem mldsa_below_eq (t b : U32) (ht : t.val < 2 ^ 31) (hb : b.val < 2 ^ 31) :
    low.generic.mldsa_poly.below t b = ok (if t.val < b.val then 1#u32 else 0#u32) := by
  have h := mldsa_below_spec t b ht hb
  generalize low.generic.mldsa_poly.below t b = m at h ⊢
  cases m with
  | ret r =>
    have h' := (WP.spec_ok (p := fun r : U32 => r.val = if t.val < b.val then 1 else 0) r).mp h
    show ok r = _
    congr 1
    apply UScalar.eq_of_val_eq
    rw [h']
    split <;> rfl
  | vis e k => exact ((WP.spec_vis e k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

theorem u32_ite_one_eq_one (c : Prop) [Decidable c] : ((if c then 1#u32 else 0#u32) = 1#u32) = c := by
  by_cases h : c <;> simp [h]

/-- The portable loop adds `RejBoundedPoly`'s coefficients from byte `i` of
`buf` to `r`. -/
theorem rej_eta_loop_spec (ETA : U32) (hη : ETA.val = 2 ∨ ETA.val = 4) (bound : U32)
    (hb : bound.val = etaBound ETA.val) (W : List ℤ) (buf : Slice U8) (r : Coeffs) (ctr i : Usize)
    (hi : i.val ≤ buf.length) (hf : FilledZ (W ++ etaAccepted ETA.val (bv (buf.val.take i.val))) r ctr.val) :
    low.generic.mldsa_poly.rej_eta_loop ETA r buf bound ctr i ⦃ res =>
      FilledZ (W ++ etaAccepted ETA.val (bv buf.val)) res.2 res.1.val ⦄ := by
  have hbl : buf.val.length = buf.length := rfl
  unfold low.generic.mldsa_poly.rej_eta_loop
  refine loop_ghost (fun n (x : Coeffs × Usize × Usize) => n = x.2.2.val ∧ x.2.2.val ≤ buf.length ∧
      FilledZ (W ++ etaAccepted ETA.val (bv (buf.val.take x.2.2.val))) x.1 x.2.1.val) _ _ buf.length ?_ i.val
    (r, ctr, i) ⟨rfl, hi, hf⟩
  rintro n ⟨r, ctr, i⟩ ⟨rfl, hi, hf⟩
  simp only at hi hf ⊢
  have hrl : r.val.length = 256 := r.property
  unfold low.generic.mldsa_poly.rej_eta_loop.body
  simp only [lift, bind_ok]
  split_ifs with hc hib
  · have hc' : ctr.val < 256 := by
      have : ctr.val < (Array.to_slice r).len.val := hc
      simpa using this
    have hib' : i.val < buf.length := by
      have : i.val < buf.len.val := hib
      simpa using this
    step as ⟨z, hz⟩
    step as ⟨i5, hi5⟩
    have hzv : z = buf.val[i.val]! := by rw [hz, getElem!_pos buf.val i.val (by omega)]
    have hz8 : z.val < 256 := z.hBounds
    have hlo : (core.convert.num.FromU32U8.from (z &&& 15#u8)).val = z.val % 16 := by
      rw [core.convert.num.FromU32U8.from_val_eq, UScalar.val_and,
        show (15#u8 : U8).val = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have hhi : (core.convert.num.FromU32U8.from i5).val = z.val / 16 := by
      rw [core.convert.num.FromU32U8.from_val_eq, hi5, Nat.shiftRight_eq_div_pow]
    set E := W ++ etaAccepted ETA.val (bv (buf.val.take i.val)) with hE
    have hbd : bound.val < 2 ^ 31 := by rw [hb, etaBound]; split <;> omega
    have hlo31 : (core.convert.num.FromU32U8.from (z &&& 15#u8)).val < 2 ^ 31 := by rw [hlo]; omega
    have hhi31 : (core.convert.num.FromU32U8.from i5).val < 2 ^ 31 := by rw [hhi]; omega
    simp only [mldsa_below_eq _ _ hlo31 hbd, mldsa_below_eq _ _ hhi31 hbd, low.ct.into_public, bind_ok,
      u32_ite_one_eq_one]
    refine WP.spec_bind (Pₘ := fun p : Coeffs × Usize =>
      FilledZ (E ++ (coeffFromHalfByte ETA.val (z.val % 16)).toList) p.1 p.2.val ∧ p.2.val ≤ 256) ?_ ?_
    · split_ifs with hlt
      · have hlt' : z.val % 16 < etaBound ETA.val := by rw [← hlo, ← hb]; exact hlt
        rw [half_eta _ _ hη, ite_eq_left hlt']
        step with eta_map_spec ETA _ hη (by rw [hlo]; exact hlt') as ⟨v, hv⟩
        step as ⟨a, ha⟩
        step as ⟨c2, hc2⟩
        refine ⟨?_, by omega⟩
        rw [ha, hc2]
        exact filledZ_push _ _ _ _ _ (by rw [hv, hlo]) hf hc'
      · have hlt' : ¬ z.val % 16 < etaBound ETA.val := by rw [← hlo, ← hb]; exact hlt
        rw [half_eta _ _ hη, ite_eq_right hlt', List.append_nil]
        simp only [WP.spec_ok]
        exact ⟨hf, by omega⟩
    rintro ⟨r1, ctr1⟩ ⟨hf1, hc1⟩
    have hr1l : r1.val.length = 256 := r1.property
    refine WP.spec_bind (Pₘ := fun p : Coeffs × Usize =>
      FilledZ (E ++ (coeffFromHalfByte ETA.val (z.val % 16)).toList ++
        (coeffFromHalfByte ETA.val (z.val / 16)).toList) p.1 p.2.val) ?_ ?_
    · split_ifs with hlt hlt2
      · have hc1' : ctr1.val < 256 := by
          have : ctr1.val < (Array.to_slice r1).len.val := hlt
          simpa using this
        have hlt2' : z.val / 16 < etaBound ETA.val := by rw [← hhi, ← hb]; exact hlt2
        rw [half_eta _ (z.val / 16) hη, ite_eq_left hlt2']
        step with eta_map_spec ETA _ hη (by rw [hhi]; exact hlt2') as ⟨v, hv⟩
        step as ⟨a, ha⟩
        step as ⟨c3, hc3⟩
        rw [ha, hc3]
        exact filledZ_push _ _ _ _ _ (by rw [hv, hhi]) hf1 hc1'
      · have hlt2' : ¬ z.val / 16 < etaBound ETA.val := by rw [← hhi, ← hb]; exact hlt2
        rw [half_eta _ (z.val / 16) hη, ite_eq_right hlt2', List.append_nil]
        simp only [WP.spec_ok]
        exact hf1
      · have hc1' : 256 ≤ ctr1.val := by
          have : ¬ ctr1.val < (Array.to_slice r1).len.val := hlt
          simp at this
          omega
        simp only [WP.spec_ok]
        exact filledZ_full _ _ _ _ hf1 hc1'
    rintro ⟨r2, ctr2⟩ hf2
    step as ⟨i7, hi7⟩
    refine ⟨by omega, ?_, by omega⟩
    rw [hi7, take_succ_bv _ _ (by omega), etaAccepted_append, ← hzv, etaAccepted_byte, ← List.append_assoc,
      ← List.append_assoc, ← hE]
    exact hf2
  · simp only [WP.spec_ok]
    have hie : i.val = buf.length := by
      have : ¬ i.val < buf.len.val := hib
      simp at this; omega
    rw [hie, ← hbl, List.take_length] at hf
    exact hf
  · simp only [WP.spec_ok]
    have hc' : 256 ≤ ctr.val := by
      have : ¬ ctr.val < (Array.to_slice r).len.val := hc
      simp at this
      omega
    have hfull := filledZ_full _ (etaAccepted ETA.val (bv (buf.val.drop i.val))) _ _ hf hc'
    rwa [List.append_assoc, ← etaAccepted_append, show bv (buf.val.take i.val) ++ bv (buf.val.drop i.val) =
      bv buf.val by simp only [bv, ← List.map_append, List.take_append_drop]] at hfull

/-- The portable `rej_eta` adds `buf`'s coefficients to the ones of `W` that `r`
holds. -/
theorem generic_rej_eta_spec (ETA : U32) (hη : ETA.val = 2 ∨ ETA.val = 4) (W : List ℤ) (r : Coeffs)
    (offset : Usize) (buf : Slice U8) (hf : FilledZ W r offset.val) :
    low.generic.mldsa_poly.rej_eta ETA r offset buf ⦃ res =>
      FilledZ (W ++ etaAccepted ETA.val (bv buf.val)) res.2 res.1.val ⦄ := by
  unfold low.generic.mldsa_poly.rej_eta
  have hb : (if ETA = 2#u32 then ok 15#u32 else ok 9#u32) ⦃ b => b.val = etaBound ETA.val ⦄ := by
    split_ifs with h
    · simp only [WP.spec_ok]
      rw [h]
      rfl
    · simp only [WP.spec_ok]
      have : ETA.val ≠ 2 := fun e => h (UScalar.eq_of_val_eq (by rw [e]; rfl))
      simp [etaBound, this]
  apply WP.spec_bind hb
  intro bound hbound
  exact rej_eta_loop_spec ETA hη bound hbound W buf r offset 0#usize (by simp)
    (by simpa [bv, etaAccepted] using hf)

/-- An empty count means nothing yet. -/
theorem filledZ_zero (W : List ℤ) (r : Coeffs) (offset : Usize) (h : FilledZ W r offset.val)
    (h0 : offset.val = 0) : W = [] :=
  List.length_eq_zero_iff.mp (by have := h.1; omega)

/-- s2n-bignum's routine, from a fresh polynomial: `RejBoundedPoly`'s first 256
coefficients of `buf`. -/
theorem filledZ_asm (Out : List U8 → List ℤ) (η : ℕ) (hOut : ∀ b, Out b = (etaAccepted η (bv b)).take 256)
    (buf : List U8) (c : Usize) (r1 : Coeffs) (hc : c.val = (Out buf).length)
    (hr : ∀ k < (Out buf).length, (r1.val[k]!).val = (Out buf)[k]!) :
    FilledZ ([] ++ etaAccepted η (bv buf)) r1 c.val := by
  rw [List.nil_append, hc]
  refine ⟨by rw [hOut]; simp, fun k hk => ?_⟩
  have hk' := hk
  rw [hOut] at hk'
  rw [hr k hk, hOut, getElem!_pos _ k hk', getElem!_pos _ k (by simp at hk'; omega), List.getElem_take]

theorem rej_eta2_spec (havx : MlDsaRoutines.HasAvx2) (W : List ℤ) (r : Coeffs) (offset : Usize) (buf : Slice U8) (hf : FilledZ W r offset.val) :
    low.x86_64.mldsa.mldsa_rej_uniform_eta2_vartime r offset buf ⦃ res =>
      FilledZ (W ++ etaAccepted 2 (bv buf.val)) res.2 res.1.val ⦄ := by
  have generic := generic_rej_eta_spec 2#u32 (Or.inl rfl) W r offset buf hf
  refine rej_eta2_dispatch havx r offset buf _ (fun h0 _ c r1 hc hr => ?_)
    (by
      unfold low.generic.mldsa_poly.mldsa_rej_uniform_eta2_vartime
      exact WP.spec_bind generic fun ⟨i, a⟩ h => (WP.spec_ok (i, a)).mpr h)
  have hW := filledZ_zero W r offset hf h0
  subst hW
  exact filledZ_asm rejEta2Out 2 rejEta2Out_eq buf.val c r1 hc hr

theorem rej_eta4_spec (havx : MlDsaRoutines.HasAvx2) (W : List ℤ) (r : Coeffs) (offset : Usize) (buf : Slice U8) (hf : FilledZ W r offset.val) :
    low.x86_64.mldsa.mldsa_rej_uniform_eta4_vartime r offset buf ⦃ res =>
      FilledZ (W ++ etaAccepted 4 (bv buf.val)) res.2 res.1.val ⦄ := by
  have generic := generic_rej_eta_spec 4#u32 (Or.inr rfl) W r offset buf hf
  refine rej_eta4_dispatch havx r offset buf _ (fun h0 _ c r1 hc hr => ?_)
    (by
      unfold low.generic.mldsa_poly.mldsa_rej_uniform_eta4_vartime
      exact WP.spec_bind generic fun ⟨i, a⟩ h => (WP.spec_ok (i, a)).mpr h)
  have hW := filledZ_zero W r offset hf h0
  subst hW
  exact filledZ_asm rejEta4Out 4 rejEta4Out_eq buf.val c r1 hc hr

/-- `rej_eta` adds `buf`'s `RejBoundedPoly` coefficients to the ones of `W`
that `r` holds. -/
theorem rej_eta_spec (havx : MlDsaRoutines.HasAvx2) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (E : I32) (hE : P.ETA = ok E)
    (hEv : E.val = 2 ∨ E.val = 4) (W : List ℤ) (r : Coeffs) (offset : Usize) (buf : Slice U8)
    (hf : FilledZ W r offset.val) :
    mid.mldsa.rej_eta P r offset buf ⦃ res =>
      FilledZ (W ++ etaAccepted E.val.toNat (bv buf.val)) res.2 res.1.val ⦄ := by
  unfold mid.mldsa.rej_eta
  rw [hE, bind_ok]
  split
  · step with rej_eta2_spec havx W r offset buf hf as ⟨res, hres⟩
    exact hres
  · rename_i h
    have h4 : E.val = 4 := by
      rcases hEv with h2 | h4
      · exact absurd (IScalar.eq_of_val_eq (by rw [h2]; rfl)) h
      · exact h4
    rw [h4]
    step with rej_eta4_spec havx W r offset buf hf as ⟨res, hres⟩
    exact hres

/-! ## Seeds -/

/-- `IntegerToBytes(x, 2)` of a 16-bit `x`, as `to_le_bytes` writes it. -/
theorem le16_bytes (x : Usize) (hx : x.val < 2 ^ 16) :
    (((UScalar.cast .U16 x).bv.toLEBytes.map (@UScalar.mk UScalarTy.U8)).map (·.bv)) = integerToBytes x.val 2 := by
  have hc : (UScalar.cast .U16 x).bv.toNat = x.val := by
    rw [UScalar.bv_toNat, UScalar.cast_val_eq]; simp; omega
  rw [BitVec.toLEBytes, BitVec.toLEBytes, BitVec.toLEBytes]
  simp only [integerToBytes, List.map_cons, List.map_nil,
    List.range_succ, List.range_zero, List.nil_append, List.map_append]
  refine List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩
  · apply BitVec.eq_of_toNat_eq
    show (BitVec.setWidth 8 (UScalar.cast .U16 x).bv).toNat = (BitVec.ofNat 8 (x.val / 256 ^ 0)).toNat
    rw [BitVec.toNat_setWidth, hc, BitVec.toNat_ofNat]
    simp
  · apply BitVec.eq_of_toNat_eq
    show (BitVec.setWidth 8 (BitVec.setWidth (16 - 8) ((UScalar.cast .U16 x).bv >>> 8))).toNat =
      (BitVec.ofNat 8 (x.val / 256 ^ 1)).toNat
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hc, BitVec.toNat_ofNat]
    simp only [Nat.shiftRight_eq_div_pow]
    omega

/-- `ExpandS`'s seed for polynomial `idx`, `ρ' ‖ IntegerToBytes(idx, 2)`. -/
def seedS (rho : List Byte) (idx : ℕ) : List Byte := rho ++ integerToBytes idx 2

/-- A seed buffer with `ρ'` copied in, then the index bytes. -/
theorem seedS_bytes (A R B : List U8) (hA : A.length = 66) (hR : R.length = 64) (hB : B.length = 2) :
    bv (((A.setSlice! 0 R).setSlice! 64 B)) = bv R ++ bv B := by
  have hL1 : (A.setSlice! 0 R).length = 66 := by simp [hA]
  have hL2 : ((A.setSlice! 0 R).setSlice! 64 B).length = 66 := by simp [hL1]
  apply List.ext_getElem (by simp only [bv, List.length_map, List.length_append, hL2, hR, hB])
  intro j h1 h2
  have hj : j < 66 := by simp only [bv, List.length_map, hL2] at h1; omega
  simp only [bv]
  by_cases hj64 : j < 64
  · rw [List.getElem_append_left (by simp [hR]; omega), List.getElem_map, List.getElem_map,
      List.getElem_setSlice!_prefix _ _ _ _ ⟨by omega, by omega⟩,
      List.getElem_setSlice!_middle _ _ _ _ ⟨by omega, by simp [hR]; omega, by omega⟩]
    simp
  · rw [List.getElem_append_right (by simp [hR]; omega), List.getElem_map, List.getElem_map,
      List.getElem_setSlice!_middle _ _ _ _ ⟨by omega, by simp [hB]; omega, by omega⟩]
    simp [hR]

/-- The seeds loop writes each lane's seed. -/
theorem seeds_loop_spec (rho : Std.Array U8 64#usize) (done1 : Usize) (hd : done1.val ≤ 64)
    (iter : core.ops.range.Range Usize) (he : iter.end.val = 8) (hs : iter.start.val = 0)
    (seeds : Std.Array (Std.Array U8 66#usize) 8#usize) :
    mid.mldsa.expand_s_loop0_loop0 iter rho done1 seeds ⦃ r =>
      ∀ n < 8, bv (r.val[n]!).val = seedS (bv rho.val) (done1.val + n) ⦄ := by
  unfold mid.mldsa.expand_s_loop0_loop0
  apply range_loop' (σ := Std.Array (Std.Array U8 66#usize) 8#usize) 8
    (fun t (g : Std.Array (Std.Array U8 66#usize) 8#usize) =>
      ∀ n < t, bv (g.val[n]!).val = seedS (bv rho.val) (done1.val + n)) _ _ _
    iter seeds he (by omega) (by rw [hs]; intro n hn; omega)
  rintro it g he' hs' hinv
  unfold mid.mldsa.expand_s_loop0_loop0.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    step*
    refine ⟨by rw [he1]; exact he', hst, by omega, fun n hn => ?_⟩
    have hgl : g.val.length = 8 := g.property
    rw [index_mut_back2_post, Std.Array.set_val_eq, list_set_getElem! _ _ _ (by
      rw [index_mut_back_post, Std.Array.set_val_eq, List.length_set, hgl]; omega)]
    by_cases hn' : it.start.val = n
    · rw [ite_eq_left hn']
      subst hn'
      have ha2 : a2 = index_mut_back1 s2 := by
        rw [a2_post, index_mut_back_post]; simp
      have hv : (index_mut_back3 s5).val = (a.val.setSlice! 0 rho.val).setSlice! 64 a3.val := by
        rw [s3_post2, ha2, s_post2, s2_post, s1_post, s5_post, s4_post]; simp
      rw [hv, seedS_bytes _ _ _ a.property rho.property a3.property, a3_post, i1_post, seedS]
      congr 1
      rw [← i_post]
      exact le16_bytes i (by omega)
    · rw [ite_eq_right hn', index_mut_back_post, Std.Array.set_val_eq, list_set_getElem! _ _ _ (by rw [hgl]; omega),
        ite_eq_right hn']
      exact hinv n (by omega)
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = 8 := by omega
    rw [this] at hinv
    exact hinv

/-! ## SHAKE256's output, block by block -/

theorem shake256_take (M : List Byte) (m n : ℕ) (h : m ≤ n) :
    (rind.spec.shake256 M n).take m = rind.spec.shake256 M m := by
  unfold rind.spec.shake256 sponge
  exact squeeze_take _ _ _ _ h

theorem length_shake256 (M : List Byte) (n : ℕ) : (rind.spec.shake256 M n).length = n :=
  length_sponge _ _ _ _

/-- Further output's coefficients follow the first `a` bytes'. -/
theorem eta_extend (η : ℕ) (M : List Byte) (a b : ℕ) (hab : a ≤ b) :
    etaAccepted η (rind.spec.shake256 M a) ++ etaAccepted η ((rind.spec.shake256 M b).drop a) =
      etaAccepted η (rind.spec.shake256 M b) := by
  conv_rhs => rw [← List.take_append_drop a (rind.spec.shake256 M b)]
  rw [shake256_take M a b hab, etaAccepted_append]

/-- A lane's polynomial and count, after `c` bytes of SHAKE256's output on `M`. -/
def LaneS (η : ℕ) (M : List Byte) (c : ℕ) (p : Coeffs) (f : Usize) : Prop :=
  FilledZ (etaAccepted η (rind.spec.shake256 M c)) p f.val

theorem block_spec : mid.mldsa.expand_s.BLOCK ⦃ b => b.val = 136 ⦄ := by
  unfold mid.mldsa.expand_s.BLOCK mid.sha3.SHAKE_256_R_BYTES
  step*

/-! ## The first block or two per lane -/

/-- The first loop reads each lane's first `first` bytes into its polynomial. -/
theorem first_loop_spec (havx : MlDsaRoutines.HasAvx2) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (E : I32) (hE : P.ETA = ok E)
    (hEv : E.val = 2 ∨ E.val = 4) (M : ℕ → List Byte) (done1 count first : Usize) (hcount : count.val ≤ 8)
    (hfirst : first.val ≤ 272) (buf : Std.Array (Std.Array U8 272#usize) 8#usize)
    (hbuf : ∀ n < count.val, bv (buf.val[n]!).val = rind.spec.shake256 (M n) 272)
    (s : Slice Coeffs) (hs : done1.val + count.val ≤ s.length) (filled : Std.Array Usize 8#usize) :
    mid.mldsa.expand_s_loop0_loop1 P { start := 0#usize, «end» := count } s first done1 buf filled ⦃ r =>
      r.1.length = s.length ∧
      (∀ idx, (idx < done1.val ∨ done1.val + count.val ≤ idx) → r.1.val[idx]! = s.val[idx]!) ∧
      ∀ n < count.val, LaneS E.val.toNat (M n) first.val (r.1.val[done1.val + n]!) (r.2.val[n]!) ⦄ := by
  unfold mid.mldsa.expand_s_loop0_loop1
  have hsl : s.val.length = s.length := rfl
  apply range_loop' (σ := Slice Coeffs × Std.Array Usize 8#usize) count.val
    (fun t (g : Slice Coeffs × Std.Array Usize 8#usize) => g.1.length = s.length ∧
      (∀ idx, (idx < done1.val ∨ done1.val + count.val ≤ idx) → g.1.val[idx]! = s.val[idx]!) ∧
      ∀ n < t, LaneS E.val.toNat (M n) first.val (g.1.val[done1.val + n]!) (g.2.val[n]!))
    _ _ _ { start := 0#usize, «end» := count } (s, filled) rfl (by simp)
    ⟨rfl, fun _ _ => rfl, fun n hn => by simp at hn⟩
  rintro it ⟨g, f⟩ he' hs' ⟨hgl, hun, hinv⟩
  unfold mid.mldsa.expand_s_loop0_loop1.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hgl' : g.val.length = s.length := hgl
    have hfl : f.val.length = 8 := f.property
    step as ⟨i, hi⟩
    step as ⟨mp, back, hmp, hback⟩
    step as ⟨a, ha⟩
    step as ⟨s1, hs1, hs1l⟩
    step with rej_eta_spec havx P E hE hEv [] mp 0#usize s1 ⟨by simp, fun k hk => by simp at hk⟩ as ⟨i1, mp1, hf1⟩
    step as ⟨a1, ha1⟩
    have ha' : a = buf.val[it.start.val]! := by
      rw [ha, getElem!_pos buf.val _ (by simp; omega)]
    have hs1v : bv s1.val = rind.spec.shake256 (M it.start.val) first.val := by
      rw [hs1, Std.Array.val_to_slice, ha']
      rw [← shake256_take _ _ 272 hfirst, ← hbuf it.start.val (by omega)]
      simp only [bv, List.slice, Nat.sub_zero, List.drop_zero, List.map_take]
    rw [List.nil_append, hs1v] at hf1
    refine ⟨by rw [he1]; exact he', hst, by omega, ?_, ?_, ?_⟩
    · rw [hback]
      simp [Slice.length, hgl']
    · intro idx hidx
      rw [hback, Slice.set_val_eq, list_set_getElem! _ _ _ (by omega), ite_eq_right (by omega)]
      exact hun idx hidx
    · intro n hn
      rw [hback, Slice.set_val_eq, list_set_getElem! _ _ _ (by omega), ha1, Std.Array.set_val_eq,
        list_set_getElem! _ _ _ (by omega)]
      by_cases hnt : it.start.val = n
      · subst hnt
        have c2 : i.val = done1.val + it.start.val := hi
        rw [ite_eq_left c2, ite_eq_left rfl]
        exact hf1
      · have c2 : i.val ≠ done1.val + n := by omega
        rw [ite_eq_right c2, ite_eq_right hnt]
        exact hinv n (by omega)
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have hend : it.start.val = count.val := by omega
    rw [hend] at hinv
    exact ⟨hgl, hun, hinv⟩

/-! ## The second block of an `η = 2` lane -/

/-- The copy loop takes each lane's second squeezed block. -/
theorem copy_loop_spec (buf : Std.Array (Std.Array U8 272#usize) 8#usize)
    (iter : core.ops.range.Range Usize) (he : iter.end.val = 8) (hs : iter.start.val = 0)
    (block : Std.Array (Std.Array U8 136#usize) 8#usize) :
    mid.mldsa.expand_s_loop0_loop2_loop0 iter buf block ⦃ r =>
      ∀ n < 8, (r.val[n]!).val = (buf.val[n]!).val.drop 136 ⦄ := by
  unfold mid.mldsa.expand_s_loop0_loop2_loop0
  apply range_loop' (σ := Std.Array (Std.Array U8 136#usize) 8#usize) 8
    (fun t (g : Std.Array (Std.Array U8 136#usize) 8#usize) =>
      ∀ n < t, (g.val[n]!).val = (buf.val[n]!).val.drop 136) _ _ _
    iter block he (by omega) (by rw [hs]; intro n hn; omega)
  rintro it g he' hs' hinv
  unfold mid.mldsa.expand_s_loop0_loop2_loop0.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    step*
    step with block_spec as ⟨bi, hbi⟩
    step*
    refine ⟨by rw [he1]; exact he', hst, by omega, fun n hn => ?_⟩
    have hgl : g.val.length = 8 := g.property
    rw [index_mut_back_post, Std.Array.set_val_eq, list_set_getElem! _ _ _ (by rw [hgl]; omega)]
    by_cases hn' : it.start.val = n
    · rw [ite_eq_left hn']
      subst hn'
      have hs2l : s2.val.length = (136#usize : Usize).val := by
        rw [s2_post, s1_post, Std.Array.val_to_slice, hbi, List.length_drop, a1.property]; rfl
      rw [to_slice_mut_back_post, Std.Array.from_slice_val _ _ hs2l, s2_post, s1_post, Std.Array.val_to_slice, hbi,
        a1_post, getElem!_pos buf.val _ (by simp; omega)]
    · rw [ite_eq_right hn']
      exact hinv n (by omega)
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = 8 := by omega
    rw [this] at hinv
    exact hinv

/-! ## A further block per lane -/

/-- The block loop reads each unfilled lane's next 136 bytes into its
polynomial. -/
theorem block_loop_spec (havx : MlDsaRoutines.HasAvx2) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (E : I32) (hE : P.ETA = ok E)
    (hEv : E.val = 2 ∨ E.val = 4) (M : ℕ → List Byte) (done1 count : Usize) (c : ℕ)
    (hcount : count.val ≤ 8) (block : Std.Array (Std.Array U8 136#usize) 8#usize)
    (hblock : ∀ n < count.val, bv (block.val[n]!).val = (rind.spec.shake256 (M n) (c + 136)).drop c)
    (s : Slice Coeffs) (hs : done1.val + count.val ≤ s.length) (filled : Std.Array Usize 8#usize)
    (hl : ∀ n < count.val, LaneS E.val.toNat (M n) c (s.val[done1.val + n]!) (filled.val[n]!)) :
    mid.mldsa.expand_s_loop0_loop2_loop1 P { start := 0#usize, «end» := count } s done1 filled block ⦃ r =>
      r.1.length = s.length ∧
      (∀ idx, (idx < done1.val ∨ done1.val + count.val ≤ idx) → r.1.val[idx]! = s.val[idx]!) ∧
      ∀ n < count.val, LaneS E.val.toNat (M n) (c + 136) (r.1.val[done1.val + n]!) (r.2.val[n]!) ⦄ := by
  unfold mid.mldsa.expand_s_loop0_loop2_loop1
  have hsl : s.val.length = s.length := rfl
  apply range_loop' (σ := Slice Coeffs × Std.Array Usize 8#usize) count.val
    (fun t (g : Slice Coeffs × Std.Array Usize 8#usize) => g.1.length = s.length ∧
      (∀ idx, (idx < done1.val ∨ done1.val + count.val ≤ idx) → g.1.val[idx]! = s.val[idx]!) ∧
      ∀ n < count.val, LaneS E.val.toNat (M n) (if n < t then c + 136 else c) (g.1.val[done1.val + n]!) (g.2.val[n]!))
    _ _ _ { start := 0#usize, «end» := count } (s, filled) rfl (by simp)
    ⟨rfl, fun _ _ => rfl, fun n hn => by simpa using hl n hn⟩
  rintro it ⟨g, f⟩ he' hs' ⟨hgl, hun, hinv⟩
  unfold mid.mldsa.expand_s_loop0_loop2_loop1.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hgl' : g.val.length = s.length := hgl
    have hfl : f.val.length = 8 := f.property
    step as ⟨i, hi⟩
    have hi' : i = f.val[it.start.val]! := by rw [hi, getElem!_pos f.val _ (by omega)]
    have hlane := hinv it.start.val (by omega)
    rw [ite_eq_right (by omega)] at hlane
    rw [n_eq]
    split_ifs with hfull
    · step as ⟨i1, hi1⟩
      step as ⟨mp, back, hmp, hback⟩
      step as ⟨a, ha⟩
      simp only [lift, bind_ok]
      have hmp' : mp = g.val[done1.val + it.start.val]! := by
        rw [hmp, ← getElem!_pos g.val i1.val (by omega), hi1]
      have ha' : a = block.val[it.start.val]! := by
        rw [ha, getElem!_pos block.val _ (by simp; omega)]
      step with rej_eta_spec havx P E hE hEv _ mp i a.to_slice (by rw [hmp', hi']; exact hlane) as ⟨i2, mp1, hf2⟩
      step as ⟨a1, ha1⟩
      have hacc : bv a.to_slice.val = (rind.spec.shake256 (M it.start.val) (c + 136)).drop c := by
        rw [Std.Array.val_to_slice, ha', hblock it.start.val (by omega)]
      rw [hacc, eta_extend _ _ _ _ (by omega)] at hf2
      refine ⟨by rw [he1]; exact he', hst, by omega, ?_, ?_, ?_⟩
      · rw [hback]
        simp [Slice.length, hgl']
      · intro idx hidx
        rw [hback, Slice.set_val_eq, list_set_getElem! _ _ _ (by omega), ite_eq_right (by omega)]
        exact hun idx hidx
      · intro n hn
        rw [hback, Slice.set_val_eq, list_set_getElem! _ _ _ (by omega), ha1, Std.Array.set_val_eq,
          list_set_getElem! _ _ _ (by omega)]
        have hinvn := hinv n hn
        by_cases hnt : it.start.val = n
        · subst hnt
          have c2 : i1.val = done1.val + it.start.val := hi1
          rw [ite_eq_left (show it.start.val < it1.start.val by omega), ite_eq_left c2, ite_eq_left rfl]
          exact hf2
        · have c2 : i1.val ≠ done1.val + n := by omega
          rw [ite_eq_right c2, ite_eq_right hnt]
          by_cases hlt' : n < it.start.val
          · rw [ite_eq_left hlt'] at hinvn
            rwa [ite_eq_left (show n < it1.start.val by omega)]
          · rw [ite_eq_right hlt'] at hinvn
            rwa [ite_eq_right (show ¬ n < it1.start.val by omega)]
    · simp only [WP.spec_ok]
      have hfull' : 256 ≤ (f.val[it.start.val]!).val := by
        rw [← hi']; have : ¬ i.val < 256 := hfull; omega
      refine ⟨by rw [he1]; exact he', hst, by omega, hgl, hun, fun n hn => ?_⟩
      have hinvn := hinv n hn
      by_cases hnt : it.start.val = n
      · subst hnt
        rw [ite_eq_left (show it.start.val < it1.start.val by omega)]
        have := filledZ_full _ (etaAccepted E.val.toNat ((rind.spec.shake256 (M it.start.val) (c + 136)).drop c))
          _ _ hlane hfull'
        rwa [eta_extend _ _ _ _ (by omega)] at this
      · by_cases hlt' : n < it.start.val
        · rw [ite_eq_left hlt'] at hinvn
          rwa [ite_eq_left (show n < it1.start.val by omega)]
        · rw [ite_eq_right hlt'] at hinvn
          rwa [ite_eq_right (show ¬ n < it1.start.val by omega)]
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have hend : it.start.val = count.val := by omega
    refine ⟨hgl, hun, fun n hn => ?_⟩
    have := hinv n hn
    rwa [hend, ite_eq_left hn] at this

/-- The loop after a squeeze is the loop after the copy. -/
theorem loop2_eq {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (it : core.ops.range.Range Usize)
    (s : Slice Coeffs) (done1 : Usize) (filled : Std.Array Usize 8#usize)
    (block : Std.Array (Std.Array U8 136#usize) 8#usize) :
    mid.mldsa.expand_s_loop0_loop2_loop2 P it s done1 filled block =
      mid.mldsa.expand_s_loop0_loop2_loop1 P it s done1 filled block := by
  unfold mid.mldsa.expand_s_loop0_loop2_loop2 mid.mldsa.expand_s_loop0_loop2_loop1
  rfl

/-! ## Squeezing until every lane is full -/

/-- A lane holding 256 coefficients holds `RejBoundedPoly`'s. -/
theorem laneS_full (η : ℕ) (M : List Byte) (bound L : ℕ) (Q : List ℤ)
    (hQ : rejBoundedLoop η [] (rind.spec.shake256 M bound) = some Q) (p : Coeffs) (f : Usize)
    (hl : LaneS η M L p f) (hf : 256 ≤ f.val) :
    ∀ k < 256, (p.val[k]!).val = Q[k]! := by
  obtain ⟨h1, h2⟩ := hl
  have hS : ∀ c ≤ bound + L, (rind.spec.shake256 M (bound + L)).take c = rind.spec.shake256 M c :=
    fun c hc => shake256_take M c _ hc
  rw [← hS bound (by omega)] at hQ
  have hlen : 256 ≤ (etaAccepted η ((rind.spec.shake256 M (bound + L)).take L)).length := by
    rw [hS L (by omega)]
    omega
  have hQe := rejBoundedLoop_any η _ bound L Q hQ hlen
  rw [hS L (by omega)] at hQe hlen
  intro k hk
  rw [h2 k (by omega), hQe, getElem!_pos _ k (by omega), getElem!_pos _ k (by simp; omega), List.getElem_take]

/-- A lane short of 256 coefficients has not reached the bound. -/
theorem laneS_short (η : ℕ) (M : List Byte) (bound L : ℕ) (Q : List ℤ)
    (hQ : rejBoundedLoop η [] (rind.spec.shake256 M bound) = some Q) (p : Coeffs) (f : Usize)
    (hl : LaneS η M L p f) (hf : f.val < 256) : L < bound := by
  by_contra hb
  have hS : ∀ c ≤ L, (rind.spec.shake256 M L).take c = rind.spec.shake256 M c :=
    fun c hc => shake256_take M c _ hc
  rw [← hS bound (by omega)] at hQ
  have := (rejBoundedLoop_take η _ bound L (by omega) Q hQ).1
  rw [hS L le_rfl] at this
  have h1 := hl.1
  omega

/-- Squeezing a block per lane, after the second for `η = 2`, until every lane
holds 256 coefficients leaves each with `RejBoundedPoly`'s, when each finishes
within `bound` bytes. -/
theorem fill_loop_spec (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (E : I32)
    (hE : P.ETA = ok E) (hEv : E.val = 2 ∨ E.val = 4) (M : ℕ → List Byte) (bound : ℕ) (Q : ℕ → List ℤ)
    (done1 count : Usize) (hcount : 1 ≤ count.val ∧ count.val ≤ 8)
    (hQ : ∀ n < count.val, rejBoundedLoop E.val.toNat [] (rind.spec.shake256 (M n) bound) = some (Q n))
    (buf : Std.Array (Std.Array U8 272#usize) 8#usize)
    (hbuf : ∀ n < count.val, bv (buf.val[n]!).val = rind.spec.shake256 (M n) 272)
    (s0 : Slice Coeffs) (hs0 : done1.val + count.val ≤ s0.length) :
    ∀ (j : ℕ) (s : Slice Coeffs) (xof : mid.sha3.Shake8x 136#usize) (filled : Std.Array Usize 8#usize)
      (extra : Bool),
      s.length = s0.length →
      (∀ idx, (idx < done1.val ∨ done1.val + count.val ≤ idx) → s.val[idx]! = s0.val[idx]!) →
      xof.lanes.val = count.val → Squeezing8 xof M (if extra then 2 else j) → (extra = true → j = 1) →
      (∀ n < count.val, LaneS E.val.toNat (M n) (136 * j) (s.val[done1.val + n]!) (filled.val[n]!)) →
      mid.mldsa.expand_s_loop0_loop2 P s done1 count xof buf filled extra ⦃ r =>
        r.length = s0.length ∧
        (∀ idx, (idx < done1.val ∨ done1.val + count.val ≤ idx) → r.val[idx]! = s0.val[idx]!) ∧
        ∀ n < count.val, ∀ k < 256, ((r.val[done1.val + n]!).val[k]!).val = (Q n)[k]! ⦄ := by
  intro j s xof filled extra hsl hun hxl hx hex hl
  unfold mid.mldsa.expand_s_loop0_loop2
  refine loop_ghost (fun j (x : Slice Coeffs × mid.sha3.Shake8x 136#usize × Std.Array Usize 8#usize × Bool) =>
      x.1.length = s0.length ∧
      (∀ idx, (idx < done1.val ∨ done1.val + count.val ≤ idx) → x.1.val[idx]! = s0.val[idx]!) ∧
      x.2.1.lanes.val = count.val ∧ Squeezing8 x.2.1 M (if x.2.2.2 then 2 else j) ∧ (x.2.2.2 = true → j = 1) ∧
      ∀ n < count.val, LaneS E.val.toNat (M n) (136 * j) (x.1.val[done1.val + n]!) (x.2.2.1.val[n]!)) _ _ bound ?_ j
    (s, xof, filled, extra) ⟨hsl, hun, hxl, hx, hex, hl⟩
  rintro j ⟨s, xof, filled, extra⟩ ⟨hsl, hun, hxl, hx, hex, hl⟩
  simp only at hsl hun hxl hx hex hl ⊢
  unfold mid.mldsa.expand_s_loop0_loop2.body
  simp only [Array.index_SliceIndexRangeToUsizeSlice]
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := count } filled.to_slice
    (by show count.val ≤ filled.to_slice.val.length; rw [Std.Array.val_to_slice, filled.property]; scalar_tac)
    as ⟨sf, hsf, hsfl⟩
  have hfl : filled.val.length = 8 := filled.property
  have hsv : ∀ n < count.val, sf.val[n]! = filled.val[n]! := by
    intro n hn
    rw [hsf, Std.Array.val_to_slice, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Nat.zero_add]
  step with all_filled_spec sf as ⟨b, hb⟩
  have hprog : ¬ b = true → 136 * j < bound := fun hbt => by
    have hsome : ∃ n < count.val, (filled.val[n]!).val < 256 := by
      by_contra hne
      simp only [not_exists, not_and, not_lt] at hne
      exact hbt (hb.2 fun n hn => by
        rw [hsv n (by rw [hsfl] at hn; exact hn)]; exact hne n (by rw [hsfl] at hn; exact hn))
    obtain ⟨n0, hn0, hf0⟩ := hsome
    exact laneS_short _ (M n0) bound _ (Q n0) (hQ n0 hn0) _ _ (hl n0 hn0) hf0
  split_ifs with hbt hext
  · simp only [WP.spec_ok]
    have hall := hb.1 hbt
    refine ⟨hsl, hun, fun n hn k hk => ?_⟩
    have hf : 256 ≤ (filled.val[n]!).val := by
      rw [← hsv n hn]
      exact hall n (by rw [hsfl]; exact hn)
    exact laneS_full _ (M n) bound _ (Q n) (hQ n hn) _ _ (hl n hn) hf k hk
  · have hmb := hprog hbt
    have hj1 := hex hext
    subst hj1
    rw [ite_eq_left hext] at hx
    step with copy_loop_spec buf { start := 0#usize, «end» := 8#usize } rfl rfl _ as ⟨block1, hblk⟩
    step with block_loop_spec havx P E hE hEv M done1 count 136 hcount.2 block1
      (fun n hn => by
        rw [hblk n (by omega)]
        simp only [bv, List.map_drop]
        rw [← hbuf n hn]
        rfl)
      s (by omega) filled (by simpa using hl) as ⟨s2, filled1, hs2l, hs2u, hs2⟩
    refine ⟨2, by rw [hs2l, hsl], fun idx hidx => by rw [hs2u idx hidx, hun idx hidx], hxl,
      by simpa using hx, by simp, fun n hn => by simpa using hs2 n hn, by omega⟩
  · have hmb := hprog hbt
    rw [ite_eq_right hext] at hx
    step with shake8x_squeeze_spec h (N := 136#usize) (by decide) (by decide) xof M j hx _
      as ⟨xof1, block1, hx1l, hx1, hblk⟩
    rw [loop2_eq]
    step with block_loop_spec havx P E hE hEv M done1 count (136 * j) hcount.2 block1
      (fun n hn => by
        rw [hblk n (by omega)]
        show _ = (sponge 136 shakePad (M n) _).drop _
        congr 2)
      s (by omega) filled hl as ⟨s2, filled1, hs2l, hs2u, hs2⟩
    refine ⟨j + 1, by rw [hs2l, hsl], fun idx hidx => by rw [hs2u idx hidx, hun idx hidx],
      by rw [hx1l, hxl], by rw [ite_eq_right hext]; simpa using hx1, by simp [hext], fun n hn => by
        rw [show 136 * (j + 1) = 136 * j + 136 by ring]; exact hs2 n hn, by omega⟩

/-! ## Batches of up to eight polynomials -/

/-- The batch loop fills each polynomial from `done1` on with
`RejBoundedPoly`'s coefficients on its seed, eight lanes of SHAKE256 at a
time. -/
theorem batches_spec (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (E : I32)
    (hE : P.ETA = ok E) (hEv : E.val = 2 ∨ E.val = 4) (rho : Std.Array U8 64#usize) (first total : Usize)
    (hfirst : first.val = if E.val = 2 then 136 else 272) (htot : total.val ≤ 64) (bound : ℕ) (Q : ℕ → List ℤ)
    (hQ : ∀ idx < total.val,
      rejBoundedLoop E.val.toNat [] (rind.spec.shake256 (seedS (bv rho.val) idx) bound) = some (Q idx)) :
    ∀ (s : Slice Coeffs) (done1 : Usize), s.length = total.val → done1.val ≤ total.val →
      (∀ idx < done1.val, ∀ k < 256, ((s.val[idx]!).val[k]!).val = (Q idx)[k]!) →
      mid.mldsa.expand_s_loop0 P E rho s first total done1 ⦃ r => r.length = total.val ∧
        ∀ idx < total.val, ∀ k < 256, ((r.val[idx]!).val[k]!).val = (Q idx)[k]! ⦄ := by
  intro s done1 hsl hd hinv
  unfold mid.mldsa.expand_s_loop0
  refine loop_ghost (fun n (x : Slice Coeffs × Usize) => n = x.2.val ∧ x.1.length = total.val ∧
      x.2.val ≤ total.val ∧
      ∀ idx < x.2.val, ∀ k < 256, ((x.1.val[idx]!).val[k]!).val = (Q idx)[k]!)
    _ _ total.val ?_ done1.val (s, done1) ⟨rfl, hsl, hd, hinv⟩
  rintro n ⟨s, done1⟩ ⟨rfl, hsl, hd, hinv⟩
  simp only at hsl hd hinv ⊢
  unfold mid.mldsa.expand_s_loop0.body
  split_ifs with hlt
  · step as ⟨i, hi⟩
    have hcnt : (if i < 8#usize then ok i else ok 8#usize) ⦃ x => x.val = min i.val 8 ⦄ := by
      split_ifs with h8
      · simp only [WP.spec_ok]
        have : i.val < 8 := h8
        omega
      · simp only [WP.spec_ok]
        have : ¬ i.val < 8 := h8
        scalar_tac
    apply WP.spec_bind hcnt
    intro count hcount
    have hc1 : 1 ≤ count.val ∧ count.val ≤ 8 := by
      have : done1.val < total.val := hlt
      omega
    step with seeds_loop_spec rho done1 (by omega) { start := 0#usize, «end» := 8#usize } rfl rfl _
      as ⟨seeds1, hseeds⟩
    step as ⟨sd, hsd, hsdl⟩
    have hsv : ∀ j < count.val, sd.val[j]! = seeds1.val[j]! := by
      intro j hj
      rw [hsd, Std.Array.val_to_slice, List.getElem!_slice _ _ _ _ ⟨by rw [seeds1.property]; scalar_tac, by omega⟩,
        Nat.zero_add]
    have hMs : ∀ j < count.val, bv (sd.val[j]!).val = seedS (bv rho.val) (done1.val + j) := by
      intro j hj
      rw [hsv j hj, hseeds j (by omega)]
    step with shake8x_new_spec 136#usize (by decide) (LEN := 66#usize) (by decide) sd
      ⟨by rw [hsdl]; exact hc1.1, by rw [hsdl]; exact hc1.2⟩ as ⟨xof, hxl, hx⟩
    step with shake8x_squeeze_spec h (N := 272#usize) (by decide) (by decide) xof _ 0 hx _
      as ⟨xof1, buf1, hx1l, hx1, hbuf⟩
    have hfirst' : first.val ≤ 272 := by split_ifs at hfirst <;> omega
    step with first_loop_spec havx P E hE hEv (fun j => bv (sd.val[j]!).val) done1 count first hc1.2 hfirst' buf1
      (fun n hn => by rw [hbuf n (by rw [hxl, hsdl]; exact hn)]; rfl) s (by omega) _
      as ⟨s2, filled1, hs2l, hs2u, hs2⟩
    set jj : ℕ := if E.val = 2 then 1 else 2 with hjj
    have hfj : first.val = 136 * jj := by rw [hfirst, hjj]; split_ifs <;> rfl
    step with fill_loop_spec havx h P E hE hEv (fun j => bv (sd.val[j]!).val) bound (fun n => Q (done1.val + n))
      done1 count hc1
      (fun n hn => by
        show rejBoundedLoop _ [] (rind.spec.shake256 (bv (sd.val[n]!).val) bound) = some (Q (done1.val + n))
        rw [hMs n hn]
        exact hQ _ (by omega))
      buf1 (fun n hn => by rw [hbuf n (by rw [hxl, hsdl]; exact hn)]; rfl) s2 (by omega) jj s2 xof1 filled1
      (decide (E = 2#i32)) rfl (fun _ _ => rfl) (by rw [hx1l, hxl, hsdl])
      (by
        rw [hjj]
        by_cases h2 : E.val = 2
        · have : E = 2#i32 := IScalar.eq_of_val_eq (by rw [h2]; rfl)
          simpa [this] using hx1
        · have : ¬ E = 2#i32 := fun he => h2 (by rw [he]; rfl)
          simp only [this, decide_false, h2, ite_false]
          simpa using hx1)
      (by
        intro hex
        have : E = 2#i32 := by simpa using hex
        rw [hjj, ite_eq_left (by rw [this]; rfl)])
      (fun n hn => by rw [← hfj]; exact hs2 n hn)
      as ⟨s3, hs3l, hs3u, hs3⟩
    step as ⟨done2, hdone2⟩
    refine ⟨by rw [hs3l, hs2l, hsl], by omega, fun idx hidx k hk => ?_, by omega⟩
    by_cases hlo : idx < done1.val
    · rw [hs3u idx (Or.inl hlo), hs2u idx (Or.inl hlo)]
      exact hinv idx hlo k hk
    · have := hs3 (idx - done1.val) (by omega) k hk
      rwa [show done1.val + (idx - done1.val) = idx by omega] at this
  · simp only [WP.spec_ok]
    have : done1.val = total.val := by
      have : ¬ done1.val < total.val := hlt
      omega
    rw [this] at hinv
    exact ⟨hsl, hinv⟩

/-! ## `ExpandS` -/

/-- `expand_s` writes FIPS 204's `ExpandS`, `s₁` then `s₂`, whenever each
`RejBoundedPoly` finishes within the bound. -/
theorem expand_s_spec (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (K L : Usize)
    (E : I32) (hK : P.K = ok K) (hL : P.L = ok L) (hE : P.ETA = ok E) (hKv : K.val ≤ 8) (hLv : L.val ≤ 7)
    (hEv : E.val = 2 ∨ E.val = 4) (rho : Std.Array U8 64#usize) (s : Slice Coeffs)
    (hs : s.length = K.val + L.val) (p : Params) (b : Bounds) (hpk : p.k = K.val) (hpl : p.ℓ = L.val)
    (hpη : p.η = E.val.toNat) (s1 s2 : List IPoly) (hS : expandS p b (bv rho.val) = some (s1, s2)) :
    mid.mldsa.expand_s P rho s ⦃ r => r.length = s.length ∧
      (∀ j < L.val, ∀ k < 256, ((r.val[j]!).val[k]!).val = (s1[j]!)[k]!) ∧
      (∀ j < K.val, ∀ k < 256, ((r.val[L.val + j]!).val[k]!).val = (s2[j]!)[k]!) ⦄ := by
  unfold expandS at hS
  rw [hpk, hpl, hpη] at hS
  cases h1 : (List.range L.val).mapM (fun r =>
      rejBoundedPoly E.val.toNat b.rejBounded (bv rho.val ++ integerToBytes r 2)) with
  | none => simp [h1] at hS
  | some s1' =>
    cases h2 : (List.range K.val).mapM (fun r =>
        rejBoundedPoly E.val.toNat b.rejBounded (bv rho.val ++ integerToBytes (r + L.val) 2)) with
    | none => simp [h1, h2] at hS
    | some s2' =>
      simp only [h1, h2, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at hS
      obtain ⟨rfl, rfl⟩ := hS
      have hr1 := mapM_range_some _ _ _ h1
      have hr2 := mapM_range_some _ _ _ h2
      set Q : ℕ → List ℤ := fun idx =>
        (rejBoundedLoop E.val.toNat [] (rind.spec.shake256 (seedS (bv rho.val) idx) b.rejBounded)).getD []
        with hQdef
      have hQ : ∀ idx < K.val + L.val,
          rejBoundedLoop E.val.toNat [] (rind.spec.shake256 (seedS (bv rho.val) idx) b.rejBounded) = some (Q idx) ∧
          ∀ k < 256, (if idx < L.val then (s1'[idx]!)[k]! else (s2'[idx - L.val]!)[k]!) = (Q idx)[k]! := by
        intro idx hidx
        by_cases hlo : idx < L.val
        · obtain ⟨A, hA1, hA2⟩ := rejBoundedPoly_some _ _ _ _ (hr1.2 idx hlo)
          rw [H, rind.spec.vgSha3.shake256_eq_vg, ← seedS] at hA1
          refine ⟨by rw [hQdef]; simp only [hA1]; rfl, fun k hk => ?_⟩
          rw [ite_eq_left hlo, hA2 k hk, hQdef]
          simp only [hA1]
          rfl
        · obtain ⟨A, hA1, hA2⟩ := rejBoundedPoly_some _ _ _ _ (hr2.2 (idx - L.val) (by omega))
          rw [H, rind.spec.vgSha3.shake256_eq_vg, show idx - L.val + L.val = idx by omega, ← seedS] at hA1
          refine ⟨by rw [hQdef]; simp only [hA1]; rfl, fun k hk => ?_⟩
          rw [ite_eq_right hlo, hA2 k hk, hQdef]
          simp only [hA1]
          rfl
      unfold mid.mldsa.expand_s
      simp only [hE, hK, hL, bind_ok]
      have hfirst : (if E = 2#i32 then mid.mldsa.expand_s.BLOCK else do
          let i1 ← mid.mldsa.expand_s.BLOCK
          2#usize * i1) ⦃ f => f.val = if E.val = 2 then 136 else 272 ⦄ := by
        split_ifs with he he'
        · exact WP.spec_mono block_spec (fun f hf => hf)
        · exact absurd (by rw [he]; rfl) he'
        · step with block_spec as ⟨bi, hbi⟩
          step*
        · step with block_spec as ⟨bi, hbi⟩
          step*
      apply WP.spec_bind hfirst
      intro first hf
      step as ⟨total, htotal⟩
      step with batches_spec havx h P E hE hEv rho first total hf (by omega) b.rejBounded Q
        (fun idx hidx => (hQ idx (by omega)).1) s 0#usize (by omega) (by simp) (fun idx hidx => by simp at hidx)
        as ⟨r, hrl, hr⟩
      refine ⟨by omega, fun j hj k hk => ?_, fun j hj k hk => ?_⟩
      · rw [hr j (by omega) k hk, ← (hQ j (by omega)).2 k hk, ite_eq_left hj]
      · rw [hr (L.val + j) (by omega) k hk, ← (hQ (L.val + j) (by omega)).2 k hk, ite_eq_right (by omega),
          show L.val + j - L.val = j by omega]

/-! ## What `expand_s` returns, without termination -/

/-- A longer output has at least as many coefficients. -/
theorem eta_mono (η : ℕ) (M : List Byte) (a b : ℕ) (hab : a ≤ b) :
    (etaAccepted η (rind.spec.shake256 M a)).length ≤ (etaAccepted η (rind.spec.shake256 M b)).length := by
  rw [← eta_extend η M a b hab, List.length_append]
  omega

/-- If the squeezing loop returns, every lane holds 256 coefficients of some
bytes of output. -/
theorem fill_loop_dspec (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) {X PK SK Sig : Type}
    (P : mid.mldsa.Params X PK SK Sig) (E : I32) (hE : P.ETA = ok E) (hEv : E.val = 2 ∨ E.val = 4)
    (M : ℕ → List Byte) (done1 count : Usize) (hcount : 1 ≤ count.val ∧ count.val ≤ 8)
    (buf : Std.Array (Std.Array U8 272#usize) 8#usize)
    (hbuf : ∀ n < count.val, bv (buf.val[n]!).val = rind.spec.shake256 (M n) 272)
    (len : ℕ) (hlen : done1.val + count.val ≤ len) :
    ∀ (j : ℕ) (s : Slice Coeffs) (xof : mid.sha3.Shake8x 136#usize) (filled : Std.Array Usize 8#usize)
      (extra : Bool),
      s.length = len → xof.lanes.val = count.val → Squeezing8 xof M (if extra then 2 else j) →
      (extra = true → j = 1) →
      (∀ n < count.val, LaneS E.val.toNat (M n) (136 * j) (s.val[done1.val + n]!) (filled.val[n]!)) →
      mid.mldsa.expand_s_loop0_loop2 P s done1 count xof buf filled extra ⦃ r => r.length = len ∧
        ∃ c, ∀ n < count.val, 256 ≤ (etaAccepted E.val.toNat (rind.spec.shake256 (M n) c)).length ⦄div := by
  intro j s xof filled extra hsl hxl hx hex hl
  unfold mid.mldsa.expand_s_loop0_loop2
  refine loop_dspec (fun (x : Slice Coeffs × mid.sha3.Shake8x 136#usize × Std.Array Usize 8#usize × Bool) =>
      ∃ j, x.1.length = len ∧ x.2.1.lanes.val = count.val ∧ Squeezing8 x.2.1 M (if x.2.2.2 then 2 else j) ∧
      (x.2.2.2 = true → j = 1) ∧
      ∀ n < count.val, LaneS E.val.toNat (M n) (136 * j) (x.1.val[done1.val + n]!) (x.2.2.1.val[n]!)) _ _ ?_
    (s, xof, filled, extra) ⟨j, hsl, hxl, hx, hex, hl⟩
  rintro ⟨s, xof, filled, extra⟩ ⟨j, hsl, hxl, hx, hex, hl⟩
  simp only at hsl hxl hx hex hl ⊢
  unfold mid.mldsa.expand_s_loop0_loop2.body
  simp only [Array.index_SliceIndexRangeToUsizeSlice]
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := count } filled.to_slice
    (by show count.val ≤ filled.to_slice.val.length; rw [Std.Array.val_to_slice, filled.property]; scalar_tac)
    as ⟨sf, hsf, hsfl⟩
  have hfl : filled.val.length = 8 := filled.property
  have hsv : ∀ n < count.val, sf.val[n]! = filled.val[n]! := by
    intro n hn
    rw [hsf, Std.Array.val_to_slice, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Nat.zero_add]
  step with all_filled_spec sf as ⟨b, hb⟩
  split_ifs with hbt hext
  · simp only [WP.dspec_ok]
    have hall := hb.1 hbt
    refine ⟨hsl, 136 * j, fun n hn => ?_⟩
    have hf : 256 ≤ (filled.val[n]!).val := by
      rw [← hsv n hn]
      exact hall n (by rw [hsfl]; exact hn)
    have h1 := (hl n hn).1
    omega
  · have hj1 := hex hext
    subst hj1
    rw [ite_eq_left hext] at hx
    step with copy_loop_spec buf { start := 0#usize, «end» := 8#usize } rfl rfl _ as ⟨block1, hblk⟩
    step with block_loop_spec havx P E hE hEv M done1 count 136 hcount.2 block1
      (fun n hn => by
        rw [hblk n (by omega)]
        simp only [bv, List.map_drop]
        rw [← hbuf n hn]
        rfl)
      s (by omega) filled (by simpa using hl) as ⟨s2, filled1, hs2l, hs2u, hs2⟩
    refine (WP.dspec_ok _).mpr ⟨2, by rw [hs2l, hsl], hxl, by simpa using hx, by simp,
      fun n hn => by simpa using hs2 n hn⟩
  · rw [ite_eq_right hext] at hx
    step with shake8x_squeeze_spec h (N := 136#usize) (by decide) (by decide) xof M j hx _
      as ⟨xof1, block1, hx1l, hx1, hblk⟩
    rw [loop2_eq]
    step with block_loop_spec havx P E hE hEv M done1 count (136 * j) hcount.2 block1
      (fun n hn => by
        rw [hblk n (by omega)]
        show _ = (sponge 136 shakePad (M n) _).drop _
        congr 2)
      s (by omega) filled hl as ⟨s2, filled1, hs2l, hs2u, hs2⟩
    refine (WP.dspec_ok _).mpr ⟨j + 1, by rw [hs2l, hsl], by rw [hx1l, hxl],
      by rw [ite_eq_right hext]; simpa using hx1, by simp [hext], fun n hn => by
        rw [show 136 * (j + 1) = 136 * j + 136 by ring]; exact hs2 n hn⟩

/-- If the batch loop returns, each polynomial's `RejBoundedPoly` loop
finishes within some bytes of output. -/
theorem batches_dspec (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) {X PK SK Sig : Type}
    (P : mid.mldsa.Params X PK SK Sig) (E : I32) (hE : P.ETA = ok E) (hEv : E.val = 2 ∨ E.val = 4)
    (rho : Std.Array U8 64#usize) (first total : Usize)
    (hfirst : first.val = if E.val = 2 then 136 else 272) (htot : total.val ≤ 64) :
    ∀ (s : Slice Coeffs), s.length = total.val →
      mid.mldsa.expand_s_loop0 P E rho s first total 0#usize ⦃ r => r.length = total.val ∧ ∃ B,
        ∀ idx < total.val, 256 ≤ (etaAccepted E.val.toNat (rind.spec.shake256 (seedS (bv rho.val) idx) B)).length ⦄div := by
  intro s hsl
  unfold mid.mldsa.expand_s_loop0
  refine loop_dspec (fun (x : Slice Coeffs × Usize) => x.1.length = total.val ∧ x.2.val ≤ total.val ∧
      ∃ B, ∀ idx < x.2.val, 256 ≤ (etaAccepted E.val.toNat (rind.spec.shake256 (seedS (bv rho.val) idx) B)).length)
    _ _ ?_ (s, 0#usize) ⟨hsl, by simp, 0, fun idx hidx => by simp at hidx⟩
  rintro ⟨s, done1⟩ ⟨hsl, hd, B, hinv⟩
  simp only at hsl hd hinv ⊢
  unfold mid.mldsa.expand_s_loop0.body
  split_ifs with hlt
  · step as ⟨i, hi⟩
    have hcnt : (if i < 8#usize then ok i else ok 8#usize) ⦃ x => x.val = min i.val 8 ⦄ := by
      split_ifs with h8
      · simp only [WP.spec_ok]
        have : i.val < 8 := h8
        omega
      · simp only [WP.spec_ok]
        have : ¬ i.val < 8 := h8
        scalar_tac
    apply WP.dspec_bind (WP.spec_dspec _ _ _ hcnt)
    intro count hcount
    have hc1 : 1 ≤ count.val ∧ count.val ≤ 8 := by
      have : done1.val < total.val := hlt
      omega
    step with seeds_loop_spec rho done1 (by omega) { start := 0#usize, «end» := 8#usize } rfl rfl _
      as ⟨seeds1, hseeds⟩
    step as ⟨sd, hsd, hsdl⟩
    have hsv : ∀ j < count.val, sd.val[j]! = seeds1.val[j]! := by
      intro j hj
      rw [hsd, Std.Array.val_to_slice, List.getElem!_slice _ _ _ _ ⟨by rw [seeds1.property]; scalar_tac, by omega⟩,
        Nat.zero_add]
    have hMs : ∀ j < count.val, bv (sd.val[j]!).val = seedS (bv rho.val) (done1.val + j) := by
      intro j hj
      rw [hsv j hj, hseeds j (by omega)]
    step with shake8x_new_spec 136#usize (by decide) (LEN := 66#usize) (by decide) sd
      ⟨by rw [hsdl]; exact hc1.1, by rw [hsdl]; exact hc1.2⟩ as ⟨xof, hxl, hx⟩
    step with shake8x_squeeze_spec h (N := 272#usize) (by decide) (by decide) xof _ 0 hx _
      as ⟨xof1, buf1, hx1l, hx1, hbuf⟩
    have hfirst' : first.val ≤ 272 := by split_ifs at hfirst <;> omega
    step with first_loop_spec havx P E hE hEv (fun j => bv (sd.val[j]!).val) done1 count first hc1.2 hfirst' buf1
      (fun n hn => by rw [hbuf n (by rw [hxl, hsdl]; exact hn)]; rfl) s (by omega) _
      as ⟨s2, filled1, hs2l, hs2u, hs2⟩
    set jj : ℕ := if E.val = 2 then 1 else 2 with hjj
    have hfj : first.val = 136 * jj := by rw [hfirst, hjj]; split_ifs <;> rfl
    step with fill_loop_dspec havx h P E hE hEv (fun j => bv (sd.val[j]!).val) done1 count hc1
      buf1 (fun n hn => by rw [hbuf n (by rw [hxl, hsdl]; exact hn)]; rfl) s2.length (by omega) jj s2 xof1 filled1
      (decide (E = 2#i32)) rfl (by rw [hx1l, hxl, hsdl])
      (by
        rw [hjj]
        by_cases h2 : E.val = 2
        · have : E = 2#i32 := IScalar.eq_of_val_eq (by rw [h2]; rfl)
          simpa [this] using hx1
        · have : ¬ E = 2#i32 := fun he => h2 (by rw [he]; rfl)
          simp only [this, decide_false, h2, ite_false]
          simpa using hx1)
      (by
        intro hex
        have : E = 2#i32 := by simpa using hex
        rw [hjj, ite_eq_left (by rw [this]; rfl)])
      (fun n hn => by rw [← hfj]; exact hs2 n hn)
      as ⟨s3, hs3l, c, hfull⟩
    step as ⟨done2, hdone2⟩
    apply (WP.dspec_ok _).mpr
    dsimp only
    refine ⟨by rw [hs3l, hs2l, hsl], by omega, max B c, fun idx hidx => ?_⟩
    by_cases hlo : idx < done1.val
    · exact le_trans (hinv idx hlo) (eta_mono _ _ _ _ (le_max_left _ _))
    · have hf := hfull (idx - done1.val) (by omega)
      rw [hMs _ (by omega), show done1.val + (idx - done1.val) = idx by omega] at hf
      exact le_trans hf (eta_mono _ _ _ _ (le_max_right _ _))
  · simp only [WP.dspec_ok]
    have : done1.val = total.val := by
      have : ¬ done1.val < total.val := hlt
      omega
    rw [this] at hinv
    exact ⟨hsl, B, hinv⟩

/-- If `expand_s` returns, each `RejBoundedPoly` loop finishes within some
bound on the SHAKE256 output. -/
theorem expand_s_dspec (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) {X PK SK Sig : Type}
    (P : mid.mldsa.Params X PK SK Sig) (K L : Usize)
    (E : I32) (hK : P.K = ok K) (hL : P.L = ok L) (hE : P.ETA = ok E) (hKv : K.val ≤ 8) (hLv : L.val ≤ 7)
    (hEv : E.val = 2 ∨ E.val = 4) (rho : Std.Array U8 64#usize) (s : Slice Coeffs)
    (hs : s.length = K.val + L.val) :
    mid.mldsa.expand_s P rho s ⦃ r => r.length = s.length ∧ ∃ B, ∀ idx < K.val + L.val,
      256 ≤ (etaAccepted E.val.toNat (rind.spec.shake256 (seedS (bv rho.val) idx) B)).length ⦄div := by
  unfold mid.mldsa.expand_s
  simp only [hE, hK, hL, bind_ok]
  have hfirst : (if E = 2#i32 then mid.mldsa.expand_s.BLOCK else do
      let i1 ← mid.mldsa.expand_s.BLOCK
      2#usize * i1) ⦃ f => f.val = if E.val = 2 then 136 else 272 ⦄ := by
    split_ifs with he he'
    · exact WP.spec_mono block_spec (fun f hf => hf)
    · exact absurd (by rw [he]; rfl) he'
    · step with block_spec as ⟨bi, hbi⟩
      step*
    · step with block_spec as ⟨bi, hbi⟩
      step*
  apply WP.dspec_bind (WP.spec_dspec _ _ _ hfirst)
  intro first hf
  step as ⟨total, htotal⟩
  step with batches_dspec havx h P E hE hEv rho first total hf (by omega) s (by omega) as ⟨r, hrl, B, hr⟩
  exact ⟨by omega, B, fun idx hidx => hr idx (by omega)⟩

/-- `ExpandS` finishes within a bound under which each `RejBoundedPoly` loop
sees 256 coefficients. -/
theorem expandS_of_full (p : Params) (b : Bounds) (rho : List Byte)
    (hf : ∀ idx < p.ℓ + p.k, 256 ≤ (etaAccepted p.η (rind.spec.shake256 (seedS rho idx) b.rejBounded)).length) :
    ∃ s1 s2, expandS p b rho = some (s1, s2) := by
  have hpoly : ∀ idx < p.ℓ + p.k, (rejBoundedPoly p.η b.rejBounded (rho ++ integerToBytes idx 2)).isSome := by
    intro idx hidx
    have h256 := hf idx hidx
    unfold rejBoundedPoly
    rw [H, rind.spec.vgSha3.shake256_eq_vg, rejBoundedLoop_eq _ _ [] (by simp), List.nil_append]
    simp only [seedS] at h256
    simp [h256]
  obtain ⟨s1, h1⟩ := mapM_isSome (fun r => rejBoundedPoly p.η b.rejBounded (rho ++ integerToBytes r 2))
    (List.range p.ℓ) fun r hr => hpoly r (by rw [List.mem_range] at hr; omega)
  obtain ⟨s2, h2⟩ := mapM_isSome (fun r => rejBoundedPoly p.η b.rejBounded (rho ++ integerToBytes (r + p.ℓ) 2))
    (List.range p.k) fun r hr => hpoly (r + p.ℓ) (by rw [List.mem_range] at hr; omega)
  refine ⟨s1, s2, ?_⟩
  unfold expandS
  simp [h1, h2]

end MlDsaExpandS

end rind.x86_64
