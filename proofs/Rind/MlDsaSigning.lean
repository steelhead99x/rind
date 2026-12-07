module
public import Rind.S2nMlDsa
public import Rind.MlDsaCoding
public import Rind.MlDsaRounding
@[expose] public section

/-!
# FIPS 204's signing arithmetic

The facts that tie rind's signing, which keeps each value as a small integer,
to Algorithm 7's, which keeps them in `R_q`:

* `nttInv_mul`: `NTT⁻¹(NTT(a) ∘ NTT(b))` is the negacyclic product of `a` and
  `b` (`negmul`), from `Rind.MlDsaNtt`'s closed forms; with `ball_weight`, the
  sum of `SampleInBall`'s coefficients' magnitudes, at most `τ`, it bounds
  `c s₂` by `β = τ η` (`cs_bound`).
* `centered`: a coefficient within `6283009` of zero, as rind's reduction
  leaves it, is its residue's `mod±` representative unless both reach any
  bound up to `q - 6283009`.
* `decompose_sub` and `lowBits_sub_iff`: subtracting a small `e` from `w`
  shifts `Decompose(w)`'s low part by `e`, whenever that stays below `γ₂`,
  and `‖LowBits(w - e)‖` reaches `γ₂ - β` exactly when the shifted low part
  does; so rind's `w₀ - c s₂` is Algorithm 7's `r₀`.
* `bitUnpack_bitPack` and `skDecode_skEncode`: decoding an encoded private key
  returns its parts.
-/

open VG.Spec.MlDsa Finset rind.spec.s2n.mldsa Fin.CommRing

namespace rind.spec.mldsa

/-! ## The negacyclic product -/

/-- Coefficient `k` of the product of `a` and `b` in `ℤ[X]/(X ^ 256 + 1)`. -/
def negmul (a b : IPoly) (k : ℕ) : ℤ :=
  ∑ j ∈ range 256, a[j]! * (if j ≤ k then b[k - j]! else -b[k + 256 - j]!)

theorem ζ_512 : ζ ^ 512 = 1 := by
  rw [show 512 = 256 * 2 by rfl, pow_mul, ζ_256, neg_one_sq]

theorem toRq_get (a : IPoly) (j : ℕ) (hj : j < 256) : (toRq a)[j]! = ofInt a[j]! := by
  rw [getElem!_pos _ j hj, getElem!_pos a j hj]
  simp [toRq]

/-- A sum over `BitRev₈`'s images is the sum over `range 256`. -/
theorem sum_bitRev {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i ∈ range 256, f (bitRev 8 i) = ∑ m ∈ range 256, f m := by
  apply Finset.sum_nbij' (bitRev 8) (bitRev 8)
  · intro i hi; exact mem_range.2 (bitRev_lt i (mem_range.1 hi))
  · intro i hi; exact mem_range.2 (bitRev_lt i (mem_range.1 hi))
  · intro i hi; exact bitRev_bitRev i (mem_range.1 hi)
  · intro i hi; exact bitRev_bitRev i (mem_range.1 hi)
  · intro i _; rfl

/-- The roots' powers sum to `256 ζ ^ t` when `256 ∣ t`, and to zero otherwise. -/
theorem sum_roots (t : ℕ) :
    ∑ i ∈ range 256, ζ ^ ((2 * bitRev 8 i + 1) * t) = if 256 ∣ t then 256 * ζ ^ t else 0 := by
  have e : ∀ i, ζ ^ ((2 * bitRev 8 i + 1) * t) = ζ ^ t * (ζ ^ (2 * t)) ^ bitRev 8 i := fun i => by
    rw [← pow_mul, ← pow_add]; ring_nf
  simp only [e]
  rw [← mul_sum, sum_bitRev (fun m => (ζ ^ (2 * t)) ^ m), geom_ζ]
  split_ifs <;> ring

/-- One factor's coefficient, from the other's, of each coefficient of a
negacyclic product: the one index `l < 256` with `256 ∣ j + l + 511 k`. -/
theorem sum_partner (b : ℕ → Zq) (j k : ℕ) (hj : j < 256) (hk : k < 256) :
    ∑ l ∈ range 256, b l * (if 256 ∣ j + l + 511 * k then ζ ^ (j + l + 511 * k) else 0) =
      if j ≤ k then b (k - j) else -b (k + 256 - j) := by
  split_ifs with hjk
  · rw [sum_eq_single (k - j)]
    · rw [ite_eq_left (by omega), show j + (k - j) + 511 * k = 512 * k by omega, pow_mul, ζ_512, one_pow,
        mul_one]
    · intro l hl hne; rw [ite_eq_right (by have := mem_range.1 hl; omega), mul_zero]
    · intro h; exact absurd (mem_range.2 (by omega)) h
  · rw [sum_eq_single (k + 256 - j)]
    · rw [ite_eq_left (by omega), show j + (k + 256 - j) + 511 * k = 512 * k + 256 by omega, pow_add,
        pow_mul, ζ_512, one_pow, one_mul, ζ_256]
      ring
    · intro l hl hne; rw [ite_eq_right (by have := mem_range.1 hl; omega), mul_zero]
    · intro h; exact absurd (mem_range.2 (by omega)) h

/-- `NTT⁻¹(NTT(a) ∘ NTT(b))` is the negacyclic product of `a` and `b`. -/
theorem nttInv_mul (a b : IPoly) (k : ℕ) (hk : k < 256) :
    (nttInv (multiplyNTT (ntt (toRq a)) (ntt (toRq b))))[k]! = ofInt (negmul a b k) := by
  have hmul : ∀ i < 256, (multiplyNTT (ntt (toRq a)) (ntt (toRq b)))[i]! =
      (ntt (toRq a))[i]! * (ntt (toRq b))[i]! := fun i hi => by
    rw [getElem!_pos _ i hi, getElem!_pos (ntt (toRq a)) i hi, getElem!_pos (ntt (toRq b)) i hi]
    simp [multiplyNTT]
  rw [nttInv_get _ k hk, ← ζ_511]
  have hterm : ∀ i ∈ range 256, (multiplyNTT (ntt (toRq a)) (ntt (toRq b)))[i]! *
      (ζ ^ 511) ^ ((2 * bitRev 8 i + 1) * k) = ∑ j ∈ range 256, ∑ l ∈ range 256,
        ofInt a[j]! * ofInt b[l]! * ζ ^ ((2 * bitRev 8 i + 1) * (j + l + 511 * k)) := by
    intro i hi
    rw [hmul i (mem_range.1 hi), ntt_get _ i (mem_range.1 hi), ntt_get _ i (mem_range.1 hi), sum_mul,
      sum_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun l hl => ?_
    rw [toRq_get _ _ (mem_range.1 hj), toRq_get _ _ (mem_range.1 hl), ← pow_mul,
      show (2 * bitRev 8 i + 1) * (j + l + 511 * k) =
        (2 * bitRev 8 i + 1) * j + (2 * bitRev 8 i + 1) * l + 511 * ((2 * bitRev 8 i + 1) * k) by ring,
      pow_add, pow_add]
    ring
  rw [sum_congr rfl hterm, sum_comm]
  have hinner : ∀ j ∈ range 256, ∑ i ∈ range 256, ∑ l ∈ range 256,
      ofInt a[j]! * ofInt b[l]! * ζ ^ ((2 * bitRev 8 i + 1) * (j + l + 511 * k)) =
        256 * (ofInt a[j]! * if j ≤ k then ofInt b[k - j]! else -ofInt b[k + 256 - j]!) := by
    intro j hj
    rw [sum_comm]
    simp only [← mul_sum, sum_roots]
    rw [← sum_partner (fun l => ofInt b[l]!) j k (mem_range.1 hj) hk, mul_sum, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    split_ifs <;> ring
  rw [sum_congr rfl hinner, ← mul_sum, ← mul_assoc, show (8347681 : Zq) * 256 = 1 by decide, one_mul,
    negmul, ofInt_eq_cast, Int.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [ofInt_eq_cast, ofInt_eq_cast]
  split_ifs <;> simp [ofInt_eq_cast]

/-! ## `SampleInBall`'s weight -/

/-- The sum of the coefficients' magnitudes. -/
def weight (c : IPoly) : ℤ := ∑ k ∈ range 256, |c[k]!|

theorem set!_get' (v : IPoly) (i : ℕ) (x : ℤ) (k : ℕ) (hk : k < 256) :
    (v.set! i x)[k]! = if i = k then x else v[k]! := by
  rw [getElem!_pos _ k hk, getElem!_pos v k hk]
  simp only [Vector.set!, Vector.getElem_mk, Array.set!_eq_setIfInBounds]
  rw [Array.getElem_setIfInBounds (by simp; omega)]
  rfl

/-- Moving `c[j]` to an unused `c[i]` and setting `c[j]` to `±1` adds one to
the weight. -/
theorem weight_step (c : IPoly) (i j : ℕ) (hi : i < 256) (hj : j ≤ i) (hci : c[i]! = 0) (s : ℤ)
    (hs : |s| = 1) : weight ((c.set! i c[j]!).set! j s) = weight c + 1 := by
  unfold weight
  have hj' : j < 256 := by omega
  have hsplit : ∀ f : ℕ → ℤ, ∑ k ∈ range 256, f k = f j + ∑ k ∈ (range 256).erase j, f k :=
    fun f => (add_sum_erase _ _ (mem_range.2 hj')).symm
  rw [hsplit, hsplit (fun k => |c[k]!|), set!_get' _ _ _ _ hj', ite_eq_left rfl, hs]
  have hrest : ∑ k ∈ (range 256).erase j, |((c.set! i c[j]!).set! j s)[k]!| =
      ∑ k ∈ (range 256).erase j, |(c.set! i c[j]!)[k]!| :=
    sum_congr rfl fun k hk => by
      rw [set!_get' _ _ _ _ (mem_range.1 (mem_of_mem_erase hk)), ite_eq_right (Ne.symm (ne_of_mem_erase hk))]
  rw [hrest]
  by_cases hij : i = j
  · subst hij
    have e : ∀ k ∈ (range 256).erase i, |(c.set! i c[i]!)[k]!| = |c[k]!| := fun k hk => by
      rw [set!_get' _ _ _ _ (mem_range.1 (mem_of_mem_erase hk)), ite_eq_right (Ne.symm (ne_of_mem_erase hk))]
    rw [sum_congr rfl e, hci, abs_zero]
    ring
  · have hi' : i ∈ (range 256).erase j := mem_erase.2 ⟨hij, mem_range.2 hi⟩
    rw [← add_sum_erase _ _ hi', ← add_sum_erase _ _ hi', set!_get' _ _ _ _ hi, ite_eq_left rfl, hci,
      abs_zero]
    have e : ∀ k ∈ ((range 256).erase j).erase i, |(c.set! i c[j]!)[k]!| = |c[k]!| := fun k hk => by
      rw [set!_get' _ _ _ _ (mem_range.1 (mem_of_mem_erase (mem_of_mem_erase hk))),
        ite_eq_right (Ne.symm (ne_of_mem_erase hk))]
    rw [sum_congr rfl e]
    ring

theorem ballLoop_weight (τ : ℕ) (hb : Array Bool) :
    ∀ (out : List Byte) (c : IPoly) (i : ℕ) (r : IPoly), i ≤ 256 →
      (∀ k, i ≤ k → k < 256 → c[k]! = 0) → weight c + 256 = i + τ →
      ballLoop τ hb c i out = some r → weight r = τ
  | [], c, i, r, hi, _, hw, h => by
    simp only [ballLoop] at h
    split_ifs at h with h1
    cases h
    simp only [n] at h1
    omega
  | j :: out, c, i, r, hi, hz, hw, h => by
    simp only [ballLoop] at h
    split_ifs at h with h1 h2 h3
    · cases h
      simp only [n] at h1
      omega
    · exact ballLoop_weight τ hb out c i r hi hz hw h
    all_goals
      simp only [n] at h1
      refine ballLoop_weight τ hb out _ (i + 1) r (by omega) ?_ ?_ h
      · intro k hk hk'
        rw [set!_get' _ _ _ _ hk', set!_get' _ _ _ _ hk', ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hz k (by omega) hk'
      · rw [weight_step c i j.toNat (by omega) (by omega) (hz i le_rfl (by omega)) _ (by simp)]
        push_cast
        omega

/-- `SampleInBall`'s coefficients' magnitudes sum to `τ`. -/
theorem ball_weight (τ bound : ℕ) (hτ : τ ≤ 256) (ρ : List Byte) (c : IPoly)
    (h : sampleInBall τ bound ρ = some c) : weight c = τ := by
  unfold sampleInBall at h
  dsimp only at h
  split_ifs at h
  refine ballLoop_weight τ _ _ _ _ c (by omega) (fun k _ hk => ?_) ?_ h
  · rw [getElem!_pos (Vector.replicate n (0 : ℤ)) k hk]; simp
  · have h0 : ∀ k < 256, (Vector.replicate n (0 : ℤ))[k]! = 0 := fun k hk => by
      rw [getElem!_pos (Vector.replicate n (0 : ℤ)) k hk]; simp
    have : weight (Vector.replicate n (0 : ℤ)) = 0 :=
      sum_eq_zero fun k hk => by rw [h0 k (mem_range.1 hk), abs_zero]
    rw [this]
    omega

/-- A product with `c` of weight at most `τ` and `s` of coefficients at most
`η` has coefficients at most `τ η`. -/
theorem negmul_bound (c s : IPoly) (τ η : ℕ) (hc : weight c ≤ (τ : ℤ))
    (hs : ∀ k < 256, |s[k]!| ≤ (η : ℤ)) (k : ℕ) : |negmul c s k| ≤ (τ * η : ℤ) := by
  unfold negmul
  calc |∑ j ∈ range 256, c[j]! * (if j ≤ k then s[k - j]! else -s[k + 256 - j]!)|
      ≤ ∑ j ∈ range 256, |c[j]! * (if j ≤ k then s[k - j]! else -s[k + 256 - j]!)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range 256, |c[j]!| * (η : ℤ) := sum_le_sum fun j hj => by
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        split_ifs with hjk
        · by_cases hl : k - j < 256
          · exact hs _ hl
          · rw [getElem!_neg s _ hl]; simp
        · rw [abs_neg]
          by_cases hl : k + 256 - j < 256
          · exact hs _ hl
          · rw [getElem!_neg s _ hl]; simp
    _ = weight c * (η : ℤ) := by rw [weight, sum_mul]
    _ ≤ (τ * η : ℤ) := mul_le_mul_of_nonneg_right hc (by positivity)

/-- `c s` for `SampleInBall`'s `c` and `s` of coefficients at most `η`, in
`R_q`, is the integer polynomial `negmul c s`, of coefficients at most `τ η`. -/
theorem cs_bound (τ bound : ℕ) (hτ : τ ≤ 256) (ρ : List Byte) (c s : IPoly) (η : ℕ)
    (hc : sampleInBall τ bound ρ = some c) (hs : ∀ k < 256, |s[k]!| ≤ (η : ℤ)) (k : ℕ) (hk : k < 256) :
    (nttInv (multiplyNTT (ntt (toRq c)) (ntt (toRq s))))[k]! = ofInt (negmul c s k) ∧
      |negmul c s k| ≤ (τ * η : ℤ) :=
  ⟨nttInv_mul c s k hk, negmul_bound c s τ η (le_of_eq (ball_weight τ bound hτ ρ c hc)) hs k⟩

/-! ## Centered representatives -/

theorem val_ofInt (r : ℤ) : ((ofInt r).val : ℤ) = r % 8380417 := by
  unfold ofInt
  have h0 : 0 ≤ r % (q : ℤ) := Int.emod_nonneg _ (by decide)
  have h1 : r % (q : ℤ) < q := Int.emod_lt_of_pos _ (by decide)
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg h0]
  rfl

/-- `mod±` of a residue's value. -/
theorem modPm_ofInt (r : ℤ) :
    modPm (ofInt r).val q = if r % 8380417 > 4190208 then r % 8380417 - 8380417 else r % 8380417 := by
  unfold modPm
  rw [val_ofInt]
  have : ((q : ℕ) : ℤ) = 8380417 := rfl
  simp only [this, Int.emod_emod_of_dvd _ (dvd_refl _), show q / 2 = 4190208 from rfl]
  rfl

/-- An integer of magnitude at most `q / 2` is its residue's `mod±`. -/
theorem modPm_ofInt_small (r : ℤ) (h : |r| ≤ 4190208) : modPm (ofInt r).val q = r := by
  rw [modPm_ofInt]
  rw [abs_le] at h
  split_ifs <;> omega

/-- A coefficient as rind's reduction leaves it, within `6283009` of zero,
reaches a bound up to `q - 6283009` exactly when its residue's `‖·‖∞` does,
and below the bound is its residue's `mod±`. -/
theorem centered (r B : ℤ) (hr : |r| ≤ 6283009) (hB : B ≤ 2097408) :
    (B ≤ |r| ↔ B ≤ (normZq (ofInt r) : ℤ)) ∧ (|r| < B → modPm (ofInt r).val q = r) := by
  unfold normZq
  rw [Int.natCast_natAbs, modPm_ofInt]
  rw [abs_le] at hr
  refine ⟨?_, fun h => ?_⟩
  · split_ifs <;> simp only [le_abs] <;> omega
  · rw [abs_lt] at h
    split_ifs <;> omega

/-! ## Rounding -/

theorem zq_sub_ofInt (w : Zq) (e : ℤ) : w - ofInt e = ofInt ((w.val : ℤ) - e) := by
  rw [ofInt_eq_cast, ofInt_eq_cast, Int.cast_sub, Int.cast_natCast, Fin.cast_val_eq_self]

/-- `Decompose(r)`'s range: `r₀ ∈ [-γ₂, γ₂]` for `r₁ = 0`, and `r₀ ∈ (-γ₂, γ₂]`
for `1 ≤ r₁ < (q - 1)/(2γ₂)`. -/
def DecompRange (g : ℕ) (hi lo : ℤ) : Prop :=
  (hi = 0 ∧ -(g : ℤ) ≤ lo ∧ lo ≤ g) ∨
    (1 ≤ hi ∧ hi < ((q - 1) / (2 * g) : ℕ) ∧ -(g : ℤ) < lo ∧ lo ≤ g)

/-- `Decompose(r)` is in range and sums back to `r` modulo `q`. -/
theorem decompose_char (g : ℕ) (hg : g = 95232 ∨ g = 261888) (w : Zq) :
    DecompRange g (decompose g w).1 (decompose g w).2 ∧
      ∃ k : ℤ, (w.val : ℤ) = 2 * g * (decompose g w).1 + (decompose g w).2 + 8380417 * k := by
  have hw : w.val < 8380417 := w.isLt
  unfold decompose modPm DecompRange
  rcases hg with rfl | rfl <;> dsimp only <;> split_ifs <;>
    simp only [show q = 8380417 from rfl, Nat.reduceMul, Nat.reduceDiv, Nat.reduceSub, Nat.cast_ofNat, true_and] at * <;>
    refine ⟨by omega, ?_⟩ <;> first | exact ⟨0, by omega⟩ | exact ⟨1, by omega⟩

/-- The pair in range summing to `r` modulo `q` is `Decompose(r)`. -/
theorem decompose_unique (g : ℕ) (hg : g = 95232 ∨ g = 261888) (x : Zq) (hi lo : ℤ)
    (hr : DecompRange g hi lo) (hx : ∃ k : ℤ, (x.val : ℤ) = 2 * g * hi + lo + 8380417 * k) :
    decompose g x = (hi, lo) := by
  obtain ⟨hr', k', hk'⟩ := decompose_char g hg x
  obtain ⟨k, hk⟩ := hx
  have hxl : x.val < 8380417 := x.isLt
  unfold DecompRange at hr hr'
  rw [Prod.ext_iff]
  rcases hg with rfl | rfl <;>
    simp only [show q = 8380417 from rfl, Nat.reduceMul, Nat.reduceDiv, Nat.reduceSub, Nat.cast_ofNat] at * <;>
    generalize (decompose _ x).1 = hi' at * <;> generalize (decompose _ x).2 = lo' at * <;>
    have hkk : k = k' := (by omega) <;> subst hkk <;>
    have hh : hi = hi' := (by omega) <;> omega

/-- Subtracting `e` from `w` shifts `Decompose(w)`'s low part by `e`,
whenever the shifted part stays below `γ₂` in magnitude. -/
theorem decompose_sub (g : ℕ) (hg : g = 95232 ∨ g = 261888) (w : Zq) (e : ℤ)
    (h : |(decompose g w).2 - e| < g) :
    decompose g (w - ofInt e) = ((decompose g w).1, (decompose g w).2 - e) := by
  obtain ⟨hr, k, hk⟩ := decompose_char g hg w
  apply decompose_unique g hg
  · unfold DecompRange at hr ⊢
    rw [abs_lt] at h
    omega
  · rw [zq_sub_ofInt, val_ofInt]
    exact ⟨k - ((w.val : ℤ) - e) / 8380417, by omega⟩

/-- `‖LowBits(w - e)‖` reaches `γ₂ - β` exactly when `Decompose(w)`'s low part
less `e` does, for `|e| ≤ β ≤ 1000`. -/
theorem lowBits_sub_iff (g : ℕ) (hg : g = 95232 ∨ g = 261888) (β : ℕ) (hβ : β ≤ 1000) (w : Zq) (e : ℤ)
    (he : |e| ≤ β) :
    ((g : ℤ) - β ≤ |lowBits g (w - ofInt e)|) ↔ ((g : ℤ) - β ≤ |(decompose g w).2 - e|) := by
  by_cases hlt : |(decompose g w).2 - e| < g
  · rw [lowBits, decompose_sub g hg w e hlt]
  obtain ⟨hr, k, hk⟩ := decompose_char g hg w
  obtain ⟨hr', k', hk'⟩ := decompose_char g hg (w - ofInt e)
  unfold lowBits
  rw [zq_sub_ofInt] at hr' hk' ⊢
  rw [val_ofInt] at hk'
  unfold DecompRange at hr hr'
  rw [abs_le] at he
  rw [abs_lt] at hlt
  simp only [le_abs]
  have hw : w.val < 8380417 := w.isLt
  generalize (decompose g (ofInt _)).1 = hi' at *
  generalize (decompose g (ofInt _)).2 = lo' at *
  generalize (decompose g w).1 = hi at *
  generalize (decompose g w).2 = lo at *
  generalize ((w : ℕ) : ℤ) = W at *
  obtain ⟨t, ht, ht0⟩ : ∃ t : ℤ, 2 * (g : ℤ) * hi' + lo' = 2 * g * hi + lo - e + 8380417 * t ∧ (t = -1 ∨ t = 0 ∨ t = 1) := by
    refine ⟨k - (W - e) / 8380417 - k', by omega, ?_⟩
    rcases hg with rfl | rfl <;>
      simp only [show q = 8380417 from rfl, Nat.reduceMul, Nat.reduceDiv, Nat.reduceSub, Nat.cast_ofNat] at * <;>
      omega
  clear hk hk'
  rcases hg with rfl | rfl <;>
    simp only [show q = 8380417 from rfl, Nat.reduceMul, Nat.reduceDiv, Nat.reduceSub, Nat.cast_ofNat] at * <;>
    rcases ht0 with rfl | rfl | rfl <;> omega

/-! ## Decoding an encoded private key -/

theorem bitlen_lt (m : ℕ) : m < 2 ^ bitlen m := Nat.lt_log2_self

/-- `BitPack` as `SimpleBitPack` of `b - wᵢ`. -/
theorem bitPack_simple (w : IPoly) (a b : ℕ) :
    bitPack w a b = simpleBitPack (w.map fun wi => ((b : ℤ) - wi).toNat) (a + b) := by
  simp only [bitPack, simpleBitPack, Vector.toList_map, List.flatMap_map]

theorem bitPack_length (w : IPoly) (a b : ℕ) : (bitPack w a b).length = 32 * bitlen (a + b) := by
  rw [bitPack_simple, simpleBitPack_length]

/-- Algorithm 19 inverts Algorithm 17 on coefficients in `[-a, b]`. -/
theorem bitUnpack_bitPack (w : IPoly) (a b : ℕ) (hw : ∀ i < 256, -(a : ℤ) ≤ w[i]! ∧ w[i]! ≤ (b : ℤ)) :
    bitUnpack (bitPack w a b) a b = w := by
  apply Vector.ext
  intro i hi
  rw [← getElem!_pos _ i hi, ← getElem!_pos w i hi]
  have hwi := hw i hi
  have hc : 0 < bitlen (a + b) := by unfold bitlen; omega
  have hlt : ((b : ℤ) - w[i]!).toNat < 2 ^ bitlen (a + b) :=
    lt_of_le_of_lt (by omega) (bitlen_lt (a + b))
  have hm : (w.map fun wi => ((b : ℤ) - wi).toNat)[i]! = ((b : ℤ) - w[i]!).toNat := by
    rw [getElem!_pos (w.map _) i hi, Vector.getElem_map, getElem!_pos w i hi]
  rw [bitUnpack_val _ a b i hi (((b : ℤ) - w[i]!).toNat)]
  · omega
  · intro t
    by_cases ht : t < bitlen (a + b)
    · rw [bitPack_simple, simpleBitPack_bitOf _ _ _ (by simp only [n]; nlinarith),
        show (i * bitlen (a + b) + t) / bitlen (a + b) = i by
          rw [Nat.mul_comm, Nat.mul_add_div hc, Nat.div_eq_of_lt ht, Nat.add_zero],
        show (i * bitlen (a + b) + t) % bitlen (a + b) = t by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht], hm]
      simp [ht]
    · simp only [ht, decide_false, Bool.false_and]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-- Each piece of `len` bytes after `len · i` of a concatenation of `len`-byte
encodings is the `i`th. -/
theorem flatMap_piece {α : Type} [Inhabited α] (f : α → List Byte) (len : ℕ) (C : List Byte) :
    ∀ (xs : List α), (∀ x ∈ xs, (f x).length = len) → ∀ i < xs.length,
      ((xs.flatMap f ++ C).drop (len * i)).take len = f xs[i]!
  | [], _, i, hi => by simp at hi
  | x :: xs, hl, 0, _ => by
    rw [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.append_assoc,
      List.take_left' (hl x (List.mem_cons_self ..))]
    rfl
  | x :: xs, hl, i + 1, hi => by
    rw [List.flatMap_cons, List.append_assoc, show len * (i + 1) = (f x).length + len * i by
      rw [hl x (List.mem_cons_self ..)]; ring, List.drop_length_add_append,
      flatMap_piece f len C xs (fun y hy => hl y (List.mem_cons_of_mem _ hy)) i (by simpa using hi)]
    rfl

theorem pieces_flatMap {α : Type} [Inhabited α] (f : α → List Byte) (len : ℕ) (A C : List Byte) (xs : List α)
    (hl : ∀ x ∈ xs, (f x).length = len) :
    pieces (A ++ xs.flatMap f ++ C) A.length len xs.length = xs.map f := by
  apply List.ext_getElem (by simp [pieces])
  intro i h1 h2
  simp only [pieces, List.getElem_map, List.getElem_range]
  rw [List.append_assoc, List.drop_length_add_append, flatMap_piece f len C xs hl i (by simpa using h2),
    getElem!_pos xs i (by simpa using h2)]

/-- `skDecode` returns the parts `skEncode` encodes, when `s₁` and `s₂` are
in `[-η, η]` and `t₀` in `[-2^12 + 1, 2^12]`. -/
theorem skDecode_skEncode (p : Params) (ρ K tr : List Byte) (s1 s2 t0 : List IPoly)
    (hρ : ρ.length = 32) (hK : K.length = 32) (htr : tr.length = 64) (h1 : s1.length = p.ℓ)
    (h2 : s2.length = p.k) (h0 : t0.length = p.k)
    (hs1 : ∀ s ∈ s1, ∀ i < 256, -(p.η : ℤ) ≤ s[i]! ∧ s[i]! ≤ (p.η : ℤ))
    (hs2 : ∀ s ∈ s2, ∀ i < 256, -(p.η : ℤ) ≤ s[i]! ∧ s[i]! ≤ (p.η : ℤ))
    (ht0 : ∀ t ∈ t0, ∀ i < 256, -(2 ^ (d - 1) - 1 : ℤ) ≤ t[i]! ∧ t[i]! ≤ 2 ^ (d - 1)) :
    skDecode p (skEncode p ρ K tr s1 s2 t0) = (ρ, K, tr, s1, s2, t0) := by
  have hS : ∀ s : IPoly, (bitPack s p.η p.η).length = 32 * bitlen (2 * p.η) := fun s => by
    rw [bitPack_length, two_mul]
  have hT : ∀ t : IPoly, (bitPack t (2 ^ (d - 1) - 1) (2 ^ (d - 1))).length = 32 * d := fun t => by
    rw [bitPack_length]; decide
  have hP1 : (s1.flatMap (bitPack · p.η p.η)).length = 32 * bitlen (2 * p.η) * p.ℓ := by
    rw [List.length_flatMap, ← h1]; simp [hS, mul_comm]
  have hP2 : (s2.flatMap (bitPack · p.η p.η)).length = 32 * bitlen (2 * p.η) * p.k := by
    rw [List.length_flatMap, ← h2]; simp [hS, mul_comm]
  have hA : (ρ ++ K ++ tr).length = 128 := by simp [hρ, hK, htr]
  have e1 := pieces_flatMap (bitPack · p.η p.η) (32 * bitlen (2 * p.η)) (ρ ++ K ++ tr)
    (s2.flatMap (bitPack · p.η p.η) ++ t0.flatMap (bitPack · (2 ^ (d - 1) - 1) (2 ^ (d - 1)))) s1
    (fun s _ => hS s)
  have e2 := pieces_flatMap (bitPack · p.η p.η) (32 * bitlen (2 * p.η))
    (ρ ++ K ++ tr ++ s1.flatMap (bitPack · p.η p.η))
    (t0.flatMap (bitPack · (2 ^ (d - 1) - 1) (2 ^ (d - 1)))) s2 (fun s _ => hS s)
  have e0 := pieces_flatMap (bitPack · (2 ^ (d - 1) - 1) (2 ^ (d - 1))) (32 * d)
    (ρ ++ K ++ tr ++ s1.flatMap (bitPack · p.η p.η) ++ s2.flatMap (bitPack · p.η p.η)) [] t0
    (fun t _ => hT t)
  rw [hA, h1] at e1
  rw [List.length_append, hA, hP1, h2] at e2
  rw [List.length_append, List.length_append, hA, hP1, hP2, h0, List.append_nil] at e0
  unfold skDecode skEncode
  simp only [List.append_assoc] at e1 e2 e0 ⊢
  have hd : ∀ X : List Byte, (ρ ++ (K ++ X)).drop 64 = X := fun X => by
    rw [← List.append_assoc]; exact List.drop_left' (by simp [hρ, hK])
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
  · exact List.take_left' hρ
  · exact (congrArg (List.take 32) (List.drop_left' hρ)).trans (List.take_left' hK)
  · exact (congrArg (List.take 64) (hd _)).trans (List.take_left' htr)
  · dsimp only
    rw [e1, List.map_map]
    exact (List.map_congr_left fun s hs => bitUnpack_bitPack s _ _ (hs1 s hs)).trans (List.map_id' _)
  · dsimp only
    rw [e2, List.map_map]
    exact (List.map_congr_left fun s hs => bitUnpack_bitPack s _ _ (hs2 s hs)).trans (List.map_id' _)
  · dsimp only
    rw [e0, List.map_map]
    exact (List.map_congr_left fun t ht => bitUnpack_bitPack t _ _ (by
      intro i hi; have := ht0 t ht i hi
      simp only [show d = 13 from rfl] at this ⊢; norm_num at this ⊢; exact this)).trans (List.map_id' _)

end rind.spec.mldsa
