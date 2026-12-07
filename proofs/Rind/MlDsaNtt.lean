module
public import VerifiedGarbage.Spec.MlDsa
public import Rind.SymCrypt.NatBit
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.ZMod.Basic
@[expose] public section

/-!
# FIPS 204's NTT in closed form

FIPS 204 defines the NTT of `w` as its values at the roots `ζ ^ (2 * BitRev₈ i + 1)`
of `X ^ 256 + 1` (§2.5), and computes it with Algorithms 41 and 42, which VG's
spec transliterates. `ntt_get` and `nttInv_get` prove the algorithms compute
those values and back:

* `(ntt w)[i] = ∑ j < 256, w[j] * ζ ^ ((2 * BitRev₈ i + 1) * j)`, and
* `(nttInv g)[j] = 256⁻¹ * ∑ i < 256, g[i] * ζ⁻¹ ^ ((2 * BitRev₈ i + 1) * j)`,

with `256⁻¹ = 8347681` and `ζ⁻¹ = 731434`. The proof is `Rind.MlKem`'s for
FIPS 203, with an eighth layer: after `l` of Algorithm 41's layers, block `b`
of `2 ^ l` holds the residues modulo `X ^ (2 ^ (8 - l)) - root l b`
(`Residues`), and Algorithm 42 runs those layers backwards, each merging two
blocks and doubling the scale. s2n-bignum states its ML-DSA postconditions
with these sums, so `Rind.S2nMlDsa` bridges to them.
-/

open VG.Spec.MlDsa Finset

namespace rind.spec.mldsa

instance : NeZero q := ⟨by decide⟩

/- `Zq` is `Fin q`, whose ring structure Mathlib scopes to `Fin.CommRing`. -/
open Fin.CommRing

/-! ## Algorithm 41 as layers -/

/-- Algorithm 41's butterfly at `j`, across `len`, by `z`. -/
def bfly (z : Zq) (len : ℕ) (w : Poly) (j : ℕ) : Poly :=
  (w.set! (j + len) (w[j]! - z * w[j + len]!)).set! j
    ((w.set! (j + len) (w[j]! - z * w[j + len]!))[j]! + z * w[j + len]!)

/-- One block of one of Algorithm 41's layers, after `s.2` roots. -/
def step (len : ℕ) (s : Poly × ℕ) (start : ℕ) : Poly × ℕ :=
  ((List.range' start len).foldl (bfly (zetas (s.2 + 1)) len) s.1, s.2 + 1)

/-- One of Algorithm 41's layers, from the count `m` of roots its earlier
layers took, as the algorithm's `do` block runs it. -/
def layer (len : ℕ) (s : Poly × ℕ) : Poly × ℕ :=
  (List.range' 0 (n / (2 * len)) (2 * len)).foldl (step len) s

theorem ntt_eq_layers (w : Poly) :
    ntt w = ([128, 64, 32, 16, 8, 4, 2, 1].foldl (fun s len => layer len s) (w, 0)).1 := by
  unfold ntt
  simp only [Id.run, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure]
  rfl

theorem get_set! (g : Poly) (i p : ℕ) (a : Zq) (hi : i < 256) :
    (g.set! i a)[p]! = if p = i then a else g[p]! := by
  split_ifs with h
  · exact Vector.getElem!_set! ⟨hi, h⟩
  · exact Vector.getElem!_set!_ne (Ne.symm h)

theorem bfly_get (z : Zq) (len j p : ℕ) (w : Poly) (hj : j + len < 256) (hl : 0 < len) :
    (bfly z len w j)[p]! =
      if p = j then w[j]! + z * w[j + len]!
      else if p = j + len then w[j]! - z * w[j + len]!
      else w[p]! := by
  have hne : j ≠ j + len := by omega
  unfold bfly
  rw [get_set! _ _ _ _ (by omega : j < 256)]
  split_ifs with h1 h2 <;> rw [get_set! _ _ _ _ hj] <;> split_ifs <;> first | omega | rfl

/-- The butterflies of one block, from its `j`th on. -/
theorem block_get (z : ℕ → Zq) (c : ℕ) (len start p : ℕ) (hs : start + 2 * len ≤ 256) :
    ∀ k j (g : Poly), j + k = len →
    ((List.range' (start + j) k).foldl (bfly (z c) len) g)[p]! =
      if start + j ≤ p ∧ p < start + len then g[p]! + z c * g[p + len]!
      else if start + len + j ≤ p ∧ p < start + 2 * len then g[p - len]! - z c * g[p]!
      else g[p]! := by
  intro k
  induction k with
  | zero =>
    intro j g hk
    simp only [List.range'_zero, List.foldl_nil]
    split_ifs <;> first | omega | rfl
  | succ k ih =>
    intro j g hk
    rw [List.range'_succ, List.foldl_cons, show start + j + 1 = start + (j + 1) by omega,
      ih (j + 1) _ (by omega)]
    have hl : 0 < len := by omega
    have hjl : j < len := by omega
    have hj : start + j + len < 256 := by omega
    clear ih hk
    simp only [bfly_get _ _ _ _ _ hj hl]
    split_ifs <;> first | omega | rfl | (subst_vars; simp)

/-- The blocks of one of Algorithm 41's layers, from the `c`th on. -/
theorem blocks_get (len : ℕ) (hlen : 0 < len) :
    ∀ k c (s : Poly × ℕ), 2 * len * c + 2 * len * k = 256 →
    ((List.range' (2 * len * c) k (2 * len)).foldl (step len) s).2 = s.2 + k ∧
    ∀ p < 256, ((List.range' (2 * len * c) k (2 * len)).foldl (step len) s).1[p]! =
      if p < 2 * len * c then s.1[p]!
      else if (p - 2 * len * c) % (2 * len) < len then
        s.1[p]! + zetas (s.2 + 1 + (p - 2 * len * c) / (2 * len)) * s.1[p + len]!
      else s.1[p - len]! - zetas (s.2 + 1 + (p - 2 * len * c) / (2 * len)) * s.1[p]! := by
  intro k
  induction k with
  | zero =>
    intro c s hk
    refine ⟨rfl, fun p hp => ?_⟩
    have : p < 2 * len * c := by omega
    simp [this]
  | succ k ih =>
    intro c s hk
    have hc : 2 * len * c + 2 * len ≤ 256 := by
      have : 0 ≤ 2 * len * k := by positivity
      nlinarith
    rw [List.range'_succ, List.foldl_cons, show 2 * len * c + 2 * len = 2 * len * (c + 1) by ring]
    obtain ⟨ih2, ih1⟩ := ih (c + 1) (step len s (2 * len * c)) (by rw [Nat.mul_add]; linarith)
    refine ⟨by rw [ih2]; simp only [step]; omega, fun p hp => ?_⟩
    rw [ih1 p hp]
    have inner := fun q => block_get (fun m => zetas m) (s.2 + 1) len (2 * len * c) q hc len 0 s.1
      (by omega)
    simp only [Nat.add_zero] at inner
    simp only [step]
    by_cases h1 : p < 2 * len * c
    · have : p < 2 * len * (c + 1) := by nlinarith
      simp only [h1, this, ite_true, inner]
      split_ifs <;> first | omega | rfl
    · by_cases h2 : p < 2 * len * (c + 1)
      · simp only [h1, h2, ite_true, ite_false, inner]
        have hd : (p - 2 * len * c) / (2 * len) = 0 :=
          Nat.div_eq_of_lt (by rw [Nat.mul_add] at h2; omega)
        have hm : (p - 2 * len * c) % (2 * len) = p - 2 * len * c :=
          Nat.mod_eq_of_lt (by rw [Nat.mul_add] at h2; omega)
        rw [hd, hm, Nat.add_zero]
        rw [Nat.mul_add] at h2
        split_ifs <;> first | omega | rfl
      · simp only [h1, h2, ite_false]
        rw [Nat.mul_add] at h2
        have e : p - 2 * len * c = (p - (2 * len * c + 2 * len)) + 2 * len := by omega
        have hd : (p - 2 * len * c) / (2 * len) = (p - (2 * len * c + 2 * len)) / (2 * len) + 1 := by
          rw [e, Nat.add_div_right _ (by omega)]
        have hm : (p - 2 * len * c) % (2 * len) = (p - (2 * len * c + 2 * len)) % (2 * len) := by
          rw [e, Nat.add_mod_right]
        have o1 : ((List.range' (2 * len * c) len).foldl (bfly (zetas (s.2 + 1)) len) s.1)[p]! =
            s.1[p]! := by
          rw [inner]; split_ifs <;> first | omega | rfl
        have o2 : ((List.range' (2 * len * c) len).foldl (bfly (zetas (s.2 + 1)) len) s.1)[p + len]! =
            s.1[p + len]! := by
          rw [inner]; split_ifs <;> first | omega | rfl
        rw [hd, hm, Nat.mul_add, Nat.mul_one, o1,
          show s.2 + 1 + 1 + (p - (2 * len * c + 2 * len)) / (2 * len) =
            s.2 + 1 + ((p - (2 * len * c + 2 * len)) / (2 * len) + 1) by omega]
        split_ifs with h
        · rw [o2]
        · have := Nat.mod_add_div (p - (2 * len * c + 2 * len)) (2 * len)
          have o3 : ((List.range' (2 * len * c) len).foldl (bfly (zetas (s.2 + 1)) len) s.1)[p - len]! =
              s.1[p - len]! := by
            rw [inner]; split_ifs <;> first | omega | rfl
          rw [o3]

/-- One of Algorithm 41's layers. -/
theorem layer_get (len : ℕ) (hlen : 0 < len) (k : ℕ) (hk : 2 * len * k = 256) (s : Poly × ℕ) :
    (layer len s).2 = s.2 + k ∧ ∀ p < 256, (layer len s).1[p]! =
      if p % (2 * len) < len then s.1[p]! + zetas (s.2 + 1 + p / (2 * len)) * s.1[p + len]!
      else s.1[p - len]! - zetas (s.2 + 1 + p / (2 * len)) * s.1[p]! := by
  have hn : n / (2 * len) = k := by
    show 256 / (2 * len) = k
    rw [← hk, Nat.mul_div_cancel_left _ (by omega)]
  have := blocks_get len hlen k 0 s (by simpa using hk)
  simp only [Nat.mul_zero, Nat.sub_zero, Nat.not_lt_zero, ite_false] at this
  unfold layer
  rw [hn]
  exact this

/-! ## Algorithm 41 splits the residues -/

theorem sum_range_even_odd {M : Type*} [AddCommMonoid M] (F : ℕ → M) (n : ℕ) :
    ∑ s ∈ range (2 * n), F s = ∑ s ∈ range n, F (2 * s) + ∑ s ∈ range n, F (2 * s + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ]
    abel

/-- The root of the modulus of block `b` of the `2 ^ l` blocks after `l` of
Algorithm 41's layers. -/
def root (l b : ℕ) : Zq := ζ ^ ((2 * bitRev l b + 1) * 2 ^ (8 - l))

/-- After `l` of Algorithm 41's layers, block `b` of the `2 ^ l`, each of
`2 ^ (8 - l)` coefficients, holds `κ` times `f mod (X ^ (2 ^ (8 - l)) - root l b)`. -/
def Residues (l : ℕ) (κ : Zq) (g f : Poly) : Prop :=
  ∀ b < 2 ^ l, ∀ t < 2 ^ (8 - l),
    g[b * 2 ^ (8 - l) + t]! = κ * ∑ s ∈ range (2 ^ l), f[t + 2 ^ (8 - l) * s]! * root l b ^ s

theorem bitRev_split : ∀ l < 8, ∀ b < 2 ^ l,
    bitRev8 (2 ^ l + b) = (2 * bitRev (l + 1) (2 * b) + 1) * 2 ^ (8 - (l + 1)) ∧
    (2 * bitRev (l + 1) (2 * b + 1) + 1) * 2 ^ (8 - (l + 1)) = 256 + bitRev8 (2 ^ l + b) ∧
    (2 * bitRev l b + 1) * 2 ^ (8 - l) = 2 * bitRev8 (2 ^ l + b) := by
  decide +kernel

theorem ζ_256 : ζ ^ 256 = -1 := by decide

theorem roots (l b : ℕ) (hl : l < 8) (hb : b < 2 ^ l) :
    root (l + 1) (2 * b) = zetas (2 ^ l + b) ∧
    root (l + 1) (2 * b + 1) = - zetas (2 ^ l + b) ∧
    root l b = zetas (2 ^ l + b) ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := bitRev_split l hl b hb
  refine ⟨?_, ?_, ?_⟩
  · rw [root, zetas, h1]
  · rw [root, h2, pow_add, ζ_256, zetas]; ring
  · rw [root, h3, zetas, mul_comm 2, pow_mul]

theorem residues_zero (f : Poly) : Residues 0 1 f f := by
  intro b hb t ht
  have : b = 0 := by omega
  subst this
  simp

theorem div_mod_block (len b c t : ℕ) (hc : c < 2) (ht : t < len) :
    ((2 * b + c) * len + t) / (2 * len) = b ∧ ((2 * b + c) * len + t) % (2 * len) = c * len + t := by
  have e : (2 * b + c) * len + t = (c * len + t) + b * (2 * len) := by ring
  have hlt : c * len + t < 2 * len := by
    interval_cases c <;> omega
  rw [e, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right,
    Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
  simp

/-- One of Algorithm 41's layers splits each block in two. -/
theorem residues_step (l : ℕ) (hl : l < 8) (s : Poly × ℕ) (f : Poly) (hs : s.2 = 2 ^ l - 1)
    (h : Residues l 1 s.1 f) :
    (layer (2 ^ (7 - l)) s).2 = 2 ^ (l + 1) - 1 ∧ Residues (l + 1) 1 (layer (2 ^ (7 - l)) s).1 f := by
  set len := 2 ^ (7 - l) with hlen
  have hB' : 2 ^ (8 - (l + 1)) = len := by rw [hlen]; congr 1; omega
  have hB : 2 ^ (8 - l) = 2 * len := by
    rw [hlen, ← pow_succ']; congr 1; omega
  have hk : 2 * len * 2 ^ l = 256 := by
    rw [← hB, ← pow_add]; rw [show 8 - l + l = 8 by omega]; rfl
  have h1l : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  obtain ⟨hm2, hget⟩ := layer_get len (by positivity) (2 ^ l) hk s
  refine ⟨by rw [hm2, hs, pow_succ]; omega, ?_⟩
  intro b' hb' t ht
  rw [hB'] at ht ⊢
  obtain ⟨b, c, hc, rfl⟩ : ∃ b c, c < 2 ∧ b' = 2 * b + c := ⟨b' / 2, b' % 2, by omega, by omega⟩
  have hb : b < 2 ^ l := by rw [pow_succ] at hb'; omega
  have hp : (2 * b + c) * len + t < 256 := by
    have : (2 * b + c) * len + t < (2 * b + c + 1) * len := by nlinarith
    have : (2 * b + c + 1) * len ≤ 2 * len * 2 ^ l := by nlinarith
    omega
  obtain ⟨hd, hm⟩ := div_mod_block len b c t hc ht
  rw [hget _ hp, hd, hm, hs, show 2 ^ l - 1 + 1 + b = 2 ^ l + b by omega]
  obtain ⟨r0, r1, r2⟩ := roots l b hl hb
  set z := zetas (2 ^ l + b)
  rw [pow_succ', sum_range_even_odd, one_mul]
  have hlo := h b hb t (by omega)
  have hhi := h b hb (t + len) (by omega)
  rw [hB, r2, one_mul] at hlo hhi
  interval_cases c
  · simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero, show t < len from ht, ite_true]
    rw [show 2 * b * len + t = b * (2 * len) + t by ring, hlo,
      show b * (2 * len) + t + len = b * (2 * len) + (t + len) by ring, hhi, r0]
    refine congrArg₂ (· + ·) ?_ ?_
    · apply sum_congr rfl; intro s _
      rw [show t + len * (2 * s) = t + 2 * len * s by ring, pow_mul]
    · rw [Finset.mul_sum]; apply sum_congr rfl; intro s _
      rw [show t + len * (2 * s + 1) = t + len + 2 * len * s by ring, pow_succ z (2 * s), pow_mul]
      ring
  · have e1 : (2 * b + 1) * len + t - len = b * (2 * len) + t := by
      have : (2 * b + 1) * len + t = b * (2 * len) + t + len := by ring
      omega
    have e2 : (2 * b + 1) * len + t = b * (2 * len) + (t + len) := by ring
    have hn : ¬ 1 * len + t < len := by omega
    rw [ite_eq_right hn, e1, hlo, e2, hhi, r1, sub_eq_add_neg, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · apply sum_congr rfl; intro s _
      rw [show t + len * (2 * s) = t + 2 * len * s by ring, pow_mul, neg_sq]
    · apply sum_congr rfl; intro s _
      rw [show t + len * (2 * s + 1) = t + len + 2 * len * s by ring, pow_succ (-z) (2 * s),
        pow_mul, neg_sq]
      ring

/-- Algorithm 41's eight layers leave the residues modulo `X - root 8 b`. -/
theorem ntt_residues (w : Poly) : Residues 8 1 (ntt w) w := by
  rw [ntt_eq_layers]
  simp only [List.foldl_cons, List.foldl_nil]
  have r1 := residues_step 0 (by norm_num) (w, 0) w rfl (residues_zero w)
  have r2 := residues_step 1 (by norm_num) _ w r1.1 r1.2
  have r3 := residues_step 2 (by norm_num) _ w r2.1 r2.2
  have r4 := residues_step 3 (by norm_num) _ w r3.1 r3.2
  have r5 := residues_step 4 (by norm_num) _ w r4.1 r4.2
  have r6 := residues_step 5 (by norm_num) _ w r5.1 r5.2
  have r7 := residues_step 6 (by norm_num) _ w r6.1 r6.2
  have r8 := residues_step 7 (by norm_num) _ w r7.1 r7.2
  exact r8.2

/-- FIPS 204's `NTT`, Algorithm 41, evaluates `w` at `ζ ^ (2 * BitRev₈ i + 1)` (§2.5). -/
theorem ntt_get (w : Poly) (i : ℕ) (hi : i < 256) :
    (ntt w)[i]! = ∑ j ∈ range 256, w[j]! * ζ ^ ((2 * bitRev 8 i + 1) * j) := by
  have := ntt_residues w i hi 0 (by norm_num)
  simp only [root, show 8 - 8 = 0 from rfl, pow_zero, mul_one, one_mul, zero_add, add_zero,
    Nat.reducePow] at this
  rw [this]
  apply sum_congr rfl; intro j _
  rw [pow_mul]

/-! ## Algorithm 42 as layers -/

/-- Algorithm 42's butterfly at `j`, across `len`, by `z`. -/
def ibfly (z : Zq) (len : ℕ) (w : Poly) (j : ℕ) : Poly :=
  let w1 := w.set! j (w[j]! + w[j + len]!)
  let w2 := w1.set! (j + len) (w[j]! - w1[j + len]!)
  w2.set! (j + len) (z * w2[j + len]!)

/-- One block of one of Algorithm 42's layers, `s.2` roots before its end. -/
def istep (len : ℕ) (s : Poly × ℕ) (start : ℕ) : Poly × ℕ :=
  ((List.range' start len).foldl (ibfly (-zetas (s.2 - 1)) len) s.1, s.2 - 1)

/-- One of Algorithm 42's layers. -/
def ilayer (len : ℕ) (s : Poly × ℕ) : Poly × ℕ :=
  (List.range' 0 (n / (2 * len)) (2 * len)).foldl (istep len) s

theorem nttInv_eq_layers (w : Poly) :
    nttInv w = ([1, 2, 4, 8, 16, 32, 64, 128].foldl (fun s len => ilayer len s) (w, 256)).1.map
      (· * 8347681) := by
  unfold nttInv
  simp only [Id.run, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure]
  rfl

theorem ibfly_get (z : Zq) (len j p : ℕ) (w : Poly) (hj : j + len < 256) (hl : 0 < len) :
    (ibfly z len w j)[p]! =
      if p = j then w[j]! + w[j + len]!
      else if p = j + len then z * (w[j]! - w[j + len]!)
      else w[p]! := by
  unfold ibfly
  simp only [get_set! _ _ _ _ hj, get_set! _ _ _ _ (by omega : j < 256)]
  split_ifs <;> first | omega | rfl

/-- The butterflies of one of Algorithm 42's blocks, from its `j`th on. -/
theorem iblock_get (z : ℕ → Zq) (c : ℕ) (len start p : ℕ) (hs : start + 2 * len ≤ 256) :
    ∀ k j (g : Poly), j + k = len →
    ((List.range' (start + j) k).foldl (ibfly (z c) len) g)[p]! =
      if start + j ≤ p ∧ p < start + len then g[p]! + g[p + len]!
      else if start + len + j ≤ p ∧ p < start + 2 * len then z c * (g[p - len]! - g[p]!)
      else g[p]! := by
  intro k
  induction k with
  | zero =>
    intro j g hk
    simp only [List.range'_zero, List.foldl_nil]
    split_ifs <;> first | omega | rfl
  | succ k ih =>
    intro j g hk
    rw [List.range'_succ, List.foldl_cons, show start + j + 1 = start + (j + 1) by omega,
      ih (j + 1) _ (by omega)]
    have hl : 0 < len := by omega
    have hjl : j < len := by omega
    have hj : start + j + len < 256 := by omega
    clear ih hk
    simp only [ibfly_get _ _ _ _ _ hj hl]
    split_ifs <;> first | omega | rfl | (subst_vars; simp)

/-- The blocks of one of Algorithm 42's layers, from the `c`th on. -/
theorem iblocks_get (len : ℕ) (hlen : 0 < len) :
    ∀ k c (s : Poly × ℕ), 2 * len * c + 2 * len * k = 256 →
    ((List.range' (2 * len * c) k (2 * len)).foldl (istep len) s).2 = s.2 - k ∧
    ∀ p < 256, ((List.range' (2 * len * c) k (2 * len)).foldl (istep len) s).1[p]! =
      if p < 2 * len * c then s.1[p]!
      else if (p - 2 * len * c) % (2 * len) < len then s.1[p]! + s.1[p + len]!
      else -zetas (s.2 - 1 - (p - 2 * len * c) / (2 * len)) * (s.1[p - len]! - s.1[p]!) := by
  intro k
  induction k with
  | zero =>
    intro c s hk
    refine ⟨rfl, fun p hp => ?_⟩
    have : p < 2 * len * c := by omega
    simp [this]
  | succ k ih =>
    intro c s hk
    have hc : 2 * len * c + 2 * len ≤ 256 := by
      have : 0 ≤ 2 * len * k := by positivity
      nlinarith
    rw [List.range'_succ, List.foldl_cons, show 2 * len * c + 2 * len = 2 * len * (c + 1) by ring]
    obtain ⟨ih2, ih1⟩ := ih (c + 1) (istep len s (2 * len * c)) (by rw [Nat.mul_add]; linarith)
    refine ⟨by rw [ih2]; simp only [istep]; omega, fun p hp => ?_⟩
    rw [ih1 p hp]
    have inner := fun q => iblock_get (fun m => -zetas m) (s.2 - 1) len (2 * len * c) q hc len 0
      s.1 (by omega)
    simp only [Nat.add_zero] at inner
    simp only [istep]
    by_cases h1 : p < 2 * len * c
    · have : p < 2 * len * (c + 1) := by nlinarith
      simp only [h1, this, ite_true, inner]
      split_ifs <;> first | omega | rfl
    · by_cases h2 : p < 2 * len * (c + 1)
      · simp only [h1, h2, ite_true, ite_false, inner]
        have hd : (p - 2 * len * c) / (2 * len) = 0 :=
          Nat.div_eq_of_lt (by rw [Nat.mul_add] at h2; omega)
        have hm : (p - 2 * len * c) % (2 * len) = p - 2 * len * c :=
          Nat.mod_eq_of_lt (by rw [Nat.mul_add] at h2; omega)
        rw [hd, hm, Nat.sub_zero]
        rw [Nat.mul_add] at h2
        split_ifs <;> first | omega | rfl
      · simp only [h1, h2, ite_false]
        rw [Nat.mul_add] at h2
        have e : p - 2 * len * c = (p - (2 * len * c + 2 * len)) + 2 * len := by omega
        have hd : (p - 2 * len * c) / (2 * len) = (p - (2 * len * c + 2 * len)) / (2 * len) + 1 := by
          rw [e, Nat.add_div_right _ (by omega)]
        have hm : (p - 2 * len * c) % (2 * len) = (p - (2 * len * c + 2 * len)) % (2 * len) := by
          rw [e, Nat.add_mod_right]
        have o1 : ((List.range' (2 * len * c) len).foldl (ibfly (-zetas (s.2 - 1)) len) s.1)[p]! =
            s.1[p]! := by
          rw [inner]; split_ifs <;> first | omega | rfl
        have o2 : ((List.range' (2 * len * c) len).foldl (ibfly (-zetas (s.2 - 1)) len) s.1)[p + len]! =
            s.1[p + len]! := by
          rw [inner]; split_ifs <;> first | omega | rfl
        rw [hd, hm, Nat.mul_add, Nat.mul_one, o1, o2,
          show s.2 - 1 - 1 - (p - (2 * len * c + 2 * len)) / (2 * len) =
            s.2 - 1 - ((p - (2 * len * c + 2 * len)) / (2 * len) + 1) by omega]
        split_ifs with h
        · rfl
        · have := Nat.mod_add_div (p - (2 * len * c + 2 * len)) (2 * len)
          have o3 : ((List.range' (2 * len * c) len).foldl (ibfly (-zetas (s.2 - 1)) len) s.1)[p - len]! =
              s.1[p - len]! := by
            rw [inner]; split_ifs <;> first | omega | rfl
          rw [o3]

/-- One of Algorithm 42's layers. -/
theorem ilayer_get (len : ℕ) (hlen : 0 < len) (k : ℕ) (hk : 2 * len * k = 256) (s : Poly × ℕ) :
    (ilayer len s).2 = s.2 - k ∧ ∀ p < 256, (ilayer len s).1[p]! =
      if p % (2 * len) < len then s.1[p]! + s.1[p + len]!
      else -zetas (s.2 - 1 - p / (2 * len)) * (s.1[p - len]! - s.1[p]!) := by
  have hn : n / (2 * len) = k := by
    show 256 / (2 * len) = k
    rw [← hk, Nat.mul_div_cancel_left _ (by omega)]
  have := iblocks_get len hlen k 0 s (by simpa using hk)
  simp only [Nat.mul_zero, Nat.sub_zero, Nat.not_lt_zero, ite_false] at this
  unfold ilayer
  rw [hn]
  exact this

/-! ## Algorithm 42 merges the residues -/

theorem bitRev_merge : ∀ l < 8, ∀ b < 2 ^ l,
    bitRev8 (2 ^ (l + 1) - 1 - b) + bitRev8 (2 ^ l + b) = 256 := by
  decide +kernel

/-- One of Algorithm 42's layers merges each pair of blocks. -/
theorem merge_step (l : ℕ) (hl : l < 8) (κ : Zq) (s : Poly × ℕ) (f : Poly)
    (hs : s.2 = 2 ^ (l + 1)) (h : Residues (l + 1) κ s.1 f) :
    (ilayer (2 ^ (7 - l)) s).2 = 2 ^ l ∧ Residues l (2 * κ) (ilayer (2 ^ (7 - l)) s).1 f := by
  set len := 2 ^ (7 - l) with hlen
  have hB' : 2 ^ (8 - (l + 1)) = len := by rw [hlen]; congr 1; omega
  have hB : 2 ^ (8 - l) = 2 * len := by
    rw [hlen, ← pow_succ']; congr 1; omega
  have hk : 2 * len * 2 ^ l = 256 := by
    rw [← hB, ← pow_add]; rw [show 8 - l + l = 8 by omega]; rfl
  obtain ⟨hm2, hget⟩ := ilayer_get len (by positivity) (2 ^ l) hk s
  refine ⟨by rw [hm2, hs, pow_succ]; omega, ?_⟩
  intro b hb t ht
  rw [hB] at ht ⊢
  have hp : b * (2 * len) + t < 256 := by
    have : b * (2 * len) + t < (b + 1) * (2 * len) := by nlinarith
    have : (b + 1) * (2 * len) ≤ 2 * len * 2 ^ l := by nlinarith
    omega
  have hd : (b * (2 * len) + t) / (2 * len) = b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ht, Nat.zero_add]
  have hm : (b * (2 * len) + t) % (2 * len) = t := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  rw [hget _ hp, hd, hm, hs]
  obtain ⟨r0, r1, r2⟩ := roots l b hl hb
  set z := zetas (2 ^ l + b)
  have hb2 : 2 * b < 2 ^ (l + 1) := by rw [pow_succ]; omega
  have hb2' : 2 * b + 1 < 2 ^ (l + 1) := by rw [pow_succ]; omega
  have hz : zetas (2 ^ (l + 1) - 1 - b) * z = -1 := by
    rw [show z = ζ ^ bitRev8 (2 ^ l + b) from rfl, zetas, ← pow_add, bitRev_merge l hl b hb, ζ_256]
  set w := zetas (2 ^ (l + 1) - 1 - b)
  rw [r2]
  split_ifs with hlt
  · have hlo := h (2 * b) hb2 t (by rw [hB']; exact hlt)
    have hhi := h (2 * b + 1) hb2' t (by rw [hB']; exact hlt)
    rw [hB', r0] at hlo
    rw [hB', r1] at hhi
    rw [show b * (2 * len) + t = 2 * b * len + t by ring, hlo,
      show 2 * b * len + t + len = (2 * b + 1) * len + t by ring, hhi, pow_succ', sum_range_even_odd,
      sum_range_even_odd]
    simp only [mul_add, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro s _
    rw [show t + len * (2 * s) = t + 2 * len * s by ring, (even_two_mul s).neg_pow,
      (odd_two_mul_add_one s).neg_pow, ← pow_mul]
    ring
  · obtain ⟨u, rfl⟩ : ∃ u, t = len + u := ⟨t - len, by omega⟩
    have hlo := h (2 * b) hb2 u (by rw [hB']; omega)
    have hhi := h (2 * b + 1) hb2' u (by rw [hB']; omega)
    rw [hB', r0] at hlo
    rw [hB', r1] at hhi
    rw [neg_mul, ← mul_neg, neg_sub,
      show b * (2 * len) + (len + u) = (2 * b + 1) * len + u by ring, hhi,
      show (2 * b + 1) * len + u - len = 2 * b * len + u by
        rw [show (2 * b + 1) * len + u = 2 * b * len + u + len by ring]; omega, hlo,
      pow_succ', sum_range_even_odd, sum_range_even_odd]
    simp only [mul_add, mul_sub, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl; intro s _
    rw [show u + (len * (2 * s) + len * 1) = len + u + 2 * len * s by ring, (even_two_mul s).neg_pow,
      (odd_two_mul_add_one s).neg_pow, ← pow_mul, pow_succ]
    linear_combination (-2 * κ * f[len + u + 2 * len * s]! * z ^ (2 * s)) * hz

/-- Algorithm 42's eight layers, before its final scaling by `256⁻¹`, merge the
residues back into the coefficients scaled by 256. -/
theorem ilayers_residues (g f : Poly) (h : Residues 8 1 g f) :
    Residues 0 256
      ([1, 2, 4, 8, 16, 32, 64, 128].foldl (fun s len => ilayer len s) (g, 256)).1 f := by
  simp only [List.foldl_cons, List.foldl_nil]
  have r7 := merge_step 7 (by norm_num) 1 (g, 256) f rfl h
  have r6 := merge_step 6 (by norm_num) _ _ f r7.1 r7.2
  have r5 := merge_step 5 (by norm_num) _ _ f r6.1 r6.2
  have r4 := merge_step 4 (by norm_num) _ _ f r5.1 r5.2
  have r3 := merge_step 3 (by norm_num) _ _ f r4.1 r4.2
  have r2 := merge_step 2 (by norm_num) _ _ f r3.1 r3.2
  have r1 := merge_step 1 (by norm_num) _ _ f r2.1 r2.2
  have r0 := merge_step 0 (by norm_num) _ _ f r1.1 r1.2
  rw [show (2 : Zq) * (2 * (2 * (2 * (2 * (2 * (2 * (2 * 1))))))) = 256 by decide] at r0
  exact r0.2

/-! ## Orthogonality of the roots

`ζ` has order 512, so the sum of `ω ^ j` over `j < 256` vanishes for each
`ω = ζ ^ (2 * m)` but 1. That makes `invClosed` a right inverse of `ntt`, and the
layer chain makes `nttInv` a left inverse, so `nttInv` is `invClosed`. -/

instance : Fact (Nat.Prime q) := ⟨by norm_num⟩

theorem orderOf_ζ : orderOf ζ = 512 := by
  have h1 : ¬ ζ ^ 2 ^ 8 = 1 := by rw [show 2 ^ 8 = 256 from rfl, ζ_256]; decide
  have h2 : ζ ^ 2 ^ (8 + 1) = 1 := by
    rw [pow_succ, pow_mul, show 2 ^ 8 = 256 from rfl, ζ_256, neg_one_sq]
  exact orderOf_eq_prime_pow h1 h2

theorem ζ_pow_eq_one (n : ℕ) : ζ ^ n = 1 ↔ 512 ∣ n := by
  rw [← orderOf_ζ, orderOf_dvd_iff_pow_eq_one]

theorem geom_ζ (m : ℕ) :
    ∑ j ∈ range 256, (ζ ^ (2 * m)) ^ j = if 256 ∣ m then 256 else 0 := by
  split_ifs with hm
  · rw [(ζ_pow_eq_one _).2 (by omega)]; simp
  · have hne : ζ ^ (2 * m) - 1 ≠ 0 := by
      rw [sub_ne_zero, Ne, ζ_pow_eq_one]; omega
    have hgeom := geom_sum_mul (ζ ^ (2 * m)) 256
    rw [← pow_mul, (ζ_pow_eq_one (2 * m * 256)).2 (by omega), sub_self] at hgeom
    -- `Zq` is `Fin q`, which Mathlib makes a ring but not a field, so cancel in `ZMod q`.
    have e := congrArg (ZMod.finEquiv q) hgeom
    rw [map_mul, map_zero] at e
    have hne' : ZMod.finEquiv q (ζ ^ (2 * m) - 1) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (ZMod.finEquiv q).injective]; exact hne
    exact (map_eq_zero_iff _ (ZMod.finEquiv q).injective).1 ((mul_eq_zero.1 e).resolve_right hne')

theorem bitRev_lt : ∀ i < 256, bitRev 8 i < 256 := by decide +kernel
theorem bitRev_bitRev : ∀ i < 256, bitRev 8 (bitRev 8 i) = i := by decide +kernel

theorem ζ_511 : ζ ^ 511 = 731434 := by decide

/-- The closed form of FIPS 204's `NTT⁻¹`, Algorithm 42. -/
def invClosed (g : Poly) : Poly :=
  Vector.ofFn fun k => 8347681 * ∑ i ∈ range 256, g[i]! * 731434 ^ ((2 * bitRev 8 i + 1) * k.val)

theorem invClosed_get (g : Poly) (j : ℕ) (hj : j < 256) :
    (invClosed g)[j]! = 8347681 * ∑ i ∈ range 256, g[i]! * 731434 ^ ((2 * bitRev 8 i + 1) * j) := by
  rw [getElem!_pos (invClosed g) j hj]
  simp only [invClosed, Vector.getElem_ofFn]

theorem ntt_invClosed (g : Poly) (a : ℕ) (ha : a < 256) : (ntt (invClosed g))[a]! = g[a]! := by
  rw [ntt_get _ a ha]
  have hF : ∀ j ∈ range 256, (invClosed g)[j]! * ζ ^ ((2 * bitRev 8 a + 1) * j) =
      8347681 * ∑ i ∈ range 256, g[i]! *
        (ζ ^ (2 * (511 * bitRev 8 i + bitRev 8 a + 256))) ^ j := by
    intro j hj
    rw [invClosed_get g j (mem_range.1 hj), mul_assoc, sum_mul]
    refine congrArg (8347681 * ·) (sum_congr rfl fun i _ => ?_)
    rw [← ζ_511, mul_assoc, ← pow_mul, ← pow_add, ← pow_mul]
    rw [show 511 * ((2 * bitRev 8 i + 1) * j) + (2 * bitRev 8 a + 1) * j =
      2 * (511 * bitRev 8 i + bitRev 8 a + 256) * j by ring]
  rw [sum_congr rfl hF, ← mul_sum, sum_comm]
  simp only [← mul_sum, geom_ζ]
  rw [sum_eq_single a]
  · have : 256 ∣ 511 * bitRev 8 a + bitRev 8 a + 256 := by omega
    rw [ite_eq_left this, ← mul_assoc, mul_comm _ (g[a]!), mul_assoc]
    rw [show (8347681 : Zq) * 256 = 1 by decide, mul_one]
  · intro i hi hia
    have h1 := bitRev_lt i (mem_range.1 hi)
    have h2 := bitRev_lt a ha
    have : bitRev 8 i ≠ bitRev 8 a := fun e => hia (by
      rw [← bitRev_bitRev i (mem_range.1 hi), e, bitRev_bitRev a ha])
    rw [ite_eq_right (by omega), mul_zero]
  · intro h; exact absurd (mem_range.2 ha) h

/-- FIPS 204's `NTT⁻¹`, Algorithm 42, in closed form: the values back to the coefficients. -/
theorem nttInv_get (g : Poly) (j : ℕ) (hj : j < 256) :
    (nttInv g)[j]! = 8347681 * ∑ i ∈ range 256, g[i]! * 731434 ^ ((2 * bitRev 8 i + 1) * j) := by
  have hres : Residues 8 1 g (invClosed g) := by
    intro i hi t ht
    have := ntt_residues (invClosed g) i hi t ht
    rw [← this]
    simp only [show 8 - 8 = 0 from rfl, pow_zero] at ht ⊢
    have ht0 : t = 0 := by omega
    subst ht0
    rw [mul_one, add_zero, ntt_invClosed g i hi]
  have h0 := ilayers_residues g _ hres 0 (by norm_num) j (by norm_num; omega)
  simp only [pow_zero, show 8 - 0 = 8 from rfl, zero_mul, zero_add, sum_range_one, mul_zero,
    add_zero, mul_one] at h0
  rw [nttInv_eq_layers, ← invClosed_get g j hj]
  rw [getElem!_pos _ j hj, Vector.getElem_map, ← getElem!_pos _ j hj, h0, mul_comm, ← mul_assoc,
    show (8347681 : Zq) * 256 = 1 by decide, one_mul]

end rind.spec.mldsa
