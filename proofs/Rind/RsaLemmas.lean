module
public import Rind.Rsa
public import Rind.Spec
public import Mathlib.Tactic
@[expose] public section
open Aeneas Aeneas.Std

/-! Arithmetic the RSA proofs rest on: Montgomery reduction's bound, and the
quotient estimate of one step of Knuth's algorithm D, each over `Nat`. -/

namespace rind.spec.rsa

/-! ## Montgomery reduction -/

/-- A Montgomery reduction's result is below twice the modulus: `n·q + a`
is `R·T` for `q < R` and `a < n²`, with `n < R`. -/
theorem redc_lt {n q a T R : Nat} (hR : n < R) (hq : q < R) (ha : a < n * n)
    (heq : n * q + a = R * T) : T < 2 * n := by
  by_contra h
  push Not at h
  have h1 : R * (2 * n) ≤ R * T := Nat.mul_le_mul_left _ h
  have h2 : n * q < n * R := Nat.mul_lt_mul_of_pos_left hq (by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at ha
    · exact hn)
  have h3 : n * n ≤ n * R := Nat.mul_le_mul_left _ hR.le
  nlinarith

/-- A Montgomery reduction's result is `a / R` modulo `n`. -/
theorem redc_mod {n q a T R : Nat} (heq : n * q + a = R * T) : T * R % n = a % n := by
  rw [Nat.mul_comm, ← heq, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]

/-! ## One step of Knuth's algorithm D

`N = T3·S + rN` is divided by `D = D2·S + rD`, each `rN` and `rD` below `S`:
`T3` is the dividend's top three words and `D2` the divisor's top two. -/

section knuth
variable {S T3 D2 rN rD : Nat}

/-- A quotient digit whose product with `D2` exceeds `T3` is too large. -/
theorem knuth_gt (hrN : rN < S) (q : Nat) (hq : T3 < q * D2) :
    (T3 * S + rN) / (D2 * S + rD) < q := by
  have hS : 0 < S := by omega
  rw [Nat.div_lt_iff_lt_mul (by
    rcases Nat.eq_zero_or_pos D2 with h | h
    · subst h; simp at hq
    · positivity)]
  have : (T3 + 1) * S ≤ q * D2 * S := Nat.mul_le_mul_right _ hq
  nlinarith

/-- A quotient digit at most `T3 / D2` is at most one too large, for
`D2` of at least `B` and `T3` below `(D2 + 1)·B`. -/
theorem knuth_le_succ (hrD : rD < S) {B : Nat} (hB0 : 0 < B) (hB : B ≤ D2) (hT : T3 < (D2 + 1) * B)
    (q : Nat) (hq : q * D2 ≤ T3) : q ≤ (T3 * S + rN) / (D2 * S + rD) + 1 := by
  have hS : 0 < S := by omega
  have hD2 : 0 < D2 + 1 := by omega
  -- `T3 / (D2 + 1)` is at most the quotient, since `D < (D2 + 1)·S`.
  have hlow : T3 / (D2 + 1) ≤ (T3 * S + rN) / (D2 * S + rD) := by
    rw [Nat.le_div_iff_mul_le (by nlinarith)]
    have h1 : T3 / (D2 + 1) * (D2 + 1) ≤ T3 := Nat.div_mul_le_self _ _
    have h2 : T3 / (D2 + 1) * rD ≤ T3 / (D2 + 1) * S := Nat.mul_le_mul_left _ hrD.le
    nlinarith
  -- and `q` at most `T3 / D2`, which is at most one more.
  have hq' : q ≤ T3 / D2 := (Nat.le_div_iff_mul_le (by omega)).mpr hq
  have hstep : T3 / D2 ≤ T3 / (D2 + 1) + 1 := by
    set s := T3 / (D2 + 1)
    set r := T3 % (D2 + 1)
    have hdecomp : T3 = (D2 + 1) * s + r := (Nat.div_add_mod _ _).symm
    have hr : r < D2 + 1 := Nat.mod_lt _ hD2
    have hs : s < B := by
      rw [Nat.div_lt_iff_lt_mul hD2]
      nlinarith
    rw [Nat.div_le_iff_le_mul_add_pred (by omega), hdecomp, Nat.mul_succ, Nat.succ_mul]
    omega
  omega

end knuth

/-- The first estimate, the top two words of `U` over `D`'s top word, or
`B - 1` when those reach it, is at least `U / D`: `U` is `T2·S + rU` and `D`
at least `d1·S`, with `U < D·B`. -/
theorem knuth_q0_ge {B S T2 rU D d1 : Nat} (hrU : rU < S) (hD : d1 * S ≤ D) (hUD : T2 * S + rU < D * B)
    (hd1 : 0 < d1) : (T2 * S + rU) / D ≤ if T2 / B < d1 then T2 / d1 else B - 1 := by
  have hS : 0 < S := by omega
  have hDpos : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h | h
    · subst h; simp at hUD
    · exact h
  have hQB : (T2 * S + rU) / D < B := by
    rw [Nat.div_lt_iff_lt_mul hDpos]; linarith
  split
  · rw [Nat.le_div_iff_mul_le hd1]
    set Q := (T2 * S + rU) / D
    have h1 : Q * D ≤ T2 * S + rU := Nat.div_mul_le_self _ _
    have h2 : Q * (d1 * S) ≤ Q * D := Nat.mul_le_mul_left _ hD
    have h3 : Q * d1 * S < (T2 + 1) * S := by nlinarith
    have := Nat.lt_of_mul_lt_mul_right h3
    omega
  · omega

/-- A quotient digit `q` with `Q ≤ q ≤ Q + 1` for `Q = U / D`, whose
product with `D` is subtracted from `U` as `low`, the `K`-word difference,
and the words `u2 - cy - bw` above it. The difference is `U mod D` when the
words above do not go negative, and `low + D - K` is when they do. -/
theorem msub_result {U D K q low u2 cy bw : Nat} (hD : 0 < D) (hDK : D ≤ K) (hlow : low < K)
    (hbw : bw ≤ 1) (hq1 : U / D ≤ q) (hq2 : q ≤ U / D + 1)
    (heq : (U : Int) - q * D = low + K * ((u2 : Int) - cy - bw)) :
    (¬(u2 < cy ∨ (u2 = cy ∧ bw = 1)) → low = U % D) ∧
      ((u2 < cy ∨ (u2 = cy ∧ bw = 1)) → K ≤ low + D ∧ low + D - K = U % D) := by
  have hdm := Nat.div_add_mod U D
  have hr := Nat.mod_lt U hD
  set Q := U / D
  set r := U % D
  have hU : (U : Int) = Q * D + r := by rw [Nat.mul_comm] at hdm; exact_mod_cast hdm.symm
  rcases (show q = Q ∨ q = Q + 1 by omega) with rfl | rfl
  · -- `U - q·D` is `r`, below `D`, so no borrow reaches above.
    have h : (r : Int) = low + K * ((u2 : Int) - cy - bw) := by rw [← heq, hU]; ring
    have ht : (u2 : Int) - cy - bw = 0 := by
      rcases lt_trichotomy ((u2 : Int) - cy - bw) 0 with h1 | h1 | h1
      · nlinarith
      · exact h1
      · nlinarith
    refine ⟨fun _ => by rw [ht] at h; omega, fun hneg => ?_⟩
    exfalso; omega
  · -- `U - q·D` is `r - D`, negative.
    have h : (r : Int) - D = low + K * ((u2 : Int) - cy - bw) := by rw [← heq, hU]; push_cast; ring
    have ht : (u2 : Int) - cy - bw = -1 := by
      rcases lt_trichotomy ((u2 : Int) - cy - bw) (-1) with h1 | h1 | h1
      · nlinarith
      · exact h1
      · have : 0 ≤ (u2 : Int) - cy - bw := by omega
        nlinarith
    refine ⟨fun hpos => ?_, fun _ => ?_⟩
    · exfalso; omega
    · rw [ht] at h; omega

/-- Möller and Granlund's estimate of a quotient word ("Improved division by
invariant integers", 2011): with `v` the reciprocal of `d1`,
`(B + v)·d1 < B² ≤ (B + v + 1)·d1`, and `u2 ≤ d1 < B`, `u2 + u2·v / B` is
below `B`, its product with `d1` at most `u2·B + u1`, and it at most three
below their quotient. -/
theorem recip_estimate {B v d1 u2 u1 : Nat} (hv : (B + v) * d1 < B * B) (hv1 : B * B ≤ (B + v + 1) * d1)
    (hvB : v < B) (hd1 : d1 < B) (hu2 : u2 ≤ d1) (hu1 : u1 < B) :
    u2 + u2 * v / B < B ∧ (u2 + u2 * v / B) * d1 ≤ u2 * B + u1 ∧
      u2 * B + u1 < (u2 + u2 * v / B + 4) * d1 := by
  have hB : 0 < B := by omega
  have hq : u2 + u2 * v / B = u2 * (B + v) / B := by
    rw [mul_add, Nat.add_comm (u2 * B), Nat.add_mul_div_right _ _ hB, Nat.add_comm]
  rw [hq]
  obtain ⟨q, hqd⟩ : ∃ q, q = u2 * (B + v) / B := ⟨_, rfl⟩
  rw [← hqd]
  have h1 : q * B ≤ u2 * (B + v) := by rw [hqd]; exact Nat.div_mul_le_self _ _
  have h2 : u2 * (B + v) < (q + 1) * B := by
    have hdm := Nat.div_add_mod (u2 * (B + v)) B
    rw [← hqd] at hdm
    have := Nat.mod_lt (u2 * (B + v)) hB
    calc u2 * (B + v) = B * q + u2 * (B + v) % B := hdm.symm
      _ < B * q + B := by omega
      _ = (q + 1) * B := by ring
  have h3 : u2 * (B + v) ≤ d1 * (B + v) := Nat.mul_le_mul_right _ hu2
  refine ⟨?_, ?_, ?_⟩
  · have : q * B < B * B := by
      calc q * B ≤ u2 * (B + v) := h1
        _ ≤ d1 * (B + v) := h3
        _ = (B + v) * d1 := by ring
        _ < B * B := hv
    exact Nat.lt_of_mul_lt_mul_right this
  · have h4 : q * d1 * B ≤ u2 * B * B := by
      calc q * d1 * B = q * B * d1 := by ring
        _ ≤ u2 * (B + v) * d1 := Nat.mul_le_mul_right _ h1
        _ = u2 * ((B + v) * d1) := by ring
        _ ≤ u2 * (B * B) := Nat.mul_le_mul_left _ hv.le
        _ = u2 * B * B := by ring
    have := Nat.le_of_mul_le_mul_right h4 hB
    omega
  · have h4 : (u2 * B + u1) * B < (u2 + 1) * (B * B) := by
      calc (u2 * B + u1) * B < (u2 * B + B) * B := Nat.mul_lt_mul_of_pos_right (by omega) hB
        _ = (u2 + 1) * (B * B) := by ring
    have h5 : (u2 + 1) * (B * B) ≤ (u2 + 1) * ((B + v + 1) * d1) := Nat.mul_le_mul_left _ hv1
    have h6 : u2 * (B + v) + (u2 + B + v + 1) ≤ (q + 4) * B := by nlinarith
    have h7 : (u2 * B + u1) * B < (q + 4) * d1 * B := by
      calc (u2 * B + u1) * B < (u2 + 1) * ((B + v + 1) * d1) := lt_of_lt_of_le h4 h5
        _ = (u2 * (B + v) + (u2 + B + v + 1)) * d1 := by ring
        _ ≤ (q + 4) * B * d1 := Nat.mul_le_mul_right _ h6
        _ = (q + 4) * d1 * B := by ring
    exact Nat.lt_of_mul_lt_mul_right h7

/-- Knuth's Theorem B (TAOCP 4.3.1): an estimate `q` at most both `num / d1`
and `B - 1` is at most two above `W / D`, for `d1` of at least `B / 2`, `W`
of at least `num·L`, and `D` below `(d1 + 1)·L`. -/
theorem knuth_b {B L W D d1 num q : Nat} (hD0 : 0 < D) (hq : q * d1 ≤ num) (hqB : q ≤ B - 1)
    (hW : num * L ≤ W) (hD : D < (d1 + 1) * L) (hd1 : B ≤ 2 * d1) : q ≤ W / D + 2 := by
  by_contra hc
  push Not at hc
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = W / D := ⟨_, rfl⟩
  rw [← hQd] at hc
  have h1 : W < (Q + 1) * D := by
    have hdm := Nat.div_add_mod W D
    rw [← hQd] at hdm
    have := Nat.mod_lt W hD0
    calc W = D * Q + W % D := hdm.symm
      _ < D * Q + D := by omega
      _ = (Q + 1) * D := by ring
  have h2 : q * d1 * L < (Q + 1) * (d1 + 1) * L := by
    calc q * d1 * L ≤ num * L := Nat.mul_le_mul_right _ hq
      _ ≤ W := hW
      _ < (Q + 1) * D := h1
      _ ≤ (Q + 1) * ((d1 + 1) * L) := Nat.mul_le_mul_left _ hD.le
      _ = (Q + 1) * (d1 + 1) * L := by ring
  have h3 : q * d1 < (Q + 1) * (d1 + 1) := Nat.lt_of_mul_lt_mul_right h2
  have h4 : (Q + 3) * d1 ≤ q * d1 := Nat.mul_le_mul_right _ (by omega)
  have h5 : 2 * d1 < Q + 1 := by nlinarith
  omega

/-- One step of algorithm D with an estimate `q` at most `B - 1`, with
`q·d1 + rem = u2·B + u1` and `rem < d1` unless `q` is `B - 1`, then Knuth's
test of it against the next word (step D3) once. `W·B` and `D·B` are laid
out by their top three and two words over `S`, `d1` is at least `B / 2`, and
`W` is below `D·B`. Where the test fails, `q - 1`, and otherwise `q`, is
`W / D` or one more. -/
theorem recip_refine {B S W D u2 u1 u0 d1 d0 rN rD q rem : Nat}
    (hu1 : u1 < B) (hu0 : u0 < B) (hd0 : d0 < B) (hd1B : d1 < B) (hd1 : B ≤ 2 * d1)
    (hW : W * B = ((u2 * B + u1) * B + u0) * S + rN) (hrN : rN < S)
    (hD : D * B = (d1 * B + d0) * S + rD) (hrD : rD < S) (hWD : W < D * B)
    (hrem : q * d1 + rem = u2 * B + u1) (hqB : q ≤ B - 1) (hq : q = B - 1 ∨ rem < d1) :
    ((rem < B ∧ rem * B + u0 < q * d0) → 1 ≤ q ∧ W / D ≤ q - 1 ∧ q - 1 ≤ W / D + 1) ∧
      (¬(rem < B ∧ rem * B + u0 < q * d0) → W / D ≤ q ∧ q ≤ W / D + 1) := by
  have hB : 0 < B := by omega
  have hS : 0 < S := by omega
  have hd1p : 0 < d1 := by omega
  have hqB' : q + 1 ≤ B := by omega
  have hQ : W / D = W * B / (D * B) := (Nat.mul_div_mul_right W D hB).symm
  obtain ⟨num, hnum⟩ : ∃ n, n = u2 * B + u1 := ⟨_, rfl⟩
  obtain ⟨T3, hT3⟩ : ∃ t, t = num * B + u0 := ⟨_, rfl⟩
  obtain ⟨D2, hD2⟩ : ∃ t, t = d1 * B + d0 := ⟨_, rfl⟩
  rw [← hnum] at hW hrem
  rw [← hT3] at hW
  rw [← hD2] at hD
  have hBD2 : B ≤ D2 := by have := Nat.le_mul_of_pos_left B hd1p; omega
  have hDpos : 0 < D * B := by have := Nat.mul_pos (show 0 < D2 by omega) hS; omega
  have hT : T3 < (D2 + 1) * B := by
    have hrB : rD * B < S * B := Nat.mul_lt_mul_of_pos_right hrD hB
    have h1 : T3 * S < (D2 + 1) * B * S := by
      calc T3 * S ≤ W * B := by omega
        _ < D * B * B := Nat.mul_lt_mul_of_pos_right hWD hB
        _ = (D2 * S + rD) * B := by rw [hD]
        _ = D2 * S * B + rD * B := by ring
        _ < D2 * S * B + S * B := by omega
        _ = (D2 + 1) * B * S := by ring
    exact Nat.lt_of_mul_lt_mul_right h1
  have hnumD2 : num ≤ D2 := by
    have h1 : num * B < (D2 + 1) * B := by omega
    have := Nat.lt_of_mul_lt_mul_right h1
    omega
  have hu2 : u2 ≤ d1 := by
    by_contra h
    push Not at h
    have h1 := Nat.mul_le_mul_right B (show d1 + 1 ≤ u2 by omega)
    rw [Nat.add_mul, one_mul] at h1
    omega
  have hE : num * (S * B) + (u0 * S + rN) = W * B := by rw [hW, hT3]; ring
  -- `W / D` is at most `q`,
  have hlow : W / D ≤ q := by
    have hrU : u0 * S + rN < S * B := by
      have h1 := Nat.mul_le_mul_right S (show u0 + 1 ≤ B by omega)
      rw [Nat.add_mul, one_mul, Nat.mul_comm B S] at h1
      omega
    have hdS : d1 * (S * B) ≤ D * B := by
      have h1 : d1 * (S * B) ≤ D2 * S := by
        calc d1 * (S * B) = d1 * B * S := by ring
          _ ≤ D2 * S := Nat.mul_le_mul_right _ (by omega)
      omega
    have h := knuth_q0_ge (B := B) (S := S * B) (T2 := num) (rU := u0 * S + rN) (D := D * B) (d1 := d1)
      hrU hdS (by rw [hE]; exact Nat.mul_lt_mul_of_pos_right hWD hB) hd1p
    rw [hE, ← hQ] at h
    have hdiv : num / B = u2 := by
      rw [hnum, Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hu1, Nat.zero_add]
    rw [hdiv] at h
    refine le_trans h ?_
    split
    · rename_i hlt
      rcases hq with hq | hq
      · have h1 := Nat.mul_le_mul_right B (show u2 + 1 ≤ d1 by omega)
        rw [Nat.add_mul, one_mul, Nat.mul_comm d1 B] at h1
        have : num / d1 < B := (Nat.div_lt_iff_lt_mul hd1p).mpr (by omega)
        omega
      · have : num / d1 = q := by
          rw [← hrem, Nat.add_comm, Nat.add_mul_div_right _ _ hd1p, Nat.div_eq_of_lt hq, Nat.zero_add]
        omega
    · rename_i hge
      rcases hq with hq | hq
      · omega
      · exfalso
        have hud : u2 = d1 := by omega
        rw [hud] at hnum
        have h1 := Nat.mul_le_mul_right d1 hqB'
        rw [Nat.add_mul, one_mul, Nat.mul_comm B d1] at h1
        omega
  -- and `q` at most two more.
  have hup2 : q ≤ W / D + 2 := by
    have hDL : D * B < (d1 + 1) * (S * B) := by
      have h1 : (D2 + 1) * S ≤ (d1 + 1) * (S * B) := by
        calc (D2 + 1) * S ≤ (d1 * B + B) * S := Nat.mul_le_mul_right _ (by omega)
          _ = (d1 + 1) * (S * B) := by ring
      rw [Nat.add_mul, one_mul] at h1
      omega
    rw [hQ]
    exact knuth_b (B := B) (L := S * B) (num := num) hDpos (by omega) hqB (by omega) hDL hd1
  have e1 : q * D2 = q * d1 * B + q * d0 := by rw [hD2]; ring
  have e2 : T3 = q * d1 * B + (rem * B + u0) := by rw [hT3, ← hrem]; ring
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = W / D := ⟨_, rfl⟩
  rw [← hQd] at hlow hup2 ⊢
  constructor
  · rintro ⟨hrB, hlt⟩
    have hgt : T3 < q * D2 := by omega
    have hgtQ : Q < q := by
      rw [hQd, hQ, hW, hD]
      exact knuth_gt (S := S) (T3 := T3) (D2 := D2) (rN := rN) (rD := rD) hrN q hgt
    omega
  · intro hn
    have hle : q * D2 ≤ T3 := by
      by_cases hrB : rem < B
      · have : q * d0 ≤ rem * B + u0 := by
          by_contra h
          push Not at h
          exact hn ⟨hrB, h⟩
        omega
      · have h1 : q * d0 < B * B := Nat.mul_lt_mul'' (by omega) hd0
        have h2 : B * B ≤ rem * B := Nat.mul_le_mul_right _ (by omega)
        omega
    have hleQ : q ≤ Q + 1 := by
      rw [hQd, hQ, hW, hD]
      exact knuth_le_succ (S := S) (T3 := T3) (D2 := D2) (rN := rN) hrD hB hBD2 hT q hle
    exact ⟨hlow, hleQ⟩

/-! ## Limbs -/

theorem wordsNat_lt' (w : List U64) : rind.spec.wordsNat w < 2 ^ (64 * w.length) := by
  unfold rind.spec.wordsNat
  have := Nat.ofDigits_lt_base_pow_length (b := 2 ^ 64) (l := w.map (·.val)) (by norm_num)
    (fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact y.hBounds)
  simpa [pow_mul] using this

/-- Words of one length are equal where their values are. -/
theorem wordsNat_inj : ∀ (a b : List U64), a.length = b.length →
    rind.spec.wordsNat a = rind.spec.wordsNat b → a = b
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hl, h => by
    simp only [rind.spec.wordsNat, List.map_cons, Nat.ofDigits_cons] at h
    have hx := x.hBounds
    have hy := y.hBounds
    simp only [UScalarTy.numBits] at hx hy
    have e : x.val = y.val := by omega
    have e' : rind.spec.wordsNat xs = rind.spec.wordsNat ys := by simp only [rind.spec.wordsNat]; omega
    rw [UScalar.eq_of_val_eq e, wordsNat_inj xs ys (by simpa using hl) e']

theorem wordsNat_append (a b : List U64) :
    rind.spec.wordsNat (a ++ b) = rind.spec.wordsNat a + 2 ^ (64 * a.length) * rind.spec.wordsNat b := by
  simp only [rind.spec.wordsNat, List.map_append, Nat.ofDigits_append, List.length_map, pow_mul]

theorem wordsNat_cons (x : U64) (l : List U64) :
    rind.spec.wordsNat (x :: l) = x.val + 2 ^ 64 * rind.spec.wordsNat l := by
  simp [rind.spec.wordsNat, Nat.ofDigits_cons]

theorem wordsNat_nil : rind.spec.wordsNat [] = 0 := rfl

theorem wordsNat_replicate_zero (n : Nat) : rind.spec.wordsNat (List.replicate n 0#u64) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, wordsNat_cons, ih]; simp

theorem wordsNat_take_drop (l : List U64) (i : Nat) :
    rind.spec.wordsNat l = rind.spec.wordsNat (l.take i) +
      2 ^ (64 * (l.take i).length) * rind.spec.wordsNat (l.drop i) := by
  rw [← wordsNat_append, List.take_append_drop]

theorem wordsNat_take_mod (l : List U64) (k : Nat) :
    rind.spec.wordsNat (l.take k) = rind.spec.wordsNat l % 2 ^ (64 * k) := by
  have h := wordsNat_take_drop l k
  by_cases hk : k ≤ l.length
  · have hlen : (l.take k).length = k := by simp [hk]
    rw [hlen] at h
    have hlt := wordsNat_lt' (l.take k)
    rw [hlen] at hlt
    rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · have ht : l.take k = l := List.take_of_length_le (by omega)
    have hlt := wordsNat_lt' l
    rw [ht, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-! ## Montgomery exponentiation -/

/-- A Montgomery product's result, by `R` coprime to `n`, cancelled. -/
theorem mont_cancel {n R a b : Nat} (hR : Nat.Coprime R n) (h : a * R ≡ b * R [MOD n]) :
    a ≡ b [MOD n] :=
  Nat.ModEq.cancel_right_of_coprime (by rw [Nat.gcd_comm]; exact hR) h

theorem coprime_two_pow_odd {n : Nat} (hn : n % 2 = 1) (k : Nat) : Nat.Coprime (2 ^ k) n :=
  Nat.Coprime.pow_left _ ((Nat.coprime_two_left).mpr (Nat.odd_iff.mpr hn))

/-- One bit of `e`, down from its top: `e / 2^j` is twice `e / 2^(j+1)`, plus the bit. -/
theorem div_two_pow_succ (e j : Nat) : e / 2 ^ j = 2 * (e / 2 ^ (j + 1)) + e / 2 ^ j % 2 := by
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]; omega

section mont_exp
variable {N R A C : Nat} (hR : Nat.Coprime R N)
include hR

/-- Squaring `C^t` in the Montgomery domain gives `C^(2t)`. -/
theorem mont_exp_sqr {S t : Nat} (hA : A ≡ C ^ t * R [MOD N]) (hS : S * R ≡ A * A [MOD N]) :
    S ≡ C ^ (2 * t) * R [MOD N] := by
  apply mont_cancel hR
  refine hS.trans ((hA.mul hA).trans (by unfold Nat.ModEq; congr 1; ring))

/-- Multiplying `C^t` by `C` in the Montgomery domain gives `C^(t+1)`. -/
theorem mont_exp_mul {M Cm t : Nat} (hA : A ≡ C ^ t * R [MOD N]) (hCm : Cm ≡ C * R [MOD N])
    (hM : M * R ≡ A * Cm [MOD N]) : M ≡ C ^ (t + 1) * R [MOD N] := by
  apply mont_cancel hR
  refine hM.trans ((hA.mul hCm).trans (by unfold Nat.ModEq; congr 1; ring))

/-- Multiplying `C^t` by `C` itself leaves the Montgomery domain with `C^(t+1)`. -/
theorem mont_exp_out {M t : Nat} (hA : A ≡ C ^ t * R [MOD N]) (hM : M * R ≡ A * C [MOD N]) :
    M ≡ C ^ (t + 1) [MOD N] := by
  apply mont_cancel hR
  refine hM.trans ((hA.mul_right C).trans (by unfold Nat.ModEq; congr 1; ring))

end mont_exp

end rind.spec.rsa
