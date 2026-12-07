module
public import VerifiedGarbage.Spec.MlDsa
@[expose] public section

/-!
# ML-DSA coefficient rounding

The AVX2 and NEON decomposition and hint routines have HOL Light
postconditions in terms of the same s2n-bignum functions. Their high
part is a natural number; VG's FIPS 204 Algorithms 36 and 40 return an
integer. At the top of the coefficient range the high part wraps to zero
and the low part is one smaller than the centered remainder.

The HOL definitions below are from
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/common/mlkem_mldsa.ml#L2339-L2361
and the corresponding `_88` definitions at lines 2417 and 2613.
-/

namespace rind.spec.mldsa

open VG.Spec.MlDsa

/-- HOL Light's `mldsa_cmod`. -/
def cmod (r m : Nat) : Int :=
  let t := r % m
  if t * 2 ≤ m then (t : Int) else (t : Int) - m

/-- HOL Light's `mldsa_decompose_32` and `mldsa_decompose_88` at their respective moduli. -/
def holDecompose (m r : Nat) : Nat × Int :=
  let lo := cmod r m
  if (r : Int) - lo = 8380416 then (0, lo - 1)
  else ((((r : Int) - lo) / m).toNat, lo)

/-- HOL Light's `mldsa_use_hint_32`. -/
def holUseHint32 (h r : Nat) : Nat :=
  let (hi, lo) := holDecompose 523776 r
  if h = 1 ∧ lo > 0 then (hi + 1) % 16
  else if h = 1 ∧ lo ≤ 0 then (hi + 15) % 16
  else hi

/-- HOL Light's `mldsa_use_hint_88`. -/
def holUseHint88 (h r : Nat) : Nat :=
  let (hi, lo) := holDecompose 190464 r
  if h = 1 ∧ lo > 0 then (if hi = 43 then 0 else hi + 1)
  else if h = 1 ∧ lo ≤ 0 then (if hi = 0 then 43 else hi - 1)
  else hi

private theorem cmod_eq (r m : Nat) : cmod r m = modPm r m := by
  unfold cmod modPm
  rw [← Int.natCast_emod]
  dsimp only
  split <;> split <;> omega

theorem decompose_eq (r : Zq) (g : Nat) :
    let p := holDecompose (2 * g) r.val
    ((p.1 : Int), p.2) = decompose g r := by
  unfold holDecompose decompose
  rw [cmod_eq]
  dsimp only
  change _ = if (r.val : Int) - modPm r.val (2 * g) = 8380416 then _ else _
  split
  · rfl
  · dsimp
    congr 1
    apply Int.toNat_of_nonneg
    apply Int.ediv_nonneg _ (by omega)
    rw [← cmod_eq]
    unfold cmod
    dsimp only
    have := Nat.mod_le r.val (2 * g)
    split <;> omega

private theorem high88_lt (r : Zq) : (holDecompose 190464 r.val).1 < 44 := by
  have hr := r.isLt
  unfold holDecompose cmod
  dsimp only
  split <;> split <;> simp_all [q] <;> omega

theorem useHint32_eq (r : Zq) (h : Bool) :
    (holUseHint32 h.toNat r.val : Int) = useHint 261888 h r := by
  unfold holUseHint32 useHint
  rw [← decompose_eq]
  rw [show 2 * 261888 = 523776 by decide]
  generalize holDecompose 523776 r.val = p
  obtain ⟨hi, lo⟩ := p
  cases h <;> simp [q] <;> (repeat' split) <;> omega

theorem useHint88_eq (r : Zq) (h : Bool) :
    (holUseHint88 h.toNat r.val : Int) = useHint 95232 h r := by
  have hb := high88_lt r
  unfold holUseHint88 useHint
  rw [← decompose_eq]
  rw [show 2 * 95232 = 190464 by decide]
  generalize holDecompose 190464 r.val = p at *
  obtain ⟨hi, lo⟩ := p
  cases h <;> simp [q] <;> (repeat' split) <;> omega

/-- The quotient in `compute_t` rounds a half down, so the low part may equal 4096. -/
theorem power2Round_eq (r : Zq) :
    let hi := ((r.val : Int) + 4095) / 8192
    (hi, (r.val : Int) - hi * 8192) = power2Round r := by
  unfold power2Round modPm
  dsimp only
  rw [show (2 ^ d : Nat) = 8192 from rfl, show (2 ^ d : Int) = 8192 from rfl]
  split <;> apply Prod.ext <;> dsimp <;> omega

/-- After rejecting an excessive low part or correction, `pack_hints` tests
the corrected low part against the two endpoints. The lower endpoint belongs
to high part zero only, since `q ≡ 1 (mod 2γ₂)`. -/
theorem makeHint_eq (g : Nat) (hg : g = 261888 ∨ g = 95232)
    (hi lo : Int) (hb : 0 ≤ hi ∧ hi < ((q - 1) / (2 * g) : Nat))
    (hl : -(2 * (g : Int)) < lo ∧ lo < 2 * (g : Int))
    (z r : Zq) (hr : (r.val : Int) = (hi * (2 * g) + lo) % q)
    (hz : highBits g (r + z) = hi) :
    makeHint g z r = decide (lo > (g : Int) ∨ lo < -(g : Int) ∨
      (lo = -(g : Int) ∧ hi ≠ 0)) := by
  unfold makeHint
  rw [hz]
  apply decide_eq_decide.mpr
  unfold highBits decompose modPm
  clear hz
  have hwrap : (r.val : Int) = hi * (2 * g) + lo ∨ (r.val : Int) = hi * (2 * g) + lo + q := by
    rcases hg with rfl | rfl <;> simp [q] at hb hl hr ⊢ <;> omega
  clear hr
  rcases hg with rfl | rfl <;> simp [q] at hb hl hwrap ⊢ <;>
    rcases hwrap with he | he <;> (repeat' split) <;> omega

end rind.spec.mldsa
