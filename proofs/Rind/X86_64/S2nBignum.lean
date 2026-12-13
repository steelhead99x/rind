module
public import Rind.X86_64.Funs
import Rind.X86_64.Generated.S2nBignum
public import Rind.X86_64.VgCurve25519
public import Rind.Spec
import Rind.HolInverseMod
public import Rind.Ed25519
public import Mathlib.Data.Nat.Size
public import Rind.Keccak
public import Rind.Nist
public import Rind.X86_64.AvxIfmaCurve25519
public import Rind.P256Group
public import Rind.P384Group
public import Rind.SpecTest.Ed25519
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# s2n-bignum's contracts on x86_64

The contracts here follow from `Rind.X86_64.Generated.S2nBignum`.
`admin/hol-axioms` reads the statements of s2n-bignum's HOL Light theorems
at the pinned revision and the checked statements of rind's own proofs.
It binds the arguments of the opaque Rust wrappers to the assembly operands.
A mutable result cannot overlap an input or the routine's code. The routine's
stack lies below the caller's frame. Total correctness (`ensures`) gives
the `ok`. Remaining hypotheses are discharged at each call site.

A leaf that needs a CPU feature (the ADX and BMI2 `bignum_mul_p25519`) has no
check of its own, so its axiom holds only where its mux selected it: each such
leaf's mux theorem takes that as its `Runs` hypothesis, and nothing else calls
the leaf.

`admin/prove bytes` checks the object code and regenerates the axioms.
-/

namespace rind.x86_64

/-- What `admin/hol-axioms.toml` translates HOL Light's
`if p divides n then 0 else inverse_mod p n` to, for a prime `p`: below `p`,
0 when `p` divides `n`, and otherwise `n`'s inverse mod `p`. -/
theorem holInv_spec {p : Nat} (hp : p.Prime) (n : Nat) :
    (if p ∣ n then 0 else nist.inv p (n % p)) < p ∧
      (n % p = 0 → (if p ∣ n then 0 else nist.inv p (n % p)) = 0) ∧
      (n % p ≠ 0 → n * (if p ∣ n then 0 else nist.inv p (n % p)) % p = 1) := by
  have := Fact.mk hp
  by_cases hd : p ∣ n
  · simp only [hd, ↓reduceIte]
    exact ⟨hp.pos, fun _ => trivial, fun h => absurd (Nat.mod_eq_zero_of_dvd hd) h⟩
  · simp only [hd, ↓reduceIte]
    have hn : n % p ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
    have hex : n % p < p ∧ ∃ x, x < p ∧ n % p * x % p = 1 := by
      refine ⟨Nat.mod_lt _ hp.pos, ((n % p : ℕ) : ZMod p)⁻¹.val, ZMod.val_lt _, ?_⟩
      have hz : ((n % p : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact fun h => hn (Nat.eq_zero_of_dvd_of_lt h (Nat.mod_lt _ hp.pos))
      have h1 := congrArg ZMod.val (mul_inv_cancel₀ hz)
      rwa [ZMod.val_mul, ZMod.val_natCast, ZMod.val_one, Nat.mod_mod] at h1
    have hspec : nist.inv p (n % p) < p ∧ n % p * nist.inv p (n % p) % p = 1 := by
      unfold nist.inv
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact Classical.choose_spec hex.2
    refine ⟨hspec.1, fun h => absurd h hn, fun _ => ?_⟩
    have h2 := hspec.2
    rw [Nat.mul_mod, Nat.mod_mod] at h2
    rw [Nat.mul_mod]
    exact h2

/-! ### s2n-bignum's projective coordinates and `Rind.Ed25519`'s

The generated axioms state edwards25519's projective coordinates as HOL Light
defines them, `edProjectiveXyz` and `edExprojectiveXyzw`, by division in the
field; the hand-written statements, as `Projective` and `ExProjective`, by
congruences of the words. These agree for a point on the curve. -/

section Projective

local notation "F" => ZMod p25519

instance : Fact (Nat.Prime p25519) := ⟨p25519_prime⟩

/-- A number below p as an element of the field, read back. -/
theorem ed_val_cast {x : Int} (h0 : 0 ≤ x) (h : x < p25519) : (((x : F).val : Nat) : Int) = x := by
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 h]

theorem ed_cast_ne {Z : Nat} (h : Z < p25519) (h0 : Z ≠ 0) : (Z : F) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun hd => h0 (Nat.eq_zero_of_dvd_of_lt hd h)

/-- `X / Z` is `x`, for `x` and `Z` in [0, p) and `Z` nonzero, exactly when
`X ≡ x Z`. -/
theorem ed_div_iff {X Z : Nat} {x : Int} (hZ : Z < p25519) (hZ0 : Z ≠ 0) (hx0 : 0 ≤ x) (hx : x < p25519) :
    ((((X : F) * (Z : F)⁻¹).val : Nat) : Int) = x ↔ (X : Int) ≡ x * Z [ZMOD p25519] := by
  have hz := ed_cast_ne hZ hZ0
  rw [← div_eq_mul_inv, ← ZMod.intCast_eq_intCast_iff]
  push_cast
  constructor
  · intro h
    have h' := congrArg (fun i : Int => (i : F)) h
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h'
    rw [← h', div_mul_cancel₀ _ hz]
  · intro h
    rw [h, mul_div_cancel_right₀ _ hz]
    exact ed_val_cast hx0 hx

/-- Four coordinates of `q` as `bignum_quadruple_from_memory (q,4)` reads
them. -/
abbrev edQuad (q : List U64) : Nat × Nat × Nat × Nat :=
  (wordsNat (q.take 4), wordsNat ((q.drop 4).take 4), wordsNat ((q.drop 8).take 4), wordsNat ((q.drop 12).take 4))

/-- Three coordinates of `q` as `bignum_triple_from_memory (q,4)` reads
them. -/
abbrev edTriple (q : List U64) : Nat × Nat × Nat :=
  (wordsNat (q.take 4), wordsNat ((q.drop 4).take 4), wordsNat ((q.drop 8).take 4))

/-- A point's coordinates lie in [0, p), as those of a point on the curve
and of every sum do. -/
abbrev EdRange (P : EdPoint) : Prop := 0 ≤ P.1 ∧ P.1 < p25519 ∧ 0 ≤ P.2 ∧ P.2 < p25519

theorem EdRange.of_onCurve {P : EdPoint} (h : edOnCurve P) : EdRange P :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem edMul_range (P Q : EdPoint) : EdRange (edMul P Q) :=
  ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _), Int.natCast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _)⟩

theorem projective_xyz {P : EdPoint} (hP : EdRange P) {q : List U64} :
    Projective P q ↔ edProjectiveXyz P (edTriple q) := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  unfold Projective edProjectiveXyz
  constructor
  · rintro ⟨hx, hy, hz, hz0, ex, ey⟩
    exact ⟨h1, h2, h3, h4, hx, hy, hz, hz0, (ed_div_iff hz hz0 h1 h2).2 ex, (ed_div_iff hz hz0 h3 h4).2 ey⟩
  · rintro ⟨-, -, -, -, hx, hy, hz, hz0, ex, ey⟩
    exact ⟨hx, hy, hz, hz0, (ed_div_iff hz hz0 h1 h2).1 ex, (ed_div_iff hz hz0 h3 h4).1 ey⟩

/-- With `X ≡ x Z` and `Y ≡ y Z`, `W / Z` is `x y` exactly when `W Z ≡ X Y`. -/
theorem ed_w_iff {X Y Z W : Nat} {x y : Int} (hZ : Z < p25519) (hZ0 : Z ≠ 0)
    (ex : (X : Int) ≡ x * Z [ZMOD p25519]) (ey : (Y : Int) ≡ y * Z [ZMOD p25519]) :
    ((((W : F) * (Z : F)⁻¹).val : Nat) : Int) = ((((x * y : Int) : F).val : Nat) : Int) ↔
      (W : Int) * Z ≡ (X : Int) * Y [ZMOD p25519] := by
  have hz := ed_cast_ne hZ hZ0
  rw [← div_eq_mul_inv]
  rw [← ZMod.intCast_eq_intCast_iff] at ex ey ⊢
  push_cast at ex ey ⊢
  rw [Int.natCast_inj, (ZMod.val_injective _).eq_iff, ex, ey, div_eq_iff hz]
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    apply mul_right_cancel₀ hz
    rw [h]
    ring

theorem exProjective_xyzw {P : EdPoint} (hP : EdRange P) {q : List U64} :
    ExProjective P q ↔ edExprojectiveXyzw P (edQuad q) := by
  unfold ExProjective edExprojectiveXyzw
  constructor
  · rintro ⟨hpr, hw, ew⟩
    refine ⟨(projective_xyz hP).1 hpr, hw, ?_⟩
    obtain ⟨-, -, hz, hz0, ex, ey⟩ := hpr
    exact (ed_w_iff hz hz0 ex ey).2 ew
  · rintro ⟨hpr, hw, ew⟩
    have hpr' : Projective P q := (projective_xyz hP).2 hpr
    refine ⟨hpr', hw, ?_⟩
    obtain ⟨-, -, hz, hz0, ex, ey⟩ := hpr'
    exact (ed_w_iff hz hz0 ex ey).1 ew

end Projective

/-- `holInv_spec`'s translation, for `n` below `p`, is `nist.inv`. -/
theorem holInv_eq {p : Nat} {n : Nat} (hn : n < p) :
    (if p ∣ n then 0 else nist.inv p (n % p)) = nist.inv p n := by
  by_cases hd : p ∣ n
  · have h0 : n = 0 := Nat.eq_zero_of_dvd_of_lt hd hn
    subst h0
    simp only [dvd_zero, ↓reduceIte]
    unfold nist.inv
    rw [dite_eq_right_of_eq_false (eq_false ?_)]
    rintro ⟨-, x, -, hx⟩
    rw [Nat.zero_mul, Nat.zero_mod] at hx
    exact absurd hx (by decide)
  · simp only [hd, ↓reduceIte, Nat.mod_eq_of_lt hn]

/-- `CURVE25519_X25519_SUBROUTINE_CORRECT`, from `curve25519_x25519_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem curve25519_x25519_spec (res scalar point : Std.Array U64 4#usize) :
    low.x86_64.curve25519_x25519.curve25519_x25519 res scalar point ⦃ r =>
      wordsNat r.val = rfcx25519 (wordsNat scalar.val) (wordsNat point.val) ⦄ :=
  curve25519_x25519_spec_generated res scalar point

/-- `CURVE25519_X25519_ALT_SUBROUTINE_CORRECT`, from `curve25519_x25519_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem curve25519_x25519_alt_spec (res scalar point : Std.Array U64 4#usize) :
    low.x86_64.curve25519_x25519_alt.curve25519_x25519_alt res scalar point ⦃ r =>
      wordsNat r.val = rfcx25519 (wordsNat scalar.val) (wordsNat point.val) ⦄ :=
  curve25519_x25519_alt_spec_generated res scalar point

/-- `CURVE25519_X25519BASE_SUBROUTINE_CORRECT`, from `curve25519_x25519base_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem curve25519_x25519base_spec (res scalar : Std.Array U64 4#usize) :
    low.x86_64.curve25519_x25519base.curve25519_x25519base res scalar ⦃ r =>
      wordsNat r.val = rfcx25519 (wordsNat scalar.val) 9 ⦄ :=
  curve25519_x25519base_spec_generated res scalar

/-- `CURVE25519_X25519BASE_ALT_SUBROUTINE_CORRECT`, from `curve25519_x25519base_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem curve25519_x25519base_alt_spec (res scalar : Std.Array U64 4#usize) :
    low.x86_64.curve25519_x25519base_alt.curve25519_x25519base_alt res scalar ⦃ r =>
      wordsNat r.val = rfcx25519 (wordsNat scalar.val) 9 ⦄ :=
  curve25519_x25519base_alt_spec_generated res scalar

/-- `BIGNUM_EQ_SUBROUTINE_CORRECT`, whose 1 or 0 the wrapper returns as
`true` or `false`, from `bignum_eq_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_eq_spec (x y : Slice U64) :
    low.x86_64.bignum_eq.bignum_eq x y ⦃ b => b = decide (wordsNat x.val = wordsNat y.val) ⦄ :=
  WP.spec_mono (bignum_eq_spec_generated x y) fun r h => by
    by_cases e : wordsNat x.val = wordsNat y.val <;> simp_all

/-! ### Ed25519 -/

/-- `EDWARDS25519_DECODE_SUBROUTINE_CORRECT`, whose 0 for a valid
encoding the wrapper returns as `true`, from `edwards25519_decode_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem edwards25519_decode_spec (z : Std.Array U64 8#usize) (c : Std.Array U8 32#usize) :
    low.x86_64.edwards25519_decode.edwards25519_decode z c ⦃ r =>
      (r.1 = true ↔ edValidEncode (leNat c.val)) ∧
        (edValidEncode (leNat c.val) → pairNat r.2.val = edModEncodePair (edDecode (leNat c.val))) ⦄ :=
  WP.spec_mono (edwards25519_decode_spec_generated z c) fun r ⟨h1, h2⟩ =>
    ⟨by by_cases e : edValidEncode (leNat c.val) <;> simp_all, h2⟩

/-- `EDWARDS25519_SCALARMULBASE_SUBROUTINE_CORRECT`, whose `tables`
preconditions hold because rind links s2n-bignum's constant table, which the
routine addresses PC-relative,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/edwards25519_scalarmulbase.ml#L5312 -/
@[step]
theorem edwards25519_scalarmulbase_spec (res : Std.Array U64 8#usize)
    (scalar : Std.Array U64 4#usize) :
    low.x86_64.edwards25519_scalarmulbase.edwards25519_scalarmulbase res scalar ⦃ r =>
      pairNat r.val = edModEncodePair (edPow edB (wordsNat scalar.val)) ⦄ :=
  edwards25519_scalarmulbase_spec_generated res scalar

/-- `BIGNUM_MADD_N25519_SUBROUTINE_CORRECT`, from `bignum_madd_n25519_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_madd_n25519_spec (z x y c : Std.Array U64 4#usize) :
    low.x86_64.bignum_madd_n25519.bignum_madd_n25519 z x y c ⦃ r =>
      wordsNat r.val = (wordsNat x.val * wordsNat y.val + wordsNat c.val) % n25519 ⦄ :=
  bignum_madd_n25519_spec_generated z x y c

/-- `EDWARDS25519_DECODE_ALT_SUBROUTINE_CORRECT`, whose 0 for a valid
encoding the wrapper returns as `true`, from `edwards25519_decode_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem edwards25519_decode_alt_spec (z : Std.Array U64 8#usize) (c : Std.Array U8 32#usize) :
    low.x86_64.edwards25519_decode_alt.edwards25519_decode_alt z c ⦃ r =>
      (r.1 = true ↔ edValidEncode (leNat c.val)) ∧
        (edValidEncode (leNat c.val) → pairNat r.2.val = edModEncodePair (edDecode (leNat c.val))) ⦄ :=
  WP.spec_mono (edwards25519_decode_alt_spec_generated z c) fun r ⟨h1, h2⟩ =>
    ⟨by by_cases e : edValidEncode (leNat c.val) <;> simp_all, h2⟩

/-- `EDWARDS25519_SCALARMULBASE_ALT_SUBROUTINE_CORRECT`, whose `tables`
preconditions hold because rind links s2n-bignum's constant table, which the
routine addresses PC-relative,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/edwards25519_scalarmulbase_alt.ml#L5418 -/
@[step]
theorem edwards25519_scalarmulbase_alt_spec (res : Std.Array U64 8#usize)
    (scalar : Std.Array U64 4#usize) :
    low.x86_64.edwards25519_scalarmulbase_alt.edwards25519_scalarmulbase_alt res scalar ⦃ r =>
      pairNat r.val = edModEncodePair (edPow edB (wordsNat scalar.val)) ⦄ :=
  edwards25519_scalarmulbase_alt_spec_generated res scalar

/-- `BIGNUM_MADD_N25519_ALT_SUBROUTINE_CORRECT`, from `bignum_madd_n25519_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_madd_n25519_alt_spec (z x y c : Std.Array U64 4#usize) :
    low.x86_64.bignum_madd_n25519_alt.bignum_madd_n25519_alt z x y c ⦃ r =>
      wordsNat r.val = (wordsNat x.val * wordsNat y.val + wordsNat c.val) % n25519 ⦄ :=
  bignum_madd_n25519_alt_spec_generated z x y c

/-- `BIGNUM_MOD_N25519_SUBROUTINE_CORRECT`, for the slice's length as `k`, from `bignum_mod_n25519_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_mod_n25519_spec (z : Std.Array U64 4#usize) (x : Slice U64) :
    low.x86_64.bignum_mod_n25519.bignum_mod_n25519 z x ⦃ r =>
      wordsNat r.val = wordsNat x.val % n25519 ⦄ :=
  bignum_mod_n25519_spec_generated z x

/-- `BIGNUM_ADD_P25519_SUBROUTINE_CORRECT`, from `bignum_add_p25519_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_add_p25519_spec (z x y : Std.Array U64 4#usize) :
    low.x86_64.bignum_add_p25519.bignum_add_p25519 z x y ⦃ r =>
      wordsNat x.val < p25519 → wordsNat y.val < p25519 →
      wordsNat r.val = (wordsNat x.val + wordsNat y.val) % p25519 ⦄ :=
  WP.spec_mono (bignum_add_p25519_spec_generated z x y) fun r h => by simp_all

/-- `BIGNUM_SUB_P25519_SUBROUTINE_CORRECT`, from `bignum_sub_p25519_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_sub_p25519_spec (z x y : Std.Array U64 4#usize) :
    low.x86_64.bignum_sub_p25519.bignum_sub_p25519 z x y ⦃ r =>
      wordsNat x.val < p25519 → wordsNat y.val < p25519 →
      (wordsNat r.val : Int) = ((wordsNat x.val : Int) - wordsNat y.val) % p25519 ⦄ :=
  WP.spec_mono (bignum_sub_p25519_spec_generated z x y) fun r h => by simp_all

/-- `BIGNUM_SQR_P25519_SUBROUTINE_CORRECT`, from `bignum_sqr_p25519_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_sqr_p25519_spec (z x : Std.Array U64 4#usize) :
    low.x86_64.bignum_sqr_p25519.bignum_sqr_p25519 z x ⦃ r =>
      wordsNat r.val = wordsNat x.val ^ 2 % p25519 ⦄ :=
  bignum_sqr_p25519_spec_generated z x

/-- `BIGNUM_SQR_P25519_ALT_SUBROUTINE_CORRECT`, from `bignum_sqr_p25519_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_sqr_p25519_alt_spec (z x : Std.Array U64 4#usize) :
    low.x86_64.bignum_sqr_p25519_alt.bignum_sqr_p25519_alt z x ⦃ r =>
      wordsNat r.val = wordsNat x.val ^ 2 % p25519 ⦄ :=
  bignum_sqr_p25519_alt_spec_generated z x

/-- `BIGNUM_ADD_P521_SUBROUTINE_CORRECT`, from `bignum_add_p521_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_add_p521_spec (z x y : Std.Array U64 9#usize) :
    low.x86_64.bignum_add_p521.bignum_add_p521 z x y ⦃ r =>
      wordsNat x.val < p521 → wordsNat y.val < p521 →
      wordsNat r.val = (wordsNat x.val + wordsNat y.val) % p521 ⦄ :=
  WP.spec_mono (bignum_add_p521_spec_generated z x y) fun r h => by simp_all

/-- `BIGNUM_NEG_P521_SUBROUTINE_CORRECT`, from `bignum_neg_p521_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_neg_p521_spec (z x : Std.Array U64 9#usize) :
    low.x86_64.bignum_neg_p521.bignum_neg_p521 z x ⦃ r =>
      wordsNat x.val ≤ p521 → wordsNat r.val = (p521 - wordsNat x.val) % p521 ⦄ :=
  bignum_neg_p521_spec_generated z x

/-- `BIGNUM_INV_P521_SUBROUTINE_CORRECT`, from `bignum_inv_p521_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_inv_p521_spec (z x : Std.Array U64 9#usize) :
    low.x86_64.bignum_inv_p521.bignum_inv_p521 z x ⦃ r =>
      wordsNat x.val < p521 → wordsNat r.val = nist.inv p521 (wordsNat x.val) ⦄ :=
  WP.spec_mono (bignum_inv_p521_spec_generated z x) fun _ h hx => h.trans (holInv_eq hx)

/-- `BIGNUM_MUL_P521_SUBROUTINE_CORRECT`, from `bignum_mul_p521_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_mul_p521_spec (z x y : Std.Array U64 9#usize) :
    low.x86_64.bignum_mul_p521.bignum_mul_p521 z x y ⦃ r =>
      wordsNat x.val < p521 → wordsNat y.val < p521 →
      wordsNat r.val = wordsNat x.val * wordsNat y.val % p521 ⦄ :=
  WP.spec_mono (bignum_mul_p521_spec_generated z x y bignum_mul_p521_verified) fun r h => by simp_all

/-- `BIGNUM_MUL_P521_ALT_SUBROUTINE_CORRECT`, from `bignum_mul_p521_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_mul_p521_alt_spec (z x y : Std.Array U64 9#usize) :
    low.x86_64.bignum_mul_p521_alt.bignum_mul_p521_alt z x y ⦃ r =>
      wordsNat x.val < p521 → wordsNat y.val < p521 →
      wordsNat r.val = wordsNat x.val * wordsNat y.val % p521 ⦄ :=
  WP.spec_mono (bignum_mul_p521_alt_spec_generated z x y) fun r h => by simp_all

/-- `BIGNUM_SQR_P521_SUBROUTINE_CORRECT`, from `bignum_sqr_p521_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_sqr_p521_spec (z x : Std.Array U64 9#usize) :
    low.x86_64.bignum_sqr_p521.bignum_sqr_p521 z x ⦃ r =>
      wordsNat x.val < p521 → wordsNat r.val = wordsNat x.val ^ 2 % p521 ⦄ :=
  bignum_sqr_p521_spec_generated z x

/-- `BIGNUM_SQR_P521_ALT_SUBROUTINE_CORRECT`, from `bignum_sqr_p521_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_sqr_p521_alt_spec (z x : Std.Array U64 9#usize) :
    low.x86_64.bignum_sqr_p521_alt.bignum_sqr_p521_alt z x ⦃ r =>
      wordsNat x.val < p521 → wordsNat r.val = wordsNat x.val ^ 2 % p521 ⦄ :=
  bignum_sqr_p521_alt_spec_generated z x

/-- `BIGNUM_MOD_N521_9_SUBROUTINE_CORRECT`, from `bignum_mod_n521_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_mod_n521_spec (z x : Std.Array U64 9#usize) :
    low.x86_64.bignum_mod_n521.bignum_mod_n521 z x ⦃ r =>
      wordsNat r.val = wordsNat x.val % n521 ⦄ :=
  bignum_mod_n521_spec_generated z x

/-- `BIGNUM_MOD_N521_9_ALT_SUBROUTINE_CORRECT`, from `bignum_mod_n521_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_mod_n521_alt_spec (z x : Std.Array U64 9#usize) :
    low.x86_64.bignum_mod_n521_alt.bignum_mod_n521_alt z x ⦃ r =>
      wordsNat r.val = wordsNat x.val % n521 ⦄ :=
  bignum_mod_n521_alt_spec_generated z x

/-- `P521_JADD_SUBROUTINE_CORRECT`, from `p521_jadd_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem p521_jadd_spec (z x y : Std.Array U64 27#usize) :
    low.x86_64.p521_jadd.p521_jadd z x y ⦃ r =>
      ∀ P Q, p521Represents P x.val → p521Represents Q y.val →
      (P = Q → Q = none) → p521Represents (nist.add p521 P Q) r.val ⦄ :=
  WP.spec_mono (p521_jadd_spec_generated z x y) fun _ h P Q h1 h2 h3 =>
    (p521Represents_xyz _ _).2 (h P Q ⟨(p521Represents_xyz _ _).1 h1, (p521Represents_xyz _ _).1 h2, h3⟩)

/-- `P521_JADD_ALT_SUBROUTINE_CORRECT`, from `p521_jadd_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem p521_jadd_alt_spec (z x y : Std.Array U64 27#usize) :
    low.x86_64.p521_jadd_alt.p521_jadd_alt z x y ⦃ r =>
      ∀ P Q, p521Represents P x.val → p521Represents Q y.val →
      (P = Q → Q = none) → p521Represents (nist.add p521 P Q) r.val ⦄ :=
  WP.spec_mono (p521_jadd_alt_spec_generated z x y) fun _ h P Q h1 h2 h3 =>
    (p521Represents_xyz _ _).2 (h P Q ⟨(p521Represents_xyz _ _).1 h1, (p521Represents_xyz _ _).1 h2, h3⟩)

/-- `P521_JDOUBLE_SUBROUTINE_CORRECT`, from `p521_jdouble_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem p521_jdouble_spec (z x : Std.Array U64 27#usize) :
    low.x86_64.p521_jdouble.p521_jdouble z x ⦃ r =>
      ∀ P, p521Represents P x.val → p521Represents (nist.add p521 P P) r.val ⦄ :=
  WP.spec_mono (p521_jdouble_spec_generated z x) fun _ h P h1 =>
    (p521Represents_xyz _ _).2 (h P ((p521Represents_xyz _ _).1 h1))

/-- `P521_JDOUBLE_ALT_SUBROUTINE_CORRECT`, from `p521_jdouble_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem p521_jdouble_alt_spec (z x : Std.Array U64 27#usize) :
    low.x86_64.p521_jdouble_alt.p521_jdouble_alt z x ⦃ r =>
      ∀ P, p521Represents P x.val → p521Represents (nist.add p521 P P) r.val ⦄ :=
  WP.spec_mono (p521_jdouble_alt_spec_generated z x) fun _ h P h1 =>
    (p521Represents_xyz _ _).2 (h P ((p521Represents_xyz _ _).1 h1))

/-- `P521_JSCALARMUL_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/p521_jscalarmul.ml#L7657 -/
@[step]
theorem p521_jscalarmul_spec (res : Std.Array U64 27#usize) (scalar : Std.Array U64 9#usize)
    (point : Std.Array U64 27#usize) :
    low.x86_64.p521_jscalarmul.p521_jscalarmul res scalar point ⦃ r =>
      ∀ P, p521OnCurve P → p521Represents P point.val →
        p521Represents (p521Pow P (wordsNat scalar.val)) r.val ⦄ :=
  WP.spec_mono (p521_jscalarmul_spec_generated res scalar point) fun _ h P h1 h2 =>
    (p521Represents_xyz _ _).2 (h P ⟨h1, (p521Represents_xyz _ _).1 h2⟩)

/-- `P521_JSCALARMUL_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/p521_jscalarmul_alt.ml#L7574 -/
@[step]
theorem p521_jscalarmul_alt_spec (res : Std.Array U64 27#usize) (scalar : Std.Array U64 9#usize)
    (point : Std.Array U64 27#usize) :
    low.x86_64.p521_jscalarmul_alt.p521_jscalarmul_alt res scalar point ⦃ r =>
      ∀ P, p521OnCurve P → p521Represents P point.val →
        p521Represents (p521Pow P (wordsNat scalar.val)) r.val ⦄ :=
  WP.spec_mono (p521_jscalarmul_alt_spec_generated res scalar point) fun _ h P h1 h2 =>
    (p521Represents_xyz _ _).2 (h P ⟨h1, (p521Represents_xyz _ _).1 h2⟩)

/-- `BIGNUM_NEG_P25519_SUBROUTINE_CORRECT`, from `bignum_neg_p25519_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_neg_p25519_spec (z x : Std.Array U64 4#usize) :
    low.x86_64.bignum_neg_p25519.bignum_neg_p25519 z x ⦃ r =>
      wordsNat x.val ≤ p25519 → wordsNat r.val = (p25519 - wordsNat x.val) % p25519 ⦄ :=
  bignum_neg_p25519_spec_generated z x

/-- `BIGNUM_MUL_P25519_SUBROUTINE_CORRECT`, from `bignum_mul_p25519_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_mul_p25519_spec (z x y : Std.Array U64 4#usize) :
    low.x86_64.bignum_mul_p25519.bignum_mul_p25519 z x y ⦃ r =>
      wordsNat r.val = wordsNat x.val * wordsNat y.val % p25519 ⦄ :=
  bignum_mul_p25519_spec_generated z x y

/-- `BIGNUM_MUL_P25519_ALT_SUBROUTINE_CORRECT`, from `bignum_mul_p25519_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_mul_p25519_alt_spec (z x y : Std.Array U64 4#usize) :
    low.x86_64.bignum_mul_p25519_alt.bignum_mul_p25519_alt z x y ⦃ r =>
      wordsNat r.val = wordsNat x.val * wordsNat y.val % p25519 ⦄ :=
  bignum_mul_p25519_alt_spec_generated z x y

/-- `EDWARDS25519_EPADD_SUBROUTINE_CORRECT`, from `edwards25519_epadd_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem edwards25519_epadd_spec (p3 p1 p2 : Std.Array U64 16#usize) :
    low.x86_64.edwards25519_epadd.edwards25519_epadd p3 p1 p2 ⦃ r =>
      ∀ P1 P2, edOnCurve P1 → edOnCurve P2 → ExProjective P1 p1.val → ExProjective P2 p2.val →
        ExProjective (edMul P1 P2) r.val ⦄ :=
  WP.spec_mono (edwards25519_epadd_spec_generated p3 p1 p2) fun _ h P1 P2 h1 h2 h3 h4 =>
    (exProjective_xyzw (edMul_range P1 P2)).2 (h P1 P2
      ⟨h1, h2, (exProjective_xyzw (.of_onCurve h1)).1 h3, (exProjective_xyzw (.of_onCurve h2)).1 h4⟩)

/-- `EDWARDS25519_EPADD_ALT_SUBROUTINE_CORRECT`, from `edwards25519_epadd_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem edwards25519_epadd_alt_spec (p3 p1 p2 : Std.Array U64 16#usize) :
    low.x86_64.edwards25519_epadd_alt.edwards25519_epadd_alt p3 p1 p2 ⦃ r =>
      ∀ P1 P2, edOnCurve P1 → edOnCurve P2 → ExProjective P1 p1.val → ExProjective P2 p2.val →
        ExProjective (edMul P1 P2) r.val ⦄ :=
  WP.spec_mono (edwards25519_epadd_alt_spec_generated p3 p1 p2) fun _ h P1 P2 h1 h2 h3 h4 =>
    (exProjective_xyzw (edMul_range P1 P2)).2 (h P1 P2
      ⟨h1, h2, (exProjective_xyzw (.of_onCurve h1)).1 h3, (exProjective_xyzw (.of_onCurve h2)).1 h4⟩)

/-- `EDWARDS25519_EPDOUBLE_SUBROUTINE_CORRECT`, from `edwards25519_epdouble_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem edwards25519_epdouble_spec (p3 : Std.Array U64 16#usize) (p1 : Std.Array U64 12#usize) :
    low.x86_64.edwards25519_epdouble.edwards25519_epdouble p3 p1 ⦃ r =>
      ∀ P1, edOnCurve P1 → Projective P1 p1.val → ExProjective (edMul P1 P1) r.val ⦄ :=
  WP.spec_mono (edwards25519_epdouble_spec_generated p3 p1) fun _ h P1 h1 h2 =>
    (exProjective_xyzw (edMul_range P1 P1)).2 (h P1 ⟨h1, (projective_xyz (.of_onCurve h1)).1 h2⟩)

/-- `EDWARDS25519_EPDOUBLE_ALT_SUBROUTINE_CORRECT`, from `edwards25519_epdouble_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem edwards25519_epdouble_alt_spec (p3 : Std.Array U64 16#usize) (p1 : Std.Array U64 12#usize) :
    low.x86_64.edwards25519_epdouble_alt.edwards25519_epdouble_alt p3 p1 ⦃ r =>
      ∀ P1, edOnCurve P1 → Projective P1 p1.val → ExProjective (edMul P1 P1) r.val ⦄ :=
  WP.spec_mono (edwards25519_epdouble_alt_spec_generated p3 p1) fun _ h P1 h1 h2 =>
    (exProjective_xyzw (edMul_range P1 P1)).2 (h P1 ⟨h1, (projective_xyz (.of_onCurve h1)).1 h2⟩)

/-- `EDWARDS25519_PDOUBLE_SUBROUTINE_CORRECT`, from `edwards25519_pdouble_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem edwards25519_pdouble_spec (p3 : Std.Array U64 12#usize) (p1 : Std.Array U64 12#usize) :
    low.x86_64.edwards25519_pdouble.edwards25519_pdouble p3 p1 ⦃ r =>
      ∀ P1, edOnCurve P1 → Projective P1 p1.val → Projective (edMul P1 P1) r.val ⦄ :=
  WP.spec_mono (edwards25519_pdouble_spec_generated p3 p1) fun _ h P1 h1 h2 =>
    (projective_xyz (edMul_range P1 P1)).2 (h P1 ⟨h1, (projective_xyz (.of_onCurve h1)).1 h2⟩)

/-- `EDWARDS25519_PDOUBLE_ALT_SUBROUTINE_CORRECT`, from `edwards25519_pdouble_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem edwards25519_pdouble_alt_spec (p3 : Std.Array U64 12#usize) (p1 : Std.Array U64 12#usize) :
    low.x86_64.edwards25519_pdouble_alt.edwards25519_pdouble_alt p3 p1 ⦃ r =>
      ∀ P1, edOnCurve P1 → Projective P1 p1.val → Projective (edMul P1 P1) r.val ⦄ :=
  WP.spec_mono (edwards25519_pdouble_alt_spec_generated p3 p1) fun _ h P1 h1 h2 =>
    (projective_xyz (edMul_range P1 P1)).2 (h P1 ⟨h1, (projective_xyz (.of_onCurve h1)).1 h2⟩)

/-- `BIGNUM_LT_SUBROUTINE_CORRECT`, for the slices' lengths as `m` and `n`, from
`bignum_cmp_lt_spec_generated`, which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_cmp_lt_spec (x y : Slice U64) :
    low.x86_64.bignum_cmp_lt.bignum_cmp_lt x y ⦃ r =>
      r.val = if wordsNat x.val < wordsNat y.val then 1 else 0 ⦄ :=
  bignum_cmp_lt_spec_generated x y

/-! ### Keccak-f[1600]

Each routine permutes the 25-lane states it is given in place, for the round
constants, and the four-way one's byte-shuffle constants, that rind passes. -/

/-- `SHA3_KECCAK_F1600_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/sha3_keccak_f1600.ml#L736 -/
theorem sha3_keccak_f1600_spec (a : Std.Array U64 25#usize) (rc : Std.Array U64 24#usize)
    (hrc : rc.val.map (·.bv) = keccakRoundConstants) :
    low.x86_64.sha3_keccak_f1600.sha3_keccak_f1600 a rc ⦃ r =>
      r.val.map (·.bv) = keccak 24 (a.val.map (·.bv)) ⦄ :=
  sha3_keccak_f1600_spec_generated a rc hrc

/-- `SHA3_KECCAK4_F1600_ALT_SUBROUTINE_CORRECT`, whose four states are
consecutive, as an array of them is,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/sha3_keccak4_f1600_alt.ml#L1081 -/
theorem sha3_keccak4_f1600_alt_spec (a : Std.Array (Std.Array U64 25#usize) 4#usize)
    (rc : Std.Array U64 24#usize) (rho8 rho56 : Std.Array U64 4#usize)
    (hrc : rc.val.map (·.bv) = keccakRoundConstants) (h8 : rho8.val.map (·.bv) = keccakRho8)
    (h56 : rho56.val.map (·.bv) = keccakRho56) :
    low.x86_64.sha3_keccak4_f1600_alt.sha3_keccak4_f1600 a rc rho8 rho56 ⦃ r =>
      r.val.map (·.val.map (·.bv)) = (a.val.map (·.val.map (·.bv))).map (keccak 24) ⦄ :=
  WP.spec_mono (sha3_keccak4_f1600_spec_generated a rc rho8 rho56
    (by rw [hrc, h8]; decide) (by rw [hrc, h56]; decide) (by rw [h8, h56]; decide)
    hrc h8 h56) fun r h => by
      apply List.ext_getElem (by simp)
      intro i hi hi'
      have hi4 : i < 4 := by simpa using hi
      simp only [List.getElem_map]
      interval_cases i
      · simpa [getElem!_pos] using h.1
      · simpa [getElem!_pos] using h.2.1
      · simpa [getElem!_pos] using h.2.2.1
      · simpa [getElem!_pos] using h.2.2.2

/-! ### P-256 -/

/-- `BIGNUM_TOMONT_P256_SUBROUTINE_CORRECT`, from `bignum_tomont_p256_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_tomont_p256_spec (z x : Std.Array U64 4#usize) :
    low.x86_64.bignum_tomont_p256.bignum_tomont_p256 z x ⦃ r =>
      wordsNat r.val = 2 ^ 256 * wordsNat x.val % p256 ⦄ :=
  bignum_tomont_p256_spec_generated z x

/-- `BIGNUM_TOMONT_P256_ALT_SUBROUTINE_CORRECT`, from `bignum_tomont_p256_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_tomont_p256_alt_spec (z x : Std.Array U64 4#usize) :
    low.x86_64.bignum_tomont_p256_alt.bignum_tomont_p256_alt z x ⦃ r =>
      wordsNat r.val = 2 ^ 256 * wordsNat x.val % p256 ⦄ :=
  bignum_tomont_p256_alt_spec_generated z x

/-- `BIGNUM_DEMONT_P256_SUBROUTINE_CORRECT`, from `bignum_demont_p256_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_demont_p256_spec (z x : Std.Array U64 4#usize) :
    low.x86_64.bignum_demont_p256.bignum_demont_p256 z x ⦃ r =>
      wordsNat x.val < p256 → wordsNat r.val = p256RInv * wordsNat x.val % p256 ⦄ :=
  bignum_demont_p256_spec_generated z x

/-- `BIGNUM_DEMONT_P256_ALT_SUBROUTINE_CORRECT`, from `bignum_demont_p256_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_demont_p256_alt_spec (z x : Std.Array U64 4#usize) :
    low.x86_64.bignum_demont_p256_alt.bignum_demont_p256_alt z x ⦃ r =>
      wordsNat x.val < p256 → wordsNat r.val = p256RInv * wordsNat x.val % p256 ⦄ :=
  bignum_demont_p256_alt_spec_generated z x

/-- `BIGNUM_ADD_P256_SUBROUTINE_CORRECT`, from `bignum_add_p256_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_add_p256_spec (z x y : Std.Array U64 4#usize) :
    low.x86_64.bignum_add_p256.bignum_add_p256 z x y ⦃ r =>
      wordsNat x.val < p256 → wordsNat y.val < p256 →
        wordsNat r.val = (wordsNat x.val + wordsNat y.val) % p256 ⦄ :=
  WP.spec_mono (bignum_add_p256_spec_generated z x y) fun r h => by simp_all

/-- `BIGNUM_MONTMUL_P256_SUBROUTINE_CORRECT`, from `bignum_montmul_p256_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_montmul_p256_spec (z x y : Std.Array U64 4#usize) :
    low.x86_64.bignum_montmul_p256.bignum_montmul_p256 z x y ⦃ r =>
      wordsNat x.val * wordsNat y.val ≤ 2 ^ 256 * p256 →
        wordsNat r.val = p256RInv * wordsNat x.val * wordsNat y.val % p256 ⦄ := by
  simpa only [Nat.mul_assoc] using bignum_montmul_p256_spec_generated z x y

/-- `BIGNUM_MONTMUL_P256_ALT_SUBROUTINE_CORRECT`, from `bignum_montmul_p256_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_montmul_p256_alt_spec (z x y : Std.Array U64 4#usize) :
    low.x86_64.bignum_montmul_p256_alt.bignum_montmul_p256_alt z x y ⦃ r =>
      wordsNat x.val * wordsNat y.val ≤ 2 ^ 256 * p256 →
        wordsNat r.val = p256RInv * wordsNat x.val * wordsNat y.val % p256 ⦄ := by simpa only [Nat.mul_assoc] using bignum_montmul_p256_alt_spec_generated z x y

/-- `BIGNUM_MONTSQR_P256_SUBROUTINE_CORRECT`, from `bignum_montsqr_p256_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_montsqr_p256_spec (z x : Std.Array U64 4#usize) :
    low.x86_64.bignum_montsqr_p256.bignum_montsqr_p256 z x ⦃ r =>
      wordsNat x.val ^ 2 ≤ 2 ^ 256 * p256 →
        wordsNat r.val = p256RInv * wordsNat x.val ^ 2 % p256 ⦄ :=
  bignum_montsqr_p256_spec_generated z x

/-- `BIGNUM_MONTSQR_P256_ALT_SUBROUTINE_CORRECT`, from `bignum_montsqr_p256_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_montsqr_p256_alt_spec (z x : Std.Array U64 4#usize) :
    low.x86_64.bignum_montsqr_p256_alt.bignum_montsqr_p256_alt z x ⦃ r =>
      wordsNat x.val ^ 2 ≤ 2 ^ 256 * p256 →
        wordsNat r.val = p256RInv * wordsNat x.val ^ 2 % p256 ⦄ :=
  bignum_montsqr_p256_alt_spec_generated z x

/-- `P256_SCALARMUL_SUBROUTINE_CORRECT`, whose stack frame is 1368 bytes, from `p256_scalarmul_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem p256_scalarmul_spec (res : Std.Array U64 8#usize) (scalar : Std.Array U64 4#usize)
    (point : Std.Array U64 8#usize) :
    low.x86_64.p256_scalarmul.p256_scalarmul res scalar point ⦃ r =>
      ∀ P, p256OnCurve P → p256Affine (pairNat point.val) P →
        p256AffineZ (pairNat r.val) (p256Pow P (wordsNat scalar.val)) ⦄ :=
  WP.spec_mono (p256_scalarmul_spec_generated res scalar point) fun _ h P h1 h2 => h P ⟨h1, h2⟩

/-- `P256_SCALARMUL_ALT_SUBROUTINE_CORRECT`, whose stack frame is 1368 bytes, from `p256_scalarmul_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem p256_scalarmul_alt_spec (res : Std.Array U64 8#usize) (scalar : Std.Array U64 4#usize)
    (point : Std.Array U64 8#usize) :
    low.x86_64.p256_scalarmul_alt.p256_scalarmul_alt res scalar point ⦃ r =>
      ∀ P, p256OnCurve P → p256Affine (pairNat point.val) P →
        p256AffineZ (pairNat r.val) (p256Pow P (wordsNat scalar.val)) ⦄ :=
  WP.spec_mono (p256_scalarmul_alt_spec_generated res scalar point) fun _ h P h1 h2 => h P ⟨h1, h2⟩

/-- `BIGNUM_MOD_N256_4_SUBROUTINE_CORRECT`, from `bignum_mod_n256_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_mod_n256_spec (z x : Std.Array U64 4#usize) :
    low.x86_64.bignum_mod_n256.bignum_mod_n256 z x ⦃ r =>
      wordsNat r.val = wordsNat x.val % n256 ⦄ :=
  bignum_mod_n256_spec_generated z x

/-- `BIGNUM_INV_P256_SUBROUTINE_CORRECT`, with `inverse_mod p_256 n` stated
as what it is: the number below p that n times is 1 mod p, from `bignum_inv_p256_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_inv_p256_spec (z x : Std.Array U64 4#usize) :
    low.x86_64.bignum_inv_p256.bignum_inv_p256 z x ⦃ r =>
      wordsNat r.val < p256 ∧
        (wordsNat x.val % p256 = 0 → wordsNat r.val = 0) ∧
        (wordsNat x.val % p256 ≠ 0 → wordsNat x.val * wordsNat r.val % p256 = 1) ⦄ :=
  WP.spec_mono (bignum_inv_p256_spec_generated z x) fun _ h => h ▸ holInv_spec p256_prime _

/-- `BIGNUM_NEG_P256_SUBROUTINE_CORRECT`, from `bignum_neg_p256_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_neg_p256_spec (z x : Std.Array U64 4#usize) :
    low.x86_64.bignum_neg_p256.bignum_neg_p256 z x ⦃ r =>
      wordsNat x.val ≤ p256 → wordsNat r.val = (p256 - wordsNat x.val) % p256 ⦄ :=
  bignum_neg_p256_spec_generated z x

/-- `P256_MONTJADD_SUBROUTINE_CORRECT`, from `p256_montjadd_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem p256_montjadd_spec (p3 p1 p2 : Std.Array U64 12#usize) :
    low.x86_64.p256_montjadd.p256_montjadd p3 p1 p2 ⦃ r =>
      ∀ P1 P2, p256Represents P1 (tripleNat p1.val) → p256Represents P2 (tripleNat p2.val) →
        (P1 = P2 → P2 = none) → p256Represents (p256Add P1 P2) (tripleNat r.val) ⦄ :=
  WP.spec_mono (p256_montjadd_spec_generated p3 p1 p2) fun _ h P1 P2 h1 h2 h3 => h P1 P2 ⟨h1, h2, h3⟩

/-- `P256_MONTJADD_ALT_SUBROUTINE_CORRECT`, from `p256_montjadd_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem p256_montjadd_alt_spec (p3 p1 p2 : Std.Array U64 12#usize) :
    low.x86_64.p256_montjadd_alt.p256_montjadd_alt p3 p1 p2 ⦃ r =>
      ∀ P1 P2, p256Represents P1 (tripleNat p1.val) → p256Represents P2 (tripleNat p2.val) →
        (P1 = P2 → P2 = none) → p256Represents (p256Add P1 P2) (tripleNat r.val) ⦄ :=
  WP.spec_mono (p256_montjadd_alt_spec_generated p3 p1 p2) fun _ h P1 P2 h1 h2 h3 => h P1 P2 ⟨h1, h2, h3⟩

/-- `P256_MONTJDOUBLE_SUBROUTINE_CORRECT`, from `p256_montjdouble_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem p256_montjdouble_spec (p3 p1 : Std.Array U64 12#usize) :
    low.x86_64.p256_montjdouble.p256_montjdouble p3 p1 ⦃ r =>
      ∀ P, p256Represents P (tripleNat p1.val) → p256Represents (p256Add P P) (tripleNat r.val) ⦄ :=
  p256_montjdouble_spec_generated p3 p1

/-- `P256_MONTJDOUBLE_ALT_SUBROUTINE_CORRECT`, from `p256_montjdouble_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem p256_montjdouble_alt_spec (p3 p1 : Std.Array U64 12#usize) :
    low.x86_64.p256_montjdouble_alt.p256_montjdouble_alt p3 p1 ⦃ r =>
      ∀ P, p256Represents P (tripleNat p1.val) → p256Represents (p256Add P P) (tripleNat r.val) ⦄ :=
  p256_montjdouble_alt_spec_generated p3 p1

/-- rind's `P256_MONTJMIXADD_SAME_X_SUBROUTINE_CORRECT`, in
`proofs/hol-light/x86_64/p256_montjmixadd.ml`: for equal or opposite points, the sum's z is
zero. -/
theorem p256_montjmixadd_same_x_spec (p3 p1 : Std.Array U64 12#usize) (p2 : Std.Array U64 8#usize) :
    low.x86_64.p256_montjmixadd.p256_montjmixadd p3 p1 p2 ⦃ r =>
      ∀ P1 P2, p256Represents P1 (tripleNat p1.val) → p256Represents2 P2 (pairNat p2.val) →
        (P1 = P2 ∨ P1 = p256Neg P2 → (tripleNat r.val).2.2 = 0) ⦄ :=
  WP.spec_mono (p256_montjmixadd_same_x_generated p3 p1 p2) fun _ h P1 P2 h1 h2 he =>
    h P1 P2 ⟨h1, h2, he⟩

/-- `P256_MONTJMIXADD_SUBROUTINE_CORRECT` for unequal points, from `p256_montjmixadd_spec_generated`,
which `admin/hol-axioms` generates from its statement, and
`p256_montjmixadd_same_x_spec` for equal or opposite ones. -/
@[step]
theorem p256_montjmixadd_spec (p3 p1 : Std.Array U64 12#usize) (p2 : Std.Array U64 8#usize) :
    low.x86_64.p256_montjmixadd.p256_montjmixadd p3 p1 p2 ⦃ r =>
      ∀ P1 P2, p256Represents P1 (tripleNat p1.val) → p256Represents2 P2 (pairNat p2.val) →
        (P1 ≠ P2 → p256Represents (p256Add P1 P2) (tripleNat r.val)) ∧
        (P1 = P2 ∨ P1 = p256Neg P2 → (tripleNat r.val).2.2 = 0) ⦄ :=
  WP.spec_mono (WP.spec_and (p256_montjmixadd_spec_generated p3 p1 p2) (p256_montjmixadd_same_x_spec p3 p1 p2))
    fun _ ⟨h, e⟩ P1 P2 h1 h2 => ⟨fun hne => h P1 P2 ⟨h1, h2, hne⟩, e P1 P2 h1 h2⟩

/-- rind's `P256_MONTJMIXADD_ALT_SAME_X_SUBROUTINE_CORRECT`, in
`proofs/hol-light/x86_64/p256_montjmixadd_alt.ml`: for equal or opposite points, the sum's z is
zero. -/
theorem p256_montjmixadd_alt_same_x_spec (p3 p1 : Std.Array U64 12#usize) (p2 : Std.Array U64 8#usize) :
    low.x86_64.p256_montjmixadd_alt.p256_montjmixadd_alt p3 p1 p2 ⦃ r =>
      ∀ P1 P2, p256Represents P1 (tripleNat p1.val) → p256Represents2 P2 (pairNat p2.val) →
        (P1 = P2 ∨ P1 = p256Neg P2 → (tripleNat r.val).2.2 = 0) ⦄ :=
  WP.spec_mono (p256_montjmixadd_alt_same_x_generated p3 p1 p2) fun _ h P1 P2 h1 h2 he =>
    h P1 P2 ⟨h1, h2, he⟩

/-- `P256_MONTJMIXADD_ALT_SUBROUTINE_CORRECT` for unequal points, from `p256_montjmixadd_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement, and
`p256_montjmixadd_alt_same_x_spec` for equal or opposite ones. -/
@[step]
theorem p256_montjmixadd_alt_spec (p3 p1 : Std.Array U64 12#usize) (p2 : Std.Array U64 8#usize) :
    low.x86_64.p256_montjmixadd_alt.p256_montjmixadd_alt p3 p1 p2 ⦃ r =>
      ∀ P1 P2, p256Represents P1 (tripleNat p1.val) → p256Represents2 P2 (pairNat p2.val) →
        (P1 ≠ P2 → p256Represents (p256Add P1 P2) (tripleNat r.val)) ∧
        (P1 = P2 ∨ P1 = p256Neg P2 → (tripleNat r.val).2.2 = 0) ⦄ :=
  WP.spec_mono (WP.spec_and (p256_montjmixadd_alt_spec_generated p3 p1 p2) (p256_montjmixadd_alt_same_x_spec p3 p1 p2))
    fun _ ⟨h, e⟩ P1 P2 h1 h2 => ⟨fun hne => h P1 P2 ⟨h1, h2, hne⟩, e P1 P2 h1 h2⟩

/-- `BIGNUM_MUX_SUBROUTINE_CORRECT`, from `bignum_mux_unchecked_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_mux_unchecked_spec (p : U64) (z x y : Slice U64) (hx : x.length = z.length)
    (hy : y.length = z.length) :
    low.x86_64.bignum_mux.bignum_mux_unchecked p z x y ⦃ r =>
      r.length = z.length ∧ wordsNat r.val = if p.val ≠ 0 then wordsNat x.val else wordsNat y.val ⦄ :=
  WP.spec_mono (bignum_mux_unchecked_spec_generated p z x y hx hy) fun r ⟨hl, hr⟩ => by
    refine ⟨hl, hr.trans ?_⟩
    have : (p.bv = BitVec.ofNat 64 0) ↔ p.val = 0 := by
      rw [← UScalar.bv_toNat, BitVec.toNat_eq]
      simp
    simp only [this]

/-- `bignum_mux_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_mux_spec (p : U64) (z x y : Slice U64) (hx : x.length = z.length)
    (hy : y.length = z.length) :
    low.x86_64.bignum_mux.bignum_mux p z x y ⦃ r =>
      r.length = z.length ∧ wordsNat r.val = if p.val ≠ 0 then wordsNat x.val else wordsNat y.val ⦄ := by
  unfold low.x86_64.bignum_mux.bignum_mux
  step*

/-! ### P-256's generator multiplication

aws-lc's mixed addition, which rind imports rather than takes from s2n-bignum,
is proven in HOL Light, of the bytes rind's Linux build emits, in
`proofs/hol-light/x86_64/`. Each Apple routine starts a 32-byte aligned
section, so its calls reach the helpers at the same offsets. `admin/apple-bytes`
checks the bytes, relocations and constants. -/

/-- `ECP_NISTZ256_POINT_ADD_AFFINE_SUBROUTINE_CORRECT`, in
`proofs/hol-light/x86_64/ecp_nistz256_point_add_affine.ml`, and
`ECP_NISTZ256_POINT_ADD_AFFINEX_SUBROUTINE_CORRECT`, in
`proofs/hol-light/x86_64/ecp_nistz256_point_add_affinex.ml`, for the routine
the wrapper picks: what aws-lc's `ecp_nistz256_point_add_affine` and
`_affinex` compute, in place, for coordinates below p: `p1` itself when `p2`
is all zeros, the affine infinity; `p2` with a Montgomery-form z of one when
`p1`'s z is zero, the Jacobian infinity; and otherwise the sum of the points
they represent, unless those are equal, which it cannot double. The
theorems also assume what the wrapper and the System V ABI give and Lean
cannot state, which is trusted: the stack is 16-byte aligned at the call,
and the `POLY` table is too, as its `align(16)` makes it;
the routine's code, its 200-byte `POLY` table, `p1`, `p2`, and its 544-byte
frame do not overlap; and the table's rip-relative displacements reach it. -/
@[step]
theorem p256_point_add_affine_spec (p1 : Std.Array U64 12#usize) (p2 : Std.Array U64 8#usize) :
    low.x86_64.ecp_nistz256.p256_point_add_affine p1 p2 ⦃ r =>
      (tripleNat p1.val).1 < p256 → (tripleNat p1.val).2.1 < p256 → (tripleNat p1.val).2.2 < p256 →
      (pairNat p2.val).1 < p256 → (pairNat p2.val).2 < p256 →
        (pairNat p2.val = (0, 0) → tripleNat r.val = tripleNat p1.val) ∧
        (pairNat p2.val ≠ (0, 0) → (tripleNat p1.val).2.2 = 0 →
          tripleNat r.val = ((pairNat p2.val).1, (pairNat p2.val).2, 2 ^ 256 % p256)) ∧
        (pairNat p2.val ≠ (0, 0) → (tripleNat p1.val).2.2 ≠ 0 →
          ∀ P1 P2, p256Represents P1 (tripleNat p1.val) → p256Represents2 P2 (pairNat p2.val) →
            P1 ≠ P2 → p256Represents (p256Add P1 P2) (tripleNat r.val)) ⦄ := by
  refine WP.spec_mono (p256_point_add_affine_generated p1 p2) ?_
  intro r h hx hy hz hu hv
  obtain ⟨zero, affine, add⟩ := h ⟨hx, hy, hz, hu, hv⟩
  have hp : pairNat p2.val = (0, 0) ↔ (pairNat p2.val).1 = 0 ∧ (pairNat p2.val).2 = 0 :=
    by simp [Prod.ext_iff]
  refine ⟨fun h0 => zero (hp.mp h0), fun hn h0 => affine ⟨mt hp.mpr hn, h0⟩, ?_⟩
  exact fun hn hne P Q hP hQ hPQ => add ⟨mt hp.mpr hn, hne⟩ P Q ⟨hP, hQ, hPQ⟩

/-! ### P-384 -/

/-- `BIGNUM_TOMONT_P384_SUBROUTINE_CORRECT`, from `bignum_tomont_p384_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_tomont_p384_spec (z x : Std.Array U64 6#usize) :
    low.x86_64.bignum_tomont_p384.bignum_tomont_p384 z x ⦃ r =>
      wordsNat r.val = 2 ^ 384 * wordsNat x.val % p384 ⦄ :=
  bignum_tomont_p384_spec_generated z x

/-- `BIGNUM_TOMONT_P384_ALT_SUBROUTINE_CORRECT`, from `bignum_tomont_p384_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_tomont_p384_alt_spec (z x : Std.Array U64 6#usize) :
    low.x86_64.bignum_tomont_p384_alt.bignum_tomont_p384_alt z x ⦃ r =>
      wordsNat r.val = 2 ^ 384 * wordsNat x.val % p384 ⦄ :=
  bignum_tomont_p384_alt_spec_generated z x

/-- `BIGNUM_DEMONT_P384_SUBROUTINE_CORRECT`, from `bignum_demont_p384_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_demont_p384_spec (z x : Std.Array U64 6#usize) :
    low.x86_64.bignum_demont_p384.bignum_demont_p384 z x ⦃ r =>
      wordsNat x.val < p384 → wordsNat r.val = p384RInv * wordsNat x.val % p384 ⦄ :=
  bignum_demont_p384_spec_generated z x

/-- `BIGNUM_DEMONT_P384_ALT_SUBROUTINE_CORRECT`, from `bignum_demont_p384_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_demont_p384_alt_spec (z x : Std.Array U64 6#usize) :
    low.x86_64.bignum_demont_p384_alt.bignum_demont_p384_alt z x ⦃ r =>
      wordsNat x.val < p384 → wordsNat r.val = p384RInv * wordsNat x.val % p384 ⦄ :=
  bignum_demont_p384_alt_spec_generated z x

/-- `BIGNUM_ADD_P384_SUBROUTINE_CORRECT`, from `bignum_add_p384_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_add_p384_spec (z x y : Std.Array U64 6#usize) :
    low.x86_64.bignum_add_p384.bignum_add_p384 z x y ⦃ r =>
      wordsNat x.val < p384 → wordsNat y.val < p384 →
        wordsNat r.val = (wordsNat x.val + wordsNat y.val) % p384 ⦄ :=
  WP.spec_mono (bignum_add_p384_spec_generated z x y) fun r h => by simp_all

/-- `BIGNUM_MONTMUL_P384_SUBROUTINE_CORRECT`, from `bignum_montmul_p384_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_montmul_p384_spec (z x y : Std.Array U64 6#usize) :
    low.x86_64.bignum_montmul_p384.bignum_montmul_p384 z x y ⦃ r =>
      wordsNat x.val * wordsNat y.val ≤ 2 ^ 384 * p384 →
        wordsNat r.val = p384RInv * wordsNat x.val * wordsNat y.val % p384 ⦄ := by simpa only [Nat.mul_assoc] using bignum_montmul_p384_spec_generated z x y

/-- `BIGNUM_MONTMUL_P384_ALT_SUBROUTINE_CORRECT`, from `bignum_montmul_p384_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_montmul_p384_alt_spec (z x y : Std.Array U64 6#usize) :
    low.x86_64.bignum_montmul_p384_alt.bignum_montmul_p384_alt z x y ⦃ r =>
      wordsNat x.val * wordsNat y.val ≤ 2 ^ 384 * p384 →
        wordsNat r.val = p384RInv * wordsNat x.val * wordsNat y.val % p384 ⦄ := by simpa only [Nat.mul_assoc] using bignum_montmul_p384_alt_spec_generated z x y

/-- `BIGNUM_MONTSQR_P384_SUBROUTINE_CORRECT`, from `bignum_montsqr_p384_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_montsqr_p384_spec (z x : Std.Array U64 6#usize) :
    low.x86_64.bignum_montsqr_p384.bignum_montsqr_p384 z x ⦃ r =>
      wordsNat x.val ^ 2 ≤ 2 ^ 384 * p384 →
        wordsNat r.val = p384RInv * wordsNat x.val ^ 2 % p384 ⦄ :=
  bignum_montsqr_p384_spec_generated z x

/-- `BIGNUM_MONTSQR_P384_ALT_SUBROUTINE_CORRECT`, from `bignum_montsqr_p384_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_montsqr_p384_alt_spec (z x : Std.Array U64 6#usize) :
    low.x86_64.bignum_montsqr_p384_alt.bignum_montsqr_p384_alt z x ⦃ r =>
      wordsNat x.val ^ 2 ≤ 2 ^ 384 * p384 →
        wordsNat r.val = p384RInv * wordsNat x.val ^ 2 % p384 ⦄ :=
  bignum_montsqr_p384_alt_spec_generated z x

/-- `BIGNUM_INV_P384_SUBROUTINE_CORRECT`, with `inverse_mod p_384 n` stated
as what it is: the number below p that n times is 1 mod p, from `bignum_inv_p384_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_inv_p384_spec (z x : Std.Array U64 6#usize) :
    low.x86_64.bignum_inv_p384.bignum_inv_p384 z x ⦃ r =>
      wordsNat r.val < p384 ∧
        (wordsNat x.val % p384 = 0 → wordsNat r.val = 0) ∧
        (wordsNat x.val % p384 ≠ 0 → wordsNat x.val * wordsNat r.val % p384 = 1) ⦄ :=
  WP.spec_mono (bignum_inv_p384_spec_generated z x) fun _ h => h ▸ holInv_spec p384_prime _

/-- `P384_MONTJSCALARMUL_SUBROUTINE_CORRECT`, from `p384_montjscalarmul_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem p384_montjscalarmul_spec (res : Std.Array U64 18#usize) (scalar : Std.Array U64 6#usize)
    (point : Std.Array U64 18#usize) :
    low.x86_64.p384_montjscalarmul.p384_montjscalarmul res scalar point ⦃ r =>
      ∀ P, p384OnCurve P → p384Represents P (tripleNat6 point.val) →
        p384Represents (p384Pow P (wordsNat scalar.val)) (tripleNat6 r.val) ⦄ :=
  WP.spec_mono (p384_montjscalarmul_spec_generated res scalar point) fun _ h P h1 h2 => h P ⟨h1, h2⟩

/-- `P384_MONTJSCALARMUL_ALT_SUBROUTINE_CORRECT`, from `p384_montjscalarmul_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem p384_montjscalarmul_alt_spec (res : Std.Array U64 18#usize) (scalar : Std.Array U64 6#usize)
    (point : Std.Array U64 18#usize) :
    low.x86_64.p384_montjscalarmul_alt.p384_montjscalarmul_alt res scalar point ⦃ r =>
      ∀ P, p384OnCurve P → p384Represents P (tripleNat6 point.val) →
        p384Represents (p384Pow P (wordsNat scalar.val)) (tripleNat6 r.val) ⦄ :=
  WP.spec_mono (p384_montjscalarmul_alt_spec_generated res scalar point) fun _ h P h1 h2 => h P ⟨h1, h2⟩

/-- `P384_MONTJADD_SUBROUTINE_CORRECT`, from `p384_montjadd_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem p384_montjadd_spec (p3 p1 p2 : Std.Array U64 18#usize) :
    low.x86_64.p384_montjadd.p384_montjadd p3 p1 p2 ⦃ r =>
      ∀ P1 P2, p384Represents P1 (tripleNat6 p1.val) → p384Represents P2 (tripleNat6 p2.val) →
        (P1 = P2 → P2 = none) → p384Represents (p384Add P1 P2) (tripleNat6 r.val) ⦄ :=
  WP.spec_mono (p384_montjadd_spec_generated p3 p1 p2) fun _ h P1 P2 h1 h2 h3 => h P1 P2 ⟨h1, h2, h3⟩

/-- `P384_MONTJADD_ALT_SUBROUTINE_CORRECT`, from `p384_montjadd_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem p384_montjadd_alt_spec (p3 p1 p2 : Std.Array U64 18#usize) :
    low.x86_64.p384_montjadd_alt.p384_montjadd_alt p3 p1 p2 ⦃ r =>
      ∀ P1 P2, p384Represents P1 (tripleNat6 p1.val) → p384Represents P2 (tripleNat6 p2.val) →
        (P1 = P2 → P2 = none) → p384Represents (p384Add P1 P2) (tripleNat6 r.val) ⦄ :=
  WP.spec_mono (p384_montjadd_alt_spec_generated p3 p1 p2) fun _ h P1 P2 h1 h2 h3 => h P1 P2 ⟨h1, h2, h3⟩

/-- `P384_MONTJDOUBLE_SUBROUTINE_CORRECT`, from `p384_montjdouble_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem p384_montjdouble_spec (p3 p1 : Std.Array U64 18#usize) :
    low.x86_64.p384_montjdouble.p384_montjdouble p3 p1 ⦃ r =>
      ∀ P, p384Represents P (tripleNat6 p1.val) → p384Represents (p384Add P P) (tripleNat6 r.val) ⦄ :=
  p384_montjdouble_spec_generated p3 p1

/-- `P384_MONTJDOUBLE_ALT_SUBROUTINE_CORRECT`, from `p384_montjdouble_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem p384_montjdouble_alt_spec (p3 p1 : Std.Array U64 18#usize) :
    low.x86_64.p384_montjdouble_alt.p384_montjdouble_alt p3 p1 ⦃ r =>
      ∀ P, p384Represents P (tripleNat6 p1.val) → p384Represents (p384Add P P) (tripleNat6 r.val) ⦄ :=
  p384_montjdouble_alt_spec_generated p3 p1

/-- rind's `P384_MONTJMIXADD_SAME_X_SUBROUTINE_CORRECT`, in
`proofs/hol-light/x86_64/p384_montjmixadd.ml`: for equal or opposite points, the sum's z is
zero. -/
theorem p384_montjmixadd_same_x_spec (p3 p1 : Std.Array U64 18#usize) (p2 : Std.Array U64 12#usize) :
    low.x86_64.p384_montjmixadd.p384_montjmixadd p3 p1 p2 ⦃ r =>
      ∀ P1 P2, p384Represents P1 (tripleNat6 p1.val) → p384Represents2 P2 (pairNat6 p2.val) →
        (P1 = P2 ∨ P1 = p384Neg P2 → (tripleNat6 r.val).2.2 = 0) ⦄ :=
  WP.spec_mono (p384_montjmixadd_same_x_generated p3 p1 p2) fun _ h P1 P2 h1 h2 he =>
    h P1 P2 ⟨h1, h2, he⟩

/-- `P384_MONTJMIXADD_SUBROUTINE_CORRECT` for unequal points, from `p384_montjmixadd_spec_generated`,
which `admin/hol-axioms` generates from its statement, and
`p384_montjmixadd_same_x_spec` for equal or opposite ones. -/
@[step]
theorem p384_montjmixadd_spec (p3 p1 : Std.Array U64 18#usize) (p2 : Std.Array U64 12#usize) :
    low.x86_64.p384_montjmixadd.p384_montjmixadd p3 p1 p2 ⦃ r =>
      ∀ P1 P2, p384Represents P1 (tripleNat6 p1.val) → p384Represents2 P2 (pairNat6 p2.val) →
        (P1 ≠ P2 → p384Represents (p384Add P1 P2) (tripleNat6 r.val)) ∧
        (P1 = P2 ∨ P1 = p384Neg P2 → (tripleNat6 r.val).2.2 = 0) ⦄ :=
  WP.spec_mono (WP.spec_and (p384_montjmixadd_spec_generated p3 p1 p2) (p384_montjmixadd_same_x_spec p3 p1 p2))
    fun _ ⟨h, e⟩ P1 P2 h1 h2 => ⟨fun hne => h P1 P2 ⟨h1, h2, hne⟩, e P1 P2 h1 h2⟩

/-- rind's `P384_MONTJMIXADD_ALT_SAME_X_SUBROUTINE_CORRECT`, in
`proofs/hol-light/x86_64/p384_montjmixadd_alt.ml`: for equal or opposite points, the sum's z is
zero. -/
theorem p384_montjmixadd_alt_same_x_spec (p3 p1 : Std.Array U64 18#usize) (p2 : Std.Array U64 12#usize) :
    low.x86_64.p384_montjmixadd_alt.p384_montjmixadd_alt p3 p1 p2 ⦃ r =>
      ∀ P1 P2, p384Represents P1 (tripleNat6 p1.val) → p384Represents2 P2 (pairNat6 p2.val) →
        (P1 = P2 ∨ P1 = p384Neg P2 → (tripleNat6 r.val).2.2 = 0) ⦄ :=
  WP.spec_mono (p384_montjmixadd_alt_same_x_generated p3 p1 p2) fun _ h P1 P2 h1 h2 he =>
    h P1 P2 ⟨h1, h2, he⟩

/-- `P384_MONTJMIXADD_ALT_SUBROUTINE_CORRECT` for unequal points, from `p384_montjmixadd_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement, and
`p384_montjmixadd_alt_same_x_spec` for equal or opposite ones. -/
@[step]
theorem p384_montjmixadd_alt_spec (p3 p1 : Std.Array U64 18#usize) (p2 : Std.Array U64 12#usize) :
    low.x86_64.p384_montjmixadd_alt.p384_montjmixadd_alt p3 p1 p2 ⦃ r =>
      ∀ P1 P2, p384Represents P1 (tripleNat6 p1.val) → p384Represents2 P2 (pairNat6 p2.val) →
        (P1 ≠ P2 → p384Represents (p384Add P1 P2) (tripleNat6 r.val)) ∧
        (P1 = P2 ∨ P1 = p384Neg P2 → (tripleNat6 r.val).2.2 = 0) ⦄ :=
  WP.spec_mono (WP.spec_and (p384_montjmixadd_alt_spec_generated p3 p1 p2) (p384_montjmixadd_alt_same_x_spec p3 p1 p2))
    fun _ ⟨h, e⟩ P1 P2 h1 h2 => ⟨fun hne => h P1 P2 ⟨h1, h2, hne⟩, e P1 P2 h1 h2⟩

/-- `BIGNUM_NEG_P384_SUBROUTINE_CORRECT`, from `bignum_neg_p384_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_neg_p384_spec (z x : Std.Array U64 6#usize) :
    low.x86_64.bignum_neg_p384.bignum_neg_p384 z x ⦃ r =>
      wordsNat x.val ≤ p384 → wordsNat r.val = (p384 - wordsNat x.val) % p384 ⦄ :=
  bignum_neg_p384_spec_generated z x

/-- `BIGNUM_MOD_N384_6_SUBROUTINE_CORRECT`, from `bignum_mod_n384_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_mod_n384_spec (z x : Std.Array U64 6#usize) :
    low.x86_64.bignum_mod_n384.bignum_mod_n384 z x ⦃ r => wordsNat r.val = wordsNat x.val % n384 ⦄ :=
  bignum_mod_n384_spec_generated z x

/-! ### Generic modular arithmetic

ECDSA's scalar arithmetic mod n. Each routine reads its inputs at the
result's length `k`, so a theorem assumes the inputs have it, and its `&mut`
result keeps it, as Rust's do. `inverse_mod m (2^(64k))` is stated as what it
is, for odd `m`: any `i` with 2^(64k)·i ≡ 1 (mod m), which are all congruent. -/

/-- `BIGNUM_MODADD_SUBROUTINE_CORRECT`, whose precondition that each input is
below `m` the theorem's callers establish,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/bignum_modadd.ml#L350 -/
@[step]
theorem bignum_modadd_unchecked_spec (z x y m : Slice U64) (hx : x.length = z.length)
    (hy : y.length = z.length) (hm : m.length = z.length)
    (ha : wordsNat x.val < wordsNat m.val) (hb : wordsNat y.val < wordsNat m.val) :
    low.x86_64.bignum_modadd.bignum_modadd_unchecked z x y m ⦃ r =>
      r.length = z.length ∧ wordsNat r.val = (wordsNat x.val + wordsNat y.val) % wordsNat m.val ⦄ :=
  bignum_modadd_unchecked_spec_generated z x y m (hx.trans hm.symm) (hy.trans hm.symm) hm.symm ha hb

/-- `bignum_modadd_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_modadd_spec (z x y m : Slice U64) (hx : x.length = z.length)
    (hy : y.length = z.length) (hm : m.length = z.length)
    (ha : wordsNat x.val < wordsNat m.val) (hb : wordsNat y.val < wordsNat m.val) :
    low.x86_64.bignum_modadd.bignum_modadd z x y m ⦃ r =>
      r.length = z.length ∧ wordsNat r.val = (wordsNat x.val + wordsNat y.val) % wordsNat m.val ⦄ := by
  unfold low.x86_64.bignum_modadd.bignum_modadd
  step*

/-- The control for `bignum_modadd_spec`: the translation keeps the wrapper's
first assertion, so an `x` shorter than `z` fails before the routine runs,
where the axiom's length hypothesis would not hold. -/
theorem bignum_modadd_short (z x y m : Slice U64) (hx : x.length < z.length) :
    low.x86_64.bignum_modadd.bignum_modadd z x y m = fail .assertionFailure := by
  have h : Slice.len z ≠ Slice.len x := fun h => by
    have := congrArg UScalar.val h
    simp only [Slice.len_val] at this
    omega
  unfold low.x86_64.bignum_modadd.bignum_modadd
  simp [massert, h]

/-- `BIGNUM_MONTMUL_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/bignum_montmul.ml#L974 -/
@[step]
theorem bignum_montmul_unchecked_spec (z x y m : Slice U64) (hx : x.length = z.length)
    (hy : y.length = z.length) (hm : m.length = z.length) :
    low.x86_64.bignum_montmul.bignum_montmul_unchecked z x y m ⦃ r =>
      r.length = z.length ∧
        (wordsNat m.val % 2 = 1 → wordsNat x.val * wordsNat y.val ≤ 2 ^ (64 * z.length) * wordsNat m.val →
          ∀ i, 2 ^ (64 * z.length) * i % wordsNat m.val = 1 % wordsNat m.val →
            wordsNat r.val = i * wordsNat x.val * wordsNat y.val % wordsNat m.val) ⦄ := by
  refine WP.spec_mono
    (bignum_montmul_unchecked_spec_generated z x y m (hx.trans hm.symm) (hy.trans hm.symm) hm.symm) ?_
  intro r hr
  refine ⟨hr.1, fun ho hs i hi => ?_⟩
  rw [show m.val.length = z.length from hm] at hr
  have hc : Nat.Coprime (2 ^ (64 * z.length)) (wordsNat m.val) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ho))
  rw [hr.2 ⟨ho, hs⟩, holInverseMod_mul_mod (by omega) hc hi, Nat.mul_assoc]

/-- `bignum_montmul_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_montmul_spec (z x y m : Slice U64) (hx : x.length = z.length)
    (hy : y.length = z.length) (hm : m.length = z.length) :
    low.x86_64.bignum_montmul.bignum_montmul z x y m ⦃ r =>
      r.length = z.length ∧
        (wordsNat m.val % 2 = 1 → wordsNat x.val * wordsNat y.val ≤ 2 ^ (64 * z.length) * wordsNat m.val →
          ∀ i, 2 ^ (64 * z.length) * i % wordsNat m.val = 1 % wordsNat m.val →
            wordsNat r.val = i * wordsNat x.val * wordsNat y.val % wordsNat m.val) ⦄ := by
  unfold low.x86_64.bignum_montmul.bignum_montmul
  step*

/-- `BIGNUM_DEMONT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/bignum_demont.ml#L762 -/
@[step]
theorem bignum_demont_unchecked_spec (z x m : Slice U64) (hx : x.length = z.length)
    (hm : m.length = z.length) :
    low.x86_64.bignum_demont.bignum_demont_unchecked z x m ⦃ r =>
      r.length = z.length ∧
        (wordsNat m.val % 2 = 1 →
          ∀ i, 2 ^ (64 * z.length) * i % wordsNat m.val = 1 % wordsNat m.val →
            wordsNat r.val = i * wordsNat x.val % wordsNat m.val) ⦄ := by
  refine WP.spec_mono (bignum_demont_unchecked_spec_generated z x m (hx.trans hm.symm) hm.symm) ?_
  intro r hr
  refine ⟨hr.1, fun ho i hi => ?_⟩
  rw [show m.val.length = z.length from hm] at hr
  have hc : Nat.Coprime (2 ^ (64 * z.length)) (wordsNat m.val) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ho))
  rw [hr.2 ho, holInverseMod_mul_mod (by omega) hc hi]

/-- `bignum_demont_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_demont_spec (z x m : Slice U64) (hx : x.length = z.length)
    (hm : m.length = z.length) :
    low.x86_64.bignum_demont.bignum_demont z x m ⦃ r =>
      r.length = z.length ∧
        (wordsNat m.val % 2 = 1 →
          ∀ i, 2 ^ (64 * z.length) * i % wordsNat m.val = 1 % wordsNat m.val →
            wordsNat r.val = i * wordsNat x.val % wordsNat m.val) ⦄ := by
  unfold low.x86_64.bignum_demont.bignum_demont
  step*

/-- `BIGNUM_MODINV_SUBROUTINE_CORRECT`, with its temporary buffer `w` of at
least 3k words,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/bignum_modinv.ml#L4793 -/
@[step]
theorem bignum_modinv_unchecked_spec (z a b w : Slice U64) (ha : a.length = z.length)
    (hb : b.length = z.length) (hw : 3 * z.length ≤ w.length)
    (hk : z.length < 2 ^ 57) :
    low.x86_64.bignum_modinv.bignum_modinv_unchecked z a b w ⦃ r =>
      r.1.length = z.length ∧
        (Nat.Coprime (wordsNat a.val) (wordsNat b.val) → wordsNat b.val % 2 = 1 → wordsNat b.val ≠ 1 →
          wordsNat r.1.val < wordsNat b.val ∧ wordsNat a.val * wordsNat r.1.val % wordsNat b.val = 1) ⦄ := by
  have hab : a.length = b.length := ha.trans hb.symm
  have hwt : 3 * b.length ≤ w.length := hb ▸ hw
  have hkb : b.length < 2 ^ 57 := hb ▸ hk
  refine WP.spec_mono (bignum_modinv_unchecked_spec_generated z a b w hab hb.symm hwt hkb) ?_
  intro _ h
  refine ⟨h.1, fun hc ho hn => ?_⟩
  obtain ⟨hr, hmod⟩ := h.2.2 ⟨hc, ho, hn⟩
  change _ % _ = 1 % _ at hmod
  exact ⟨hr, hmod.trans (Nat.mod_eq_of_lt (by omega))⟩

/-- `bignum_modinv_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_modinv_spec (z a b w : Slice U64) (ha : a.length = z.length)
    (hb : b.length = z.length) (hw : 3 * z.length ≤ w.length)
    (hk : z.length < 2 ^ 57) :
    low.x86_64.bignum_modinv.bignum_modinv z a b w ⦃ r =>
      r.1.length = z.length ∧
        (Nat.Coprime (wordsNat a.val) (wordsNat b.val) → wordsNat b.val % 2 = 1 → wordsNat b.val ≠ 1 →
          wordsNat r.1.val < wordsNat b.val ∧ wordsNat a.val * wordsNat r.1.val % wordsNat b.val = 1) ⦄ := by
  unfold low.x86_64.bignum_modinv.bignum_modinv
  step*

/-! ### RSA

Each routine reads its inputs at the lengths its Rust wrapper asserts, so a
theorem assumes them, and its `&mut` result keeps its length, as Rust's do. -/

/-- `BIGNUM_KMUL_16_32_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/bignum_kmul_16_32.ml#L1805 -/
@[step]
theorem bignum_kmul_16_32_unchecked_spec (z x y : Slice U64) (t : Std.Array U64 32#usize)
    (hz : z.length = 32) (hx : x.length = 16) (hy : y.length = 16) :
    low.x86_64.bignum_kmul_16_32.bignum_kmul_16_32_unchecked z x y t ⦃ r =>
      r.1.length = 32 ∧ wordsNat r.1.val = wordsNat x.val * wordsNat y.val ⦄ :=
  WP.spec_mono (bignum_kmul_16_32_unchecked_spec_generated z x y t hx hy hz) fun _ ⟨hl, h⟩ => ⟨hl.trans hz, h⟩

/-- `bignum_kmul_16_32_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_kmul_16_32_spec (z x y : Slice U64) (t : Std.Array U64 32#usize)
    (hz : z.length = 32) (hx : x.length = 16) (hy : y.length = 16) :
    low.x86_64.bignum_kmul_16_32.bignum_kmul_16_32 z x y t ⦃ r =>
      r.1.length = 32 ∧ wordsNat r.1.val = wordsNat x.val * wordsNat y.val ⦄ := by
  unfold low.x86_64.bignum_kmul_16_32.bignum_kmul_16_32
  step*

/-- `BIGNUM_KMUL_32_64_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/bignum_kmul_32_64.ml#L3145 -/
@[step]
theorem bignum_kmul_32_64_unchecked_spec (z x y : Slice U64) (t : Std.Array U64 96#usize)
    (hz : z.length = 64) (hx : x.length = 32) (hy : y.length = 32) :
    low.x86_64.bignum_kmul_32_64.bignum_kmul_32_64_unchecked z x y t ⦃ r =>
      r.1.length = 64 ∧ wordsNat r.1.val = wordsNat x.val * wordsNat y.val ⦄ :=
  WP.spec_mono (bignum_kmul_32_64_unchecked_spec_generated z x y t hx hy hz) fun _ ⟨hl, h⟩ => ⟨hl.trans hz, h⟩

/-- `bignum_kmul_32_64_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_kmul_32_64_spec (z x y : Slice U64) (t : Std.Array U64 96#usize)
    (hz : z.length = 64) (hx : x.length = 32) (hy : y.length = 32) :
    low.x86_64.bignum_kmul_32_64.bignum_kmul_32_64 z x y t ⦃ r =>
      r.1.length = 64 ∧ wordsNat r.1.val = wordsNat x.val * wordsNat y.val ⦄ := by
  unfold low.x86_64.bignum_kmul_32_64.bignum_kmul_32_64
  step*

/-- `BIGNUM_KSQR_16_32_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/bignum_ksqr_16_32.ml#L1203 -/
@[step]
theorem bignum_ksqr_16_32_unchecked_spec (z x : Slice U64) (t : Std.Array U64 24#usize)
    (hz : z.length = 32) (hx : x.length = 16) :
    low.x86_64.bignum_ksqr_16_32.bignum_ksqr_16_32_unchecked z x t ⦃ r =>
      r.1.length = 32 ∧ wordsNat r.1.val = wordsNat x.val ^ 2 ⦄ :=
  WP.spec_mono (bignum_ksqr_16_32_unchecked_spec_generated z x t hx hz) fun _ ⟨hl, h⟩ => ⟨hl.trans hz, h⟩

/-- `bignum_ksqr_16_32_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_ksqr_16_32_spec (z x : Slice U64) (t : Std.Array U64 24#usize)
    (hz : z.length = 32) (hx : x.length = 16) :
    low.x86_64.bignum_ksqr_16_32.bignum_ksqr_16_32 z x t ⦃ r =>
      r.1.length = 32 ∧ wordsNat r.1.val = wordsNat x.val ^ 2 ⦄ := by
  unfold low.x86_64.bignum_ksqr_16_32.bignum_ksqr_16_32
  step*

/-- `BIGNUM_KSQR_32_64_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/bignum_ksqr_32_64.ml#L2065 -/
@[step]
theorem bignum_ksqr_32_64_unchecked_spec (z x : Slice U64) (t : Std.Array U64 72#usize)
    (hz : z.length = 64) (hx : x.length = 32) :
    low.x86_64.bignum_ksqr_32_64.bignum_ksqr_32_64_unchecked z x t ⦃ r =>
      r.1.length = 64 ∧ wordsNat r.1.val = wordsNat x.val ^ 2 ⦄ :=
  WP.spec_mono (bignum_ksqr_32_64_unchecked_spec_generated z x t hx hz) fun _ ⟨hl, h⟩ => ⟨hl.trans hz, h⟩

/-- `bignum_ksqr_32_64_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_ksqr_32_64_spec (z x : Slice U64) (t : Std.Array U64 72#usize)
    (hz : z.length = 64) (hx : x.length = 32) :
    low.x86_64.bignum_ksqr_32_64.bignum_ksqr_32_64 z x t ⦃ r =>
      r.1.length = 64 ∧ wordsNat r.1.val = wordsNat x.val ^ 2 ⦄ := by
  unfold low.x86_64.bignum_ksqr_32_64.bignum_ksqr_32_64
  step*

/-- `BIGNUM_EMONTREDC_8N_SUBROUTINE_CORRECT`, for `m`'s length as `k`, which
returns the carry and leaves the quotient in `z`'s low half and the reduced
value in its high half,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/bignum_emontredc_8n.ml#L1937 -/
@[step]
theorem bignum_emontredc_8n_unchecked_spec (z m : Slice U64) (w : U64) (hz : z.length = 2 * m.length)
    (h8 : m.length % 8 = 0) :
    low.x86_64.bignum_emontredc_8n.bignum_emontredc_8n_unchecked z m w ⦃ r =>
      r.2.length = z.length ∧
        ((wordsNat m.val * w.val + 1) % 2 ^ 64 = 0 →
          wordsNat m.val * wordsNat (r.2.val.take m.length) + wordsNat z.val =
            2 ^ (64 * m.length) *
              (2 ^ (64 * m.length) * r.1.val + wordsNat (r.2.val.drop m.length))) ⦄ := by
  refine WP.spec_mono (bignum_emontredc_8n_unchecked_spec_generated z m w hz (by change m.length + m.length ≤ z.length; omega)
    (Nat.dvd_of_mod_eq_zero h8)) ?_
  intro r hr
  refine ⟨hr.1, fun hn => ?_⟩
  have ht : (r.2.val.drop m.val.length).length ≤ m.val.length := by
    rw [List.length_drop, hr.1, show z.val.length = 2 * m.val.length from hz]
    omega
  have he := hr.2 hn
  rw [List.take_of_length_le ht] at he
  exact he

/-- `bignum_emontredc_8n_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_emontredc_8n_spec (z m : Slice U64) (w : U64) (hz : z.length = 2 * m.length)
    (h8 : m.length % 8 = 0) :
    low.x86_64.bignum_emontredc_8n.bignum_emontredc_8n z m w ⦃ r =>
      r.2.length = z.length ∧
        ((wordsNat m.val * w.val + 1) % 2 ^ 64 = 0 →
          wordsNat m.val * wordsNat (r.2.val.take m.length) + wordsNat z.val =
            2 ^ (64 * m.length) *
              (2 ^ (64 * m.length) * r.1.val + wordsNat (r.2.val.drop m.length))) ⦄ := by
  unfold low.x86_64.bignum_emontredc_8n.bignum_emontredc_8n
  step*

/-- `BIGNUM_OPTSUB_SUBROUTINE_CORRECT`, whose borrow the wrapper drops,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/bignum_optsub.ml#L209 -/
@[step]
theorem bignum_optsub_unchecked_spec (z x y : Slice U64) (p : U64) (hx : x.length = z.length)
    (hy : y.length = z.length) :
    low.x86_64.bignum_optsub.bignum_optsub_unchecked z x y p ⦃ r =>
      r.length = z.length ∧
        wordsNat r.val =
          if p.val = 0 then wordsNat x.val
          else if wordsNat y.val ≤ wordsNat x.val then wordsNat x.val - wordsNat y.val
          else 2 ^ (64 * z.length) + wordsNat x.val - wordsNat y.val ⦄ := by
  apply WP.spec_mono (bignum_optsub_unchecked_spec_generated z x y p hx hy)
  intro r hr
  have hp : (p.bv = BitVec.ofNat 64 0) ↔ p.val = 0 := by
    rw [← UScalar.bv_toNat, BitVec.toNat_eq]
    simp
  simpa only [hp] using hr

/-- `bignum_optsub_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_optsub_spec (z x y : Slice U64) (p : U64) (hx : x.length = z.length)
    (hy : y.length = z.length) :
    low.x86_64.bignum_optsub.bignum_optsub z x y p ⦃ r =>
      r.length = z.length ∧
        wordsNat r.val =
          if p.val = 0 then wordsNat x.val
          else if wordsNat y.val ≤ wordsNat x.val then wordsNat x.val - wordsNat y.val
          else 2 ^ (64 * z.length) + wordsNat x.val - wordsNat y.val ⦄ := by
  unfold low.x86_64.bignum_optsub.bignum_optsub
  step*

/-- `BIGNUM_BITSIZE_SUBROUTINE_CORRECT`, for the slice's length as `k`, from `bignum_bitsize_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_bitsize_spec (x : Slice U64) :
    low.x86_64.bignum_bitsize.bignum_bitsize x ⦃ r => r.val = (wordsNat x.val).size % 2 ^ 64 ⦄ :=
  bignum_bitsize_spec_generated x

/-- `WORD_RECIP_SUBROUTINE_CORRECT`, whose `&2 pow 64 + &(val(C_RETURN s)) < &2 pow 128 / &(val a)`
and `&2 pow 128 / &(val a) <= &2 pow 64 + &(val(C_RETURN s)) + &1` are over the reals, so are these
products, for `a`'s top bit set, from `word_recip_spec_generated`, which `admin/hol-axioms`
generates from its statement. -/
@[step]
theorem word_recip_spec (a : U64) (ha : 2 ^ 63 ≤ a.val) :
    low.x86_64.word_recip.word_recip a ⦃ r =>
      (2 ^ 64 + r.val) * a.val < 2 ^ 128 ∧ 2 ^ 128 ≤ (2 ^ 64 + r.val + 1) * a.val ⦄ :=
  WP.spec_mono (word_recip_spec_generated a) fun r h => by
    have hlt := a.bv.isLt
    have hbit : a.bv.getLsbD 63 = true := by
      have : a.val = a.bv.toNat := rfl
      simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
      omega
    obtain ⟨h1, h2⟩ := h hbit
    have hpos : (0 : ℝ) < ((a.val : ℕ) : ℝ) := by exact_mod_cast (show 0 < a.val by omega)
    rw [lt_div_iff₀ hpos] at h1
    rw [div_le_iff₀ hpos] at h2
    constructor
    · have : (((2 ^ 64 + r.val) * a.val : ℕ) : ℝ) < ((2 ^ 128 : ℕ) : ℝ) := by push_cast at h1 ⊢; linarith
      exact_mod_cast this
    · have : ((2 ^ 128 : ℕ) : ℝ) ≤ (((2 ^ 64 + r.val + 1) * a.val : ℕ) : ℝ) := by push_cast at h2 ⊢; linarith
      exact_mod_cast this

/-- `BIGNUM_NEGMODINV_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/bignum_negmodinv.ml#L673 -/
@[step]
theorem bignum_negmodinv_unchecked_spec (z x : Slice U64) (hx : x.length = z.length) :
    low.x86_64.bignum_negmodinv.bignum_negmodinv_unchecked z x ⦃ r =>
      r.length = z.length ∧
        (wordsNat x.val % 2 = 1 →
          (wordsNat x.val * wordsNat r.val + 1) % 2 ^ (64 * z.length) = 0) ⦄ :=
  bignum_negmodinv_unchecked_spec_generated z x hx

/-- `bignum_negmodinv_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_negmodinv_spec (z x : Slice U64) (hx : x.length = z.length) :
    low.x86_64.bignum_negmodinv.bignum_negmodinv z x ⦃ r =>
      r.length = z.length ∧
        (wordsNat x.val % 2 = 1 →
          (wordsNat x.val * wordsNat r.val + 1) % 2 ^ (64 * z.length) = 0) ⦄ := by
  unfold low.x86_64.bignum_negmodinv.bignum_negmodinv
  step*

/-- `BIGNUM_MONTIFIER_SUBROUTINE_CORRECT`, for `z`'s length as `k`, with the
temporary buffer `t` of at least `k` words, which the wrapper asserts,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/bignum_montifier.ml#L3115 -/
@[step]
theorem bignum_montifier_unchecked_spec (z m t : Slice U64) (hm : m.length = z.length) (ht : z.length ≤ t.length) :
    low.x86_64.bignum_montifier.bignum_montifier_unchecked z m t ⦃ r =>
      r.1.length = z.length ∧
        (wordsNat m.val % 2 = 1 → wordsNat r.1.val = 2 ^ (128 * z.length) % wordsNat m.val) ⦄ := by
  have ht' : m.length ≤ t.length := hm.trans_le ht
  apply WP.spec_mono (bignum_montifier_unchecked_spec_generated z m t hm.symm ht')
  intro r hr
  rw [show m.val.length = z.length from hm] at hr
  exact ⟨hr.1, hr.2.2⟩

/-- `bignum_montifier_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_montifier_spec (z m t : Slice U64) (hm : m.length = z.length) (ht : z.length ≤ t.length) :
    low.x86_64.bignum_montifier.bignum_montifier z m t ⦃ r =>
      r.1.length = z.length ∧
        (wordsNat m.val % 2 = 1 → wordsNat r.1.val = 2 ^ (128 * z.length) % wordsNat m.val) ⦄ := by
  unfold low.x86_64.bignum_montifier.bignum_montifier
  step*

/-- `BIGNUM_MONTREDC_SUBROUTINE_CORRECT`, for `z`'s length as `k` and `x`'s as
`r`, whose `inverse_mod n (2^(64p))` is any `i` with `2^(64p)·i ≡ 1 (mod n)`,
and whose bound on `r` holds for any slice of `u64`, of under `2^60`
elements, which the theorem's caller establishes,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/bignum_montredc.ml#L1092 -/
@[step]
theorem bignum_montredc_unchecked_spec (z x m : Slice U64) (p : U64) (hm : m.length = z.length)
    (hp : p.val < 2 ^ 61) (hr : x.length < 2 ^ 61) :
    low.x86_64.bignum_montredc.bignum_montredc_unchecked z x m p ⦃ r =>
      r.length = z.length ∧
        (wordsNat m.val % 2 = 1 →
          wordsNat x.val % 2 ^ (64 * (z.length + p.val)) ≤ 2 ^ (64 * p.val) * wordsNat m.val →
          ∀ i, 2 ^ (64 * p.val) * i % wordsNat m.val = 1 % wordsNat m.val →
            wordsNat r.val = i * (wordsNat x.val % 2 ^ (64 * (z.length + p.val))) % wordsNat m.val) ⦄ := by
  refine WP.spec_mono (bignum_montredc_unchecked_spec_generated z x m p hm hp hr) ?_
  intro r h
  refine ⟨h.1, fun ho hs i hi => ?_⟩
  have hc : Nat.Coprime (2 ^ (64 * p.val)) (wordsNat m.val) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ho))
  rw [h.2 ⟨ho, hs⟩, holInverseMod_mul_mod (by omega) hc hi]

/-- `bignum_montredc_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_montredc_spec (z x m : Slice U64) (p : U64) (hm : m.length = z.length)
    (hp : p.val < 2 ^ 61) (hr : x.length < 2 ^ 61) :
    low.x86_64.bignum_montredc.bignum_montredc z x m p ⦃ r =>
      r.length = z.length ∧
        (wordsNat m.val % 2 = 1 →
          wordsNat x.val % 2 ^ (64 * (z.length + p.val)) ≤ 2 ^ (64 * p.val) * wordsNat m.val →
          ∀ i, 2 ^ (64 * p.val) * i % wordsNat m.val = 1 % wordsNat m.val →
            wordsNat r.val = i * (wordsNat x.val % 2 ^ (64 * (z.length + p.val))) % wordsNat m.val) ⦄ := by
  unfold low.x86_64.bignum_montredc.bignum_montredc
  step*

/-- `BIGNUM_MODSUB_SUBROUTINE_CORRECT`, whose `rem` is Euclidean, as Lean's
`Int` `%` is,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/bignum_modsub.ml#L292 -/
@[step]
theorem bignum_modsub_unchecked_spec (z x y m : Slice U64) (hx : x.length = z.length)
    (hy : y.length = z.length) (hm : m.length = z.length)
    (ha : wordsNat x.val < wordsNat m.val) (hb : wordsNat y.val < wordsNat m.val) :
    low.x86_64.bignum_modsub.bignum_modsub_unchecked z x y m ⦃ r =>
      r.length = z.length ∧
        (wordsNat r.val : Int) = ((wordsNat x.val : Int) - wordsNat y.val) % wordsNat m.val ⦄ :=
  bignum_modsub_unchecked_spec_generated z x y m hx hy hm ha hb

/-- `bignum_modsub_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_modsub_spec (z x y m : Slice U64) (hx : x.length = z.length)
    (hy : y.length = z.length) (hm : m.length = z.length)
    (ha : wordsNat x.val < wordsNat m.val) (hb : wordsNat y.val < wordsNat m.val) :
    low.x86_64.bignum_modsub.bignum_modsub z x y m ⦃ r =>
      r.length = z.length ∧
        (wordsNat r.val : Int) = ((wordsNat x.val : Int) - wordsNat y.val) % wordsNat m.val ⦄ := by
  unfold low.x86_64.bignum_modsub.bignum_modsub
  step*

/-- `BIGNUM_MUL_SUBROUTINE_CORRECT`, for the slices' lengths as `p`, `m`, and
`n`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/bignum_mul.ml#L477 -/
@[step]
theorem bignum_mul_unchecked_spec (z x y : Slice U64) (_hz : x.length + y.length ≤ z.length) :
    low.x86_64.bignum_mul.bignum_mul_unchecked z x y ⦃ r =>
      r.length = z.length ∧ wordsNat r.val = wordsNat x.val * wordsNat y.val % 2 ^ (64 * z.length) ⦄ :=
  bignum_mul_unchecked_spec_generated z x y

/-- `bignum_mul_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_mul_spec (z x y : Slice U64) (hz : x.length + y.length ≤ z.length) :
    low.x86_64.bignum_mul.bignum_mul z x y ⦃ r =>
      r.length = z.length ∧ wordsNat r.val = wordsNat x.val * wordsNat y.val % 2 ^ (64 * z.length) ⦄ := by
  unfold low.x86_64.bignum_mul.bignum_mul
  step*

/-- `BIGNUM_ADD_SUBROUTINE_CORRECT`, for the slices' lengths as `p`, `m`, and
`n`, which returns the carry, from `bignum_add_spec_generated`, which
`admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_add_spec (z x y : Slice U64) :
    low.x86_64.bignum_add.bignum_add z x y ⦃ r =>
      r.2.length = z.length ∧
        wordsNat r.2.val = (wordsNat x.val + wordsNat y.val) % 2 ^ (64 * z.length) ∧
        2 ^ (64 * z.length) * r.1.val + wordsNat r.2.val =
          wordsNat x.val % 2 ^ (64 * z.length) + wordsNat y.val % 2 ^ (64 * z.length) ⦄ :=
  bignum_add_spec_generated z x y

/-- `BIGNUM_DIGITSIZE_SUBROUTINE_CORRECT`, for the slice's length as `k`, from `bignum_digitsize_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_digitsize_spec (x : Slice U64) :
    low.x86_64.bignum_digitsize.bignum_digitsize x ⦃ r =>
      r.val = ((wordsNat x.val).size + 63) / 64 % 2 ^ 64 ⦄ :=
  bignum_digitsize_spec_generated x

/-- `BIGNUM_COPY_ROW_FROM_TABLE_SUBROUTINE_CORRECT`, whose bound on `width`
holds for `z`, a slice of `u64` as long, which the theorem's caller
establishes,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/bignum_copy_row_from_table.ml#L692 -/
@[step]
theorem bignum_copy_row_from_table_unchecked_spec (z table : Slice U64) (height width idx : U64)
    (hz : z.length = width.val) (ht : table.length = height.val * width.val)
    (hw : 8 * width.val < 2 ^ 64) (hidx : idx.val < height.val) :
    low.x86_64.bignum_copy_row_from_table.bignum_copy_row_from_table_unchecked z table height width idx ⦃ r =>
      r.length = z.length ∧
        wordsNat r.val = wordsNat ((table.val.drop (idx.val * width.val)).take width.val) ⦄ := by
  have hrow : idx.val * width.val + width.val ≤ table.length := by
    rw [ht, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hidx
  exact bignum_copy_row_from_table_unchecked_spec_generated z table height width idx ht hz hrow hw hidx

/-- `bignum_copy_row_from_table_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_copy_row_from_table_spec (z table : Slice U64) (height width idx : U64)
    (hz : z.length = width.val) (ht : table.length = height.val * width.val)
    (hw : 8 * width.val < 2 ^ 64) (hidx : idx.val < height.val) :
    low.x86_64.bignum_copy_row_from_table.bignum_copy_row_from_table z table height width idx ⦃ r =>
      r.length = z.length ∧
        wordsNat r.val = wordsNat ((table.val.drop (idx.val * width.val)).take width.val) ⦄ := by
  unfold low.x86_64.bignum_copy_row_from_table.bignum_copy_row_from_table
  step*
  have hb : (Slice.len table).val < 2 ^ 64 := by
    have := (Slice.len table).hBounds
    rcases System.Platform.numBits_eq with h | h <;> simp only [UScalarTy.numBits, h] at this <;> omega
  have hi3 : i3.val = table.length := by
    rw [i3_post, UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt hb, Slice.len_val]
  rw [Slice.len_val] at hb
  have ho : o = some i3 := by
    rcases o with _ | o <;> simp only at o_post
    · have := U64.max_eq
      omega
    · obtain ⟨-, ho, -⟩ := o_post
      congr 1
      apply UScalar.eq_of_val_eq
      omega
  subst ho
  simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq, liftFun2, bind_ok, massert]
  simp only [core.cmp.impls.PartialEqU64.eq, beq_self_eq_true, decide_true, ↓reduceIte, bind_ok]
  exact bignum_copy_row_from_table_unchecked_spec z table height width idx hz ht hw hidx

/-- rind runs on this CPU: its entry guards' CPU-feature checks pass, and its
BMI2/ADX and AVX2 dispatches read the CPU. None reads an input. -/
def Runs : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧ (∃ e, low.entry.Entry.new_public = ok e) ∧
    (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = ok t) ∧ ∃ t, low.x86_64.cpu.HaveAvx2.check = ok t

/-- The AVX-IFMA check returned `a`: a token on CPUs with AVX-IFMA, where
X25519's variable-point ladder, without AVX-512 IFMA, and Ed25519
verification of a key loaded from its bytes run rind's AVX-IFMA re-encoding of
pyca/verified-garbage's routines, which `Rind.X86_64.AvxIfmaCurve25519`
restates, and `none` where they run s2n-bignum's and rind's glue. The check
reads no input. -/
def AvxIfma (a : Option low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma) : Prop :=
  low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check = ok a

/-- The AVX-IFMA check returned none, so a key loaded from its bytes, where
the AVX-512 IFMA check returns none too, verifies on rind's own arithmetic;
`Rind.X86_64.Ed25519AvxIfma` proves the other case. -/
def NoAvxIfma : Prop := AvxIfma none

/-- The CPU check for pyca/verified-garbage's AVX-512 IFMA X25519 and Ed25519
returned `o`: a token where X25519 and Ed25519 run VG's routines,
`Rind.X86_64.VgCurve25519` restates, and `none` where they run s2n-bignum's
and rind's glue, as X25519's public key always does then, and its agreement
does where the AVX-IFMA check returns none too. The check reads no input. -/
def CurveIfma (o : Option low.x86_64.curve25519_ifma.Curve25519Ifma) : Prop :=
  low.x86_64.curve25519_ifma.Curve25519Ifma.check = ok o

/-- `CurveIfma o`, and where `o` is `none`, that the AVX-IFMA check, which
X25519's variable-point ladder then reads, returns. The base-point routines
need only `CurveIfma o`. The checks read no input. -/
def CurveIfmaLadder (o : Option low.x86_64.curve25519_ifma.Curve25519Ifma) : Prop :=
  CurveIfma o ∧ (o = none → ∃ a, AvxIfma a)

/-- The CPU lacks AVX-512 IFMA, so Ed25519 signing runs s2n-bignum's routines
and rind's glue, as verification does where `NoAvxIfma` holds too. Ed25519's
proofs on VG's routines are in `Rind.X86_64.Ed25519Ifma`, and on rind's
AVX-IFMA re-encoding of its verification in `Rind.X86_64.Ed25519AvxIfma`. -/
def NoCurveIfma : Prop := low.x86_64.curve25519_ifma.Curve25519Ifma.check = ok none

/-- RFC 7748's X25519, common to every proven path of the variable-point
ladder's dispatch: s2n-bignum's, VG's, and rind's AVX-IFMA re-encoding of
VG's. -/
def cpuX25519 (_ : Option low.x86_64.curve25519_ifma.Curve25519Ifma) : Nat → Nat → Nat :=
  rfcx25519

/-- X25519 of a scalar and the base point, 9, as the dispatch computes it
where `CurveIfma o`: `rfcx25519` at 9 on every path. armv7, whose proofs
are this target's renamed, runs its public key on other code than its shared
secret, so the shared proofs name this apart. -/
def cpuX25519Base (_ : Option low.x86_64.curve25519_ifma.Curve25519Ifma) (k : Nat) : Nat :=
  rfcx25519 k 9

/-- The 32 bytes of four words' number, read back, are the number. -/
theorem decodeLE_encodeLE_words (w : Std.Array U64 4#usize) :
    VG.Spec.Ed25519.decodeLE (VG.Spec.Ed25519.encodeLE 32 (wordsNat w.val)) = wordsNat w.val := by
  rw [decodeLE_encodeLE, Nat.mod_eq_of_lt]
  have h := Nat.ofDigits_lt_base_pow_length (b := 2 ^ 64) (l := w.val.map (·.val)) (by norm_num)
    (fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; exact y.hBounds)
  rw [List.length_map, w.property] at h
  simpa [wordsNat] using h

@[step]
theorem new_secret_spec (h : Runs) : low.entry.Entry.new_secret ⦃ _ => True ⦄ := by
  obtain ⟨⟨e, he⟩, -⟩ := h
  simp [he]

@[step]
theorem new_public_spec (h : Runs) : low.entry.Entry.new_public ⦃ _ => True ⦄ := by
  obtain ⟨-, ⟨e, he⟩, -⟩ := h
  simp [he]

/-- The dispatch runs VG's routine, rind's AVX-IFMA re-encoding of it, or one
of s2n-bignum's twins, whose contracts agree. -/
@[step]
theorem curve25519_x25519_mux_spec {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma} (h : Runs) (hi : CurveIfmaLadder o) (res scalar point : Std.Array U64 4#usize) :
    low.x86_64.adx_mux.curve25519_x25519 res scalar point ⦃ r =>
      wordsNat r.val = cpuX25519 o (wordsNat scalar.val) (wordsNat point.val) ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  obtain ⟨hi, ha⟩ := hi
  unfold low.x86_64.adx_mux.curve25519_x25519
  rw [hi]
  rcases o with _ | ifma
  · obtain ⟨a, ha⟩ := ha rfl
    rw [ha, ht]
    simp only [cpuX25519]
    rcases a with _ | avx
    · cases t <;> step*
    · step as ⟨r, hr⟩
      rw [← decodeLE_encodeLE_words r, hr]
      exact vgX25519_eq_rfcx25519 _ _
  · step as ⟨r, hr⟩
    rw [← decodeLE_encodeLE_words r, hr]
    exact vgX25519_eq_rfcx25519 _ _

@[step]
theorem curve25519_x25519base_mux_spec {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma} (h : Runs) (hi : CurveIfma o) (res scalar : Std.Array U64 4#usize) :
    low.x86_64.adx_mux.curve25519_x25519base res scalar ⦃ r =>
      wordsNat r.val = cpuX25519Base o (wordsNat scalar.val) ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.curve25519_x25519base
  rw [hi, ht]
  rcases o with _ | ifma
  · simp only [cpuX25519Base]
    cases t <;> step*
  · step as ⟨r, hr⟩
    rw [← decodeLE_encodeLE_words r, hr, ← encodeLE_nine]
    exact vgX25519_eq_rfcx25519 _ _

@[step]
theorem edwards25519_decode_mux_spec (h : Runs) (z : Std.Array U64 8#usize)
    (c : Std.Array U8 32#usize) :
    low.x86_64.adx_mux.edwards25519_decode z c ⦃ r =>
      (r.1 = true ↔ edValidEncode (leNat c.val)) ∧
        (edValidEncode (leNat c.val) → pairNat r.2.val = edModEncodePair (edDecode (leNat c.val))) ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.edwards25519_decode
  rw [ht]
  cases t <;> step*

@[step]
theorem edwards25519_scalarmulbase_mux_spec (h : Runs) (res : Std.Array U64 8#usize)
    (scalar : Std.Array U64 4#usize) :
    low.x86_64.adx_mux.edwards25519_scalarmulbase res scalar ⦃ r =>
      pairNat r.val = edModEncodePair (edPow edB (wordsNat scalar.val)) ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.edwards25519_scalarmulbase
  rw [ht]
  cases t <;> step*

@[step]
theorem bignum_madd_n25519_mux_spec (h : Runs) (z x y c : Std.Array U64 4#usize) :
    low.x86_64.adx_mux.bignum_madd_n25519 z x y c ⦃ r =>
      wordsNat r.val = (wordsNat x.val * wordsNat y.val + wordsNat c.val) % n25519 ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.bignum_madd_n25519
  rw [ht]
  cases t <;> step*

@[step]
theorem bignum_mul_p521_mux_spec (h : Runs) (z x y : Std.Array U64 9#usize) :
    low.x86_64.adx_mux.bignum_mul_p521 z x y ⦃ r =>
      wordsNat x.val < p521 → wordsNat y.val < p521 →
      wordsNat r.val = wordsNat x.val * wordsNat y.val % p521 ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.bignum_mul_p521
  rw [ht]
  cases t <;> step*

@[step]
theorem bignum_sqr_p521_mux_spec (h : Runs) (z x : Std.Array U64 9#usize) :
    low.x86_64.adx_mux.bignum_sqr_p521 z x ⦃ r =>
      wordsNat x.val < p521 → wordsNat r.val = wordsNat x.val ^ 2 % p521 ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.bignum_sqr_p521
  rw [ht]
  cases t <;> step*

@[step]
theorem bignum_mod_n521_mux_spec (h : Runs) (z x : Std.Array U64 9#usize) :
    low.x86_64.adx_mux.bignum_mod_n521 z x ⦃ r =>
      wordsNat r.val = wordsNat x.val % n521 ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.bignum_mod_n521
  rw [ht]
  cases t <;> step*

@[step]
theorem p521_jadd_mux_spec (h : Runs) (z x y : Std.Array U64 27#usize) :
    low.x86_64.adx_mux.p521_jadd z x y ⦃ r =>
      ∀ P Q, p521Represents P x.val → p521Represents Q y.val →
      (P = Q → Q = none) → p521Represents (nist.add p521 P Q) r.val ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.p521_jadd
  rw [ht]
  cases t <;> step*

@[step]
theorem p521_jdouble_mux_spec (h : Runs) (z x : Std.Array U64 27#usize) :
    low.x86_64.adx_mux.p521_jdouble z x ⦃ r =>
      ∀ P, p521Represents P x.val → p521Represents (nist.add p521 P P) r.val ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.p521_jdouble
  rw [ht]
  cases t <;> step*

@[step]
theorem p521_jscalarmul_mux_spec (h : Runs) (res : Std.Array U64 27#usize) (scalar : Std.Array U64 9#usize)
    (point : Std.Array U64 27#usize) :
    low.x86_64.adx_mux.p521_jscalarmul res scalar point ⦃ r =>
      ∀ P, p521OnCurve P → p521Represents P point.val →
        p521Represents (p521Pow P (wordsNat scalar.val)) r.val ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.p521_jscalarmul
  rw [ht]
  cases t <;> step*

@[step]
theorem bignum_sqr_p25519_mux_spec (h : Runs) (z x : Std.Array U64 4#usize) :
    low.x86_64.adx_mux.bignum_sqr_p25519 z x ⦃ r =>
      wordsNat r.val = wordsNat x.val ^ 2 % p25519 ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.bignum_sqr_p25519
  rw [ht]
  cases t <;> step*

@[step]
theorem bignum_mul_p25519_mux_spec (h : Runs) (z x y : Std.Array U64 4#usize) :
    low.x86_64.adx_mux.bignum_mul_p25519 z x y ⦃ r =>
      wordsNat r.val = wordsNat x.val * wordsNat y.val % p25519 ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.bignum_mul_p25519
  rw [ht]
  cases t <;> step*

@[step]
theorem edwards25519_epadd_mux_spec (h : Runs) (p3 p1 p2 : Std.Array U64 16#usize) :
    low.x86_64.adx_mux.edwards25519_epadd p3 p1 p2 ⦃ r =>
      ∀ P1 P2, edOnCurve P1 → edOnCurve P2 → ExProjective P1 p1.val → ExProjective P2 p2.val →
        ExProjective (edMul P1 P2) r.val ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.edwards25519_epadd
  rw [ht]
  cases t <;> step*

@[step]
theorem edwards25519_epdouble_mux_spec (h : Runs) (p3 : Std.Array U64 16#usize) (p1 : Std.Array U64 12#usize) :
    low.x86_64.adx_mux.edwards25519_epdouble p3 p1 ⦃ r =>
      ∀ P1, edOnCurve P1 → Projective P1 p1.val → ExProjective (edMul P1 P1) r.val ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.edwards25519_epdouble
  rw [ht]
  cases t <;> step*

@[step]
theorem edwards25519_pdouble_mux_spec (h : Runs) (p3 p1 : Std.Array U64 12#usize) :
    low.x86_64.adx_mux.edwards25519_pdouble p3 p1 ⦃ r =>
      ∀ P1, edOnCurve P1 → Projective P1 p1.val → Projective (edMul P1 P1) r.val ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.edwards25519_pdouble
  rw [ht]
  cases t <;> step*

@[step]
theorem bignum_tomont_p256_mux_spec (h : Runs) (z x : Std.Array U64 4#usize) :
    low.x86_64.adx_mux.bignum_tomont_p256 z x ⦃ r =>
      wordsNat r.val = 2 ^ 256 * wordsNat x.val % p256 ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.bignum_tomont_p256
  rw [ht]
  cases t <;> step*

@[step]
theorem bignum_demont_p256_mux_spec (h : Runs) (z x : Std.Array U64 4#usize) :
    low.x86_64.adx_mux.bignum_demont_p256 z x ⦃ r =>
      wordsNat x.val < p256 → wordsNat r.val = p256RInv * wordsNat x.val % p256 ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.bignum_demont_p256
  rw [ht]
  cases t <;> step*

@[step]
theorem bignum_montmul_p256_mux_spec (h : Runs) (z x y : Std.Array U64 4#usize) :
    low.x86_64.adx_mux.bignum_montmul_p256 z x y ⦃ r =>
      wordsNat x.val * wordsNat y.val ≤ 2 ^ 256 * p256 →
        wordsNat r.val = p256RInv * wordsNat x.val * wordsNat y.val % p256 ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.bignum_montmul_p256
  rw [ht]
  cases t <;> step*

@[step]
theorem bignum_montsqr_p256_mux_spec (h : Runs) (z x : Std.Array U64 4#usize) :
    low.x86_64.adx_mux.bignum_montsqr_p256 z x ⦃ r =>
      wordsNat x.val ^ 2 ≤ 2 ^ 256 * p256 →
        wordsNat r.val = p256RInv * wordsNat x.val ^ 2 % p256 ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.bignum_montsqr_p256
  rw [ht]
  cases t <;> step*

@[step]
theorem p256_scalarmul_mux_spec (h : Runs) (res : Std.Array U64 8#usize) (scalar : Std.Array U64 4#usize)
    (point : Std.Array U64 8#usize) :
    low.x86_64.adx_mux.p256_scalarmul res scalar point ⦃ r =>
      ∀ P, p256OnCurve P → p256Affine (pairNat point.val) P →
        p256AffineZ (pairNat r.val) (p256Pow P (wordsNat scalar.val)) ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.p256_scalarmul
  rw [ht]
  cases t <;> step*

@[step]
theorem p256_montjadd_mux_spec (h : Runs) (p3 p1 p2 : Std.Array U64 12#usize) :
    low.x86_64.adx_mux.p256_montjadd p3 p1 p2 ⦃ r =>
      ∀ P1 P2, p256Represents P1 (tripleNat p1.val) → p256Represents P2 (tripleNat p2.val) →
        (P1 = P2 → P2 = none) → p256Represents (p256Add P1 P2) (tripleNat r.val) ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.p256_montjadd
  rw [ht]
  cases t <;> step*

@[step]
theorem p256_montjdouble_mux_spec (h : Runs) (p3 p1 : Std.Array U64 12#usize) :
    low.x86_64.adx_mux.p256_montjdouble p3 p1 ⦃ r =>
      ∀ P, p256Represents P (tripleNat p1.val) → p256Represents (p256Add P P) (tripleNat r.val) ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.p256_montjdouble
  rw [ht]
  cases t <;> step*

@[step]
theorem p256_montjmixadd_mux_spec (h : Runs) (p3 p1 : Std.Array U64 12#usize) (p2 : Std.Array U64 8#usize) :
    low.x86_64.adx_mux.p256_montjmixadd p3 p1 p2 ⦃ r =>
      ∀ P1 P2, p256Represents P1 (tripleNat p1.val) → p256Represents2 P2 (pairNat p2.val) →
        (P1 ≠ P2 → p256Represents (p256Add P1 P2) (tripleNat r.val)) ∧
        (P1 = P2 ∨ P1 = p256Neg P2 → (tripleNat r.val).2.2 = 0) ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.p256_montjmixadd
  rw [ht]
  cases t <;> step* <;> apply r_post <;> assumption

set_option exponentiation.threshold 384 in
@[step]
theorem bignum_tomont_p384_mux_spec (h : Runs) (z x : Std.Array U64 6#usize) :
    low.x86_64.adx_mux.bignum_tomont_p384 z x ⦃ r =>
      wordsNat r.val = 2 ^ 384 * wordsNat x.val % p384 ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.bignum_tomont_p384
  rw [ht]
  cases t <;> step*

@[step]
theorem bignum_demont_p384_mux_spec (h : Runs) (z x : Std.Array U64 6#usize) :
    low.x86_64.adx_mux.bignum_demont_p384 z x ⦃ r =>
      wordsNat x.val < p384 → wordsNat r.val = p384RInv * wordsNat x.val % p384 ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.bignum_demont_p384
  rw [ht]
  cases t <;> step*

set_option exponentiation.threshold 384 in
@[step]
theorem bignum_montmul_p384_mux_spec (h : Runs) (z x y : Std.Array U64 6#usize) :
    low.x86_64.adx_mux.bignum_montmul_p384 z x y ⦃ r =>
      wordsNat x.val * wordsNat y.val ≤ 2 ^ 384 * p384 →
        wordsNat r.val = p384RInv * wordsNat x.val * wordsNat y.val % p384 ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.bignum_montmul_p384
  rw [ht]
  cases t <;> step*

set_option exponentiation.threshold 384 in
@[step]
theorem bignum_montsqr_p384_mux_spec (h : Runs) (z x : Std.Array U64 6#usize) :
    low.x86_64.adx_mux.bignum_montsqr_p384 z x ⦃ r =>
      wordsNat x.val ^ 2 ≤ 2 ^ 384 * p384 →
        wordsNat r.val = p384RInv * wordsNat x.val ^ 2 % p384 ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.bignum_montsqr_p384
  rw [ht]
  cases t <;> step*

@[step]
theorem p384_montjscalarmul_mux_spec (h : Runs) (res : Std.Array U64 18#usize) (scalar : Std.Array U64 6#usize)
    (point : Std.Array U64 18#usize) :
    low.x86_64.adx_mux.p384_montjscalarmul res scalar point ⦃ r =>
      ∀ P, p384OnCurve P → p384Represents P (tripleNat6 point.val) →
        p384Represents (p384Pow P (wordsNat scalar.val)) (tripleNat6 r.val) ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.p384_montjscalarmul
  rw [ht]
  cases t <;> step*

@[step]
theorem p384_montjdouble_mux_spec (h : Runs) (p3 p1 : Std.Array U64 18#usize) :
    low.x86_64.adx_mux.p384_montjdouble p3 p1 ⦃ r =>
      ∀ P, p384Represents P (tripleNat6 p1.val) → p384Represents (p384Add P P) (tripleNat6 r.val) ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.p384_montjdouble
  rw [ht]
  cases t <;> step*

@[step]
theorem p384_montjadd_mux_spec (h : Runs) (p3 p1 p2 : Std.Array U64 18#usize) :
    low.x86_64.adx_mux.p384_montjadd p3 p1 p2 ⦃ r =>
      ∀ P1 P2, p384Represents P1 (tripleNat6 p1.val) → p384Represents P2 (tripleNat6 p2.val) →
        (P1 = P2 → P2 = none) → p384Represents (p384Add P1 P2) (tripleNat6 r.val) ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.p384_montjadd
  rw [ht]
  cases t <;> step*

@[step]
theorem p384_montjmixadd_mux_spec (h : Runs) (p3 p1 : Std.Array U64 18#usize) (p2 : Std.Array U64 12#usize) :
    low.x86_64.adx_mux.p384_montjmixadd p3 p1 p2 ⦃ r =>
      ∀ P1 P2, p384Represents P1 (tripleNat6 p1.val) → p384Represents2 P2 (pairNat6 p2.val) →
        (P1 ≠ P2 → p384Represents (p384Add P1 P2) (tripleNat6 r.val)) ∧
        (P1 = P2 ∨ P1 = p384Neg P2 → (tripleNat6 r.val).2.2 = 0) ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.p384_montjmixadd
  rw [ht]
  cases t <;> step* <;> apply r_post <;> assumption

/-- `P521_JMIXADD_SUBROUTINE_CORRECT`, from `p521_jmixadd_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem p521_jmixadd_spec (z : Std.Array U64 27#usize) (x : Std.Array U64 27#usize) (y : Std.Array U64 18#usize) :
    low.x86_64.p521_jmixadd.p521_jmixadd z x y ⦃ r =>
      ∀ P Q, p521Represents P x.val → p521Affine Q y.val → P ≠ Q →
        p521Represents (nist.add p521 P Q) r.val ⦄ :=
  WP.spec_mono (p521_jmixadd_spec_generated z x y) fun _ h P Q h1 h2 h3 =>
    (p521Represents_xyz _ _).2 (h P Q ⟨(p521Represents_xyz _ _).1 h1, (p521Affine_xy _ _).1 h2, h3⟩)

/-- `P521_JMIXADD_ALT_SUBROUTINE_CORRECT`, from `p521_jmixadd_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem p521_jmixadd_alt_spec (z : Std.Array U64 27#usize) (x : Std.Array U64 27#usize) (y : Std.Array U64 18#usize) :
    low.x86_64.p521_jmixadd_alt.p521_jmixadd_alt z x y ⦃ r =>
      ∀ P Q, p521Represents P x.val → p521Affine Q y.val → P ≠ Q →
        p521Represents (nist.add p521 P Q) r.val ⦄ :=
  WP.spec_mono (p521_jmixadd_alt_spec_generated z x y) fun _ h P Q h1 h2 h3 =>
    (p521Represents_xyz _ _).2 (h P Q ⟨(p521Represents_xyz _ _).1 h1, (p521Affine_xy _ _).1 h2, h3⟩)

@[step]
theorem p521_jmixadd_mux_spec (h : Runs) (z : Std.Array U64 27#usize) (x : Std.Array U64 27#usize) (y : Std.Array U64 18#usize) :
    low.x86_64.adx_mux.p521_jmixadd z x y ⦃ r =>
      ∀ P Q, p521Represents P x.val → p521Affine Q y.val → P ≠ Q →
        p521Represents (nist.add p521 P Q) r.val ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.p521_jmixadd
  rw [ht]
  cases t <;> step*

end rind.x86_64
