module
public import Rind.X86_64.Nist.Funs
public import Rind.X86_64.S2nBignum
public import Rind.X86_64.Generated.S2nNist
public import Rind.X86_64.Generated.Affine
public import Rind.X86_64.Generated.Affinex
public import Rind.Nist
import Rind.X86_64.MixAddBridge
import Rind.X86_64.MixAddSameX
public import Rind.P256Group
public import Rind.P384Group
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.nist

/-!
# s2n-bignum's NIST curve (P-256, P-384, P-521) contracts on x86_64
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
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/x86/proofs/p521_jscalarmul.ml#L7657 -/
@[step]
theorem p521_jscalarmul_spec (res : Std.Array U64 27#usize) (scalar : Std.Array U64 9#usize)
    (point : Std.Array U64 27#usize) :
    low.x86_64.p521_jscalarmul.p521_jscalarmul res scalar point ⦃ r =>
      ∀ P, p521OnCurve P → p521Represents P point.val →
        p521Represents (p521Pow P (wordsNat scalar.val)) r.val ⦄ :=
  WP.spec_mono (p521_jscalarmul_spec_generated res scalar point) fun _ h P h1 h2 =>
    (p521Represents_xyz _ _).2 (h P ⟨h1, (p521Represents_xyz _ _).1 h2⟩)

/-- `P521_JSCALARMUL_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/x86/proofs/p521_jscalarmul_alt.ml#L7574 -/
@[step]
theorem p521_jscalarmul_alt_spec (res : Std.Array U64 27#usize) (scalar : Std.Array U64 9#usize)
    (point : Std.Array U64 27#usize) :
    low.x86_64.p521_jscalarmul_alt.p521_jscalarmul_alt res scalar point ⦃ r =>
      ∀ P, p521OnCurve P → p521Represents P point.val →
        p521Represents (p521Pow P (wordsNat scalar.val)) r.val ⦄ :=
  WP.spec_mono (p521_jscalarmul_alt_spec_generated res scalar point) fun _ h P h1 h2 =>
    (p521Represents_xyz _ _).2 (h P ⟨h1, (p521Represents_xyz _ _).1 h2⟩)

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

/-- For equal or opposite points, the sum's z is zero. Changing affine y
makes the unequal-point theorem applicable and leaves the output z unchanged. -/
theorem p256_montjmixadd_same_x_spec (p3 p1 : Std.Array U64 12#usize) (p2 : Std.Array U64 8#usize) :
    low.x86_64.p256_montjmixadd.p256_montjmixadd p3 p1 p2 ⦃ r =>
      ∀ P1 P2, p256Represents P1 (tripleNat p1.val) → p256Represents2 P2 (pairNat p2.val) →
        (P1 = P2 ∨ P1 = p256Neg P2 → (tripleNat r.val).2.2 = 0) ⦄ := by
  refine WP.spec_mono (mixAdd.p256_z p3 p1 p2) fun r seen P Q hp hq he => ?_
  refine mixAdd.Seen.zero (a := p2) (n := 4) seen mixAdd.checked256 rfl (by decide)
    (by unfold p256RInv; decide) p256RInv_spec.1 hq.2.2 he ?_
  intro q R hx hy hR ne sum
  obtain ⟨u, hu, hz⟩ := WP.spec_exists (WP.spec_and (p256_montjmixadd_spec_generated p3 p1 q)
    (mixAdd.p256_z p3 p1 q))
  have hr := hu P R ⟨hp, ⟨by rw [hx]; exact hq.1, hy, hR⟩, ne⟩
  have h := hr.2.2.2
  rw [show p256Add P R = none from sum] at h
  exact ⟨(u.val.drop 8).take 4, hz, nist.infinity_z p256RInv_spec.2 hr.2.2.1 h⟩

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

/-- For equal or opposite points, the sum's z is zero. Changing affine y
makes the unequal-point theorem applicable and leaves the output z unchanged. -/
theorem p256_montjmixadd_alt_same_x_spec (p3 p1 : Std.Array U64 12#usize) (p2 : Std.Array U64 8#usize) :
    low.x86_64.p256_montjmixadd_alt.p256_montjmixadd_alt p3 p1 p2 ⦃ r =>
      ∀ P1 P2, p256Represents P1 (tripleNat p1.val) → p256Represents2 P2 (pairNat p2.val) →
        (P1 = P2 ∨ P1 = p256Neg P2 → (tripleNat r.val).2.2 = 0) ⦄ := by
  refine WP.spec_mono (mixAdd.p256_alt_z p3 p1 p2) fun r seen P Q hp hq he => ?_
  refine mixAdd.Seen.zero (a := p2) (n := 4) seen mixAdd.checked256Alt rfl (by decide)
    (by unfold p256RInv; decide) p256RInv_spec.1 hq.2.2 he ?_
  intro q R hx hy hR ne sum
  obtain ⟨u, hu, hz⟩ := WP.spec_exists (WP.spec_and (p256_montjmixadd_alt_spec_generated p3 p1 q)
    (mixAdd.p256_alt_z p3 p1 q))
  have hr := hu P R ⟨hp, ⟨by rw [hx]; exact hq.1, hy, hR⟩, ne⟩
  have h := hr.2.2.2
  rw [show p256Add P R = none from sum] at h
  exact ⟨(u.val.drop 8).take 4, hz, nist.infinity_z p256RInv_spec.2 hr.2.2.1 h⟩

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

/-! ### P-256's generator multiplication

`Rind.X86_64.AffineProof` proves both aws-lc routines, including their local
field helpers. The generated bindings supply their in-place System V ABI and
the `POLY` table. -/

/-- Both dispatch paths preserve either input for the other's infinity and
add unequal finite points, including inverses, for coordinates below p. -/
@[step]
theorem p256_point_add_affine_spec (h : Runs) (p1 : Std.Array U64 12#usize) (p2 : Std.Array U64 8#usize) :
    low.x86_64.ecp_nistz256.p256_point_add_affine p1 p2 ⦃ r =>
      (tripleNat p1.val).1 < p256 → (tripleNat p1.val).2.1 < p256 → (tripleNat p1.val).2.2 < p256 →
      (pairNat p2.val).1 < p256 → (pairNat p2.val).2 < p256 →
        (pairNat p2.val = (0, 0) → tripleNat r.val = tripleNat p1.val) ∧
        (pairNat p2.val ≠ (0, 0) → (tripleNat p1.val).2.2 = 0 →
          tripleNat r.val = ((pairNat p2.val).1, (pairNat p2.val).2, 2 ^ 256 % p256)) ∧
        (pairNat p2.val ≠ (0, 0) → (tripleNat p1.val).2.2 ≠ 0 →
          ∀ P1 P2, p256Represents P1 (tripleNat p1.val) → p256Represents2 P2 (pairNat p2.val) →
            P1 ≠ P2 → p256Represents (p256Add P1 P2) (tripleNat r.val)) ⦄ := by
  obtain ⟨o, ho⟩ := h.2.2.1
  unfold low.x86_64.ecp_nistz256.p256_point_add_affine
  simp only [ho, bind_ok]
  cases o with
  | none => exact affine_spec_generated p1 p2
  | some token => exact affinex_spec_generated p1 p2 token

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

/-- For equal or opposite points, the sum's z is zero. Changing affine y
makes the unequal-point theorem applicable and leaves the output z unchanged. -/
theorem p384_montjmixadd_same_x_spec (p3 p1 : Std.Array U64 18#usize) (p2 : Std.Array U64 12#usize) :
    low.x86_64.p384_montjmixadd.p384_montjmixadd p3 p1 p2 ⦃ r =>
      ∀ P1 P2, p384Represents P1 (tripleNat6 p1.val) → p384Represents2 P2 (pairNat6 p2.val) →
        (P1 = P2 ∨ P1 = p384Neg P2 → (tripleNat6 r.val).2.2 = 0) ⦄ := by
  refine WP.spec_mono (mixAdd.p384_z p3 p1 p2) fun r seen P Q hp hq he => ?_
  refine mixAdd.Seen.zero (a := p2) (n := 6) seen mixAdd.checked384 rfl (by decide)
    (by unfold p384RInv; decide) p384RInv_spec.1 hq.2.2 he ?_
  intro q R hx hy hR ne sum
  obtain ⟨u, hu, hz⟩ := WP.spec_exists (WP.spec_and (p384_montjmixadd_spec_generated p3 p1 q)
    (mixAdd.p384_z p3 p1 q))
  have hr := hu P R ⟨hp, ⟨by rw [hx]; exact hq.1, hy, hR⟩, ne⟩
  have h := hr.2.2.2
  rw [show p384Add P R = none from sum] at h
  exact ⟨(u.val.drop 12).take 6, hz, nist.infinity_z p384RInv_spec.2 hr.2.2.1 h⟩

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

/-- For equal or opposite points, the sum's z is zero. Changing affine y
makes the unequal-point theorem applicable and leaves the output z unchanged. -/
theorem p384_montjmixadd_alt_same_x_spec (p3 p1 : Std.Array U64 18#usize) (p2 : Std.Array U64 12#usize) :
    low.x86_64.p384_montjmixadd_alt.p384_montjmixadd_alt p3 p1 p2 ⦃ r =>
      ∀ P1 P2, p384Represents P1 (tripleNat6 p1.val) → p384Represents2 P2 (pairNat6 p2.val) →
        (P1 = P2 ∨ P1 = p384Neg P2 → (tripleNat6 r.val).2.2 = 0) ⦄ := by
  refine WP.spec_mono (mixAdd.p384_alt_z p3 p1 p2) fun r seen P Q hp hq he => ?_
  refine mixAdd.Seen.zero (a := p2) (n := 6) seen mixAdd.checked384Alt rfl (by decide)
    (by unfold p384RInv; decide) p384RInv_spec.1 hq.2.2 he ?_
  intro q R hx hy hR ne sum
  obtain ⟨u, hu, hz⟩ := WP.spec_exists (WP.spec_and (p384_montjmixadd_alt_spec_generated p3 p1 q)
    (mixAdd.p384_alt_z p3 p1 q))
  have hr := hu P R ⟨hp, ⟨by rw [hx]; exact hq.1, hy, hR⟩, ne⟩
  have h := hr.2.2.2
  rw [show p384Add P R = none from sum] at h
  exact ⟨(u.val.drop 12).take 6, hz, nist.infinity_z p384RInv_spec.2 hr.2.2.1 h⟩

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
