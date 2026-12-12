module
public import Rind.Aarch64.Funs
import Rind.Aarch64.Generated.S2nBignum
public import Rind.Spec
public import Rind.Ed25519
import Rind.Ed25519Coords
public import Rind.Keccak
public import Rind.Nist
import Rind.P256Group
import Rind.P384Group
import Rind.P521Group
public import Rind.S2nGcm
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# s2n-bignum's contracts on aarch64

These contracts describe opaque Rust wrappers around s2n-bignum's routines
at the revision rind transliterates (ff331f43). The arithmetic theorems
below that use `Generated.S2nBignum` derive their contracts from axioms
generated from the corresponding HOL Light statements. rind's aarch64 X25519 runs
the `_byte_alt` sources under the plain names, whose 32 little-endian bytes
are the `[u64; 4]`'s memory, as the theorems' `bytes` and the word routines'
`bignum_from_memory` read the same number. Its Ed25519 runs the `_alt`
sources under the plain names for the base-point multiplication, the point
routines, decoding, `bignum_madd_n25519`, and `bignum_mul_p25519`, and so
does its P-384 for field multiplication and squaring and the point routines.
The theorem's
preconditions hold for every call from safe Rust: the `&mut` result cannot overlap an input or
the routine's code or table, the routine's stack lies below the caller's
frame, and the ABI keeps the stack pointer 16-byte aligned. Its total correctness
(`ensures`) gives the `ok`.

The hand-written axioms trust their restatement and the correspondence of
the inline assembly, constant table, and argument bindings to the routine
the proof checks. `bignum_eq`'s theorem is rind's own, of the bytes rind's
build emits, with the wrapper's argument bindings trusted.
-/

namespace rind.aarch64

/-- `CURVE25519_X25519_BYTE_ALT_CORRECT`, between the wrapper's stack saves and restores. -/
theorem curve25519_x25519_spec (res scalar point : Std.Array U64 4#usize) :
    low.aarch64.curve25519_x25519.curve25519_x25519 res scalar point ⦃ r =>
      wordsNat r.val = rfcx25519 (wordsNat scalar.val) (wordsNat point.val) ⦄ :=
  curve25519_x25519_spec_generated res scalar point

/-- `CURVE25519_X25519BASE_BYTE_ALT_SUBROUTINE_CORRECT`, whose `tables`
precondition holds because rind's copy of the constant table is s2n-bignum's,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/curve25519_x25519base_byte_alt.ml#L3876 -/
theorem curve25519_x25519base_spec (res scalar : Std.Array U64 4#usize) :
    low.aarch64.curve25519_x25519base.curve25519_x25519base res scalar ⦃ r =>
      wordsNat r.val = rfcx25519 (wordsNat scalar.val) 9 ⦄ :=
  curve25519_x25519base_spec_generated res scalar

/-- `BIGNUM_EQ_CORRECT`, rind's own proof of the wrapper's `asm!` block, as
rind's build emits it, which ends where the block does, and whose 1 or 0 the
wrapper returns as `true` or `false`, in `proofs/hol-light/aarch64/bignum_eq.ml`
at rind's commit. -/
@[step]
theorem bignum_eq_spec (x y : Slice U64) :
    low.aarch64.bignum_eq.bignum_eq x y ⦃ b => b = decide (wordsNat x.val = wordsNat y.val) ⦄ :=
  WP.spec_mono (bignum_eq_spec_generated x y) fun _ h => by
    by_cases equal : wordsNat x.val = wordsNat y.val <;> simpa [equal] using h

/-! ### Ed25519 -/

/-- `EDWARDS25519_DECODE_ALT_SUBROUTINE_CORRECT`, whose 0 for a valid
encoding the wrapper returns as `true`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/edwards25519_decode_alt.ml#L1703 -/
@[step]
theorem edwards25519_decode_spec (z : Std.Array U64 8#usize) (c : Std.Array U8 32#usize) :
    low.aarch64.edwards25519_decode.edwards25519_decode z c ⦃ r =>
      (r.1 = true ↔ edValidEncode (leNat c.val)) ∧
        (edValidEncode (leNat c.val) → pairNat r.2.val = edModEncodePair (edDecode (leNat c.val))) ⦄ :=
  WP.spec_mono (edwards25519_decode_spec_generated z c) fun _ ⟨h1, h2⟩ =>
    ⟨by rw [h1]; by_cases hv : edValidEncode (leNat c.val) <;> simp [hv], h2⟩

/-- `EDWARDS25519_SCALARMULBASE_ALT_SUBROUTINE_CORRECT`, whose `tables`
preconditions hold because rind links s2n-bignum's constant table, which the
routine addresses PC-relative,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/edwards25519_scalarmulbase_alt.ml#L3878 -/
@[step]
theorem edwards25519_scalarmulbase_spec (res : Std.Array U64 8#usize)
    (scalar : Std.Array U64 4#usize) :
    low.aarch64.edwards25519_scalarmulbase.edwards25519_scalarmulbase res scalar ⦃ r =>
      pairNat r.val = edModEncodePair (edPow edB (wordsNat scalar.val)) ⦄ :=
  edwards25519_scalarmulbase_spec_generated res scalar

/-- `BIGNUM_MADD_N25519_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_madd_n25519_alt.ml#L829 -/
@[step]
theorem bignum_madd_n25519_spec (z x y c : Std.Array U64 4#usize) :
    low.aarch64.bignum_madd_n25519.bignum_madd_n25519 z x y c ⦃ r =>
      wordsNat r.val = (wordsNat x.val * wordsNat y.val + wordsNat c.val) % n25519 ⦄ :=
  bignum_madd_n25519_spec_generated z x y c

/-- `BIGNUM_MOD_N25519_SUBROUTINE_CORRECT`, for the slice's length as `k`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_mod_n25519.ml#L434 -/
@[step]
theorem bignum_mod_n25519_spec (z : Std.Array U64 4#usize) (x : Slice U64) :
    low.aarch64.bignum_mod_n25519.bignum_mod_n25519 z x ⦃ r =>
      wordsNat r.val = wordsNat x.val % n25519 ⦄ :=
  bignum_mod_n25519_spec_generated z x

/-- `BIGNUM_ADD_P25519_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_add_p25519.ml#L118 -/
@[step]
theorem bignum_add_p25519_spec (z x y : Std.Array U64 4#usize) :
    low.aarch64.bignum_add_p25519.bignum_add_p25519 z x y ⦃ r =>
      wordsNat x.val < p25519 → wordsNat y.val < p25519 →
      wordsNat r.val = (wordsNat x.val + wordsNat y.val) % p25519 ⦄ :=
  WP.spec_mono (bignum_add_p25519_spec_generated z x y) fun _ h hx hy => h ⟨hx, hy⟩

/-- `BIGNUM_SUB_P25519_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_sub_p25519.ml#L109 -/
@[step]
theorem bignum_sub_p25519_spec (z x y : Std.Array U64 4#usize) :
    low.aarch64.bignum_sub_p25519.bignum_sub_p25519 z x y ⦃ r =>
      wordsNat x.val < p25519 → wordsNat y.val < p25519 →
      (wordsNat r.val : Int) = ((wordsNat x.val : Int) - wordsNat y.val) % p25519 ⦄ :=
  WP.spec_mono (bignum_sub_p25519_spec_generated z x y) fun _ h hx hy => h ⟨hx, hy⟩

/-- `BIGNUM_SQR_P25519_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_sqr_p25519_alt.ml#L257 -/
@[step]
theorem bignum_sqr_p25519_spec (z x : Std.Array U64 4#usize) :
    low.aarch64.bignum_sqr_p25519.bignum_sqr_p25519 z x ⦃ r =>
      wordsNat r.val = wordsNat x.val ^ 2 % p25519 ⦄ :=
  bignum_sqr_p25519_spec_generated z x

/-- `BIGNUM_ADD_P521_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_add_p521.ml#L157 -/
@[step]
theorem bignum_add_p521_spec (z x y : Std.Array U64 9#usize) :
    low.aarch64.bignum_add_p521.bignum_add_p521 z x y ⦃ r =>
      wordsNat x.val < p521 → wordsNat y.val < p521 →
      wordsNat r.val = (wordsNat x.val + wordsNat y.val) % p521 ⦄ :=
  WP.spec_mono (bignum_add_p521_spec_generated z x y) fun _ h hx hy => h ⟨hx, hy⟩

/-- `BIGNUM_NEG_P521_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_neg_p521.ml#L114 -/
@[step]
theorem bignum_neg_p521_spec (z x : Std.Array U64 9#usize) :
    low.aarch64.bignum_neg_p521.bignum_neg_p521 z x ⦃ r =>
      wordsNat x.val ≤ p521 → wordsNat r.val = (p521 - wordsNat x.val) % p521 ⦄ :=
  bignum_neg_p521_spec_generated z x

/-- `BIGNUM_INV_P521_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_inv_p521.ml#L3530 -/
@[step]
theorem bignum_inv_p521_spec (z x : Std.Array U64 9#usize) :
    low.aarch64.bignum_inv_p521.bignum_inv_p521 z x ⦃ r =>
      wordsNat x.val < p521 → wordsNat r.val = nist.inv p521 (wordsNat x.val) ⦄ :=
  WP.spec_mono (bignum_inv_p521_spec_generated z x) fun _ h hx =>
    h.trans (primeInverseMod_eq_inv p521_prime hx)

/-- `BIGNUM_MUL_P521_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_mul_p521_alt.ml#L659 -/
@[step]
theorem bignum_mul_p521_spec (z x y : Std.Array U64 9#usize) :
    low.aarch64.bignum_mul_p521.bignum_mul_p521 z x y ⦃ r =>
      wordsNat x.val < p521 → wordsNat y.val < p521 →
      wordsNat r.val = wordsNat x.val * wordsNat y.val % p521 ⦄ :=
  WP.spec_mono (bignum_mul_p521_spec_generated z x y) fun _ h hx hy => h ⟨hx, hy⟩

/-- `BIGNUM_SQR_P521_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_sqr_p521_alt.ml#L485 -/
@[step]
theorem bignum_sqr_p521_spec (z x : Std.Array U64 9#usize) :
    low.aarch64.bignum_sqr_p521.bignum_sqr_p521 z x ⦃ r =>
      wordsNat x.val < p521 → wordsNat r.val = wordsNat x.val ^ 2 % p521 ⦄ :=
  bignum_sqr_p521_spec_generated z x

/-- `BIGNUM_MOD_N521_9_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_mod_n521_9.ml#L250 -/
@[step]
theorem bignum_mod_n521_spec (z x : Std.Array U64 9#usize) :
    low.aarch64.bignum_mod_n521.bignum_mod_n521 z x ⦃ r =>
      wordsNat r.val = wordsNat x.val % n521 ⦄ :=
  bignum_mod_n521_spec_generated z x

/-- `P521_JADD_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/p521_jadd_alt.ml#L6643 -/
@[step]
theorem p521_jadd_spec (z x y : Std.Array U64 27#usize) :
    low.aarch64.p521_jadd.p521_jadd z x y ⦃ r =>
      ∀ P Q, p521Represents P x.val → p521Represents Q y.val →
      (P = Q → Q = none) → p521Represents (nist.add p521 P Q) r.val ⦄ :=
  WP.spec_mono (p521_jadd_spec_generated z x y) fun _ h P Q hp hq he =>
    h P Q ⟨hp, hq, he⟩

/-- `P521_JDOUBLE_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/p521_jdouble_alt.ml#L4616 -/
@[step]
theorem p521_jdouble_spec (z x : Std.Array U64 27#usize) :
    low.aarch64.p521_jdouble.p521_jdouble z x ⦃ r =>
      ∀ P, p521Represents P x.val → p521Represents (nist.add p521 P P) r.val ⦄ :=
  p521_jdouble_spec_generated z x

/-- `P521_JSCALARMUL_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/p521_jscalarmul_alt.ml#L5704 -/
@[step]
axiom p521_jscalarmul_spec (res : Std.Array U64 27#usize) (scalar : Std.Array U64 9#usize)
    (point : Std.Array U64 27#usize) :
    low.aarch64.p521_jscalarmul.p521_jscalarmul res scalar point ⦃ r =>
      ∀ P, p521OnCurve P → p521Represents P point.val →
        p521Represents (p521Pow P (wordsNat scalar.val)) r.val ⦄

/-- `BIGNUM_NEG_P25519_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_neg_p25519.ml#L90 -/
@[step]
theorem bignum_neg_p25519_spec (z x : Std.Array U64 4#usize) :
    low.aarch64.bignum_neg_p25519.bignum_neg_p25519 z x ⦃ r =>
      wordsNat x.val ≤ p25519 → wordsNat r.val = (p25519 - wordsNat x.val) % p25519 ⦄ :=
  bignum_neg_p25519_spec_generated z x

/-- `BIGNUM_LT_SUBROUTINE_CORRECT`, for the slices' lengths as `m` and `n`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_lt.ml#L346 -/
@[step]
theorem bignum_cmp_lt_spec (x y : Slice U64) :
    low.aarch64.bignum_cmp_lt.bignum_cmp_lt x y ⦃ r =>
      r.val = if wordsNat x.val < wordsNat y.val then 1 else 0 ⦄ :=
  bignum_cmp_lt_spec_generated x y

/-- `BIGNUM_MUL_P25519_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_mul_p25519_alt.ml#L281 -/
@[step]
theorem bignum_mul_p25519_spec (z x y : Std.Array U64 4#usize) :
    low.aarch64.bignum_mul_p25519.bignum_mul_p25519 z x y ⦃ r =>
      wordsNat r.val = wordsNat x.val * wordsNat y.val % p25519 ⦄ :=
  bignum_mul_p25519_spec_generated z x y

/-- `EDWARDS25519_EPADD_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/edwards25519_epadd_alt.ml#L1872 -/
@[step]
theorem edwards25519_epadd_spec (p3 p1 p2 : Std.Array U64 16#usize) :
    low.aarch64.edwards25519_epadd.edwards25519_epadd p3 p1 p2 ⦃ r =>
      ∀ P1 P2, edOnCurve P1 → edOnCurve P2 → ExProjective P1 p1.val → ExProjective P2 p2.val →
        ExProjective (edMul P1 P2) r.val ⦄ :=
  WP.spec_mono (edwards25519_epadd_spec_generated p3 p1 p2) fun _ h P1 P2 h1 h2 e1 e2 => by
    have e := h P1 P2 ⟨h1, h2, (exProjective_xyzw (edReduced_of_onCurve h1)).1 e1,
      (exProjective_xyzw (edReduced_of_onCurve h2)).1 e2⟩
    exact (exProjective_xyzw (edReduced_of_xyz e.1)).2 e

/-- `EDWARDS25519_EPDOUBLE_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/edwards25519_epdouble_alt.ml#L1561 -/
@[step]
theorem edwards25519_epdouble_spec (p3 : Std.Array U64 16#usize) (p1 : Std.Array U64 12#usize) :
    low.aarch64.edwards25519_epdouble.edwards25519_epdouble p3 p1 ⦃ r =>
      ∀ P1, edOnCurve P1 → Projective P1 p1.val → ExProjective (edMul P1 P1) r.val ⦄ :=
  WP.spec_mono (edwards25519_epdouble_spec_generated p3 p1) fun _ h P1 h1 e1 => by
    have e := h P1 ⟨h1, (projective_xyz (edReduced_of_onCurve h1)).1 e1⟩
    exact (exProjective_xyzw (edReduced_of_xyz e.1)).2 e

/-- `EDWARDS25519_PDOUBLE_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/edwards25519_pdouble_alt.ml#L1458 -/
@[step]
theorem edwards25519_pdouble_spec (p3 p1 : Std.Array U64 12#usize) :
    low.aarch64.edwards25519_pdouble.edwards25519_pdouble p3 p1 ⦃ r =>
      ∀ P1, edOnCurve P1 → Projective P1 p1.val → Projective (edMul P1 P1) r.val ⦄ :=
  WP.spec_mono (edwards25519_pdouble_spec_generated p3 p1) fun _ h P1 h1 e1 => by
    have e := h P1 ⟨h1, (projective_xyz (edReduced_of_onCurve h1)).1 e1⟩
    exact (projective_xyz (edReduced_of_xyz e)).2 e

/-! ### P-256

rind's aarch64 P-256 runs the `_alt` scalar multiplications and Montgomery
multiplication and squaring under the plain names, and the plain sources of
the other routines, which have no `_alt`. -/

/-- `p256_tabulates P 6 tab len tabulation`, for the table rind passes: entry
`j` of row `i`, counting entries from 1, represents `P` times 2⁶ⁱ·j. Its length
condition, (256 / 6 + 1) · 2⁵ · 64 ≤ len, is the type's 43 rows of 256 words,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/p256_scalarmulbase_alt.ml#L3063 -/
def p256Tabulates (P : P256Point) (table : Std.Array (Std.Array U64 256#usize) 43#usize) : Prop :=
  ∀ i < 43, ∀ j, 1 ≤ j → j ≤ 32 →
    p256Represents2 (p256Pow P (2 ^ (6 * i) * j)) (pairNat ((table.val[i]!).val.drop (8 * (j - 1))))

/-- `BIGNUM_TOMONT_P256_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_tomont_p256.ml#L415 -/
@[step]
theorem bignum_tomont_p256_spec (z x : Std.Array U64 4#usize) :
    low.aarch64.bignum_tomont_p256.bignum_tomont_p256 z x ⦃ r =>
      wordsNat r.val = 2 ^ 256 * wordsNat x.val % p256 ⦄ :=
  bignum_tomont_p256_spec_generated z x

/-- `BIGNUM_DEMONT_P256_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_demont_p256.ml#L117 -/
@[step]
theorem bignum_demont_p256_spec (z x : Std.Array U64 4#usize) :
    low.aarch64.bignum_demont_p256.bignum_demont_p256 z x ⦃ r =>
      wordsNat x.val < p256 → wordsNat r.val = p256RInv * wordsNat x.val % p256 ⦄ :=
  bignum_demont_p256_spec_generated z x

/-- `BIGNUM_ADD_P256_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_add_p256.ml#L107 -/
@[step]
theorem bignum_add_p256_spec (z x y : Std.Array U64 4#usize) :
    low.aarch64.bignum_add_p256.bignum_add_p256 z x y ⦃ r =>
      wordsNat x.val < p256 → wordsNat y.val < p256 →
        wordsNat r.val = (wordsNat x.val + wordsNat y.val) % p256 ⦄ :=
  WP.spec_mono (bignum_add_p256_spec_generated z x y) fun _ h hx hy => h ⟨hx, hy⟩

/-- `BIGNUM_MONTMUL_P256_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_montmul_p256_alt.ml#L239 -/
@[step]
theorem bignum_montmul_p256_spec (z x y : Std.Array U64 4#usize) :
    low.aarch64.bignum_montmul_p256.bignum_montmul_p256 z x y ⦃ r =>
      wordsNat x.val * wordsNat y.val ≤ 2 ^ 256 * p256 →
        wordsNat r.val = p256RInv * wordsNat x.val * wordsNat y.val % p256 ⦄ := by
  simpa only [Nat.mul_assoc] using bignum_montmul_p256_spec_generated z x y

/-- `BIGNUM_MONTSQR_P256_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_montsqr_p256_alt.ml#L213 -/
@[step]
theorem bignum_montsqr_p256_spec (z x : Std.Array U64 4#usize) :
    low.aarch64.bignum_montsqr_p256.bignum_montsqr_p256 z x ⦃ r =>
      wordsNat x.val ^ 2 ≤ 2 ^ 256 * p256 →
        wordsNat r.val = p256RInv * wordsNat x.val ^ 2 % p256 ⦄ :=
  bignum_montsqr_p256_spec_generated z x

/-- `BIGNUM_MOD_N256_4_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_mod_n256_4.ml#L110 -/
@[step]
theorem bignum_mod_n256_spec (z x : Std.Array U64 4#usize) :
    low.aarch64.bignum_mod_n256.bignum_mod_n256 z x ⦃ r =>
      wordsNat r.val = wordsNat x.val % n256 ⦄ :=
  bignum_mod_n256_spec_generated z x

/-- `BIGNUM_INV_P256_SUBROUTINE_CORRECT`, with `inverse_mod p_256 n` stated
as what it is: the number below p that n times is 1 mod p,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_inv_p256.ml#L3120 -/
@[step]
theorem bignum_inv_p256_spec (z x : Std.Array U64 4#usize) :
    low.aarch64.bignum_inv_p256.bignum_inv_p256 z x ⦃ r =>
      wordsNat r.val < p256 ∧
        (wordsNat x.val % p256 = 0 → wordsNat r.val = 0) ∧
        (wordsNat x.val % p256 ≠ 0 → wordsNat x.val * wordsNat r.val % p256 = 1) ⦄ :=
  WP.spec_mono (bignum_inv_p256_spec_generated z x) fun _ h => by
    rw [h]
    exact primeInverseMod_spec p256_prime

/-- `BIGNUM_NEG_P256_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_neg_p256.ml#L92 -/
@[step]
theorem bignum_neg_p256_spec (z x : Std.Array U64 4#usize) :
    low.aarch64.bignum_neg_p256.bignum_neg_p256 z x ⦃ r =>
      wordsNat x.val ≤ p256 → wordsNat r.val = (p256 - wordsNat x.val) % p256 ⦄ :=
  bignum_neg_p256_spec_generated z x

/-- `P256_MONTJADD_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/p256_montjadd_alt.ml#L2677 -/
@[step]
theorem p256_montjadd_spec (p3 p1 p2 : Std.Array U64 12#usize) :
    low.aarch64.p256_montjadd.p256_montjadd p3 p1 p2 ⦃ r =>
      ∀ P1 P2, p256Represents P1 (tripleNat p1.val) → p256Represents P2 (tripleNat p2.val) →
        (P1 = P2 → P2 = none) → p256Represents (p256Add P1 P2) (tripleNat r.val) ⦄ :=
  WP.spec_mono (p256_montjadd_spec_generated p3 p1 p2) fun _ h P Q hp hq he =>
    h P Q ⟨hp, hq, he⟩

/-- `P256_MONTJDOUBLE_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/p256_montjdouble_alt.ml#L2349 -/
@[step]
theorem p256_montjdouble_spec (p3 p1 : Std.Array U64 12#usize) :
    low.aarch64.p256_montjdouble.p256_montjdouble p3 p1 ⦃ r =>
      ∀ P, p256Represents P (tripleNat p1.val) → p256Represents (p256Add P P) (tripleNat r.val) ⦄ :=
  p256_montjdouble_spec_generated p3 p1

/-- `P256_MONTJMIXADD_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/p256_montjmixadd_alt.ml#L2108,
for unequal points, and rind's `P256_MONTJMIXADD_ALT_SAME_X_SUBROUTINE_CORRECT`,
in `proofs/hol-light/aarch64/p256_montjmixadd.ml`, for equal or opposite ones,
whose sum's z is zero. -/
@[step]
theorem p256_montjmixadd_spec (p3 p1 : Std.Array U64 12#usize) (p2 : Std.Array U64 8#usize) :
    low.aarch64.p256_montjmixadd.p256_montjmixadd p3 p1 p2 ⦃ r =>
      ∀ P1 P2, p256Represents P1 (tripleNat p1.val) → p256Represents2 P2 (pairNat p2.val) →
        (P1 ≠ P2 → p256Represents (p256Add P1 P2) (tripleNat r.val)) ∧
        (P1 = P2 ∨ P1 = p256Neg P2 → (tripleNat r.val).2.2 = 0) ⦄ :=
  WP.spec_mono
    (WP.spec_and (p256_montjmixadd_unequal_spec_generated p3 p1 p2)
      (p256_montjmixadd_same_x_spec_generated p3 p1 p2)) fun _ h P Q hp hq =>
    ⟨fun hne => h.1 P Q ⟨hp, hq, hne⟩, fun he => h.2 P Q ⟨hp, hq, he⟩⟩

/-! ### P-384 -/

/-- `BIGNUM_TOMONT_P384_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_tomont_p384.ml#L501 -/
@[step]
theorem bignum_tomont_p384_spec (z x : Std.Array U64 6#usize) :
    low.aarch64.bignum_tomont_p384.bignum_tomont_p384 z x ⦃ r =>
      wordsNat r.val = 2 ^ 384 * wordsNat x.val % p384 ⦄ :=
  bignum_tomont_p384_spec_generated z x

/-- `BIGNUM_DEMONT_P384_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_demont_p384.ml#L424 -/
@[step]
theorem bignum_demont_p384_spec (z x : Std.Array U64 6#usize) :
    low.aarch64.bignum_demont_p384.bignum_demont_p384 z x ⦃ r =>
      wordsNat x.val < p384 → wordsNat r.val = p384RInv * wordsNat x.val % p384 ⦄ :=
  bignum_demont_p384_spec_generated z x

/-- `BIGNUM_ADD_P384_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_add_p384.ml#L171 -/
@[step]
theorem bignum_add_p384_spec (z x y : Std.Array U64 6#usize) :
    low.aarch64.bignum_add_p384.bignum_add_p384 z x y ⦃ r =>
      wordsNat x.val < p384 → wordsNat y.val < p384 →
        wordsNat r.val = (wordsNat x.val + wordsNat y.val) % p384 ⦄ :=
  WP.spec_mono (bignum_add_p384_spec_generated z x y) fun _ h hx hy => h ⟨hx, hy⟩

/-- `BIGNUM_MONTMUL_P384_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_montmul_p384_alt.ml#L447 -/
@[step]
theorem bignum_montmul_p384_spec (z x y : Std.Array U64 6#usize) :
    low.aarch64.bignum_montmul_p384.bignum_montmul_p384 z x y ⦃ r =>
      wordsNat x.val * wordsNat y.val ≤ 2 ^ 384 * p384 →
        wordsNat r.val = p384RInv * wordsNat x.val * wordsNat y.val % p384 ⦄ := by
  simpa only [Nat.mul_assoc] using bignum_montmul_p384_spec_generated z x y

/-- `BIGNUM_MONTSQR_P384_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_montsqr_p384_alt.ml#L386 -/
@[step]
theorem bignum_montsqr_p384_spec (z x : Std.Array U64 6#usize) :
    low.aarch64.bignum_montsqr_p384.bignum_montsqr_p384 z x ⦃ r =>
      wordsNat x.val ^ 2 ≤ 2 ^ 384 * p384 →
        wordsNat r.val = p384RInv * wordsNat x.val ^ 2 % p384 ⦄ :=
  bignum_montsqr_p384_spec_generated z x

/-- `BIGNUM_INV_P384_SUBROUTINE_CORRECT`, with `inverse_mod p_384 n` stated
as what it is: the number below p that n times is 1 mod p,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_inv_p384.ml#L3433 -/
@[step]
theorem bignum_inv_p384_spec (z x : Std.Array U64 6#usize) :
    low.aarch64.bignum_inv_p384.bignum_inv_p384 z x ⦃ r =>
      wordsNat r.val < p384 ∧
        (wordsNat x.val % p384 = 0 → wordsNat r.val = 0) ∧
        (wordsNat x.val % p384 ≠ 0 → wordsNat x.val * wordsNat r.val % p384 = 1) ⦄ :=
  WP.spec_mono (bignum_inv_p384_spec_generated z x) fun _ h => by
    rw [h]
    exact primeInverseMod_spec p384_prime

/-- `P384_MONTJSCALARMUL_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/p384_montjscalarmul_alt.ml#L8917 -/
@[step]
theorem p384_montjscalarmul_spec (res : Std.Array U64 18#usize) (scalar : Std.Array U64 6#usize)
    (point : Std.Array U64 18#usize) :
    low.aarch64.p384_montjscalarmul.p384_montjscalarmul res scalar point ⦃ r =>
      ∀ P, p384OnCurve P → p384Represents P (tripleNat6 point.val) →
        p384Represents (p384Pow P (wordsNat scalar.val)) (tripleNat6 r.val) ⦄ :=
  WP.spec_mono (p384_montjscalarmul_spec_generated res scalar point) fun _ h P hP hr => h P ⟨hP, hr⟩

/-- `P384_MONTJADD_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/p384_montjadd_alt.ml#L5225 -/
@[step]
theorem p384_montjadd_spec (p3 p1 p2 : Std.Array U64 18#usize) :
    low.aarch64.p384_montjadd.p384_montjadd p3 p1 p2 ⦃ r =>
      ∀ P1 P2, p384Represents P1 (tripleNat6 p1.val) → p384Represents P2 (tripleNat6 p2.val) →
        (P1 = P2 → P2 = none) → p384Represents (p384Add P1 P2) (tripleNat6 r.val) ⦄ :=
  WP.spec_mono (p384_montjadd_spec_generated p3 p1 p2) fun _ h P Q hp hq he =>
    h P Q ⟨hp, hq, he⟩

/-- `P384_MONTJDOUBLE_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/p384_montjdouble_alt.ml#L3633 -/
@[step]
theorem p384_montjdouble_spec (p3 p1 : Std.Array U64 18#usize) :
    low.aarch64.p384_montjdouble.p384_montjdouble p3 p1 ⦃ r =>
      ∀ P, p384Represents P (tripleNat6 p1.val) → p384Represents (p384Add P P) (tripleNat6 r.val) ⦄ :=
  p384_montjdouble_spec_generated p3 p1

/-- `P384_MONTJMIXADD_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/p384_montjmixadd_alt.ml#L3895,
for unequal points, and rind's `P384_MONTJMIXADD_ALT_SAME_X_SUBROUTINE_CORRECT`,
in `proofs/hol-light/aarch64/p384_montjmixadd.ml`, for equal or opposite
ones, whose sum's z is zero. -/
@[step]
theorem p384_montjmixadd_spec (p3 p1 : Std.Array U64 18#usize) (p2 : Std.Array U64 12#usize) :
    low.aarch64.p384_montjmixadd.p384_montjmixadd p3 p1 p2 ⦃ r =>
      ∀ P1 P2, p384Represents P1 (tripleNat6 p1.val) → p384Represents2 P2 (pairNat6 p2.val) →
        (P1 ≠ P2 → p384Represents (p384Add P1 P2) (tripleNat6 r.val)) ∧
        (P1 = P2 ∨ P1 = p384Neg P2 → (tripleNat6 r.val).2.2 = 0) ⦄ :=
  WP.spec_mono
    (WP.spec_and (p384_montjmixadd_unequal_spec_generated p3 p1 p2)
      (p384_montjmixadd_same_x_spec_generated p3 p1 p2)) fun _ h P Q hp hq =>
    ⟨fun hne => h.1 P Q ⟨hp, hq, hne⟩, fun he => h.2 P Q ⟨hp, hq, he⟩⟩

/-- `BIGNUM_NEG_P384_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_neg_p384.ml#L99 -/
@[step]
theorem bignum_neg_p384_spec (z x : Std.Array U64 6#usize) :
    low.aarch64.bignum_neg_p384.bignum_neg_p384 z x ⦃ r =>
      wordsNat x.val ≤ p384 → wordsNat r.val = (p384 - wordsNat x.val) % p384 ⦄ :=
  bignum_neg_p384_spec_generated z x

/-- `BIGNUM_MOD_N384_6_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_mod_n384_6.ml#L120 -/
@[step]
theorem bignum_mod_n384_spec (z x : Std.Array U64 6#usize) :
    low.aarch64.bignum_mod_n384.bignum_mod_n384 z x ⦃ r => wordsNat r.val = wordsNat x.val % n384 ⦄ :=
  bignum_mod_n384_spec_generated z x

/-- `BIGNUM_MUX_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_mux.ml#L104 -/
@[step]
theorem bignum_mux_unchecked_spec (p : U64) (z x y : Slice U64) (hx : x.length = z.length)
    (hy : y.length = z.length) :
    low.aarch64.bignum_mux.bignum_mux_unchecked p z x y ⦃ r =>
      r.length = z.length ∧ wordsNat r.val = if p.val ≠ 0 then wordsNat x.val else wordsNat y.val ⦄ := by
  simpa only [Nat.zero_mod] using bignum_mux_unchecked_spec_generated p z x y hx hy

/-- `bignum_mux_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_mux_spec (p : U64) (z x y : Slice U64) (hx : x.length = z.length)
    (hy : y.length = z.length) :
    low.aarch64.bignum_mux.bignum_mux p z x y ⦃ r =>
      r.length = z.length ∧ wordsNat r.val = if p.val ≠ 0 then wordsNat x.val else wordsNat y.val ⦄ := by
  unfold low.aarch64.bignum_mux.bignum_mux
  step*

/-! ### Generic modular arithmetic

Each routine reads its inputs at the result's length `k`, so a theorem
assumes the inputs have it, and its `&mut` result keeps it, as Rust's do.
`inverse_mod m (2^(64k))` is stated as what it is, for odd `m`: any `i` with
2^(64k)·i ≡ 1 (mod m), which are all congruent. -/

/-- `BIGNUM_MODADD_SUBROUTINE_CORRECT`, whose precondition that each input is
below `m` the theorem's callers establish,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_modadd.ml#L319 -/
@[step]
theorem bignum_modadd_unchecked_spec (z x y m : Slice U64) (hx : x.length = z.length)
    (hy : y.length = z.length) (hm : m.length = z.length)
    (ha : wordsNat x.val < wordsNat m.val) (hb : wordsNat y.val < wordsNat m.val) :
    low.aarch64.bignum_modadd.bignum_modadd_unchecked z x y m ⦃ r =>
      r.length = z.length ∧ wordsNat r.val = (wordsNat x.val + wordsNat y.val) % wordsNat m.val ⦄ :=
  bignum_modadd_unchecked_spec_generated z x y m (hx.trans hm.symm) (hy.trans hm.symm) hm.symm ha hb

/-- `bignum_modadd_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_modadd_spec (z x y m : Slice U64) (hx : x.length = z.length)
    (hy : y.length = z.length) (hm : m.length = z.length)
    (ha : wordsNat x.val < wordsNat m.val) (hb : wordsNat y.val < wordsNat m.val) :
    low.aarch64.bignum_modadd.bignum_modadd z x y m ⦃ r =>
      r.length = z.length ∧ wordsNat r.val = (wordsNat x.val + wordsNat y.val) % wordsNat m.val ⦄ := by
  unfold low.aarch64.bignum_modadd.bignum_modadd
  step*

/-- The control for `bignum_modadd_spec`: the translation keeps the wrapper's
first assertion, so an `x` shorter than `z` fails before the routine runs,
where the axiom's length hypothesis would not hold. -/
theorem bignum_modadd_short (z x y m : Slice U64) (hx : x.length < z.length) :
    low.aarch64.bignum_modadd.bignum_modadd z x y m = fail .assertionFailure := by
  have h : Slice.len z ≠ Slice.len x := fun h => by
    have := congrArg UScalar.val h
    simp only [Slice.len_val] at this
    omega
  unfold low.aarch64.bignum_modadd.bignum_modadd
  simp [massert, h]

/-- `BIGNUM_MONTMUL_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_montmul.ml#L844 -/
@[step]
theorem bignum_montmul_unchecked_spec (z x y m : Slice U64) (hx : x.length = z.length)
    (hy : y.length = z.length) (hm : m.length = z.length) :
    low.aarch64.bignum_montmul.bignum_montmul_unchecked z x y m ⦃ r =>
      r.length = z.length ∧
        (wordsNat m.val % 2 = 1 → wordsNat x.val * wordsNat y.val ≤ 2 ^ (64 * z.length) * wordsNat m.val →
          ∀ i, 2 ^ (64 * z.length) * i % wordsNat m.val = 1 % wordsNat m.val →
            wordsNat r.val = i * wordsNat x.val * wordsNat y.val % wordsNat m.val) ⦄ := by
  refine WP.spec_mono
    (bignum_montmul_unchecked_spec_generated z x y m (hx.trans hm.symm) (hy.trans hm.symm) hm.symm) ?_
  intro r hr
  refine ⟨hr.1, fun ho hs i hi => ?_⟩
  rw [hm] at hr
  have hc : Nat.Coprime (2 ^ (64 * z.length)) (wordsNat m.val) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ho))
  rw [hr.2 ⟨ho, hs⟩, holInverseMod_mul_mod (by omega) hc hi, Nat.mul_assoc]

/-- `bignum_montmul_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_montmul_spec (z x y m : Slice U64) (hx : x.length = z.length)
    (hy : y.length = z.length) (hm : m.length = z.length) :
    low.aarch64.bignum_montmul.bignum_montmul z x y m ⦃ r =>
      r.length = z.length ∧
        (wordsNat m.val % 2 = 1 → wordsNat x.val * wordsNat y.val ≤ 2 ^ (64 * z.length) * wordsNat m.val →
          ∀ i, 2 ^ (64 * z.length) * i % wordsNat m.val = 1 % wordsNat m.val →
            wordsNat r.val = i * wordsNat x.val * wordsNat y.val % wordsNat m.val) ⦄ := by
  unfold low.aarch64.bignum_montmul.bignum_montmul
  step*

/-- `BIGNUM_DEMONT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_demont.ml#L672 -/
@[step]
theorem bignum_demont_unchecked_spec (z x m : Slice U64) (hx : x.length = z.length)
    (hm : m.length = z.length) :
    low.aarch64.bignum_demont.bignum_demont_unchecked z x m ⦃ r =>
      r.length = z.length ∧
        (wordsNat m.val % 2 = 1 →
          ∀ i, 2 ^ (64 * z.length) * i % wordsNat m.val = 1 % wordsNat m.val →
            wordsNat r.val = i * wordsNat x.val % wordsNat m.val) ⦄ := by
  refine WP.spec_mono (bignum_demont_unchecked_spec_generated z x m (hx.trans hm.symm) hm.symm) ?_
  intro r hr
  refine ⟨hr.1, fun ho i hi => ?_⟩
  rw [hm] at hr
  have hc : Nat.Coprime (2 ^ (64 * z.length)) (wordsNat m.val) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ho))
  rw [hr.2 ho, holInverseMod_mul_mod (by omega) hc hi]

/-- `bignum_demont_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_demont_spec (z x m : Slice U64) (hx : x.length = z.length)
    (hm : m.length = z.length) :
    low.aarch64.bignum_demont.bignum_demont z x m ⦃ r =>
      r.length = z.length ∧
        (wordsNat m.val % 2 = 1 →
          ∀ i, 2 ^ (64 * z.length) * i % wordsNat m.val = 1 % wordsNat m.val →
            wordsNat r.val = i * wordsNat x.val % wordsNat m.val) ⦄ := by
  unfold low.aarch64.bignum_demont.bignum_demont
  step*

/-- `BIGNUM_MODINV_SUBROUTINE_CORRECT`, with its temporary buffer `w` of at
least 3k words,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_modinv.ml#L4890 -/
@[step]
theorem bignum_modinv_unchecked_spec (z a b w : Slice U64) (ha : a.length = z.length)
    (hb : b.length = z.length) (hw : 3 * z.length ≤ w.length)
    (hk : z.length < 2 ^ 57) :
    low.aarch64.bignum_modinv.bignum_modinv_unchecked z a b w ⦃ r =>
      r.1.length = z.length ∧
        (Nat.Coprime (wordsNat a.val) (wordsNat b.val) → wordsNat b.val % 2 = 1 → wordsNat b.val ≠ 1 →
          wordsNat r.1.val < wordsNat b.val ∧ wordsNat a.val * wordsNat r.1.val % wordsNat b.val = 1) ⦄ := by
  have hab : a.length = b.length := ha.trans hb.symm
  have hwt : 3 * b.length ≤ w.length := hb ▸ hw
  have hkb : b.length < 2 ^ 57 := hb ▸ hk
  refine WP.spec_mono (bignum_modinv_unchecked_spec_generated z a b w hab hwt hb.symm hkb) ?_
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
    low.aarch64.bignum_modinv.bignum_modinv z a b w ⦃ r =>
      r.1.length = z.length ∧
        (Nat.Coprime (wordsNat a.val) (wordsNat b.val) → wordsNat b.val % 2 = 1 → wordsNat b.val ≠ 1 →
          wordsNat r.1.val < wordsNat b.val ∧ wordsNat a.val * wordsNat r.1.val % wordsNat b.val = 1) ⦄ := by
  unfold low.aarch64.bignum_modinv.bignum_modinv
  step*

/-- `BIGNUM_MODSUB_SUBROUTINE_CORRECT`, whose `rem` is Euclidean, as Lean's
`Int` `%` is,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_modsub.ml#L261 -/
@[step]
theorem bignum_modsub_unchecked_spec (z x y m : Slice U64) (hx : x.length = z.length)
    (hy : y.length = z.length) (hm : m.length = z.length)
    (ha : wordsNat x.val < wordsNat m.val) (hb : wordsNat y.val < wordsNat m.val) :
    low.aarch64.bignum_modsub.bignum_modsub_unchecked z x y m ⦃ r =>
      r.length = z.length ∧
        (wordsNat r.val : Int) = ((wordsNat x.val : Int) - wordsNat y.val) % wordsNat m.val ⦄ :=
  bignum_modsub_unchecked_spec_generated z x y m hx hy hm ha hb

/-- `bignum_modsub_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_modsub_spec (z x y m : Slice U64) (hx : x.length = z.length)
    (hy : y.length = z.length) (hm : m.length = z.length)
    (ha : wordsNat x.val < wordsNat m.val) (hb : wordsNat y.val < wordsNat m.val) :
    low.aarch64.bignum_modsub.bignum_modsub z x y m ⦃ r =>
      r.length = z.length ∧
        (wordsNat r.val : Int) = ((wordsNat x.val : Int) - wordsNat y.val) % wordsNat m.val ⦄ := by
  unfold low.aarch64.bignum_modsub.bignum_modsub
  step*

/-- `P256_SCALARMUL_ALT_SUBROUTINE_CORRECT`, whose stack frame is 1248 bytes,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/p256_scalarmul_alt.ml#L7459 -/
@[step]
theorem p256_scalarmul_spec (res : Std.Array U64 8#usize) (scalar : Std.Array U64 4#usize)
    (point : Std.Array U64 8#usize) :
    low.aarch64.p256_scalarmul.p256_scalarmul res scalar point ⦃ r =>
      ∀ P, p256OnCurve P → p256Affine (pairNat point.val) P →
        p256AffineZ (pairNat r.val) (p256Pow P (wordsNat scalar.val)) ⦄ :=
  WP.spec_mono (p256_scalarmul_spec_generated res scalar point) fun _ h P hP hr => h P ⟨hP, hr⟩

/-- `P256_SCALARMULBASE_ALT_SUBROUTINE_CORRECT`, with the block size 6 the
wrapper passes and a table it reads but cannot overlap,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/p256_scalarmulbase_alt.ml#L4059 -/
@[step]
axiom p256_scalarmulbase_spec (res : Std.Array U64 8#usize) (scalar : Std.Array U64 4#usize)
    (table : Std.Array (Std.Array U64 256#usize) 43#usize) :
    low.aarch64.p256_scalarmulbase.p256_scalarmulbase res scalar table ⦃ r =>
      ∀ P, p256OnCurve P → p256Tabulates P table →
        p256AffineZ (pairNat r.val) (p256Pow P (wordsNat scalar.val)) ⦄

/-! ### Keccak-f[1600]

Each routine permutes the 25-lane states it is given in place, for the round
constants rind passes. -/

/-- `SHA3_KECCAK_F1600_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/sha3_keccak_f1600.ml#L460 -/
axiom sha3_keccak_f1600_spec (a : Std.Array U64 25#usize) (rc : Std.Array U64 24#usize)
    (hrc : rc.val.map (·.bv) = keccakRoundConstants) :
    low.aarch64.sha3_keccak_f1600.sha3_keccak_f1600 a rc ⦃ r =>
      r.val.map (·.bv) = keccak 24 (a.val.map (·.bv)) ⦄

/-- `SHA3_KECCAK_F1600_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/sha3_keccak_f1600_alt.ml#L245 -/
axiom sha3_keccak_f1600_alt_spec (a : Std.Array U64 25#usize) (rc : Std.Array U64 24#usize)
    (hrc : rc.val.map (·.bv) = keccakRoundConstants) :
    low.aarch64.sha3_keccak_f1600_alt.sha3_keccak_f1600 a rc ⦃ r =>
      r.val.map (·.bv) = keccak 24 (a.val.map (·.bv)) ⦄

/-- `SHA3_KECCAK_F1600_ALT2_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/3f01260ff1bd2577abf0117ce45aa008bc243a80/arm/proofs/sha3_keccak_f1600_alt2.ml#L283 -/
axiom sha3_keccak_f1600_alt2_spec (a : Std.Array U64 25#usize) (rc : Std.Array U64 24#usize)
    (hrc : rc.val.map (·.bv) = keccakRoundConstants) :
    low.aarch64.sha3_keccak_f1600_alt2.sha3_keccak_f1600 a rc ⦃ r =>
      r.val.map (·.bv) = keccak 24 (a.val.map (·.bv)) ⦄

/-- `SHA3_KECCAK2_F1600_SUBROUTINE_CORRECT`, whose two states are consecutive,
as an array of them is,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/sha3_keccak2_f1600.ml#L313 -/
axiom sha3_keccak2_f1600_spec (a : Std.Array (Std.Array U64 25#usize) 2#usize)
    (rc : Std.Array U64 24#usize) (hrc : rc.val.map (·.bv) = keccakRoundConstants) :
    low.aarch64.sha3_keccak2_f1600.sha3_keccak2_f1600 a rc ⦃ r =>
      r.val.map (·.val.map (·.bv)) = (a.val.map (·.val.map (·.bv))).map (keccak 24) ⦄

/-- `SHA3_KECCAK4_F1600_SUBROUTINE_CORRECT`, whose four states are
consecutive, as an array of them is,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/sha3_keccak4_f1600.ml#L1230 -/
axiom sha3_keccak4_f1600_spec (a : Std.Array (Std.Array U64 25#usize) 4#usize)
    (rc : Std.Array U64 24#usize) (hrc : rc.val.map (·.bv) = keccakRoundConstants) :
    low.aarch64.sha3_keccak4_f1600.sha3_keccak4_f1600 a rc ⦃ r =>
      r.val.map (·.val.map (·.bv)) = (a.val.map (·.val.map (·.bv))).map (keccak 24) ⦄

/-- `SHA3_KECCAK4_F1600_ALT_SUBROUTINE_CORRECT`, whose four states are
consecutive, as an array of them is,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/sha3_keccak4_f1600_alt.ml#L1416 -/
axiom sha3_keccak4_f1600_alt_spec (a : Std.Array (Std.Array U64 25#usize) 4#usize)
    (rc : Std.Array U64 24#usize) (hrc : rc.val.map (·.bv) = keccakRoundConstants) :
    low.aarch64.sha3_keccak4_f1600_alt.sha3_keccak4_f1600 a rc ⦃ r =>
      r.val.map (·.val.map (·.bv)) = (a.val.map (·.val.map (·.bv))).map (keccak 24) ⦄

/-! ### AES-GCM's stitched kernels

`low::aarch64::aes_gcm::stitched` runs one of these eight kernels, for an
AES-128 or AES-256 key (an AES-192 key runs aws-lc's kernels, which no theorem
here covers), on its whole blocks in place, `in_p = out_p`, with `len_bits` the blocks times 128, which
`hn` keeps from wrapping. Each theorem's `bytes128` reads are a block's 16
bytes little endian, `loadBytes`, as the vectors of round keys and table
entries hold them. The `_alt` kernels, which the cores with SHA3 run, also
require `val in_p + 16 * gcm_wb_blocks len_bits < 2 EXP 63`, which their
restatements take as `KernelBuffersLow blocks`, the compare `stitched` makes
before it runs one. -/

open rind.s2n rind.simd in
/-- What s2n-bignum's AES-GCM kernels require of their buffers: the tag
`tag0` and the counter block `ctr_block nonce c`, each in SP 800-38D's byte
order, reversed into lane order, the round keys `rk` reversed, and input block
`i` `inblock i`. -/
structure GcmKernelIn (blocks : Slice (Std.Array U8 16#usize)) (tag ivec : Std.Array U8 16#usize)
    (keys : List (BitVec 128)) (tag0 : BitVec 128) (nonce : BitVec 96) (c : Nat) (rk : List (BitVec 128))
    (inblock : Nat → BitVec 128) : Prop where
  tag : loadBytes tag.val = wordReversefields 8 tag0
  ivec : loadBytes ivec.val = wordReversefields 8 (ctrBlock nonce c)
  key : keys = rk.map (wordReversefields 8)
  input : ∀ i < blocks.length, loadBytes blocks.val[i]!.val = inblock i

open rind.s2n rind.simd in
/-- What the kernels ensure, for the cipher `enc` and the `n` blocks they
hash, `hashed`: each output block, the tag, and the counter block. -/
def GcmKernelOut (enc : BitVec 128 → List (BitVec 128) → BitVec 128) (hashed : Nat → BitVec 128) (n : Nat)
    (tag0 : BitVec 128) (nonce : BitVec 96) (c : Nat) (rk : List (BitVec 128)) (inblock : Nat → BitVec 128)
    (r : low.aarch64.aes_gcm.KernelOut) : Prop :=
  r.1.length = n ∧
  (∀ i < n, loadBytes r.1.val[i]!.val = aesCtrBlock enc c nonce rk i ^^^ inblock i) ∧
  loadBytes r.2.1.val = wordReversefields 8 (nistGhash (enc 0#128 rk) tag0 (listOfSeq hashed n)) ∧
  loadBytes r.2.2.val = wordReversefields 8 (ctrBlock nonce (n + c))

open rind.s2n rind.simd in
/-- `AES128_GCM_ENC_NOIBT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/aes128_gcm_enc.ml#L3098 -/
axiom aes128_gcm_enc_spec (blocks : Slice (Std.Array U8 16#usize)) (tag ivec : Std.Array U8 16#usize)
    (keys : Std.Array core.core_arch.arm_shared.neon.uint8x16_t 11#usize)
    (htable : Std.Array core.core_arch.arm_shared.neon.uint64x2_t 6#usize) (tag0 : BitVec 128) (nonce : BitVec 96)
    (c : Nat) (rk : List (BitVec 128)) (inblock : Nat → BitVec 128) (hn : blocks.length < 2 ^ 57)
    (hin : GcmKernelIn blocks tag ivec keys.val tag0 nonce c rk inblock)
    (hh : htable.val = htable4 (ghashTwist (aes128Cipher 0#128 rk))) :
    low.aarch64.aes128_gcm_enc.aes128_gcm_enc blocks tag ivec keys htable ⦃ r =>
      GcmKernelOut aes128Cipher (nistCipherBlock aes128Cipher c nonce rk inblock) blocks.length tag0 nonce c rk
        inblock r ⦄

open rind.s2n rind.simd in
/-- `AES128_GCM_DEC_NOIBT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/aes128_gcm_dec.ml#L3393 -/
axiom aes128_gcm_dec_spec (blocks : Slice (Std.Array U8 16#usize)) (tag ivec : Std.Array U8 16#usize)
    (keys : Std.Array core.core_arch.arm_shared.neon.uint8x16_t 11#usize)
    (htable : Std.Array core.core_arch.arm_shared.neon.uint64x2_t 6#usize) (tag0 : BitVec 128) (nonce : BitVec 96)
    (c : Nat) (rk : List (BitVec 128)) (inblock : Nat → BitVec 128) (hn : blocks.length < 2 ^ 57)
    (hin : GcmKernelIn blocks tag ivec keys.val tag0 nonce c rk inblock)
    (hh : htable.val = htable4 (ghashTwist (aes128Cipher 0#128 rk))) :
    low.aarch64.aes128_gcm_dec.aes128_gcm_dec blocks tag ivec keys htable ⦃ r =>
      GcmKernelOut aes128Cipher (nistInputBlock inblock) blocks.length tag0 nonce c rk inblock r ⦄

open rind.s2n rind.simd in
/-- `AES128_GCM_ENC_ALT_NOIBT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/aes128_gcm_enc_alt.ml#L1512 -/
axiom aes128_gcm_enc_alt_spec (blocks : Slice (Std.Array U8 16#usize)) (tag ivec : Std.Array U8 16#usize)
    (keys : Std.Array core.core_arch.arm_shared.neon.uint8x16_t 11#usize)
    (htable : Std.Array core.core_arch.arm_shared.neon.uint64x2_t 12#usize) (tag0 : BitVec 128) (nonce : BitVec 96)
    (c : Nat) (rk : List (BitVec 128)) (inblock : Nat → BitVec 128) (hn : blocks.length < 2 ^ 57)
    (haddr : low.aarch64.aes_gcm.KernelBuffersLow blocks)
    (hin : GcmKernelIn blocks tag ivec keys.val tag0 nonce c rk inblock)
    (hh : htable.val = htable8 (ghashTwist (aes128Cipher 0#128 rk))) :
    low.aarch64.aes128_gcm_enc_alt.aes128_gcm_enc_alt blocks tag ivec keys htable ⦃ r =>
      GcmKernelOut aes128Cipher (nistCipherBlock aes128Cipher c nonce rk inblock) blocks.length tag0 nonce c rk
        inblock r ⦄

open rind.s2n rind.simd in
/-- `AES128_GCM_DEC_ALT_NOIBT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/aes128_gcm_dec_alt.ml#L6844 -/
axiom aes128_gcm_dec_alt_spec (blocks : Slice (Std.Array U8 16#usize)) (tag ivec : Std.Array U8 16#usize)
    (keys : Std.Array core.core_arch.arm_shared.neon.uint8x16_t 11#usize)
    (htable : Std.Array core.core_arch.arm_shared.neon.uint64x2_t 12#usize) (tag0 : BitVec 128) (nonce : BitVec 96)
    (c : Nat) (rk : List (BitVec 128)) (inblock : Nat → BitVec 128) (hn : blocks.length < 2 ^ 57)
    (haddr : low.aarch64.aes_gcm.KernelBuffersLow blocks)
    (hin : GcmKernelIn blocks tag ivec keys.val tag0 nonce c rk inblock)
    (hh : htable.val = htable8 (ghashTwist (aes128Cipher 0#128 rk))) :
    low.aarch64.aes128_gcm_dec_alt.aes128_gcm_dec_alt blocks tag ivec keys htable ⦃ r =>
      GcmKernelOut aes128Cipher (nistInputBlock inblock) blocks.length tag0 nonce c rk inblock r ⦄

open rind.s2n rind.simd in
/-- `AES256_GCM_ENC_NOIBT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/aes256_gcm_enc.ml#L4070 -/
axiom aes256_gcm_enc_spec (blocks : Slice (Std.Array U8 16#usize)) (tag ivec : Std.Array U8 16#usize)
    (keys : Std.Array core.core_arch.arm_shared.neon.uint8x16_t 15#usize)
    (htable : Std.Array core.core_arch.arm_shared.neon.uint64x2_t 6#usize) (tag0 : BitVec 128) (nonce : BitVec 96)
    (c : Nat) (rk : List (BitVec 128)) (inblock : Nat → BitVec 128) (hn : blocks.length < 2 ^ 57)
    (hin : GcmKernelIn blocks tag ivec keys.val tag0 nonce c rk inblock)
    (hh : htable.val = htable4 (ghashTwist (aes256Cipher 0#128 rk))) :
    low.aarch64.aes256_gcm_enc.aes256_gcm_enc blocks tag ivec keys htable ⦃ r =>
      GcmKernelOut aes256Cipher (nistCipherBlock aes256Cipher c nonce rk inblock) blocks.length tag0 nonce c rk
        inblock r ⦄

open rind.s2n rind.simd in
/-- `AES256_GCM_DEC_NOIBT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/aes256_gcm_dec.ml#L3933 -/
axiom aes256_gcm_dec_spec (blocks : Slice (Std.Array U8 16#usize)) (tag ivec : Std.Array U8 16#usize)
    (keys : Std.Array core.core_arch.arm_shared.neon.uint8x16_t 15#usize)
    (htable : Std.Array core.core_arch.arm_shared.neon.uint64x2_t 6#usize) (tag0 : BitVec 128) (nonce : BitVec 96)
    (c : Nat) (rk : List (BitVec 128)) (inblock : Nat → BitVec 128) (hn : blocks.length < 2 ^ 57)
    (hin : GcmKernelIn blocks tag ivec keys.val tag0 nonce c rk inblock)
    (hh : htable.val = htable4 (ghashTwist (aes256Cipher 0#128 rk))) :
    low.aarch64.aes256_gcm_dec.aes256_gcm_dec blocks tag ivec keys htable ⦃ r =>
      GcmKernelOut aes256Cipher (nistInputBlock inblock) blocks.length tag0 nonce c rk inblock r ⦄

open rind.s2n rind.simd in
/-- `AES256_GCM_ENC_ALT_NOIBT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/aes256_gcm_enc_alt.ml#L1705 -/
axiom aes256_gcm_enc_alt_spec (blocks : Slice (Std.Array U8 16#usize)) (tag ivec : Std.Array U8 16#usize)
    (keys : Std.Array core.core_arch.arm_shared.neon.uint8x16_t 15#usize)
    (htable : Std.Array core.core_arch.arm_shared.neon.uint64x2_t 12#usize) (tag0 : BitVec 128) (nonce : BitVec 96)
    (c : Nat) (rk : List (BitVec 128)) (inblock : Nat → BitVec 128) (hn : blocks.length < 2 ^ 57)
    (haddr : low.aarch64.aes_gcm.KernelBuffersLow blocks)
    (hin : GcmKernelIn blocks tag ivec keys.val tag0 nonce c rk inblock)
    (hh : htable.val = htable8 (ghashTwist (aes256Cipher 0#128 rk))) :
    low.aarch64.aes256_gcm_enc_alt.aes256_gcm_enc_alt blocks tag ivec keys htable ⦃ r =>
      GcmKernelOut aes256Cipher (nistCipherBlock aes256Cipher c nonce rk inblock) blocks.length tag0 nonce c rk
        inblock r ⦄

open rind.s2n rind.simd in
/-- `AES256_GCM_DEC_ALT_NOIBT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/aes256_gcm_dec_alt.ml#L9119 -/
axiom aes256_gcm_dec_alt_spec (blocks : Slice (Std.Array U8 16#usize)) (tag ivec : Std.Array U8 16#usize)
    (keys : Std.Array core.core_arch.arm_shared.neon.uint8x16_t 15#usize)
    (htable : Std.Array core.core_arch.arm_shared.neon.uint64x2_t 12#usize) (tag0 : BitVec 128) (nonce : BitVec 96)
    (c : Nat) (rk : List (BitVec 128)) (inblock : Nat → BitVec 128) (hn : blocks.length < 2 ^ 57)
    (haddr : low.aarch64.aes_gcm.KernelBuffersLow blocks)
    (hin : GcmKernelIn blocks tag ivec keys.val tag0 nonce c rk inblock)
    (hh : htable.val = htable8 (ghashTwist (aes256Cipher 0#128 rk))) :
    low.aarch64.aes256_gcm_dec_alt.aes256_gcm_dec_alt blocks tag ivec keys htable ⦃ r =>
      GcmKernelOut aes256Cipher (nistInputBlock inblock) blocks.length tag0 nonce c rk inblock r ⦄

/-- rind runs on this CPU: its entry guards' CPU-feature checks pass. Neither
reads an input. -/
def Runs : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧ (∃ e, low.entry.Entry.new_public = ok e)

/-- The check for x86_64's AVX-512 IFMA X25519 and Ed25519 returned `o`, as
on x86_64; every aarch64 CPU runs s2n-bignum's routines whatever it returns. -/
def CurveIfma (o : Option low.aarch64.curve25519_ifma.Curve25519Ifma) : Prop :=
  low.aarch64.curve25519_ifma.Curve25519Ifma.check = ok o

/-- X25519 and Ed25519 run s2n-bignum's routines and rind's glue, as they do
on every aarch64 CPU, which lacks the x86_64 AVX-512 IFMA routines. -/
def NoCurveIfma : Prop := CurveIfma none

/-- The check for x86_64's AVX-IFMA X25519 and Ed25519 verification returned
`none`, as it does on every aarch64 CPU, so Ed25519 verification runs
s2n-bignum's routines and rind's glue, as on x86_64 where `NoAvxIfma` holds. -/
def NoAvxIfma : Prop := low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma.check = ok none

/-- `CurveIfma o` alone: x86_64's X25519 agreement also reads the AVX-IFMA
check where `o` is `none`, but every aarch64 CPU runs s2n-bignum's ladder
whatever either check returns, so aarch64's agreement needs nothing about
AVX-IFMA. -/
def CurveIfmaLadder (o : Option low.aarch64.curve25519_ifma.Curve25519Ifma) : Prop :=
  CurveIfma o

/-- RFC 7748's X25519 on every aarch64 CPU. The s2n-bignum contracts use
the HOL Light definition equivalence in `proofs/README.md`'s trust base. -/
def cpuX25519 (_ : Option low.aarch64.curve25519_ifma.Curve25519Ifma) : Nat → Nat → Nat := rfcx25519

/-- X25519 of a scalar and the base point, 9: `cpuX25519 o` at 9, the spec
s2n-bignum proves `curve25519_x25519base` against. -/
def cpuX25519Base (o : Option low.aarch64.curve25519_ifma.Curve25519Ifma) (k : Nat) : Nat :=
  cpuX25519 o k 9

/-- `curve25519_x25519_spec`, as the shared X25519 proof states it. -/
@[step]
theorem curve25519_x25519_cpu_spec {o : Option low.aarch64.curve25519_ifma.Curve25519Ifma}
    (_hi : CurveIfmaLadder o) (res scalar point : Std.Array U64 4#usize) :
    low.aarch64.curve25519_x25519.curve25519_x25519 res scalar point ⦃ r =>
      wordsNat r.val = cpuX25519 o (wordsNat scalar.val) (wordsNat point.val) ⦄ :=
  curve25519_x25519_spec res scalar point

/-- `curve25519_x25519base_spec`, as the shared X25519 proof states it. -/
@[step]
theorem curve25519_x25519base_cpu_spec {o : Option low.aarch64.curve25519_ifma.Curve25519Ifma}
    (_hi : CurveIfma o) (res scalar : Std.Array U64 4#usize) :
    low.aarch64.curve25519_x25519base.curve25519_x25519base res scalar ⦃ r =>
      wordsNat r.val = cpuX25519Base o (wordsNat scalar.val) ⦄ :=
  curve25519_x25519base_spec res scalar

@[step]
theorem new_secret_spec (h : Runs) : low.entry.Entry.new_secret ⦃ _ => True ⦄ := by
  obtain ⟨⟨e, he⟩, -⟩ := h
  simp [he]

@[step]
theorem new_public_spec (h : Runs) : low.entry.Entry.new_public ⦃ _ => True ⦄ := by
  obtain ⟨-, ⟨e, he⟩⟩ := h
  simp [he]

/-- `P521_JMIXADD_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/p521_jmixadd_alt.ml#L4838 -/
@[step]
theorem p521_jmixadd_spec (z : Std.Array U64 27#usize) (x : Std.Array U64 27#usize) (y : Std.Array U64 18#usize) :
    low.aarch64.p521_jmixadd.p521_jmixadd z x y ⦃ r =>
      ∀ P Q, p521Represents P x.val → p521Affine Q y.val → P ≠ Q →
        p521Represents (nist.add p521 P Q) r.val ⦄ :=
  WP.spec_mono (p521_jmixadd_spec_generated z x y) fun _ h P Q hp hq hne =>
    h P Q ⟨hp, hq, hne⟩

end rind.aarch64
