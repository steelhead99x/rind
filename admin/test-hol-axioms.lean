import Rind.X86_64.Generated.S2nBignum
open Aeneas Aeneas.Std rind.spec

/-! `admin/prove lean` checks this file: a hand-written statement that says
more than its generated axiom does not follow from it. Without its bound on
the inputs' product, `bignum_montmul_p256_spec` would claim a Montgomery
product s2n-bignum's theorem does not give, and the proof the theorem uses
fails. The same proof of the statement with its bound succeeds, so the
failure is the dropped bound's. -/

namespace rind.x86_64

example (z x y : Std.Array U64 4#usize) :
    low.x86_64.bignum_montmul_p256.bignum_montmul_p256 z x y ⦃ r =>
      wordsNat x.val * wordsNat y.val ≤ 2 ^ 256 * p256 →
        wordsNat r.val = p256RInv * wordsNat x.val * wordsNat y.val % p256 ⦄ := by
  simpa only [Nat.mul_assoc] using bignum_montmul_p256_spec_generated z x y

set_option linter.unusedVariables false in
example (z x y : Std.Array U64 4#usize) : True := by
  fail_if_success
    have : low.x86_64.bignum_montmul_p256.bignum_montmul_p256 z x y ⦃ r =>
        wordsNat r.val = p256RInv * wordsNat x.val * wordsNat y.val % p256 ⦄ := by
      simpa only [Nat.mul_assoc] using bignum_montmul_p256_spec_generated z x y
  trivial

-- The unchecked multiply needs every word its block reads. Changing
-- only the input length from 16 to 15 must break the application.
example (z x y : Slice U64) (t : Std.Array U64 32#usize)
    (hz : z.length = 32) (hx : x.length = 16) (hy : y.length = 16) :
    low.x86_64.bignum_kmul_16_32.bignum_kmul_16_32_unchecked z x y t ⦃ r =>
      r.1.length = z.length ∧ wordsNat r.1.val = wordsNat x.val * wordsNat y.val ⦄ := by
  apply bignum_kmul_16_32_unchecked_spec_generated <;> assumption

set_option linter.unusedVariables false in
example (z x y : Slice U64) (t : Std.Array U64 32#usize)
    (hz : z.length = 32) (hx : x.length = 15) (hy : y.length = 16) : True := by
  fail_if_success
    have : low.x86_64.bignum_kmul_16_32.bignum_kmul_16_32_unchecked z x y t ⦃ r =>
        r.1.length = z.length ∧ wordsNat r.1.val = wordsNat x.val * wordsNat y.val ⦄ := by
      apply bignum_kmul_16_32_unchecked_spec_generated <;> assumption
  trivial

end rind.x86_64
