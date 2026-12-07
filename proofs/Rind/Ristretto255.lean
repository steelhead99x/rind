module
public import Rind.DalekEdwards
public import Rind.RistrettoCodec
public import Proofs.Curve25519.Models.TwistedEdwards.Decaf.Lemmas
@[expose] public section
open Aeneas.Std

namespace rind.spec.ristretto255

/-- A four-limb coordinate in s2n-bignum's Edwards point. -/
def coord (q : List U64) (offset : Nat) : ZMod curve25519.p :=
  wordsNat ((q.drop offset).take 4)

theorem projective_coords {P : curve25519.edwards.Point} {q : List U64}
    (h : Projective (ofDalek P) q) :
    coord q 8 ≠ 0 ∧ coord q 0 = P.x * coord q 8 ∧ coord q 4 = P.y * coord q 8 := by
  obtain ⟨_, _, hz, hn, hx, hy⟩ := h
  rw [← p_eq] at hz hx hy
  rw [← ZMod.intCast_eq_intCast_iff] at hx hy
  refine ⟨?_, ?_, ?_⟩
  · intro e
    have he := congrArg ZMod.val e
    simp [coord, ZMod.val_natCast, Nat.mod_eq_of_lt hz, hn] at he
  · simpa [coord, ofDalek] using hx
  · simpa [coord, ofDalek] using hy

/-- RFC 9496 §4.3.3 on the projective limb arrays of the s2n-bignum
contracts: the cross-products agree exactly for points equal modulo 4-torsion. -/
theorem equal_iff (P Q : curve25519.edwards.Point) (p q : List U64)
    (hp : Projective (ofDalek P) p) (hq : Projective (ofDalek Q) q) :
    curve25519.edwards.Rel P Q ↔
      coord p 0 * coord q 4 = coord p 4 * coord q 0 ∨
      coord p 4 * coord q 4 = coord p 0 * coord q 0 := by
  obtain ⟨hpz, hpx, hpy⟩ := projective_coords hp
  obtain ⟨hqz, hqx, hqy⟩ := projective_coords hq
  rw [TwistedEdwardsModel.rel_iff_of_a_eq_neg_one curve25519.edwards_a_eq_neg_one,
    hpx, hpy, hqx, hqy]
  simp only [mul_mul_mul_comm P.x _ Q.y, mul_mul_mul_comm P.y _ Q.x,
    mul_mul_mul_comm P.x _ Q.x, mul_mul_mul_comm P.y _ Q.y,
    mul_left_inj' (mul_ne_zero hpz hqz)]
  exact or_congr_right eq_comm

end rind.spec.ristretto255
