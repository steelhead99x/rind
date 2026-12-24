module

public import VerifiedGarbage.Proof.Weierstrass.Law
public import VerifiedGarbage.Proof.Weierstrass.Env
public import VerifiedGarbage.Impl.Weierstrass.Layout.Point
public import VerifiedGarbage.TCB.Artifact

/-!
# Complete point addition and doubling as functions: what every target uses

`Proof/Weierstrass/PointContract.lean` decodes a coordinate `x` as
`x R^(p-2)` (`dec`); the proofs of the code have `toM` (`x R⁻¹`). They agree
when Fermat's little theorem holds in `Fin p` (`Fermat`, `dec_eq`), which
follows from the curve's group law (`fermat_of_law`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.Point

open VG VG.Proof.Weierstrass

/-- Fermat's little theorem in `Fin p`. -/
def Fermat (p : Nat) [NeZero p] : Prop := ∀ z : Fin p, z ≠ 0 → z * Spec.Weierstrass.pow z (p - 2) = 1

/-- Fermat's little theorem in `Fe C`: `1 = (1 Z) Z^(p-2)` (`Law.x_eq` for
the representative `(Z : 0 : Z)` of the pair `(1, 0)`). -/
theorem fermat_of_law {CW : Spec.Weierstrass.Curve} (hL : Law CW) : Fermat CW.p :=
  fun z hz => by
    rw [pow_eq_npow]
    have h : Rep CW (1 * z) (0 * z) z (.affine 1 0) := ⟨hz, rfl, rfl⟩
    have e := hL.x_eq h
    rw [e]; grind

end VG.Proof.Weierstrass.Point
