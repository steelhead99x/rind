module

public import VerifiedGarbage.Proof.Ecdh.AArch64.Main
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Abi
public import VerifiedGarbage.Proof.Ecdh.AArch64.MulOk
public import VerifiedGarbage.Proof.Ecdh.Exchange
import VerifiedGarbage.Proof.Ecdsa.AArch64.Finish
import VerifiedGarbage.Proof.Ecdsa.AArch64.Stages
import VerifiedGarbage.Proof.Ecdh.AArch64.Peer
import VerifiedGarbage.Proof.Framework.Offset

@[expose] public section

namespace VG.Proof.Ecdh.AArch64
open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ecdsa.AArch64
open VG.Proof.Ed25519.AArch64 (Keeps read_x)
open VG.Impl.Ecdh.AArch64 (QY R2P BP QXM QYM W0 W1 W2 W3 PX PY)
variable {c : Cfg}

theorem exchange_eq_of_range {C : Curve} (hC : Law C) {d : Nat} {bs : List Byte}
    (hlen : bs.length = 2 * C.len + 1) {b0 : Byte} (hb0 : bs.head? = some b0) {x y : Nat}
    (hxv : ofBytes ((bs.drop 1).take C.len) = x) (hyv : ofBytes (bs.drop (C.len + 1)) = y) {P : Point C}
    (hP : ∀ h : Ecdh.Valid C b0 x y, P = .affine ⟨x, h.2.1⟩ ⟨y, h.2.2.1⟩)
    {X Y Z : Fe C} (hR : 1 ≤ d → d < C.n → Rep C X Y Z (mul d P)) {xo : Nat} (hxo : xo < C.p)
    (hxoX : Fin.ofNat C.p xo = X * Z ^ (C.p - 2)) :
    Spec.Ecdh.exchange C d bs =
      if (1 ≤ d ∧ d < C.n) ∧ Ecdh.Valid C b0 x y ∧ Z ≠ 0 then some (toBytes C.len xo) else none := by
  by_cases hd : 1 ≤ d
  · exact exchange_eq_of_lt hC hlen hb0 hxv hyv hP (hR hd) hxo hxoX
  · unfold Spec.Ecdh.exchange
    simp only [hd, false_and, ite_false]

end VG.Proof.Ecdh.AArch64
