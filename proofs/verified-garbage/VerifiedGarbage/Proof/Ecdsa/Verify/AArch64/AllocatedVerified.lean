module

import VerifiedGarbage.Proof.EcKey.AArch64.Scrub
import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Ecdsa.Verify.P256
import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.Ecdsa.Verify.Contract
meta import VerifiedGarbage.Proof.Ecdsa.Verify.Contract
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.AllocatedPrefix
meta import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.AllocatedPrefix
import VerifiedGarbage.Proof.Ecdsa.AArch64.Verified
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.Verified
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Abi
public import VerifiedGarbage.Proof.P256.EcdhDouble.Certificate
public import VerifiedGarbage.Proof.P256.EcdhTable.Dblu
public import VerifiedGarbage.Proof.P256.EcdhTable.Zaddu
public import VerifiedGarbage.Proof.P256.EcdhDouble.Verified
public import VerifiedGarbage.Proof.P256.VerifyAllocated.CachedHead
public import VerifiedGarbage.Proof.P256.VerifyAllocated.JacTail
public import VerifiedGarbage.Proof.P256.VerifyAllocated.MixedHead
public import VerifiedGarbage.Proof.P256.VerifyAllocated.MixedTail
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.ArithmeticCachedHead
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.ArithmeticJacTail
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.ArithmeticMixedHead
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.ArithmeticMixedTail
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.ArithmeticRR
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.ArithmeticTableHead
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.ArithmeticTableTail
public import VerifiedGarbage.Proof.Weierstrass.PrimeOrder
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Spec.Ecdsa.P256
public import VerifiedGarbage.Spec.Ecdsa.Verify.Generic
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.AllocatedPoints
meta import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.AllocatedPoints
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.AllocatedRaw
meta import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.AllocatedRaw
import VerifiedGarbage.Proof.P256.Prime
meta import VerifiedGarbage.Proof.P256.Prime
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.JacChecks
meta import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.JacChecks
import VerifiedGarbage.Proof.Ecdsa.AArch64.Lays
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.Lays
import VerifiedGarbage.Proof.Framework.AArch64.Call
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.Hash
public import VerifiedGarbage.Impl.Ecdsa.AArch64.VerifyHash
import VerifiedGarbage.Proof.Ecdsa.Verify.Curves
public import VerifiedGarbage.Proof.Framework.AArch64.Taint
meta import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.Hash
meta import VerifiedGarbage.Impl.Ecdsa.AArch64.VerifyHash
meta import VerifiedGarbage.Proof.Framework.AArch64.Taint
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.Points
import VerifiedGarbage.Proof.Ecdsa.AArch64.Scalar
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Ecdsa.AArch64.Flags
import VerifiedGarbage.Proof.Framework.Block
meta import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.Points
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.Scalar
meta import VerifiedGarbage.Proof.Framework.AArch64.Syms
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.Flags
meta import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.JointLit
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.AllocatedLit
import VerifiedGarbage.Proof.Framework.AArch64.Exec
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.Main
import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.Jacobian
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.P256Bounds
import VerifiedGarbage.Proof.Ecdh.AArch64.Main
import VerifiedGarbage.Proof.Ecdsa.Verify
import VerifiedGarbage.Proof.Ecdsa.AArch64.Stages
public import VerifiedGarbage.Proof.Framework.ConstMem
import VerifiedGarbage.Proof.P256.GTable9Shape
import VerifiedGarbage.Proof.Framework.GetElem
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.JointInitTiming
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.NafWindowTiming
public import VerifiedGarbage.Proof.P256.VerifyTable.Env
import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombSelectV
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Weierstrass.AArch64.NafInvariant
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.P256.EcdhJac.Masks
import all Init.Data.Nat.Bitwise.Basic
import VerifiedGarbage.Proof.Weierstrass.AArch64.JacAdd
import VerifiedGarbage.Proof.Ed25519.AArch64.RowAcc
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Snapshot
import VerifiedGarbage.Proof.Weierstrass.CombLay
meta import VerifiedGarbage.Proof.P256.VerifyTable.Env
meta import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.P256.EcdhJac.Masks
meta import Init.Data.Nat.Bitwise.Basic
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.JacAdd
meta import VerifiedGarbage.Proof.Ed25519.AArch64.RowAcc
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Snapshot
meta import VerifiedGarbage.Proof.Weierstrass.CombLay
public import VerifiedGarbage.Proof.Weierstrass.AArch64.JointFixedTiming
public import VerifiedGarbage.Proof.Weierstrass.AArch64.FastNaf9
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.AllocatedFixedDigitTiming
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.JointFixedTiming
meta import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.AllocatedFixedDigitTiming
meta import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.JointInitTiming
meta import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.NafWindowTiming
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.Stages
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.AllocatedFieldTiming
public import VerifiedGarbage.Proof.Weierstrass.AArch64.AllocatedJointDigits
import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowBase
import VerifiedGarbage.Proof.Framework.IsPrime
import VerifiedGarbage.Proof.P256.VerifyAllocated.Timing
public import VerifiedGarbage.Proof.Weierstrass.AArch64.JacAddTiming
public import VerifiedGarbage.Proof.Weierstrass.AArch64.NafDigitRead
import VerifiedGarbage.Proof.Weierstrass.AArch64.JacTableTiming
import VerifiedGarbage.Proof.Weierstrass.AArch64.NafNeg
public import VerifiedGarbage.Proof.Weierstrass.AArch64.CachedAddTiming
meta import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.AllocatedFieldTiming
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.AllocatedJointDigits
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowBase
meta import VerifiedGarbage.Proof.Framework.IsPrime
meta import VerifiedGarbage.Proof.P256.VerifyAllocated.Timing
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.JacAddTiming
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.P256Bounds
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.NafDigitRead
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.JacTableTiming
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.NafNeg
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.CachedAddTiming
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.ArithmeticJacTail
public import VerifiedGarbage.Proof.Weierstrass.AArch64.FastNafLoop
import VerifiedGarbage.Proof.Weierstrass.AArch64.FastNafDigits
import VerifiedGarbage.Proof.Framework.PlainSimp
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.FastNafLoop
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.FastNafDigits
meta import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Weierstrass.AArch64.JointLoopTiming
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.JointLoopTiming
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.Abi
meta import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.JointLit
meta import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.AllocatedLit
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.Main
meta import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.Jacobian
meta import VerifiedGarbage.Proof.Ecdh.AArch64.Main
meta import VerifiedGarbage.Proof.Ecdsa.Verify
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.ConstMem
meta import VerifiedGarbage.Spec.Ecdsa.P256
meta import VerifiedGarbage.Spec.Ecdsa.Verify.Generic
meta import VerifiedGarbage.Proof.P256.GTable9Shape
meta import VerifiedGarbage.Proof.Framework.GetElem
meta import VerifiedGarbage.Proof.Weierstrass.PrimeOrder
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.ArithmeticTableHead
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.ArithmeticTableTail
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombSelectV
meta import VerifiedGarbage.Proof.Framework.AArch64.Call
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.NafInvariant
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.FastNaf9
public import VerifiedGarbage.Proof.Weierstrass.AArch64.InvEarlyTiming
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.InvEarlyTiming
public import VerifiedGarbage.Impl.NatPairs
meta import VerifiedGarbage.Impl.NatPairs
import VerifiedGarbage.Proof.Ecdsa.AArch64.AbiOnce
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.AbiOnce

/-! ### `Ecdsa.Verify.AArch64.AllocatedMain`, which only this module used -/

section

/-! The Jacobian verifier satisfies the existing complete verification postcondition. -/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ecdsa.AArch64 VG.Proof.Ecdh.AArch64
open VG.Impl.Ecdh.AArch64 (PX PY)
open VG.Impl.Ecdsa.Verify.AArch64 (U V)

variable {c : Cfg}

/-- Any proven joint multiplication can feed the unchanged verifier prefix and final check. -/
theorem verify_of_joint_inverse (hc : CfgOk c) {ts : String} {ws : List (BitVec 64)} (hC : Law c.C) (inverse points program : Prog isa)
    (hmid : ∀ {s₀ : State} {base : Addr} {g : Reg → BitVec 64} {s : State},
      Front c s₀ base g s → ∀ {rest : Prog isa} {Q : State → Prop},
      (∀ s',Mid c s₀ base g s' → WP isa rest s' Q) →
      WP isa (.seq (Impl.Ecdsa.Verify.AArch64.Cfg.scalars c) (.seq inverse
        (.seq (Impl.Ecdsa.Verify.AArch64.Cfg.uv c) rest))) s Q)
    (heq : program =
      .seq (.block (Impl.Ecdsa.Verify.AArch64.Cfg.args c)) (.seq (.seq (c.setupP (some D))
      (.seq (bits (c.sl K) (bitsAt c.n 0) (8*c.n)) (.block [])))
      (.seq (.block (Impl.Ecdsa.Verify.AArch64.Cfg.loadS c)) (.seq (.block (Impl.Ecdh.AArch64.Cfg.peer c))
      (.seq (Impl.Ecdh.AArch64.Cfg.validate c) (.seq (Impl.Ecdsa.Verify.AArch64.Cfg.scalars c)
      (.seq inverse (.seq (Impl.Ecdsa.Verify.AArch64.Cfg.uv c)
      (.seq points (Impl.Ecdsa.Verify.AArch64.Cfg.tail c))))))))))
    (hpoints : ∀ {s₀ : State} {base : Addr} {g : Reg → BitVec 64} {s : State},
      Mid c s₀ base g s → TblPreW ws s₀ (s₀.syms ts) base →
      ∀ {P : Point c.C},onCurve c.C P=true →
      Rep c.C (tmv c.C c.n base s (c.sl PX)) (tmv c.C c.n base s (c.sl PY))
        (tmv c.C c.n base s (c.sl ONEP)) P →
      WP isa points s fun t => FinalState c s₀ base g t ∧
        Rep c.C (tmv c.C c.n base t (c.sl RX)) (tmv c.C c.n base t (c.sl RY))
          (tmv c.C c.n base t (c.sl RZ))
          (add (mul (sv c base s U) (G c.C)) (mul (sv c base s V) P)))
    {s₀ : State} (hp : VPreT c ts ws s₀) :
    WP isa program s₀ fun s' =>
      (∀ r∈Cfg.saved.map Prod.fst,s'.gpr r=s₀.gpr r) ∧ VPost c s₀ s' := by
  have hpR := unitMod_pow_two hc.p_odd (64 * c.n)
  rw [heq]
  refine front_ok hc hp.front fun g s₁ hg hF => hmid hF fun s₂ hM => ?_
  have F₂ := hM.fixed
  have h1 := onep_tmv hc F₂
  -- The point the window method multiplies.
  let P := peerPt c (s₀.mem (s₀.gpr .x0) = 4) (keyX c s₀) (keyY c s₀)
  have hPc : onCurve c.C P = true := peerPt_onCurve hc _ _ _
  have hQ : Rep c.C (tmv c.C c.n (s₀.gpr .x3) s₂ (c.sl PX)) (tmv c.C c.n (s₀.gpr .x3) s₂ (c.sl PY))
      (tmv c.C c.n (s₀.gpr .x3) s₂ (c.sl ONEP)) P := by
    rw [h1]
    exact peerPt_rep hC _ _ _ hM.px hM.py
  refine WP.seq (WP.mono (hpoints hM hp.tbl hPc hQ) fun s₃ ⟨hP,hR⟩ => ?_)
  refine WP.mono (tail_dispatch_ok hc hC hP) fun s' ⟨saved,xo,hxo,hx,ret⟩ =>
    ⟨fun r hr => (saved r hr).trans (hg r hr),?_⟩
  -- The arguments as the specification reads them.
  have hlen : (Spec.Ecdsa.bytesAt s₀.mem (s₀.gpr .x0) (1 + 2 * c.C.len)).length = 2 * c.C.len + 1 := by
    rw [length_bytesAt]; omega_using []
  have hb0 : (Spec.Ecdsa.bytesAt s₀.mem (s₀.gpr .x0) (1 + 2 * c.C.len)).head? = some (s₀.mem (s₀.gpr .x0)) := by
    rw [peer_bytes]; rfl
  have hxv : ofBytes (((Spec.Ecdsa.bytesAt s₀.mem (s₀.gpr .x0) (1 + 2 * c.C.len)).drop 1).take c.C.len) =
      keyX c s₀ := by
    rw [peer_bytes, List.drop_one, List.tail_cons, List.take_left' (length_bytesAt _ _ _)]
  have hyv : ofBytes ((Spec.Ecdsa.bytesAt s₀.mem (s₀.gpr .x0) (1 + 2 * c.C.len)).drop (c.C.len + 1)) =
      keyY c s₀ := by
    rw [peer_bytes, List.drop_succ_cons, List.drop_left' (length_bytesAt _ _ _)]
  have hP' : ∀ h : Ecdh.Valid c.C (s₀.mem (s₀.gpr .x0)) (keyX c s₀) (keyY c s₀),
      P = .affine ⟨_, h.2.1⟩ ⟨_, h.2.2.1⟩ := fun h => by
    show peerPt c _ _ _ = _
    unfold peerPt; rw [dite_eq_left ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2⟩]
  have h16 : 2 * c.C.len = c.C.len + c.C.len := by omega_using []
  have hr : ofBytes ((Spec.Ecdsa.bytesAt s₀.mem (s₀.gpr .x2) (2 * c.C.len)).take c.C.len) = sigR c s₀ := by
    rw [h16, bytesAt_add, List.take_left' (length_bytesAt _ _ _)]
  have hs : ofBytes ((Spec.Ecdsa.bytesAt s₀.mem (s₀.gpr .x2) (2 * c.C.len)).drop c.C.len) = sigS c s₀ := by
    rw [h16, bytesAt_add, List.drop_left' (length_bytesAt _ _ _)]
  have hspec := Proof.Ecdsa.verify_eq hC hlen hb0 hxv hyv hP' hr hs hM.u_lt hM.v_lt hM.u hM.v hR hxo hx
  -- The conditions.
  have hz := not_congr (toM_eq_zero_iff hpR hP.rz_lt)
  have hiff : (Ecdh.Valid c.C (s₀.mem (s₀.gpr .x0)) (keyX c s₀) (keyY c s₀) ∧
      (1 ≤ sigR c s₀ ∧ sigR c s₀ < c.C.n) ∧ (1 ≤ sigS c s₀ ∧ sigS c s₀ < c.C.n) ∧
      tmv c.C c.n (s₀.gpr .x3) s₃ (c.sl RZ) ≠ 0 ∧ Fin.ofNat c.C.n xo = Fin.ofNat c.C.n (sigR c s₀)) ↔
      ((KeyOk c s₀ ∧ (0 < sigR c s₀ ∧ sigR c s₀ < c.C.n) ∧ (0 < sigS c s₀ ∧ sigS c s₀ < c.C.n)) ∧
        sv c (s₀.gpr .x3) s₃ RZ ≠ 0 ∧ Fin.ofNat c.C.n xo = Fin.ofNat c.C.n (sigR c s₀)) := by
    constructor
    · rintro ⟨⟨h4, hx, hy, hcv⟩, hr, hs, hZ, he⟩
      exact ⟨⟨⟨⟨⟨h4, hx⟩, hy⟩, hcv⟩, hr, hs⟩, hz.mp hZ, he⟩
    · rintro ⟨⟨⟨⟨⟨h4, hx⟩, hy⟩, hcv⟩, hr, hs⟩, hZ, he⟩
      exact ⟨⟨h4, hx, hy, hcv⟩, hr, hs, hz.mpr hZ, he⟩
  unfold VPost
  rw [hashToInt_eq c, hspec, ret]
  by_cases h : (KeyOk c s₀ ∧ (0 < sigR c s₀ ∧ sigR c s₀ < c.C.n) ∧ (0 < sigS c s₀ ∧ sigS c s₀ < c.C.n)) ∧
      sv c (s₀.gpr .x3) s₃ RZ ≠ 0 ∧ Fin.ofNat c.C.n xo = Fin.ofNat c.C.n (sigR c s₀)
  · rw [ite_eq_left (decide_eq_true (hiff.mpr h)), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.mp (of_decide_eq_true h'))), ite_eq_right h]

end VG.Proof.Ecdsa.Verify.AArch64

end

end

/-! ### `Weierstrass.AArch64.InvEarlyWrapped`, which only this module used -/

section

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64
open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Ecdsa.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)
open VG.Impl.Ecdsa.Verify.AArch64.P256Allocated (inverse saveExtra restoreExtra extra)

def invAllocatedOuterRegs : List Reg := invAllocatedRegs.filter fun r => r∉allocatedExtraRegs

def invAllocatedOuterW : List (Nat × Nat) := invAllocatedW ++ [(7800,32)]

 theorem invAllocated_save_mod {base : Addr} {size : Nat} {s a : State}
    (hs : Scr s base size) (hM : ModOkA invAllocatedCfg.M size invAllocatedModulus s.mem base)
    (ua : Outside base 7800 32 s.mem a.mem) :
    ModOkA invAllocatedCfg.M size invAllocatedModulus a.mem base := by
  refine ⟨hM.n0,hM.n10,hM.mo,hM.tmp,hM.sep,?_,hM.inv,hM.red, hM.call⟩
  rw [ua.wordsVal (by decide) (by omega_using [hM.mo,hs.nowrap])]
  exact hM.val

 theorem invAllocated_save_input {base : Addr} {size : Nat} {s a : State}
    (hs : Scr s base size) (_hsize : 8192≤size) (ua : Outside base 7800 32 s.mem a.mem) :
    wordsVal a.mem base invAllocatedCfg.base 4=wordsVal s.mem base invAllocatedCfg.base 4 :=
  ua.wordsVal (by decide) (by have := hs.nowrap; change 1248+8*4≤2^64; omega_using [])

/-- The production inverse restores every extra callee-saved register used by allocation. -/
theorem invAllocated_inverse_ok {base : Addr} {size : Nat} [NeZero invAllocatedModulus]
    (hsize : 8192≤size) (hpr : IsPrime invAllocatedModulus) (hT : InvToM invAllocatedModulus)
    (hL : InvLay invAllocatedCfg size) (hR : UnitMod invAllocatedModulus (2^256))
    {s : State} (hs : Scr s base size)
    (hM : ModOkA invAllocatedCfg.M size invAllocatedModulus s.mem base)
    (hX : wordsVal s.mem base invAllocatedCfg.base 4<invAllocatedModulus)
    (hC : InvOk invAllocatedCfg invAllocatedModulus) :
    WP isa inverse s fun t =>
      KeepRegs invAllocatedOuterRegs s t ∧ Unch base invAllocatedOuterW s.mem t.mem ∧
      wordsVal t.mem base invAllocatedCfg.acc 4<invAllocatedModulus ∧
      toM invAllocatedModulus (2^256) (wordsVal t.mem base invAllocatedCfg.acc 4)=
        toM invAllocatedModulus (2^256) (wordsVal s.mem base invAllocatedCfg.base 4) ^ (invAllocatedModulus-2) := by
  change WP isa (.seq (.block saveExtra) (.seq invAllocatedBody (.block restoreExtra))) s _
  refine WP.seq (WP.mono (allocatedSave_ok hs (by omega_using [hsize])) fun a ⟨ka,ua,sa⟩ => ?_)
  have ha := hs.of_keepRegs ka (by simp)
  have ma := invAllocated_save_mod hs hM ua
  have va := invAllocated_save_input hs hsize ua
  refine WP.seq (WP.mono (invAllocated_body_ok hsize hpr hT hL hR ha ma (by rw [va]; exact hX) hC)
    fun b ⟨kb,ub,lb,eb⟩ => ?_)
  have hb := ha.of_keepRegs kb (by decide)
  have sb := allocatedSaved_keep sa ub (by decide)
  refine WP.mono (allocatedRestore_ok hb (by omega_using [hsize]) sb) fun t ⟨kt,vt⟩ =>
    ⟨allocatedRestore_frame ka kb kt vt,?_,?_,?_⟩
  · intro x hx
    rw [kt.mem,ub x (fun w hw => hx w (List.mem_append_left _ hw)),ua x (hx (7800,32) (List.mem_append_right _ (by simp)))]
  · rw [kt.mem]; exact lb
  · rw [kt.mem,eb,va]

/-- Relational timing for the complete production inverse, including extra-register saves. -/
theorem invAllocated_inverse_relCT {base : Addr} {size X : Nat} [NeZero invAllocatedModulus]
    (hsize : 8192≤size) (hpr : IsPrime invAllocatedModulus) (hT : InvToM invAllocatedModulus)
    (hL : InvLay invAllocatedCfg size) (hR : UnitMod invAllocatedModulus (2^256))
    (hX : X<invAllocatedModulus) (hC : InvOk invAllocatedCfg invAllocatedModulus) :
    RelCT isa (fun s t => Scr s base size ∧ Scr t base size ∧ s.sp=t.sp ∧
      ModOkA invAllocatedCfg.M size invAllocatedModulus s.mem base ∧
      ModOkA invAllocatedCfg.M size invAllocatedModulus t.mem base ∧
      wordsVal s.mem base invAllocatedCfg.base 4=X ∧ wordsVal t.mem base invAllocatedCfg.base 4=X)
      inverse (AArch64.Taint.Agree (Taint.ofRegs [.x0])) := by
  let Pre := fun s t : State => Scr s base size ∧ Scr t base size ∧ s.sp=t.sp ∧
      ModOkA invAllocatedCfg.M size invAllocatedModulus s.mem base ∧
      ModOkA invAllocatedCfg.M size invAllocatedModulus t.mem base ∧
      wordsVal s.mem base invAllocatedCfg.base 4=X ∧ wordsVal t.mem base invAllocatedCfg.base 4=X
  have hpub : ∀ s t,Pre s t → AArch64.Taint.Agree (Taint.ofRegs [.x0]) s t := by
    intro s t hp
    refine ⟨hp.2.2.1,?_⟩
    intro r hr
    simp only [Taint.mem_ofRegs,List.mem_singleton] at hr
    subst r
    exact hp.1.x0.trans hp.2.1.x0.symm
  have hsave : RelCT isa Pre (.block saveExtra) Pre := by
    intro s t ts tt s' t' hp es et
    obtain ⟨_,_,xs,ks,us,_⟩ := allocatedSave_ok hp.1 (by omega_using [hsize])
    obtain ⟨_,_,xt,kt,ut,_⟩ := allocatedSave_ok hp.2.1 (by omega_using [hsize])
    obtain ⟨_,rfl⟩ := es.det xs
    obtain ⟨_,rfl⟩ := et.det xt
    refine ⟨invAllocated_save_ct _ _ _ _ _ _ trivial trivial (hpub s t hp) es et,
      hp.1.of_keepRegs ks (by simp),hp.2.1.of_keepRegs kt (by simp),
      ks.sp.trans (hp.2.2.1.trans kt.sp.symm),
      invAllocated_save_mod hp.1 hp.2.2.2.1 us,invAllocated_save_mod hp.2.1 hp.2.2.2.2.1 ut,?_,?_⟩
    · rw [invAllocated_save_input hp.1 hsize us]; exact hp.2.2.2.2.2.1
    · rw [invAllocated_save_input hp.2.1 hsize ut]; exact hp.2.2.2.2.2.2
  have hrestore : RelCT isa (AArch64.Taint.Agree (Taint.ofRegs [.x0])) (.block restoreExtra) (fun _ _ => True) := by
    intro s t ts tt s' t' hp es et
    exact ⟨invAllocated_restore_ct _ _ _ _ _ _ trivial trivial hp es et,trivial⟩
  have hfull : RelCT isa Pre inverse (fun _ _ => True) :=
    RelCT.seq hsave (RelCT.seq (invAllocated_body_relCT hsize hpr hT hL hR hX hC) hrestore)
  intro s t ts tt s' t' hp es et
  obtain ⟨trace,_⟩ := hfull _ _ _ _ _ _ hp es et
  obtain ⟨_,_,xs,ks,_,_,_⟩ := invAllocated_inverse_ok hsize hpr hT hL hR hp.1 hp.2.2.2.1
    (by rw [hp.2.2.2.2.2.1]; exact hX) hC
  obtain ⟨_,_,xt,kt,_,_,_⟩ := invAllocated_inverse_ok hsize hpr hT hL hR hp.2.1 hp.2.2.2.2.1
    (by rw [hp.2.2.2.2.2.2]; exact hX) hC
  obtain ⟨_,rfl⟩ := es.det xs
  obtain ⟨_,rfl⟩ := et.det xt
  refine ⟨trace,ks.sp.trans (hp.2.2.1.trans kt.sp.symm),?_⟩
  intro r hr
  simp only [Taint.mem_ofRegs,List.mem_singleton] at hr
  subst r
  rw [ks.gpr _ (by decide),kt.gpr _ (by decide)]
  exact hp.1.x0.trans hp.2.1.x0.symm

end VG.Proof.Weierstrass.AArch64

end

end

/-! ### `Ecdsa.Verify.AArch64.Verified`, which only this module used -/

section

/-! ### `Ecdsa.Verify.AArch64.AllocatedPointsTiming`, which this module and modules that import it used -/

section

/-! ### `Ecdsa.Verify.AArch64.JointFinishTiming`, which this module and modules that import it used -/

section

/-! ### `Weierstrass.AArch64.AllocatedJointPairedTiming`, which only this module used -/

section

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64
open VG VG.AArch64 VG.Impl.Weierstrass.AArch64
open VG.Proof.Mont.AArch64 Spec.Weierstrass

/-- Attach the point invariant and preserved counter to a field-level timing proof. -/
theorem allocatedJointPair_stage {c : Joint.Cfg} {C : Curve} {base : Addr} {size j : Nat}
    {Core : Point C → State → Prop} {A B : Point C} {code : Prog isa} {rs : List Reg} {W : List (Nat × Nat)}
    (h19 : Reg.x19∉rs)
    (hw : ∀ s, Core A s → s.gpr .x19=BitVec.ofNat 64 j →
      WP isa code s fun t => AllocatedFrame rs base W s t ∧ Core B t)
    (ht : ∀ E,RelCT isa (fun s t =>
      FieldPair c.K.M base size C.p (·∈jointSlots c) (jointLive c) E s t ∧
      Core A s ∧ Core A t ∧ s.gpr .x19=BitVec.ofNat 64 j ∧ t.gpr .x19=BitVec.ofNat 64 j)
      code (fun s t => ∃ E',FieldPair c.K.M base size C.p (·∈jointSlots c) (jointLive c) E' s t)) :
    RelCT isa (JointPair c C base size Core A j) code (JointPair c C base size Core B j) := by
  intro s t ts tt s' t' ⟨⟨E,hp⟩,cs,ct,ps,pt⟩ es et
  obtain ⟨he,hp'⟩ := ht E _ _ _ _ _ _ ⟨hp,cs,ct,ps,pt⟩ es et
  obtain ⟨_,_,xs,ks,cs'⟩ := hw s cs ps
  obtain ⟨_,_,xt,kt,ct'⟩ := hw t ct pt
  obtain ⟨_,rfl⟩ := Exec.det es xs
  obtain ⟨_,rfl⟩ := Exec.det et xt
  exact ⟨he,hp',cs',ct',(ks.regs.gpr _ h19).trans ps,
    (kt.regs.gpr _ h19).trans pt⟩

theorem allocatedJointPair_digits {c : Joint.Cfg} {o : Joint.Ops} {C : Curve} {base : Addr}
    {size u v j : Nat} {rs : List Reg} {W : List (Nat × Nat)} {Core : Point C → State → Prop} {P Q A : Point C}
    (hC : Law C) (hQ : onCurve C Q=true) (hA : onCurve C A=true) (hj : j<257)
    (hw : AllocatedJointOpsOk c o C base rs W Core P Q u v) (ht : JointOpsTiming c o C base size Core) :
    RelCT isa (JointPair c C base size Core A j) (Joint.digits c o)
      (JointPair c C base size Core (add (add A (FastNaf.point C Q 5 v j)) (FastNaf.point C P c.gw u j)) j) := by
  apply RelCT.seq (allocatedJointPair_stage hw.counter (fun s hs h19 => hw.peer A j s hj hA hs h19) (ht.peer A j hj))
  exact allocatedJointPair_stage hw.counter (fun s hs h19 => hw.generator _ j s hj
    (hC.onCurve_add hA (FastNaf.onCurve_point hC hQ 5 v j)) hs h19) (ht.generator _ j hj)

theorem allocatedJointPair_step {c : Joint.Cfg} {o : Joint.Ops} {C : Curve} {base : Addr}
    {size u v j : Nat} {rs : List Reg} {W : List (Nat × Nat)} {Core : Point C → State → Prop} {P Q : Point C}
    (hC : Law C) (hP : onCurve C P=true) (hQ : onCurve C Q=true) (hj : j<256)
    (hw : AllocatedJointOpsOk c o C base rs W Core P Q u v) (ht : JointOpsTiming c o C base size Core)
    (hc : ConstantTime isa (fun _ => True) (AArch64.Taint.Agree (Taint.ofRegs [.x19])) (.block [decCounter])) :
    RelCT isa (JointPair c C base size Core (jointPoint P Q u v (j+1) c.gw) (j+1))
      (Joint.step c o) (JointPair c C base size Core (jointPoint P Q u v j c.gw) j) := by
  have hA := jointPoint_curve hC hP hQ u v (j+1) c.gw
  apply RelCT.seq (jointPair_counter hw.keep hj hc)
  apply RelCT.seq (allocatedJointPair_stage hw.counter (fun s hs _ => hw.double _ s hA hs) (ht.double _ j))
  simpa only [jointPoint_step hC hP hQ (gw:=c.gw)] using
    allocatedJointPair_digits hC hQ (hC.onCurve_add hA hA) (by omega_using [hj] : j<257) hw ht

theorem allocatedJointPair_run {c : Joint.Cfg} {o : Joint.Ops} {C : Curve} {base : Addr}
    {size u v : Nat} {rs : List Reg} {W : List (Nat × Nat)} {Core : Point C → State → Prop} {P Q : Point C}
    (hC : Law C) (hP : onCurve C P=true) (hQ : onCurve C Q=true)
    (hu : u<2^256) (hv : v<2^256)
    (hw : AllocatedJointOpsOk c o C base rs W Core P Q u v) (ht : JointOpsTiming c o C base size Core)
    (hc : ConstantTime isa (fun _ => True) (AArch64.Taint.Agree (Taint.ofRegs [.x19])) (.block [decCounter])) :
    RelCT isa (JointPair c C base size Core .infinity 256) (Joint.run c o)
      (JointPair c C base size Core (add (mul u P) (mul v Q)) 0) := by
  have seed := allocatedJointPair_digits (j:=256) (A:=.infinity) hC hQ rfl (by decide) hw ht
  have he := jointPoint_step hC hP hQ u v 256 c.gw
  rw [jointPoint_top P Q hu hv c.gw] at he
  change add (add .infinity (FastNaf.point C Q 5 v 256))
    (FastNaf.point C P c.gw u 256)=jointPoint P Q u v 256 c.gw at he
  rw [he] at seed
  have out := jointRun_relCT (c:=c) (o:=o)
    (fun j => JointPair c C base size Core (jointPoint P Q u v j c.gw) j)
    (fun _ _ _ h => ⟨h.2.2.2.1,h.2.2.2.2⟩) seed
    (fun j hj => allocatedJointPair_step hC hP hQ hj hw ht hc)
  simpa only [jointPoint_zero (gw:=c.gw)] using out

end VG.Proof.Weierstrass.AArch64

end

end

/-! ### `Weierstrass.AArch64.FastNafTiming`, which only this module used -/

section

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64
open VG VG.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64 VG.Proof.Mont.AArch64 VG.Proof.Mont
open VG.Proof.Ed25519.AArch64 (read_x)

def fastPrepPublic : List Reg := [.x0,.x5,.x6,.x7,.x8,.x9,.x10,.x11,.x12,.x13,.x20]

structure FastPrepChecks (K : WinCfg) (src w : Nat) : Prop where
  init : ConstantTime isa (fun _ => True) (AArch64.Taint.Agree (Taint.ofRegs [.x0]))
    (.block (Impl.Weierstrass.AArch64.FastNaf.init K src w ++ Impl.Weierstrass.AArch64.FastNaf.clear K))
  step : ConstantTime isa (fun _ => True) (AArch64.Taint.Agree (Taint.ofRegs fastPrepPublic))
    (Impl.Weierstrass.AArch64.FastNaf.step w)

structure FastPrepPair (base : Addr) (size bits w k j : Nat) (s t : State) : Prop where
  left : FastPrepState base size bits w k j s
  right : FastPrepState base size bits w k j t
  sp : s.sp=t.sp

theorem FastPrepPair.public {base : Addr} {size bits w k j : Nat} {s t : State}
    (h : FastPrepPair base size bits w k j s t) : AArch64.Taint.Agree (Taint.ofRegs fastPrepPublic) s t := by
  have hv := nafVal5_inj (h.left.value.trans h.right.value.symm)
  refine ⟨h.sp,?_⟩
  intro r hr
  simp only [Taint.mem_ofRegs,fastPrepPublic,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.left.scr.x0.trans h.right.scr.x0.symm
  · exact hv.1
  · exact hv.2.1
  · exact hv.2.2.1
  · exact hv.2.2.2.1
  · exact hv.2.2.2.2
  · exact h.left.mask.trans h.right.mask.symm
  · exact h.left.sign.trans h.right.sign.symm
  · exact h.left.zero.trans h.right.zero.symm
  · exact h.left.one.trans h.right.one.symm
  · exact h.left.ptr.trans h.right.ptr.symm

theorem fastPrepStep_relCT {K : WinCfg} {src w : Nat} (hw : FastNaf.Width w) (hc : FastPrepChecks K src w)
    {base : Addr} {size k j : Nat} (hb : K.bits+264≤size) (hj : j<257)
    (hv : FastNaf.residual w k j≤2^256) :
    RelCT isa (FastPrepPair base size K.bits w k j) (Impl.Weierstrass.AArch64.FastNaf.step w)
      (fun s t => FastPrepPair base size K.bits w k (fastNextIndex w k j) s t ∧
        (s.gpr .x19=0 ↔ FastNaf.residual w k (fastNextIndex w k j)=0) ∧
        (t.gpr .x19=0 ↔ FastNaf.residual w k (fastNextIndex w k j)=0)) := by
  intro s t ts tt s' t' hp es et
  obtain ⟨_,_,xs,is,ks,_,zs⟩ := fastStep_ok hp.left hw hb hj hv
  obtain ⟨_,_,xt,it,kt,_,zt⟩ := fastStep_ok hp.right hw hb hj hv
  obtain ⟨_,rfl⟩ := Exec.det es xs
  obtain ⟨_,rfl⟩ := Exec.det et xt
  exact ⟨hc.step _ _ _ _ _ _ trivial trivial hp.public es et,
    ⟨is,it,ks.sp.trans (hp.sp.trans kt.sp.symm)⟩,zs,zt⟩

theorem fastCount_eval {s : State} {n : Nat} (h : s.gpr .x19=0 ↔ n=0) :
    eval (.nonzero .x .x19) s=some (decide (n≠0)) := by
  by_cases hn : n=0
  · simp only [eval,read_x,h.mpr hn,hn,ne_eq,not_true_eq_false,decide_false]
    rfl
  · simp only [eval,read_x,Option.some.injEq,ne_eq,hn,not_false_eq_true,decide_true,bne_iff_ne]
    exact fun hz => hn (h.mp hz)

theorem fastPrepLoop_relCT {K : WinCfg} {src w : Nat} (hw : FastNaf.Width w) (hc : FastPrepChecks K src w)
    {base : Addr} {size k : Nat} (hb : K.bits+264≤size) (hk : k<2^256) :
    RelCT isa (FastPrepPair base size K.bits w k 0)
      (.loop (Impl.Weierstrass.AArch64.FastNaf.step w) (.nonzero .x .x19)) (fun _ _ => True) := by
  let I := fun n s t => ∃ j,j<257 ∧ n=257-j ∧ FastPrepPair base size K.bits w k j s t
  have step : ∀ n,RelCT isa (I n) (Impl.Weierstrass.AArch64.FastNaf.step w) (fun s t =>
      eval (.nonzero .x .x19) s=eval (.nonzero .x .x19) t ∧
      (eval (.nonzero .x .x19) s=some false → True) ∧
      (eval (.nonzero .x .x19) s=some true → ∃ m<n,I m s t)) := by
    intro n s t ts tt s' t' ⟨j,hj,hn,hp⟩ es et
    have hv : FastNaf.residual w k j≤2^256 := Nat.le_trans
      (FastNaf.residual_bound w (Nat.le_of_lt hk) (j:=j) (by omega_using [hj]))
      (Nat.pow_le_pow_right (by decide) (by omega_using []))
    obtain ⟨he,ip,zs,zt⟩ := fastPrepStep_relCT hw hc hb hj hv _ _ _ _ _ _ hp es et
    refine ⟨he,by rw [fastCount_eval zs,fastCount_eval zt],fun _ => trivial,fun hcnd => ?_⟩
    have hz : FastNaf.residual w k (fastNextIndex w k j)≠0 := by
      rw [fastCount_eval zs] at hcnd
      exact of_decide_eq_true (Option.some.inj hcnd)
    have hj' : fastNextIndex w k j<257 := by
      by_contra h
      exact hz (FastNaf.residual_zero_ge hk (by omega_using [h]))
    refine ⟨257-fastNextIndex w k j,?_,fastNextIndex w k j,hj',rfl,ip⟩
    have := fastNextIndex_gt hw k j
    omega_using [hn, hj', this]
  exact (RelCT.loop I step 257).mono (fun _ _ h => ⟨0,by decide,rfl,h⟩) (fun _ _ h => h)

theorem fastPrep_relCT (K : WinCfg) {w : Nat} (hw : FastNaf.Width w)
    {base : Addr} {size src : Nat} (hsrc : src+32≤size) (hsrc8 : src%8=0)
    (hbits : K.bits<4096) (hbits8 : K.bits%8=0) (hb : K.bits+264≤size) (hc : FastPrepChecks K src w) :
    RelCT isa (fun s t => Scr s base size ∧ Scr t base size ∧ s.sp=t.sp ∧
      wordsVal s.mem base src 4=wordsVal t.mem base src 4)
      (Impl.Weierstrass.AArch64.FastNaf.prep K src w) (fun _ _ => True) := by
  intro s t ts tt s' t' hp es et
  have hi : RelCT isa (fun a b => Scr a base size ∧ Scr b base size ∧ a.sp=b.sp ∧
      wordsVal a.mem base src 4=wordsVal s.mem base src 4 ∧ wordsVal b.mem base src 4=wordsVal s.mem base src 4)
      (.block (Impl.Weierstrass.AArch64.FastNaf.init K src w ++ Impl.Weierstrass.AArch64.FastNaf.clear K))
      (FastPrepPair base size K.bits w (wordsVal s.mem base src 4) 0) := by
    intro a b ta tb a' b' hab ea eb
    obtain ⟨_,_,xa,ia,ka,_⟩ := fastSetup_ok K hw hab.1 hsrc hsrc8 hbits hbits8 hb
    obtain ⟨_,_,xb,ib,kb,_⟩ := fastSetup_ok K hw hab.2.1 hsrc hsrc8 hbits hbits8 hb
    obtain ⟨_,rfl⟩ := Exec.det ea xa
    obtain ⟨_,rfl⟩ := Exec.det eb xb
    rw [hab.2.2.2.1] at ia
    rw [hab.2.2.2.2] at ib
    have pub : AArch64.Taint.Agree (Taint.ofRegs [.x0]) a b := by
      refine ⟨hab.2.2.1,?_⟩
      intro r hr; simp only [Taint.mem_ofRegs,List.mem_singleton] at hr; subst r
      exact hab.1.x0.trans hab.2.1.x0.symm
    exact ⟨hc.init _ _ _ _ _ _ trivial trivial pub ea eb,ia,ib,ka.sp.trans (hab.2.2.1.trans kb.sp.symm)⟩
  exact (RelCT.seq hi (fastPrepLoop_relCT hw hc hb (wordsVal_lt ..))) _ _ _ _ _ _
    ⟨hp.1,hp.2.1,hp.2.2.1,rfl,hp.2.2.2.symm⟩ es et

end VG.Proof.Weierstrass.AArch64

end

end

/-! ### `Ecdsa.Verify.AArch64.CachedChecks`, which this module and modules that import it used -/

section

/-! ## `NafChecks` -/

@[expose] public section

/-! ## `CachedChecks` -/

section

namespace VG.Proof.Ecdsa.Verify.AArch64
open VG VG.AArch64 VG.Proof.Weierstrass.AArch64

theorem cachedAdd_checks : CachedField.Checks where
  zero := by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> jac_field_ct
  copyP := by jac_field_ct
  copyQ := by jac_field_ct
  head := by
    dsimp only [CachedField.ops]
    exact Forward.ArithmeticCachedHead.ct
  tail := by
    dsimp only [CachedField.ops]
    exact Forward.ArithmeticJacTail.ct
  double := by
    dsimp only [CachedField.ops]
    jac_field_ct
  infinity := by jac_field_ct

end VG.Proof.Ecdsa.Verify.AArch64

end

end

end

/-! ### `Ecdsa.Verify.AArch64.AllocatedCachedDigitTiming`, which only this module used -/

section

/-! ### `Weierstrass.AArch64.CachedDigitTiming`, which this module and modules that import it used -/

section

/-! ### `Weierstrass.AArch64.CachedEntryTiming`, which only this module used -/

section

/-! ### `Weierstrass.AArch64.CachedLoadTiming`, which only this module used -/

section

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64.CachedField
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Proof.Mont VG.Proof.Mont.AArch64 Spec.Weierstrass

abbrev lookupCode := Naf.digitIndex++CachedJac.load++Jacobian.publicEntry K

theorem lookupFields_ok {base : Addr} {size : Nat} {b : BitVec 8} {C : Curve}
    {Sl : Nat → Prop} (hL : Lay K.M size Sl) (hAl : Aligned K.M Sl) (hsize : 6512≤size)
    {V : List Nat} {E : Nat → Fe C} {s : State} (hi : Inv K.M base size C.p Sl V E s)
    (h2 : s.gpr .x2=b.setWidth 64)
    (ha : 1≤(nafMagnitude b+1)/2) (ha8 : (nafMagnitude b+1)/2≤8)
    (hD : ∀ x∈entryWrites,Sl x)
    (hT : ∀ x∈[(Jacobian.tablePt K ((nafMagnitude b+1)/2)).x,
      (Jacobian.tablePt K ((nafMagnitude b+1)/2)).y,(Jacobian.tablePt K ((nafMagnitude b+1)/2)).z,
      6000+64*((nafMagnitude b+1)/2-1),6032+64*((nafMagnitude b+1)/2-1)],x∈V) :
    WP isa (.block lookupCode) s fun t =>
      ProgKeep K.M base entryWrites s t ∧
      Inv K.M base size C.p Sl (entryLive V) (tmv C K.M.n base t) t ∧
      (tmv C K.M.n base t K.E.x,tmv C K.M.n base t K.E.y,tmv C K.M.n base t K.E.z)=
        (E (Jacobian.tablePt K ((nafMagnitude b+1)/2)).x,
         E (Jacobian.tablePt K ((nafMagnitude b+1)/2)).y,E (Jacobian.tablePt K ((nafMagnitude b+1)/2)).z) ∧
      tmv C K.M.n base t 5400=E (6000+64*((nafMagnitude b+1)/2-1)) ∧
      tmv C K.M.n base t 5432=E (6032+64*((nafMagnitude b+1)/2-1)) := by
  rw [lookupCode,List.append_assoc,WP.block_append_iff]
  refine WP.mono (nafIndex_ok h2) fun u ⟨u2,ku⟩ => ?_
  refine WP.mono (entryLoadFields_ok hL hAl hsize (hi.of_keeps ku (by decide)) u2 ha ha8 hD hT)
    fun t ⟨kt,it,vt,v2,v3⟩ => ⟨?_,it,vt,v2,v3⟩
  exact (keeps_prog ku (by
    intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp [clob])).trans kt

theorem lookup_relCT {base : Addr} {size : Nat} {b : BitVec 8} {C : Curve}
    {Sl : Nat → Prop} (hL : Lay K.M size Sl) (hAl : Aligned K.M Sl) (hsize : 6512≤size)
    {V : List Nat} {E : Nat → Fe C}
    (ha : 1≤(nafMagnitude b+1)/2) (ha8 : (nafMagnitude b+1)/2≤8)
    (hD : ∀ x∈entryWrites,Sl x)
    (hT : ∀ x∈[(Jacobian.tablePt K ((nafMagnitude b+1)/2)).x,
      (Jacobian.tablePt K ((nafMagnitude b+1)/2)).y,(Jacobian.tablePt K ((nafMagnitude b+1)/2)).z,
      6000+64*((nafMagnitude b+1)/2-1),6032+64*((nafMagnitude b+1)/2-1)],x∈V)
    (hct : ConstantTime isa (fun _ => True) (AArch64.Taint.Agree (Taint.ofRegs [.x0,.x2])) (.block lookupCode)) :
    RelCT isa (fun s t => FieldPair K.M base size C.p Sl V E s t ∧
      s.gpr .x2=b.setWidth 64 ∧ t.gpr .x2=b.setWidth 64) (.block lookupCode)
      (fun s t => ∃ E',FieldPair K.M base size C.p Sl (entryLive V) E' s t) := by
  let a := (nafMagnitude b+1)/2
  let p := Jacobian.tablePt K a
  let F := fun x => if x=K.E.x then E p.x else if x=K.E.y then E p.y else if x=K.E.z then E p.z
    else if x=5400 then E (6000+64*(a-1)) else E (6032+64*(a-1))
  apply fieldWrite_relCT (F:=F) hL hct
  · intro s t hp ps pt
    refine ⟨hp.sp,fun r hr => ?_⟩
    simp only [Taint.mem_ofRegs,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · exact hp.left.scr.x0.trans hp.right.scr.x0.symm
    · exact ps.trans pt.symm
  · exact hD
  · intro x hx
    simp only [entryLive,entryWrites,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
    grind
  · intro s hi hp
    refine WP.mono (lookupFields_ok hL hAl hsize hi hp ha ha8 hD hT) fun t ⟨hk,it,vt,v2,v3⟩ => ⟨_,hk,it,?_⟩
    intro x _ hx
    simp only [entryWrites,List.mem_cons,List.not_mem_nil,or_false] at hx
    simp only [Prod.mk.injEq] at vt
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · simpa only [F,ite_true] using vt.1
    · simpa only [F,show K.E.y≠K.E.x by decide,ite_false,ite_true] using vt.2.1
    · simpa only [F,show K.E.z≠K.E.x by decide,show K.E.z≠K.E.y by decide,ite_false,ite_true] using vt.2.2
    · simpa only [F,show 5400≠K.E.x by decide,show 5400≠K.E.y by decide,show 5400≠K.E.z by decide,ite_false,ite_true] using v2
    · simpa only [F,show 5432≠K.E.x by decide,show 5432≠K.E.y by decide,show 5432≠K.E.z by decide,
        show (5432:Nat)≠5400 by decide,ite_false] using v3

end VG.Proof.Weierstrass.AArch64.CachedField

end

end


@[expose] public section

namespace VG.Proof.Weierstrass.AArch64.CachedField
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Proof.Mont VG.Proof.Mont.AArch64 Spec.Weierstrass

structure EntryChecks : Prop where
  lookup : ConstantTime isa (fun _ => True) (AArch64.Taint.Agree (Taint.ofRegs [.x0,.x2]))
    (.block (lookupCode))
  sign : ConstantTime isa (fun _ => True) (AArch64.Taint.Agree (Taint.ofRegs [.x0,.x19]))
    (.block (Naf.signRead K))
  neg : FieldCT (.block (VG.Impl.Mont.AArch64.sub K.M K.E.y K.zero K.E.y))

theorem entry_relCT {C : Curve} {base : Addr} {size u v j : Nat}
    (hL : JointLayout cfg size) (hsize : 6512≤size)
    (hm : UnitMod C.p (2^(64*K.M.n)))
    (hj : j<257) (hmag : 1≤nafMagnitude (FastNaf.byte 5 v j)) (hmag15 : nafMagnitude (FastNaf.byte 5 v j)≤15)
    (hc : EntryChecks) {P : Point C} {E : Nat → Fe C} :
    RelCT isa (fun s t => FieldPair K.M base size C.p (·∈jointSlots cfg) (jointLive cfg) E s t ∧
      JointStable cfg C base P u v s ∧ JointStable cfg C base P u v t ∧
      s.gpr .x19=BitVec.ofNat 64 j ∧ t.gpr .x19=BitVec.ofNat 64 j ∧
      s.gpr .x2=(FastNaf.byte 5 v j).setWidth 64 ∧ t.gpr .x2=(FastNaf.byte 5 v j).setWidth 64)
      (CachedJac.entry K)
      (fun s t => ∃ E', FieldPair K.M base size C.p (·∈jointSlots cfg) (entryLive (jointLive cfg)) E' s t) := by
  let a := (nafMagnitude (FastNaf.byte 5 v j)+1)/2
  have ha : 1≤a := by dsimp [a]; omega_using [hmag]
  have ha8 : a≤8 := by dsimp [a]; omega_using [hmag15]
  have hD := entry_slots
  have hT := entrySources_live ha ha8
  have load := lookup_relCT (base:=base) (E:=E) (b:=FastNaf.byte 5 v j)
    hL.lay hL.aligned hsize ha ha8 hD hT hc.lookup
  have load' : RelCT isa (fun s t => FieldPair K.M base size C.p (·∈jointSlots cfg) (jointLive cfg) E s t ∧
      JointStable cfg C base P u v s ∧ JointStable cfg C base P u v t ∧
      s.gpr .x19=BitVec.ofNat 64 j ∧ t.gpr .x19=BitVec.ofNat 64 j ∧
      s.gpr .x2=(FastNaf.byte 5 v j).setWidth 64 ∧ t.gpr .x2=(FastNaf.byte 5 v j).setWidth 64)
      (.block (lookupCode))
      (fun s t => ∃ E', FieldPair K.M base size C.p (·∈jointSlots cfg) (entryLive (jointLive cfg)) E' s t ∧
        JointStable cfg C base P u v s ∧ JointStable cfg C base P u v t ∧
        s.gpr .x19=BitVec.ofNat 64 j ∧ t.gpr .x19=BitVec.ofNat 64 j) := by
    intro s t ts tt s' t' ⟨hp,ss,st,s19,t19,s2,t2⟩ es et
    obtain ⟨he,E',pair⟩ := load _ _ _ _ _ _ ⟨hp,s2,t2⟩ es et
    obtain ⟨_,_,xs,ks,_,_,_,_⟩ := lookupFields_ok hL.lay hL.aligned hsize hp.left s2 ha ha8 hD hT
    obtain ⟨_,_,xt,kt,_,_,_,_⟩ := lookupFields_ok hL.lay hL.aligned hsize hp.right t2 ha ha8 hD hT
    obtain ⟨_,rfl⟩ := Exec.det es xs
    obtain ⟨_,rfl⟩ := Exec.det et xt
    exact ⟨he,E',pair,
      ss.keep (ks.mono entry_work) (fun r hr => by have := hL.stableBounds r hr; have := hp.left.scr.nowrap; omega_arith) hL.stableSep,
      st.keep (kt.mono entry_work) (fun r hr => by have := hL.stableBounds r hr; have := hp.right.scr.nowrap; omega_arith) hL.stableSep,
      (ks.gpr _ (x19_not_clob _)).trans s19,(kt.gpr _ (x19_not_clob _)).trans t19⟩
  rw [CachedJac.entry]
  apply RelCT.seq load'
  apply RelCT.exists_
  intro E'
  have sign : RelCT isa (fun s t => FieldPair K.M base size C.p (·∈jointSlots cfg) (entryLive (jointLive cfg)) E' s t ∧
      JointStable cfg C base P u v s ∧ JointStable cfg C base P u v t ∧
      s.gpr .x19=BitVec.ofNat 64 j ∧ t.gpr .x19=BitVec.ofNat 64 j)
      (.block (Naf.signRead K))
      (fun s t => FieldPair K.M base size C.p (·∈jointSlots cfg) (entryLive (jointLive cfg)) E' s t ∧
        s.gpr .x3=BitVec.ofNat 64 (nafNegative (FastNaf.byte 5 v j)).toNat ∧
        t.gpr .x3=BitVec.ofNat 64 (nafNegative (FastNaf.byte 5 v j)).toNat) := by
    intro s t ts tt s' t' ⟨hp,ss,st,s19,t19⟩ es et
    obtain ⟨_,_,xs,vs,ks⟩ := nafSignRead_ok hp.left.scr (by decide) (by change 1824+j<size; omega_using [hsize, hj]) s19 (ss.peer.bits j hj)
    obtain ⟨_,_,xt,vt,kt⟩ := nafSignRead_ok hp.right.scr (by decide) (by change 1824+j<size; omega_using [hsize, hj]) t19 (st.peer.bits j hj)
    obtain ⟨_,rfl⟩ := Exec.det es xs
    obtain ⟨_,rfl⟩ := Exec.det et xt
    have pub : AArch64.Taint.Agree (Taint.ofRegs [.x0,.x19]) s t := by
      refine ⟨hp.sp,fun r hr => ?_⟩
      simp only [Taint.mem_ofRegs,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl
      · exact hp.left.scr.x0.trans hp.right.scr.x0.symm
      · exact s19.trans t19.symm
    exact ⟨hc.sign _ _ _ _ _ _ trivial trivial pub es et,
      ⟨hp.left.of_keeps ks (by decide),hp.right.of_keeps kt (by decide),ks.sp.trans (hp.sp.trans kt.sp.symm)⟩,vs,vt⟩
  apply RelCT.seq sign
  apply RelCT.ite
  · intro s t ⟨_,s3,t3⟩
    change some (s.read .x .x3 != 0)=some (t.read .x .x3 != 0)
    rw [VG.Proof.Ed25519.AArch64.read_x,VG.Proof.Ed25519.AArch64.read_x,s3,t3]
  · have op := fprogB_relCT (base:=base) (V:=entryLive (jointLive cfg)) (E:=E') hL.lay hL.aligned (callOf_small (Nat.le_of_eq hL.n)) hm
      [FOp.sub K.E.y K.zero K.E.y] hc.neg (by decide +kernel) (by decide +kernel)
    exact op.mono (fun _ _ h => h.1.1) (fun _ _ h => ⟨_,h.sub (fun _ hx => List.mem_cons_of_mem _ hx)⟩)
  · intro s t ts tt s' t' ⟨⟨hp,_,_⟩,_⟩ es et
    have hs : s'=s ∧ ts=[] := by cases es with | block he => simp only [execBlock,Option.some.injEq,Prod.mk.injEq] at he; exact ⟨he.1.symm,he.2.symm⟩
    have ht : t'=t ∧ tt=[] := by cases et with | block he => simp only [execBlock,Option.some.injEq,Prod.mk.injEq] at he; exact ⟨he.1.symm,he.2.symm⟩
    rcases hs with ⟨rfl,rfl⟩
    rcases ht with ⟨rfl,rfl⟩
    exact ⟨rfl,_,hp⟩

end VG.Proof.Weierstrass.AArch64.CachedField

end

end


@[expose] public section

namespace VG.Proof.Weierstrass.AArch64.CachedField
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Proof.Mont VG.Proof.Mont.AArch64 Spec.Weierstrass
open VG.Proof.Ed25519.AArch64 (read_x)

structure DigitChecks : Prop where
  entry : EntryChecks
  add : Checks
  copy : FieldCT (.block (copyPt K.M.n K.R K.D))
  digit : ConstantTime isa (fun _ => True) (AArch64.Taint.Agree (Taint.ofRegs [.x0,.x19]))
    (.block (Naf.digitRead K))

end VG.Proof.Weierstrass.AArch64.CachedField

end

end

/-! ## `AllocatedCachedTiming` -/

@[expose] public section

section

namespace VG.Proof.Ecdsa.Verify.AArch64.Allocated
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass
open VG.Impl.Weierstrass.AArch64 VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 Spec.Weierstrass
open CachedField

theorem cachedAdd_relCT (raw : RawCorrect) {base : Addr}
    (hm : UnitMod C.p (2^(64*K.M.n)))
    {V : List Nat} {E : Nat → Fe C} (hInputs : ∀ x∈CachedField.inputs,x∈V)
    (hOne : K.one<C.p) (hc : CachedField.Checks) :
    RelCT isa (FieldPair K.M base 8192 C.p Sl V E)
      (CachedJac.add K VG.Impl.Ecdsa.Verify.AArch64.P256Allocated.cachedOps)
      (fun s t => ∃ E', FieldPair K.M base 8192 C.p Sl ([K.D.x,K.D.y,K.D.z]++V) E' s t) := by
  let hL := JointLayout.layout.lay
  let hAl := JointLayout.layout.aligned
  have ke : K=CachedField.K := rfl
  have hA : RcbApart K.S K.R K.E K.D := ⟨by decide,by decide⟩
  have hSl : ∀x∈rcbW K.S K.D++rcbR K.S K.R K.E,Sl x := by decide +kernel
  have hV : ∀ x∈rcbR K.S K.R K.E,x∈V := fun x hx => hInputs x (List.mem_append_left _ hx)
  have os : ∀ x∈[K.D.x,K.D.y,K.D.z], Sl x := by
    intro x hx; apply hSl x
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [rcbW]
  have pv : ∀ x∈[K.R.x,K.R.y,K.R.z], x∈V := by
    intro x hx; apply hV x
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [rcbR]
  have qv : ∀ x∈[K.E.x,K.E.y,K.E.z], x∈V := by
    intro x hx; apply hV x
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [rcbR]
  rw [CachedJac.add]
  apply fieldBranch_relCT hL hAl hm (pv _ (by simp)) (hc.zero _ (by decide))
  · intro _
    exact (copyPoint_relCT hL hAl os qv hc.copyQ).mono (fun _ _ h => h) (fun _ _ h => ⟨_,h⟩)
  · intro _
    apply fieldBranch_relCT hL hAl hm (qv _ (by simp)) (hc.zero _ (by decide))
    · intro _
      exact (copyPoint_relCT hL hAl os pv hc.copyP).mono (fun _ _ h => h) (fun _ _ h => ⟨_,h⟩)
    · intro _
      have hh : RelCT isa (FieldPair K.M base 8192 C.p Sl V E) VG.Impl.Ecdsa.Verify.AArch64.P256Allocated.cachedOps.head
          (FieldPair K.M base 8192 C.p Sl (validAfter head V) (runOps head E)) := by
        dsimp only [VG.Impl.Ecdsa.Verify.AArch64.P256Allocated.cachedOps]
        exact field_all_relCT raw Proof.P256.VerifyAllocated.CachedHead.caseProof (by decide)
          (by decide +kernel) (readsOk_mono reads_head hInputs) Proof.P256.VerifyAllocated.CachedHead_ct
      apply RelCT.seq hh
      have oldV : ∀ x∈V, x∈validAfter head V :=
        fun x hx => (mem_validAfter _ _).mpr (Or.inl hx)
      have subV : ∀ x∈[K.D.x,K.D.y,K.D.z]++V, x∈[K.D.x,K.D.y,K.D.z]++validAfter head V := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact List.mem_append_left _ hx
        · exact List.mem_append_right _ (oldV x hx)
      apply fieldBranch_relCT hL hAl hm (a:=K.S.t3) (by
        rw [mem_validAfter]; right; decide +kernel) (hc.zero _ (by decide))
      · intro _
        apply fieldBranch_relCT hL hAl hm (a:=K.S.t5) (by
          rw [mem_validAfter]; right; decide +kernel) (hc.zero _ (by decide))
        · intro _
          have hdA : RcbApart K.S K.R K.R K.D := ⟨hA.nodup,fun x hx => hA.apart x (rcbR_self_mem _ _ _ hx)⟩
          have hdSl : ∀ x∈rcbW K.S K.D ++ rcbR K.S K.R K.R, Sl x := by
            intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hSl x (List.mem_append_left _ hx)
            · exact hSl x (List.mem_append_right _ (rcbR_self_mem _ _ _ hx))
          have hv : ∀ x∈rcbR K.S K.R K.R, x∈validAfter head V :=
            fun x hx => oldV x (hV x (rcbR_self_mem _ _ _ hx))
          have hd := Forward.field_outputs_relCT (base:=base) (E:=runOps head E) hL hAl (callOf_small (by decide)) hm hdA hdSl hv (by
            change FieldCT (VG.Impl.P256.VerifyDouble.double K.M K.S K.R K.D)
            rw [ke]
            simpa only [CachedField.ops] using hc.double)
          dsimp only [VG.Impl.Ecdsa.Verify.AArch64.P256Allocated.cachedOps,VG.Impl.Ecdsa.Verify.AArch64.P256Joint.cachedOps]
          exact hd.mono (fun _ _ h => h) (fun _ _ h => ⟨_,h.sub subV⟩)
        · intro _
          exact (infinity_relCT hL hAl os hOne hc.infinity).mono
            (fun _ _ h => h) (fun _ _ h => ⟨_,h.sub subV⟩)
      · intro _
        have ht : RelCT isa
            (FieldPair K.M base 8192 C.p Sl (validAfter head V) (runOps head E))
            VG.Impl.Ecdsa.Verify.AArch64.P256Allocated.cachedOps.tail
            (FieldPair K.M base 8192 C.p Sl ([K.D.x,K.D.y,K.D.z]++V)
              (runOps (head++tail) E)) := by
          have hr := readsOk_mono reads_full hInputs
          rw [readsOk_append,Bool.and_eq_true] at hr
          dsimp only [VG.Impl.Ecdsa.Verify.AArch64.P256Allocated.cachedOps]
          have ht := field_all_relCT raw Proof.P256.VerifyAllocated.JacTail.caseProof (by decide)
            (base:=base) (E:=runOps head E) (by decide +kernel) hr.2 Proof.P256.VerifyAllocated.JacTail_ct
          rw [runOps_append]
          exact ht.mono (fun _ _ h => h) (fun _ _ h => h.sub (by
            intro x hx
            rw [mem_validAfter]
            rcases List.mem_append.mp hx with hx | hx
            · exact Or.inr (out_tail x hx)
            · exact Or.inl ((mem_validAfter _ _).mpr (Or.inl hx))))
        exact ht.mono (fun _ _ h => h) (fun _ _ h => ⟨_,h⟩)


end VG.Proof.Ecdsa.Verify.AArch64.Allocated

end

/-! ## `AllocatedCachedDigitTiming` -/

section

namespace VG.Proof.Ecdsa.Verify.AArch64.Allocated
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 Spec.Weierstrass
open VG.Proof.Ed25519.AArch64 (read_x)
open CachedField

theorem cachedSum_relCT (raw : RawCorrect) {base : Addr}
    (hm : UnitMod C.p (2^(64*K.M.n))) (hOne : K.one<C.p)
    (hc : Checks) (hcopy : FieldCT (.block (copyPt 4 K.R K.D))) {E : Nat → Fe C} :
    RelCT isa (FieldPair K.M base 8192 C.p (·∈jointSlots cfg) (entryLive (jointLive cfg)) E)
      (.seq (CachedJac.add K VG.Impl.Ecdsa.Verify.AArch64.P256Allocated.cachedOps) (.block (copyPt 4 K.R K.D)))
      (fun s t => ∃ E',FieldPair K.M base 8192 C.p (·∈jointSlots cfg) (jointLive cfg) E' s t) := by
  let hL := JointLayout.layout
  have ha := cachedAdd_relCT raw (base:=base) (E:=E) (V:=entryLive (jointLive cfg)) hm
    (by decide +kernel) hOne hc
  apply RelCT.seq ha
  apply RelCT.exists_
  intro E'
  have cp := copyPoint_relCT (base:=base) (E:=E') hL.lay hL.aligned
    (o:=K.R) (q:=K.D) (V:=[K.D.x,K.D.y,K.D.z]++entryLive (jointLive cfg))
    (by decide +kernel) (by decide +kernel) hcopy
  exact cp.mono (fun _ _ h => h) (fun _ _ h => ⟨_,h.sub (by
    intro x hx
    exact List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ hx))))⟩)

theorem cachedDigitInline_relCT (raw : RawCorrect) {base : Addr} {u v j : Nat}
    (hm : UnitMod C.p (2^(64*K.M.n))) (hOne : K.one<C.p)
    (hj : j<257) (hc : DigitChecks)
    {P : Point C} {E : Nat → Fe C} :
    RelCT isa (fun s t => FieldPair K.M base 8192 C.p (·∈jointSlots cfg) (jointLive cfg) E s t ∧
      JointStable cfg C base P u v s ∧ JointStable cfg C base P u v t ∧
      s.gpr .x19=BitVec.ofNat 64 j ∧ t.gpr .x19=BitVec.ofNat 64 j)
      (CachedJac.digit K VG.Impl.Ecdsa.Verify.AArch64.P256Allocated.cachedOps)
      (fun s t => ∃ E', FieldPair K.M base 8192 C.p (·∈jointSlots cfg) (jointLive cfg) E' s t) := by
  let hL := JointLayout.layout
  have digit : RelCT isa (fun s t => FieldPair K.M base 8192 C.p (·∈jointSlots cfg) (jointLive cfg) E s t ∧
      JointStable cfg C base P u v s ∧ JointStable cfg C base P u v t ∧
      s.gpr .x19=BitVec.ofNat 64 j ∧ t.gpr .x19=BitVec.ofNat 64 j)
      (.block (Naf.digitRead K))
      (fun s t => FieldPair K.M base 8192 C.p (·∈jointSlots cfg) (jointLive cfg) E s t ∧
      JointStable cfg C base P u v s ∧ JointStable cfg C base P u v t ∧
      s.gpr .x19=BitVec.ofNat 64 j ∧ t.gpr .x19=BitVec.ofNat 64 j ∧
      s.gpr .x2=(FastNaf.byte 5 v j).setWidth 64 ∧ t.gpr .x2=(FastNaf.byte 5 v j).setWidth 64) := by
    intro s t ts tt s' t' ⟨hp,cs,ct,ps,pt⟩ es et
    obtain ⟨_,_,xs,vs,ks⟩ := nafRead_ok hp.left.scr (by decide) (by change 1824+j<8192; omega_using [hj]) ps (cs.peer.bits j hj) .x2
    obtain ⟨_,_,xt,vt,kt⟩ := nafRead_ok hp.right.scr (by decide) (by change 1824+j<8192; omega_using [hj]) pt (ct.peer.bits j hj) .x2
    obtain ⟨_,rfl⟩ := Exec.det es xs
    obtain ⟨_,rfl⟩ := Exec.det et xt
    have pub : AArch64.Taint.Agree (Taint.ofRegs [.x0,.x19]) s t := by
      refine ⟨hp.sp,fun r hr => ?_⟩
      simp only [Taint.mem_ofRegs,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl
      · exact hp.left.scr.x0.trans hp.right.scr.x0.symm
      · exact ps.trans pt.symm
    refine ⟨hc.digit _ _ _ _ _ _ trivial trivial pub es et,
      ⟨hp.left.of_keeps ks (by decide),hp.right.of_keeps kt (by decide),ks.sp.trans (hp.sp.trans kt.sp.symm)⟩,
      cs.of_mem ks.mem,ct.of_mem kt.mem,
      (ks.gpr _ (by decide)).trans ps,(kt.gpr _ (by decide)).trans pt,vs,vt⟩
  rw [CachedJac.digit]
  apply RelCT.seq digit
  apply RelCT.ite
  · intro s t ⟨_,_,_,_,_,s2,t2⟩
    change some (s.read .x .x2 != 0) = some (t.read .x .x2 != 0)
    rw [read_x,read_x,s2,t2]
  · intro s t ts tt s' t' ⟨⟨hp,cs,ct,s19,t19,s2,t2⟩,hn⟩ es et
    have anz : FastNaf.magnitude 5 v j≠0 := by
      intro hz
      have hb : FastNaf.byte 5 v j=0 := (FastNaf.byte_zero_iff 5 v j).mpr hz
      change some (s.read .x .x2 != 0)=some true at hn
      rw [read_x,s2,hb] at hn
      contradiction
    have entry := entry_relCT (base:=base) (P:=P) (E:=E) (u:=u) (v:=v)
      hL (by omega_using []) hm hj
      (by rw [magnitude_byte]; omega_using [anz]) (by rw [magnitude_byte]; exact FastNaf.magnitude_le (Or.inl rfl) v j) hc.entry
    have add := fun E' => cachedSum_relCT raw (base:=base) (E:=E') hm hOne hc.add hc.copy
    exact (RelCT.seq entry (RelCT.exists_ add)) _ _ _ _ _ _
      ⟨hp,cs,ct,s19,t19,s2,t2⟩ es et
  · intro s t ts tt s' t' ⟨⟨hp,_,_,_,_,_,_⟩,_⟩ es et
    have hs : s'=s ∧ ts=[] := by cases es with | block he => simp only [execBlock,Option.some.injEq,Prod.mk.injEq] at he; exact ⟨he.1.symm,he.2.symm⟩
    have ht : t'=t ∧ tt=[] := by cases et with | block he => simp only [execBlock,Option.some.injEq,Prod.mk.injEq] at he; exact ⟨he.1.symm,he.2.symm⟩
    rcases hs with ⟨rfl,rfl⟩
    rcases ht with ⟨rfl,rfl⟩
    exact ⟨rfl,_,hp⟩


theorem cachedDigit_relCT (raw : RawCorrect) {base : Addr} {u v j : Nat}
    (hm : UnitMod C.p (2^(64*K.M.n))) (hOne : K.one<C.p)
    (hj : j<257) (hc : DigitChecks)
    {P : Point C} {E : Nat → Fe C} :
    RelCT isa (fun s t => FieldPair K.M base 8192 C.p (·∈jointSlots cfg) (jointLive cfg) E s t ∧
      JointStable cfg C base P u v s ∧ JointStable cfg C base P u v t ∧
      s.gpr .x19=BitVec.ofNat 64 j ∧ t.gpr .x19=BitVec.ofNat 64 j)
      VG.Impl.Ecdsa.Verify.AArch64.P256Allocated.cachedDigit
      (fun s t => ∃ E', FieldPair K.M base 8192 C.p (·∈jointSlots cfg) (jointLive cfg) E' s t) := by
  apply AllocatedCall.call_relCT
  · intro s₁ s₂ t₁ t₂ h₁ h₂ sy₁ sy₂ ⟨h,c₁,c₂,j₁,j₂⟩
    exact ⟨allocatedFieldPair_stable h₁ h₂ sy₁ sy₂ h,c₁.of_mem h₁.mem,c₂.of_mem h₂.mem,
      (h₁.gpr _ allocatedRegs_x19).trans j₁,(h₂.gpr _ allocatedRegs_x19).trans j₂⟩
  · intro s₁ s₂ t₁ t₂ h₁ h₂ sy₁ sy₂ ⟨E',h⟩
    exact ⟨E',allocatedFieldPair_stable h₁ h₂ sy₁ sy₂ h⟩
  · exact cachedDigitInline_relCT raw hm hOne hj hc


end VG.Proof.Ecdsa.Verify.AArch64.Allocated

end

end

end

/-! ### `Weierstrass.AArch64.FastNaf9Timing`, which only this module used -/

section

/-! The width-nine recoder's constant time. -/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64
open VG VG.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64 VG.Proof.Mont.AArch64 VG.Proof.Mont
open VG.Proof.Ed25519.AArch64 (read_x)

structure FastPrep9Checks (K : WinCfg) (src : Nat) : Prop where
  init : ConstantTime isa (fun _ => True) (AArch64.Taint.Agree (Taint.ofRegs [.x0]))
    (.block (Impl.Weierstrass.AArch64.FastNaf.init K src 9 ++ Impl.Weierstrass.AArch64.FastNaf.clear9 K))
  step : ConstantTime isa (fun _ => True) (AArch64.Taint.Agree (Taint.ofRegs fastPrepPublic))
    Impl.Weierstrass.AArch64.FastNaf.step9

structure FastPrep9Pair (base : Addr) (size bits k j : Nat) (s t : State) : Prop where
  left : FastPrep9State base size bits k j s
  right : FastPrep9State base size bits k j t
  sp : s.sp=t.sp

theorem FastPrep9Pair.public {base : Addr} {size bits k j : Nat} {s t : State}
    (h : FastPrep9Pair base size bits k j s t) : AArch64.Taint.Agree (Taint.ofRegs fastPrepPublic) s t := by
  have hv := nafVal5_inj (h.left.value.trans h.right.value.symm)
  refine ⟨h.sp,?_⟩
  intro r hr
  simp only [Taint.mem_ofRegs,fastPrepPublic,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.left.scr.x0.trans h.right.scr.x0.symm
  · exact hv.1
  · exact hv.2.1
  · exact hv.2.2.1
  · exact hv.2.2.2.1
  · exact hv.2.2.2.2
  · exact h.left.mask.trans h.right.mask.symm
  · exact h.left.sign.trans h.right.sign.symm
  · exact h.left.zero.trans h.right.zero.symm
  · exact h.left.one.trans h.right.one.symm
  · exact h.left.ptr.trans h.right.ptr.symm

theorem fastPrep9Step_relCT {K : WinCfg} {src : Nat} (hc : FastPrep9Checks K src)
    {base : Addr} {size k j : Nat} (hb : K.bits+520≤size) (hj : j<257)
    (hv : FastNaf.residual 9 k j≤2^256) :
    RelCT isa (FastPrep9Pair base size K.bits k j) Impl.Weierstrass.AArch64.FastNaf.step9
      (fun s t => FastPrep9Pair base size K.bits k (fastNext9 k j) s t ∧
        (s.gpr .x19=0 ↔ FastNaf.residual 9 k (fastNext9 k j)=0) ∧
        (t.gpr .x19=0 ↔ FastNaf.residual 9 k (fastNext9 k j)=0)) := by
  intro s t ts tt s' t' hp es et
  obtain ⟨_,_,xs,is,ks,_,zs⟩ := fastStep9_ok hp.left hb hj hv
  obtain ⟨_,_,xt,it,kt,_,zt⟩ := fastStep9_ok hp.right hb hj hv
  obtain ⟨_,rfl⟩ := Exec.det es xs
  obtain ⟨_,rfl⟩ := Exec.det et xt
  exact ⟨hc.step _ _ _ _ _ _ trivial trivial hp.public es et,
    ⟨is,it,ks.sp.trans (hp.sp.trans kt.sp.symm)⟩,zs,zt⟩

theorem fastPrep9Loop_relCT {K : WinCfg} {src : Nat} (hc : FastPrep9Checks K src)
    {base : Addr} {size k : Nat} (hb : K.bits+520≤size) (hk : k<2^256) :
    RelCT isa (FastPrep9Pair base size K.bits k 0)
      (.loop Impl.Weierstrass.AArch64.FastNaf.step9 (.nonzero .x .x19)) (fun _ _ => True) := by
  let I := fun n s t => ∃ j,j<257 ∧ n=257-j ∧ FastPrep9Pair base size K.bits k j s t
  have step : ∀ n,RelCT isa (I n) Impl.Weierstrass.AArch64.FastNaf.step9 (fun s t =>
      eval (.nonzero .x .x19) s=eval (.nonzero .x .x19) t ∧
      (eval (.nonzero .x .x19) s=some false → True) ∧
      (eval (.nonzero .x .x19) s=some true → ∃ m<n,I m s t)) := by
    intro n s t ts tt s' t' ⟨j,hj,hn,hp⟩ es et
    have hv : FastNaf.residual 9 k j≤2^256 := Nat.le_trans
      (FastNaf.residual_boundB 9 (Nat.le_of_lt hk) (j:=j) (by omega_using [hj]))
      (Nat.pow_le_pow_right (by decide) (by omega_using []))
    obtain ⟨he,ip,zs,zt⟩ := fastPrep9Step_relCT hc hb hj hv _ _ _ _ _ _ hp es et
    refine ⟨he,by rw [fastCount_eval zs,fastCount_eval zt],fun _ => trivial,fun hcnd => ?_⟩
    have hz : FastNaf.residual 9 k (fastNext9 k j)≠0 := by
      rw [fastCount_eval zs] at hcnd
      exact of_decide_eq_true (Option.some.inj hcnd)
    have hj' : fastNext9 k j<257 := by
      by_contra h
      exact hz (FastNaf.residual_zero_ge hk (by omega_using [h]))
    refine ⟨257-fastNext9 k j,?_,fastNext9 k j,hj',rfl,ip⟩
    have : j<fastNext9 k j := by unfold fastNext9; split <;> omega_using []
    omega_using [hn, hj', this]
  exact (RelCT.loop I step 257).mono (fun _ _ h => ⟨0,by decide,rfl,h⟩) (fun _ _ h => h)

theorem fastPrep9_relCT (K : WinCfg)
    {base : Addr} {size src : Nat} (hsrc : src+32≤size) (hsrc8 : src%8=0)
    (hbits : K.bits<4096) (hbits8 : K.bits%8=0) (hb : K.bits+520≤size) (hc : FastPrep9Checks K src) :
    RelCT isa (fun s t => Scr s base size ∧ Scr t base size ∧ s.sp=t.sp ∧
      wordsVal s.mem base src 4=wordsVal t.mem base src 4)
      (Impl.Weierstrass.AArch64.FastNaf.prep9 K src) (fun _ _ => True) := by
  intro s t ts tt s' t' hp es et
  have hi : RelCT isa (fun a b => Scr a base size ∧ Scr b base size ∧ a.sp=b.sp ∧
      wordsVal a.mem base src 4=wordsVal s.mem base src 4 ∧ wordsVal b.mem base src 4=wordsVal s.mem base src 4)
      (.block (Impl.Weierstrass.AArch64.FastNaf.init K src 9 ++ Impl.Weierstrass.AArch64.FastNaf.clear9 K))
      (FastPrep9Pair base size K.bits (wordsVal s.mem base src 4) 0) := by
    intro a b ta tb a' b' hab ea eb
    obtain ⟨_,_,xa,ia,ka,_⟩ := fastSetup9_ok K hab.1 hsrc hsrc8 hbits hbits8 hb
    obtain ⟨_,_,xb,ib,kb,_⟩ := fastSetup9_ok K hab.2.1 hsrc hsrc8 hbits hbits8 hb
    obtain ⟨_,rfl⟩ := Exec.det ea xa
    obtain ⟨_,rfl⟩ := Exec.det eb xb
    rw [hab.2.2.2.1] at ia
    rw [hab.2.2.2.2] at ib
    have pub : AArch64.Taint.Agree (Taint.ofRegs [.x0]) a b := by
      refine ⟨hab.2.2.1,?_⟩
      intro r hr; simp only [Taint.mem_ofRegs,List.mem_singleton] at hr; subst r
      exact hab.1.x0.trans hab.2.1.x0.symm
    exact ⟨hc.init _ _ _ _ _ _ trivial trivial pub ea eb,ia,ib,ka.sp.trans (hab.2.2.1.trans kb.sp.symm)⟩
  exact (RelCT.seq hi (fastPrep9Loop_relCT hc hb (wordsVal_lt ..))) _ _ _ _ _ _
    ⟨hp.1,hp.2.1,hp.2.2.1,rfl,hp.2.2.2.symm⟩ es et

end VG.Proof.Weierstrass.AArch64

end

end


/-! ## `JointChecks` -/

@[expose] public section

section

namespace VG.Proof.Ecdsa.Verify.AArch64
open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64
open VG.Proof.Weierstrass.AArch64 VG.Impl.Weierstrass.AArch64

theorem jointMixed_checks : JointMixedChecks P256Joint.cfg.K P256Joint.cfg.K.R
    P256Joint.cfg.K.E P256Joint.cfg.K.D where
  zero := by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl <;> jac_field_ct
  copyQ := by jac_field_ct
  init := by jac_field_ct
  head := Forward.ArithmeticMixedHead.ct
  tail := Forward.ArithmeticMixedTail.ct
  double := by jac_field_ct
  infinity := by jac_field_ct

theorem jointFixed_checks : JointFixedChecks P256Joint.cfg where
  lookup := VG.Taint.constantTime (A:=taintS [P256Joint.cfg.tsym]) (Taint.ofRegs [.x0,.x2,.x3])
    (fun _ _ _ _ h => h) (by taint_decide)
  sign := by jac_reg_ct [.x0,.x19]
  neg := by jac_field_ct
  read := by jac_reg_ct [.x0,.x19]
  mixed := jointMixed_checks
  copy := by jac_field_ct

theorem jointGPrep_checks : FastPrep9Checks P256Joint.cfg.G (p256.sl U) where
  init := by jac_reg_ct [.x0]
  step := by jac_reg_ct [.x0,.x5,.x6,.x7,.x8,.x9,.x10,.x11,.x12,.x13,.x20]

theorem jointQPrep_checks : FastPrepChecks P256Joint.cfg.K (p256.sl V) 5 where
  init := by jac_reg_ct [.x0]
  step := by jac_reg_ct [.x0,.x5,.x6,.x7,.x8,.x9,.x10,.x11,.x12,.x13,.x20]

theorem cachedDigit_checks : CachedField.DigitChecks where
  entry := { lookup := by jac_reg_ct [.x0,.x2]
             sign := by jac_reg_ct [.x0,.x19]
             neg := by jac_field_ct }
  add := cachedAdd_checks
  copy := by jac_field_ct
  digit := by jac_reg_ct [.x0,.x19]

end VG.Proof.Ecdsa.Verify.AArch64

end

/-! ## `AllocatedRunTiming` -/

section

namespace VG.Proof.Ecdsa.Verify.AArch64.Allocated
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Impl.Ecdsa.Verify.AArch64 VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 Spec.Weierstrass

theorem allocatedOps_timing (raw : RawCorrect) {base T : Addr} {P Q : Point C} {u v : Nat}
    (hm : UnitMod C.p (2^(64*K.M.n))) (hC : Law C) (hOne : K.one<C.p) :
    JointOpsTiming cfg P256Allocated.ops C base 8192
      (JointCore cfg C base 8192 Q u v (JointGenerator cfg C base 8192 P T)) where
  double := by
    intro A j E
    dsimp only [P256Allocated.ops]
    have h := fieldWP_relCT (base:=base) (V:=jointLive cfg) (V':=jointLive cfg) (E:=E)
      Proof.P256.EcdhDouble.Certificate.ct fun _ hi =>
        WP.mono (double_field_ok hi) fun _ ⟨hk,it⟩ => ⟨it,hk.regs.sp⟩
    exact h.mono (fun _ _ h => h.1) (fun _ _ h => ⟨_,h⟩)
  peer := by
    intro A j hj E
    exact (cachedDigit_relCT raw (base:=base) (E:=E) hm hOne hj cachedDigit_checks).mono
      (fun _ _ h => ⟨h.1,h.2.1.stable,h.2.2.1.stable,h.2.2.2⟩) (fun _ _ h => h)
  generator := by
    intro A j hj E
    exact fixedDigit_relCT raw hC hm hOne hj jointFixed_checks

theorem allocatedRun_timing (raw : RawCorrect) {base T : Addr} {P Q : Point C} {u v : Nat}
    (hm : UnitMod C.p (2^(64*K.M.n))) (hC : Law C) (ha : AM3 C)
    (hOne : K.one<C.p) (hP : onCurve C P=true) (hQ : onCurve C Q=true)
    (hu : u<2^256) (hv : v<2^256) :
    RelCT isa (JointPair cfg C base 8192
      (JointCore cfg C base 8192 Q u v (JointGenerator cfg C base 8192 P T)) .infinity 256)
      (Joint.run cfg P256Allocated.ops)
      (JointPair cfg C base 8192
        (JointCore cfg C base 8192 Q u v (JointGenerator cfg C base 8192 P T))
        (add (mul u P) (mul v Q)) 0) :=
  allocatedJointPair_run hC hP hQ hu hv (ops_ok raw hC ha hm hOne hP hQ)
    (allocatedOps_timing raw hm hC hOne) (by jac_reg_ct [.x19])

end VG.Proof.Ecdsa.Verify.AArch64.Allocated

end

/-! ## `JointRunTiming` -/

/-! ## `JointFinishTiming` -/

section

namespace VG.Proof.Ecdsa.Verify.AArch64
open VG VG.AArch64 VG.Impl.Weierstrass.AArch64 VG.Impl.Ecdsa.AArch64
open VG.Impl.Ecdsa.Verify.AArch64 VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 Spec.Weierstrass
open VG.Proof.Ecdsa.AArch64 VG.Proof.Ecdh.AArch64
open P256Joint

theorem jointFinish_relCT (hc : CfgOk p256) (hC : Law p256.C)
    {base T : Addr} {P Q A : Point p256.C} {u v j : Nat} :
    RelCT isa (JointPair cfg p256.C base 8192
      (JointCore cfg p256.C base 8192 Q u v (JointGenerator cfg p256.C base 8192 P T)) A j)
      (Jacobian.jacFinish cfg.K) (AArch64.Taint.Agree (Taint.ofRegs [.x0])) := by
  intro s t ts tt s' t' ⟨⟨E,hp⟩,cs,ct,_,_⟩ es et
  have hm : UnitMod p256.C.p (2^(64*cfg.K.M.n)) := unitMod_pow_two hc.p_odd _
  have one : cfg.K.one<p256.C.p := Nat.mod_lt _ (by have := hc.p_ge; omega_using [this])
  have hone : toM p256.C.p (2^(64*cfg.K.M.n)) cfg.K.one=1 := toM_cmont hc.toBaseCfgOk 1
  obtain ⟨_,_,xs,ks,us,ms,ls,rs⟩ := jointFinish_ok (jacLay hc rfl) rfl (jacAligned p256 rfl)
    hm hC one hone (by decide) cs
  obtain ⟨_,_,xt,kt,ut,mt,lt,rt⟩ := jointFinish_ok (jacLay hc rfl) rfl (jacAligned p256 rfl)
    hm hC one hone (by decide) ct
  obtain ⟨_,rfl⟩ := Exec.det es xs
  obtain ⟨_,rfl⟩ := Exec.det et xt
  refine ⟨jointFinish_ct _ _ _ _ _ _ trivial trivial hp.public es et,
    ks.sp.trans (hp.sp.trans kt.sp.symm),fun r hr => ?_⟩
  simp only [Taint.mem_ofRegs,List.mem_singleton] at hr
  subst hr
  rw [ks.gpr _ (by decide),kt.gpr _ (by decide)]
  exact hp.left.scr.x0.trans hp.right.scr.x0.symm

end VG.Proof.Ecdsa.Verify.AArch64

end

end

end

/-! ### `P256.VerifyTable.Timing`, which only this module used -/

section

/-! The co-Z table's timing: its addresses and loop depend on the scratch
pointer alone, so runs from field environments that agree keep them
agreeing. -/

@[expose] public section

namespace VG.Proof.P256.VerifyTable
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64
open Spec.Weierstrass
open VG.Proof.Ed25519.AArch64 (read_x)

theorem start_ct : ConstantTime isa (fun _ => True) (AArch64.Taint.Agree (Taint.ofRegs [.x0]))
    (.block Impl.P256.VerifyTable.start) :=
  VG.Taint.constantTime (A:=taint) (Taint.ofRegs [.x0]) (fun _ _ _ _ h => h) (by taint_decide)

theorem swap_ct : ConstantTime isa (fun _ => True) (AArch64.Taint.Agree (Taint.ofRegs [.x0]))
    (.block Impl.P256.VerifyTable.swap) :=
  VG.Taint.constantTime (A:=taint) (Taint.ofRegs [.x0]) (fun _ _ _ _ h => h) (by taint_decide)

theorem finish_ct : ConstantTime isa (fun _ => True) (AArch64.Taint.Agree (Taint.ofRegs [.x0]))
    (.block Impl.P256.VerifyTable.finish) :=
  VG.Taint.constantTime (A:=taint) (Taint.ofRegs [.x0]) (fun _ _ _ _ h => h) (by taint_decide)

theorem inc_ct : ConstantTime isa (fun _ => True) (AArch64.Taint.Agree (Taint.ofRegs [.x0]))
    (.block [.addImm .x .x19 .x19 1]) :=
  VG.Taint.constantTime (A:=taint) (Taint.ofRegs [.x0]) (fun _ _ _ _ h => h) (by taint_decide)

theorem store_ct : ConstantTime isa (fun _ => True) (AArch64.Taint.Agree (Taint.ofRegs [.x0,.x19]))
    (.block (Impl.P256.VerifyTable.storeEntry ++ ([.subImm .x .x4 .x19 8] : List Instr))) :=
  VG.Taint.constantTime (A:=taint) (Taint.ofRegs [.x0,.x19]) (fun _ _ _ _ h => h) (by taint_decide)

/-- A phase whose public registers are determined by its precondition. -/
theorem phase_relCT {c : Prog isa} {τ : VG.AArch64.Taint.T} {A B : State → Prop}
    (hct : ConstantTime isa (fun _ => True) (AArch64.Taint.Agree τ) c)
    (hw : ∀ s,A s → WP isa c s fun t => B t ∧ t.sp=s.sp)
    (hp : ∀ s t,A s → A t → s.sp=t.sp → AArch64.Taint.Agree τ s t) :
    RelCT isa (fun s t => A s ∧ A t ∧ s.sp=t.sp) c (fun s t => B s ∧ B t ∧ s.sp=t.sp) := by
  intro s t ts tt s' t' ⟨as,at',sp⟩ es et
  obtain ⟨_,_,xs,bs,ks⟩ := hw s as
  obtain ⟨_,_,xt,bt,kt⟩ := hw t at'
  obtain ⟨_,rfl⟩ := Exec.det es xs
  obtain ⟨_,rfl⟩ := Exec.det et xt
  exact ⟨hct _ _ _ _ _ _ trivial trivial (hp s t as at' sp) es et,bs,bt,ks.trans (sp.trans kt.symm)⟩

theorem agree0 {base : Addr} {s t : State} (hs : Scr s base 8192) (ht : Scr t base 8192)
    (sp : s.sp=t.sp) : AArch64.Taint.Agree (Taint.ofRegs [.x0]) s t := by
  refine ⟨sp,fun r hr => ?_⟩
  simp only [Taint.mem_ofRegs,List.mem_singleton] at hr
  subst hr
  exact hs.x0.trans ht.x0.symm

theorem agree19 {base : Addr} {s t : State} (hs : Scr s base 8192) (ht : Scr t base 8192)
    (sp : s.sp=t.sp) (h19 : s.gpr .x19=t.gpr .x19) :
    AArch64.Taint.Agree (Taint.ofRegs [.x0,.x19]) s t := by
  refine ⟨sp,fun r hr => ?_⟩
  simp only [Taint.mem_ofRegs,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl
  · exact hs.x0.trans ht.x0.symm
  · exact h19

section
variable {Sl : Nat → Prop} (layout : Lay M 8192 Sl) (aligned : Aligned M Sl)
  (hs : ∀ x∈buildSlots,Sl x)
include layout aligned hs

theorem loop_relCT {base : Addr} {F : Nat → Fe C} :
    RelCT isa (fun s t =>
        (Inv M base 8192 C.p Sl (Vl 0) F s ∧ s.gpr .x19=BitVec.ofNat 64 1) ∧
        (Inv M base 8192 C.p Sl (Vl 0) F t ∧ t.gpr .x19=BitVec.ofNat 64 1) ∧ s.sp=t.sp)
      (.loop Impl.P256.VerifyTable.step (.nonzero .x .x4))
      (fun s t => Inv M base 8192 C.p Sl (Vl 7) (loopEnv 7 F) s ∧
        Inv M base 8192 C.p Sl (Vl 7) (loopEnv 7 F) t ∧ s.sp=t.sp) := by
  let Ph (n : Nat) (s : State) : Prop :=
    Inv M base 8192 C.p Sl (Vl (6-n)) (loopEnv (6-n) F) s ∧ s.gpr .x19=BitVec.ofNat 64 (7-n)
  let I (n : Nat) (s t : State) : Prop := n≤6 ∧ Ph n s ∧ Ph n t ∧ s.sp=t.sp
  have step (n : Nat) : RelCT isa (I n) Impl.P256.VerifyTable.step fun s t =>
      isa.eval (.nonzero .x .x4) s=isa.eval (.nonzero .x .x4) t ∧
      (isa.eval (.nonzero .x .x4) s=some false →
        Inv M base 8192 C.p Sl (Vl 7) (loopEnv 7 F) s ∧
        Inv M base 8192 C.p Sl (Vl 7) (loopEnv 7 F) t ∧ s.sp=t.sp) ∧
      (isa.eval (.nonzero .x .x4) s=some true → ∃ m<n,I m s t) := by
    by_cases hn : n≤6
    swap
    · exact RelCT.of_false fun _ _ h => hn h.1
    let k := 6-n
    have hk : k≤6 := by omega_using []
    let A1 (s : State) : Prop :=
      Inv M base 8192 C.p Sl (Vl k) (loopEnv k F) s ∧ s.gpr .x19=BitVec.ofNat 64 (k+2)
    let A2 (s : State) : Prop :=
      Inv M base 8192 C.p Sl (Vl k) (runOps (ops false) (loopEnv k F)) s ∧
        s.gpr .x19=BitVec.ofNat 64 (k+2)
    let A3 (s : State) : Prop :=
      Inv M base 8192 C.p Sl (Vl (k+1)) (stepEnv (k+2) (loopEnv k F)) s ∧
        s.gpr .x19=BitVec.ofNat 64 (k+2) ∧ s.gpr .x4=BitVec.ofNat 64 (k+2)-8
    have r1 : RelCT isa (fun s t => Ph n s ∧ Ph n t ∧ s.sp=t.sp) (.block [.addImm .x .x19 .x19 1])
        (fun s t => A1 s ∧ A1 t ∧ s.sp=t.sp) := by
      refine phase_relCT inc_ct (fun s ⟨is,cs⟩ => ?_) (fun s t a b sp => agree0 a.1.scr b.1.scr sp)
      refine WP.mono (Proof.P256.EcdhJac.buildIncrement_ok s (m:=k+1) (by rw [cs]; congr 1; omega_using [hn]))
        fun t ⟨ct,kt⟩ => ⟨⟨is.of_keeps kt (by decide),ct⟩,kt.sp⟩
    have r2 : RelCT isa (fun s t => A1 s ∧ A1 t ∧ s.sp=t.sp) (Impl.P256.EcdhTable.program false)
        (fun s t => A2 s ∧ A2 t ∧ s.sp=t.sp) := by
      refine phase_relCT (Proof.P256.EcdhTable.Zaddu.ct) (fun s ⟨is,cs⟩ => ?_)
        (fun s t a b sp => agree0 a.1.scr b.1.scr sp)
      exact WP.mono (zaddu_ok layout aligned hs hk is) fun t ⟨kt,ct,it⟩ =>
        ⟨⟨it,ct.trans cs⟩,kt.regs.sp⟩
    have r3 : RelCT isa (fun s t => A2 s ∧ A2 t ∧ s.sp=t.sp)
        (.block (Impl.P256.VerifyTable.storeEntry ++ ([.subImm .x .x4 .x19 8] : List Instr)))
        (fun s t => A3 s ∧ A3 t ∧ s.sp=t.sp) := by
      refine phase_relCT store_ct (fun s ⟨is,cs⟩ => ?_)
        (fun s t a b sp => agree19 a.1.scr b.1.scr sp (a.2.trans b.2.symm))
      exact WP.mono (store_ok layout hs hk is cs) fun t ⟨kt,ct,xt,it⟩ => ⟨⟨it,ct,xt⟩,kt.regs.sp⟩
    have whole := RelCT.seq r1 (RelCT.seq r2 r3)
    refine (whole.mono (fun s t ⟨_,ps,pt,sp⟩ => ⟨ps,pt,sp⟩) fun s t ⟨⟨is,cs,xs⟩,⟨it,ct,xt⟩,sp⟩ => ?_)
    have hz (u : State) (xu : u.gpr .x4=BitVec.ofNat 64 (k+2)-8) :
        isa.eval (.nonzero .x .x4) u=some (decide (n≠0)) := by
      show some (u.read .x .x4 != 0)=_
      rw [read_x,xu]
      congr 1
      by_cases h : n=0
      · rw [decide_eq_false (Classical.not_not.mpr h)]
        have : k+2=8 := by omega
        rw [this]; rfl
      · rw [decide_eq_true h,bne_iff_ne,ne_eq]
        intro he
        have hh : BitVec.ofNat 64 (k+2) = (8 : BitVec 64) := by bv_omega_arith
        have he' := congrArg BitVec.toNat hh
        simp only [BitVec.toNat_ofNat,show (8 : BitVec 64).toNat=8 from rfl,
          Nat.mod_eq_of_lt (show k+2<2^64 by omega_using [])] at he'
        omega_using [h, he']
    have e7 : loopEnv (k+1) F=stepEnv (k+2) (loopEnv k F) := rfl
    refine ⟨by rw [hz s xs,hz t xt],fun hf => ?_,fun ht => ?_⟩
    · rw [hz s xs] at hf
      have h0 : n=0 := by
        by_contra h; rw [decide_eq_true h] at hf; cases hf
      have : k+1=7 := by omega
      rw [← e7,this] at is it
      exact ⟨is,it,sp⟩
    · rw [hz s xs] at ht
      have h0 : n≠0 := by
        intro h; rw [decide_eq_false (Classical.not_not.mpr h)] at ht; cases ht
      refine ⟨n-1,by omega_using [h0],by omega_using [hn],⟨?_,?_⟩,⟨?_,?_⟩,sp⟩
      · rw [show 6-(n-1)=k+1 by omega_using [hn, h0],e7]; exact is
      · rw [cs,show 7-(n-1)=k+2 by omega_using [hn, h0]]
      · rw [show 6-(n-1)=k+1 by omega_using [hn, h0],e7]; exact it
      · rw [ct,show 7-(n-1)=k+2 by omega_using [hn, h0]]
  exact (RelCT.loop I step 6).mono (fun s t ⟨⟨is,cs⟩,⟨it,ct⟩,sp⟩ =>
    ⟨by decide,⟨is,cs⟩,⟨it,ct⟩,sp⟩) fun _ _ h => h

/-- Runs of the build from one environment leak the same and reach one
environment. -/
theorem build_relCT {base : Addr} {E : Nat → Fe C} :
    RelCT isa (fun s t => Inv M base 8192 C.p Sl V0 E s ∧ Inv M base 8192 C.p Sl V0 E t ∧ s.sp=t.sp)
      Impl.P256.VerifyTable.build
      (fun s t => Inv M base 8192 C.p Sl (copiesV l4 (Vl 7)) (buildEnv E) s ∧
        Inv M base 8192 C.p Sl (copiesV l4 (Vl 7)) (buildEnv E) t ∧ s.sp=t.sp) := by
  unfold Impl.P256.VerifyTable.build
  have r1 := phase_relCT (A:=Inv M base 8192 C.p Sl V0 E)
    (B:=fun t => Inv M base 8192 C.p Sl (dsts 1 ++ copiesV l1 V0) (startEnv E) t ∧
      t.gpr .x19=BitVec.ofNat 64 1) start_ct
    (fun s is => WP.mono (start_ok layout aligned hs is) fun t ⟨kt,ct,it⟩ => ⟨⟨it,ct⟩,kt.regs.sp⟩)
    (fun s t a b sp => agree0 a.scr b.scr sp)
  have r2 := phase_relCT
    (A:=fun t => Inv M base 8192 C.p Sl (dsts 1 ++ copiesV l1 V0) (startEnv E) t ∧
      t.gpr .x19=BitVec.ofNat 64 1)
    (B:=fun t => Inv M base 8192 C.p Sl ([704,736,768,864,896,5400,5432] ++ dsts 1 ++ V0)
      (runOps (ops true) (startEnv E)) t ∧ t.gpr .x19=BitVec.ofNat 64 1) Proof.P256.EcdhTable.Dblu.ct
    (fun s ⟨is,cs⟩ => WP.mono (dblu_ok layout aligned hs is) fun t ⟨kt,ct,it⟩ =>
      ⟨⟨it,ct.trans cs⟩,kt.regs.sp⟩)
    (fun s t a b sp => agree0 a.1.scr b.1.scr sp)
  have r3 := phase_relCT
    (A:=fun t => Inv M base 8192 C.p Sl ([704,736,768,864,896,5400,5432] ++ dsts 1 ++ V0)
      (runOps (ops true) (startEnv E)) t ∧ t.gpr .x19=BitVec.ofNat 64 1)
    (B:=fun t => Inv M base 8192 C.p Sl (Vl 0) (dbluEnv E) t ∧ t.gpr .x19=BitVec.ofNat 64 1) swap_ct
    (fun s ⟨is,cs⟩ => WP.mono (swap_ok layout aligned hs is) fun t ⟨kt,ct,it⟩ =>
      ⟨⟨it,ct.trans cs⟩,kt.regs.sp⟩)
    (fun s t a b sp => agree0 a.1.scr b.1.scr sp)
  have r5 := phase_relCT (A:=Inv M base 8192 C.p Sl (Vl 7) (loopEnv 7 (dbluEnv E)))
    (B:=Inv M base 8192 C.p Sl (copiesV l4 (Vl 7)) (buildEnv E)) finish_ct
    (fun s is => WP.mono (finish_ok layout aligned hs is) fun t ⟨kt,it⟩ => ⟨it,kt.regs.sp⟩)
    (fun s t a b sp => agree0 a.scr b.scr sp)
  exact r1.seq (r2.seq (r3.seq ((loop_relCT layout aligned hs).seq r5)))

end

end VG.Proof.P256.VerifyTable

end

end

/-! ## `ArithmeticTableChecks` -/

-- Formerly `VerifiedGarbage/Proof/Weierstrass/AArch64/ArithmeticTableTiming.lean`, which only this module imported.

@[expose] public section

/-! ## `JointPrepTiming` -/

section

namespace VG.Proof.Ecdsa.Verify.AArch64
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64
open VG.Proof.Ecdsa.AArch64 Spec.Weierstrass

theorem jointPrep_trace {base : Addr} :
    RelCT isa (fun s t => Scr s base size ∧ Scr t base size ∧ s.sp=t.sp ∧
      sv p256 base s U=sv p256 base t U ∧ sv p256 base s V=sv p256 base t V)
      jointPrepProgram (fun _ _ => True) := by
  intro s t ts tt s' t' ⟨hs,ht,hsp,hu,hv⟩ es et
  cases es with | seq gs qs =>
    cases et with | seq gt qt =>
      have e9 : Joint.gPrep P256Joint.cfg (p256.sl U)=FastNaf.prep9 P256Joint.cfg.G (p256.sl U) := rfl
      rw [e9] at gs gt
      have hg := (fastPrep9_relCT P256Joint.cfg.G
        (by decide) (by decide) (by decide) (by decide) (by decide) jointGPrep_checks
        _ _ _ _ _ _ ⟨hs,ht,hsp,hu⟩ gs gt).1
      obtain ⟨_,_,xs,ps,ks,os⟩ := fastPrep9_ok P256Joint.cfg.G hs
        (src:=p256.sl U) (by decide) (by decide) (by decide) (by decide) (by decide)
      obtain ⟨_,_,xt,pt,kt,ot⟩ := fastPrep9_ok P256Joint.cfg.G ht
        (src:=p256.sl U) (by decide) (by decide) (by decide) (by decide) (by decide)
      obtain ⟨_,rfl⟩ := Exec.det gs xs
      obtain ⟨_,rfl⟩ := Exec.det gt xt
      have vs := os.wordsVal (d:=p256.sl V) (k:=4) (by decide) (by decide)
      have vt := ot.wordsVal (d:=p256.sl V) (k:=4) (by decide) (by decide)
      have hq := (fastPrep_relCT P256Joint.cfg.K (Or.inl rfl)
        (by decide) (by decide) (by decide) (by decide) (by decide) jointQPrep_checks
        _ _ _ _ _ _ ⟨ps.scr,pt.scr,ks.sp.trans (hsp.trans kt.sp.symm),vs.trans (hv.trans vt.symm)⟩ qs qt).1
      exact ⟨by rw [hg,hq],trivial⟩

theorem JointPrepPost.fields {base : Addr} {g : Reg → BitVec 64} {P : Point p256.C} {s t : State}
    (h : JointPrepPost base g P s t) :
    ∀ x∈winRo P256Joint.cfg.K,tmv p256.C 4 base t x=tmv p256.C 4 base s x := by
  intro x hx
  simp only [winRo,List.mem_cons,List.not_mem_nil,or_false] at hx
  have e : ∀ i<45,tmv p256.C 4 base t (p256.sl i)=tmv p256.C 4 base s (p256.sl i) :=
    fun i hi => by change toM _ _ (sv p256 base t i)=toM _ _ (sv p256 base s i); rw [h.same i hi]
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [e AP (by decide),e BM (by decide),e ZERO (by decide),e VG.Impl.Ecdh.AArch64.PX (by decide),e VG.Impl.Ecdh.AArch64.PY (by decide),
    e ONEP (by decide)]

end VG.Proof.Ecdsa.Verify.AArch64

end

/-! ## `JointGeneratorFrame` -/

section

namespace VG.Proof.Ecdsa.Verify.AArch64
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64
open VG.Proof.Ecdsa.AArch64 Spec.Weierstrass

theorem jointGenerator_unch {c : Joint.Cfg} {C : Curve} {base T : Addr} {size : Nat}
    {G : Point C} {s t : State} {W : List (Nat×Nat)} (h : JointGenerator c C base size G T s)
    (hu : Unch base W s.mem t.mem) (hrd : t.rd=s.rd) (hwr : t.wr=s.wr)
    (hsym : t.syms=s.syms) (hw : ∀ w∈W,w.1+w.2≤size) :
    JointGenerator c C base size G T t := by
  have wordeq (a i : Nat) (ha : 1≤a) (ha32 : a≤jointGRows c) (hi : i<8) :
      word t.mem (T+BitVec.ofNat 64 (128*(a-1))) (8*i)=
      word s.mem (T+BitVec.ofNat 64 (128*(a-1))) (8*i) := by
    apply Mem.readW_congr
    intro b hb
    have ho := h.outside a ha ha32 i hi b (by omega_using [hb])
    apply hu
    intro w hm; have := hw w hm; dsimp only [off]; exact Or.inr (by omega_using [ho, this])
  have val (a o : Nat) (ha : 1≤a) (ha32 : a≤jointGRows c) (ho : o=0 ∨ o=32) :
      wordsVal t.mem (T+BitVec.ofNat 64 (128*(a-1))) o 4=
      wordsVal s.mem (T+BitVec.ofNat 64 (128*(a-1))) o 4 := by
    apply wordsVal_of_words₂
    intro i hi
    rcases ho with rfl | rfl
    · simpa only [Nat.zero_add] using wordeq a i ha ha32 (by omega_using [hi])
    · have e := wordeq a (4+i) ha ha32 (by omega_using [hi])
      simpa only [Nat.mul_add] using e
  refine ⟨?_,?_,h.outside,?_,?_⟩
  · rw [hsym]; exact h.symbol
  · intro a ha ha32 i hi; rw [hrd,hwr]; exact h.read a ha ha32 i hi
  · intro a ha ha32; rw [val a 0 ha ha32 (by simp),val a 32 ha ha32 (by simp)]
    exact h.bounds a ha ha32
  · intro a ha ha32; rw [val a 0 ha ha32 (by simp),val a 32 ha ha32 (by simp)]
    exact h.point a ha ha32

end VG.Proof.Ecdsa.Verify.AArch64

end

/-! ## `JointBoundaryGenerator` -/

section

namespace VG.Proof.Ecdsa.Verify.AArch64
open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64
open VG.Proof.Ecdsa.AArch64 VG.Proof.Ecdh.AArch64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 Spec.Weierstrass

/-- Both original table preconditions refer to the same public static table. -/
theorem jointBoundary_generators (hc : CfgOk p256) (hC : Law p256.C)
    (hT : CombOkW p256.C 9 1 P256Joint.p256v.tbl P256Joint.p256v.start)
    {s₀ t₀ s t : State} (ps : VPreG s₀) (pt : VPreG t₀)
    (hb : JointBoundaryG s₀ t₀ s t) :
    JointGenerator P256Joint.cfg p256.C (s₀.gpr .x3) 8192 (G p256.C) (s₀.syms P256Joint.p256v.tsym) s ∧
    JointGenerator P256Joint.cfg p256.C (s₀.gpr .x3) 8192 (G p256.C) (s₀.syms P256Joint.p256v.tsym) t := by
  obtain ⟨pub,⟨gs,ms⟩,⟨gt,mt⟩,_⟩ := hb
  have bs : s₀.gpr .x3=t₀.gpr .x3 := pub.ptrs.2 .x3 (by decide)
  have ls := JointGenerator.of_pre hc hC hT ps.tbl rfl
  have rt := JointGenerator.of_pre hc hC hT pt.tbl rfl
  rw [←bs,←pub.table] at rt
  exact ⟨jointGenerator_unch ls ms.unch ms.rd ms.wr ms.syms (by simp),
    jointGenerator_unch rt mt.unch mt.rd mt.wr mt.syms (by simp)⟩

end VG.Proof.Ecdsa.Verify.AArch64

end

/-! ## `JointInputTiming` -/

section

namespace VG.Proof.Ecdsa.Verify.AArch64
open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64
open VG.Proof.Ecdsa.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64
open VG.Proof.Ecdh.AArch64 Spec.Weierstrass

/-- The original public verifier relation determines both joint scalars and the peer. -/
theorem jointBoundary_input (hc : CfgOk p256) (hC : Law p256.C)
    {s₀ t₀ s t : State} (h : JointBoundaryG s₀ t₀ s t) :
    JacWinPublic p256 (s₀.gpr .x3)
      (peerPt p256 (s₀.mem (s₀.gpr .x0)=4) (keyX p256 s₀) (keyY p256 s₀))
      (publicV p256 s₀) s t ∧
    sv p256 (s₀.gpr .x3) s U=publicU p256 s₀ ∧
    sv p256 (s₀.gpr .x3) t U=publicU p256 s₀ := by
  obtain ⟨pub,⟨g₁,m₁⟩,⟨g₂,m₂⟩,sp⟩ := h
  have peer := mid_peer_public pub m₁ m₂
  refine ⟨⟨⟨m₁.scr,⟨g₁,m₁.fixed⟩,m₁.px_lt,m₁.py_lt,m₁.peer_rep hc hC,mid_publicV m₁⟩,
    ⟨m₂.scr,⟨g₂,m₂.fixed⟩,m₂.px_lt,m₂.py_lt,?_,(mid_publicV m₂).trans pub.v.symm⟩,
    sp,peer.1,peer.2⟩,mid_publicU m₁,(mid_publicU m₂).trans pub.u.symm⟩
  rw [pub.peerPoint]
  exact m₂.peer_rep hc hC

end VG.Proof.Ecdsa.Verify.AArch64

end

/-! ## `JointPointsTiming` -/

/-! ## `AllocatedPointsTiming` -/

section

namespace VG.Proof.Ecdsa.Verify.AArch64.Allocated
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Ecdsa.AArch64 VG.Proof.Ecdh.AArch64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 Spec.Weierstrass

/-- After preparation and the co-Z table: one field environment, and each
run's table and frame. -/
def AllocatedTablePair (base : Addr) (P : Point p256.C) (u v : Nat) (a b s t : State) : Prop :=
  (∃ E,FieldPair cfg.K.M base 8192 p256.C.p (·∈jointSlots cfg) (jointLive cfg) E s t) ∧
  ∃ g₁ g₂ a' b',JointPrepPost base g₁ P a a' ∧ JointPrepPost base g₂ P b b' ∧
    AllocatedFrame Proof.P256.VerifyTable.regs base Proof.P256.VerifyTable.buildW a' s ∧
    AllocatedFrame Proof.P256.VerifyTable.regs base Proof.P256.VerifyTable.buildW b' t ∧
    s.syms=a'.syms ∧ t.syms=b'.syms ∧
    JointStable cfg p256.C base P u v s ∧ JointStable cfg p256.C base P u v t

theorem allocatedPrepTable_relCT (hc : CfgOk p256) (hC : Law p256.C) (hO : PrimeOrder p256.C)
    {base : Addr} {P : Point p256.C} {u v : Nat} {a b : State} (hP : onCurve p256.C P=true) :
    RelCT isa (fun s t => s=a ∧ t=b ∧ JacWinPublic p256 base P v s t ∧
      sv p256 base s U=u ∧ sv p256 base t U=u)
      (.seq jointPrepProgram Impl.P256.VerifyTable.build)
      (AllocatedTablePair base P u v a b) := by
  intro s t ts tt s' t' ⟨rfl,rfl,hp,us,ut⟩ es et
  obtain ⟨g₁,fs⟩ := hp.left.fixed
  obtain ⟨g₂,ft⟩ := hp.right.fixed
  cases es with | seq ps ws =>
    cases et with | seq pt wt =>
      have he := (jointPrep_trace _ _ _ _ _ _ ⟨hp.left.scr,hp.right.scr,hp.sp,
        us.trans ut.symm,hp.left.scalar.trans hp.right.scalar.symm⟩ ps pt).1
      obtain ⟨_,_,xs,is⟩ := jointPrepStage_ok hc hC hp.left.scr fs hp.left.px hp.left.py hp.left.rep
      obtain ⟨_,_,xt,it⟩ := jointPrepStage_ok hc hC hp.right.scr ft hp.right.px hp.right.py hp.right.rep
      obtain ⟨_,rfl⟩ := Exec.det ps xs
      obtain ⟨_,rfl⟩ := Exec.det pt xt
      have li : Inv Proof.P256.VerifyTable.M base 8192 Proof.P256.VerifyTable.C.p
          (·∈jointSlots cfg) Proof.P256.VerifyTable.V0 _ _ :=
        is.field.mono_sl fun x hx => List.mem_append_left _ (List.mem_append_left _ hx)
      have ri : Inv Proof.P256.VerifyTable.M base 8192 Proof.P256.VerifyTable.C.p
          (·∈jointSlots cfg) Proof.P256.VerifyTable.V0 (tmv p256.C 4 base _) _ :=
        (it.field.congr_env (fun x hx => (it.fields x hx).trans
          ((hp.fields x hx).symm.trans (is.fields x hx).symm))).mono_sl
          fun x hx => List.mem_append_left _ (List.mem_append_left _ hx)
      obtain ⟨hw,lb,rb,sp⟩ := Proof.P256.VerifyTable.build_relCT JointLayout.layout.lay
        JointLayout.layout.aligned build_slots _ _ _ _ _ _
        ⟨li,ri,is.keep.sp.trans (hp.sp.trans it.keep.sp.symm)⟩ ws wt
      obtain ⟨_,_,ys,ks,js⟩ := WP.mono_syms (buildStage_ok hc hC hO hP is)
        fun t h sy => (⟨h.1,h.2.2,sy⟩ : _ ∧ _ ∧ _)
      obtain ⟨_,_,yt,kt,jt⟩ := WP.mono_syms (buildStage_ok hc hC hO hP it)
        fun t h sy => (⟨h.1,h.2.2,sy⟩ : _ ∧ _ ∧ _)
      obtain ⟨_,rfl⟩ := Exec.det ws ys
      obtain ⟨_,rfl⟩ := Exec.det wt yt
      rw [us,hp.left.scalar] at js
      rw [ut,hp.right.scalar] at jt
      refine ⟨by rw [he,hw],⟨_,(lb.sub build_live),(rb.sub build_live),sp⟩,g₁,g₂,_,_,is,it,ks,kt,
        js.2,jt.2,js.1,jt.1⟩

theorem AllocatedTablePair.generators {base T : Addr} {P G : Point p256.C} {u v : Nat}
    {a b s t : State} (h : AllocatedTablePair base P u v a b s t)
    (ga : Weierstrass.AArch64.JointGenerator P256Joint.cfg p256.C base size G T a)
    (gb : Weierstrass.AArch64.JointGenerator P256Joint.cfg p256.C base size G T b) :
    Weierstrass.AArch64.JointGenerator P256Joint.cfg p256.C base size G T s ∧
    Weierstrass.AArch64.JointGenerator P256Joint.cfg p256.C base size G T t := by
  obtain ⟨_,_,_,_,_,pa,pb,ka,kb,sa,sb,_,_⟩ := h
  have ga' := jointGenerator_unch ga pa.unch pa.keep.rd pa.keep.wr pa.syms (by decide +kernel)
  have gb' := jointGenerator_unch gb pb.unch pb.keep.rd pb.keep.wr pb.syms (by decide +kernel)
  exact ⟨jointGenerator_unch ga' ka.unch ka.regs.rd ka.regs.wr sa (by decide +kernel),
    jointGenerator_unch gb' kb.unch kb.regs.rd kb.regs.wr sb (by decide +kernel)⟩

theorem allocatedAfterTable_relCT (raw : RawCorrect) (hc : CfgOk p256) (hC : Law p256.C)
    {base T : Addr} {P Q : Point p256.C} {u v : Nat} {a b : State}
    (hP : onCurve p256.C P=true) (hQ : onCurve p256.C Q=true)
    (hu : u<2^256) (hv : v<2^256)
    (ga : Weierstrass.AArch64.JointGenerator cfg p256.C base 8192 P T a)
    (gb : Weierstrass.AArch64.JointGenerator cfg p256.C base 8192 P T b) :
    RelCT isa (AllocatedTablePair base Q u v a b)
      (.seq (.block [])
        (.seq (.block (Jacobian.infinity cfg.K cfg.K.R++([.movz .x .x19 256 0] : List Instr)))
          (.seq (Joint.run cfg P256Allocated.ops) (Jacobian.jacFinish cfg.K))))
      (AArch64.Taint.Agree (Taint.ofRegs [.x0])) := by
  have hm : UnitMod p256.C.p (2^(64*cfg.K.M.n)) := unitMod_pow_two hc.p_odd _
  have one : cfg.K.one<p256.C.p := Nat.mod_lt _ (by have := hc.p_ge; omega_using [this])
  have cache : RelCT isa (AllocatedTablePair base Q u v a b) (.block [])
      (JointCachePair p256.C base T P Q u v) := by
    apply RelCT.block_nil
    intro s t h
    have ⟨gs,gt⟩ := h.generators ga gb
    obtain ⟨hp,_,_,_,_,_,_,_,_,_,_,ps,pt⟩ := h
    exact ⟨hp,ps,pt,gs,gt⟩
  apply RelCT.seq cache
  apply RelCT.seq (jointInit_relCT one)
  exact RelCT.seq (allocatedRun_timing raw hm hC hc.am3 one hP hQ hu hv) (jointFinish_relCT hc hC)

theorem allocatedPoints_inputCT (raw : RawCorrect) (hc : CfgOk p256) (hC : Law p256.C)
    (hO : PrimeOrder p256.C)
    {base T : Addr} {P Q : Point p256.C} {u v : Nat} {a b : State}
    (hP : onCurve p256.C P=true) (hQ : onCurve p256.C Q=true)
    (hu : u<2^256) (hv : v<2^256)
    (ga : Weierstrass.AArch64.JointGenerator cfg p256.C base 8192 P T a)
    (gb : Weierstrass.AArch64.JointGenerator cfg p256.C base 8192 P T b) :
    RelCT isa (fun s t => s=a ∧ t=b ∧ JacWinPublic p256 base Q v s t ∧
      sv p256 base s U=u ∧ sv p256 base t U=u)
      (Joint.points cfg P256Allocated.ops (p256.sl U) (p256.sl V)) (AArch64.Taint.Agree (Taint.ofRegs [.x0])) := by
  change RelCT isa _ (.seq _ (.seq _ (.seq _ _))) _
  apply RelCT.assoc
  apply RelCT.assoc
  exact RelCT.seq (allocatedPrepTable_relCT hc hC hO hQ)
    (allocatedAfterTable_relCT raw hc hC hP hQ hu hv ga gb)

theorem allocatedPointsBody_relCT (raw : RawCorrect) (hc : CfgOk p256) (hC : Law p256.C)
    (hO : PrimeOrder p256.C)
    (hT : CombOkW p256.C 9 1 P256Joint.p256v.tbl P256Joint.p256v.start)
    {s₀ t₀ : State} (ps : VPreG s₀) (pt : VPreG t₀) :
    RelCT isa (JointBoundaryG s₀ t₀) (Joint.points cfg P256Allocated.ops (p256.sl U) (p256.sl V))
      (AArch64.Taint.Agree (Taint.ofRegs [.x0])) := by
  intro s t ts tt s' t' hb es et
  obtain ⟨hp,us,ut⟩ := jointBoundary_input hc hC hb
  obtain ⟨gs,gt⟩ := jointBoundary_generators hc hC hT ps pt hb
  have hu : publicU p256 s₀<2^256 := by
    rw [←us]
    exact wordsVal_lt s.mem (s₀.gpr .x3) (p256.sl U) 4
  have hv : publicV p256 s₀<2^256 := by
    rw [←hp.left.scalar]
    exact wordsVal_lt s.mem (s₀.gpr .x3) (p256.sl V) 4
  exact allocatedPoints_inputCT raw hc hC hO hc.onG (peerPt_onCurve hc _ _ _) hu hv gs gt
    _ _ _ _ _ _ ⟨rfl,rfl,hp,us,ut⟩ es et

private theorem saveBoundary_relCT {s₀ t₀ : State} :
    RelCT isa (JointBoundaryG s₀ t₀) (.block P256Allocated.saveExtra)
      (JointBoundaryG s₀ t₀) := by
  intro s t ts tt s' t' ⟨pub,⟨gs,ms⟩,⟨gt,mt⟩,sp⟩ es et
  obtain ⟨_,_,xs,ks,us,_⟩ := allocatedSave_ok ms.scr (by decide)
  obtain ⟨_,_,xt,kt,ut,_⟩ := allocatedSave_ok mt.scr (by decide)
  obtain ⟨_,rfl⟩ := Exec.det es xs
  obtain ⟨_,rfl⟩ := Exec.det et xt
  have hp : AArch64.Taint.Agree (Taint.ofRegs [.x0]) s t := by
    refine ⟨sp,fun r hr => ?_⟩
    have : r=.x0 := by simpa only [Taint.mem_ofRegs,List.mem_singleton] using hr
    subst r
    exact ms.scr.x0.trans mt.scr.x0.symm
  exact ⟨invAllocated_save_ct _ _ _ _ _ _ trivial trivial hp es et,
    pub,⟨gs,mid_saved ms ks us (Exec.syms es)⟩,⟨gt,mid_saved mt kt ut (Exec.syms et)⟩,
    ks.sp.trans (sp.trans kt.sp.symm)⟩

private theorem restorePublic_relCT :
    RelCT isa (AArch64.Taint.Agree (Taint.ofRegs [.x0])) (.block P256Allocated.restoreExtra)
      (AArch64.Taint.Agree (Taint.ofRegs [.x0])) := by
  intro s t ts tt s' t' hp es et
  refine ⟨invAllocated_restore_ct _ _ _ _ _ _ trivial trivial hp es et,
    (Exec.rdwr es).2.2.trans (hp.1.trans (Exec.rdwr et).2.2.symm),fun r hr => ?_⟩
  have : r=.x0 := by simpa only [Taint.mem_ofRegs,List.mem_singleton] using hr
  subst r
  have keep : ∀i∈instrs (.block P256Allocated.restoreExtra : Prog isa),clobbers i .x0 = false := by decide
  rw [Exec.gpr keep es,Exec.gpr keep et]
  exact hp.2 _ (by decide)

/-- The allocated points stage preserves the original public-input timing contract,
including the save and restore of its extra working registers. -/
theorem allocatedPoints_relCT (raw : RawCorrect) (hc : CfgOk p256) (hC : Law p256.C)
    (hO : PrimeOrder p256.C) (hT : CombOkW p256.C 9 1 P256Joint.p256v.tbl P256Joint.p256v.start)
    {s₀ t₀ : State} (ps : VPreG s₀) (pt : VPreG t₀) :
    RelCT isa (JointBoundaryG s₀ t₀) P256Allocated.points
      (AArch64.Taint.Agree (Taint.ofRegs [.x0])) := by
  rw [P256Allocated.points]
  exact RelCT.seq saveBoundary_relCT
    (RelCT.seq (allocatedPointsBody_relCT raw hc hC hO hT ps pt) restorePublic_relCT)

end VG.Proof.Ecdsa.Verify.AArch64.Allocated

end

end

end

/-! ### `Ecdsa.Verify.AArch64.GContract`, which this module and modules that import it used -/

section

/-!
# ECDSA verification over P-256 on AArch64 with its own table: the contract

`Contract.lean`'s contract with the verifier's table of `[m]G`, `m = 1 … 256`
(`P256Joint.p256v`, in the static `VG_P256_GTAB`) in place of the comb's: the
facts of `Proof.Ecdsa.verifyContract Spec.Ecdsa.P256.inst` with those constants, by name,
and the precondition the proofs are written against (`VPreG`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.AArch64

open VG VG.AArch64 Spec.Weierstrass Spec.Ecdsa
open VG.Impl.Ecdsa.Verify.AArch64 (P256Joint.p256v)

/-- The verifier's table at its static, held, not wrapping around, and apart from the regions
`wr`. -/
def TblHeldG (s : State) (wr : List Region) : Prop :=
  (∀ i < P256Joint.p256v.combWords.length,
    s.mem.readW (s.syms P256Joint.p256v.tsym + BitVec.ofNat 64 (8 * i)) 64 =
      P256Joint.p256v.combWords.getD i 0) ∧
  (s.syms P256Joint.p256v.tsym).toNat + 8 * P256Joint.p256v.combWords.length ≤ 2 ^ 64 ∧
  ∀ r ∈ wr, Region.Disjoint ⟨s.syms P256Joint.p256v.tsym, 8 * P256Joint.p256v.combWords.length⟩ r

theorem p256v_combConsts :
    P256Joint.p256v.combConsts = [(P256Joint.p256v.tsym, P256Joint.p256v.combWords)] := rfl

/-- The table has `256 · 8` words. -/
theorem p256v_combWords_length : P256Joint.p256v.combWords.length = 2048 :=
  (Proof.Weierstrass.tcombWords_length (n := 4) (R := 2 ^ 256) (p := Spec.P256.curve.p)
    (H := 256) (tbl := Impl.P256.p256G9) Proof.P256.p256G9_length Proof.P256.p256G9_rows).trans rfl

/-- The memory of the contract's witness: the table at `0x100000`. -/
@[irreducible] def satMemG : Mem := constMem 0x100000 P256Joint.p256v.combWords

theorem satMemG_held : ∀ i < P256Joint.p256v.combWords.length,
    satMemG.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = P256Joint.p256v.combWords.getD i 0 := by
  unfold satMemG
  exact constMem_held _ _ (by rw [p256v_combWords_length]; omega_using [])

/-- Whether the signature at `sig` of the hash at `digest` is valid for the
public key at `pk`, as the specification says. -/
abbrev vfG (m : Mem) (pk digest sig : Addr) : Bool :=
  verify Spec.P256.curve (bytesAt m pk 65) (hashToInt Spec.P256.curve (bytesAt m digest 32)) (bytesAt m sig 64)

def verifyGAArch64 : Contract AArch64.isa where
  pre s :=
    let pk : Region := ⟨s.gpr .x0, 65⟩
    let digest : Region := ⟨s.gpr .x1, 32⟩
    let sig : Region := ⟨s.gpr .x2, 64⟩
    let scratch : Region := ⟨s.gpr .x3, 8192⟩
    s.rd = [pk, digest, sig, ⟨s.syms P256Joint.p256v.tsym, 8 * P256Joint.p256v.combWords.length⟩] ∧
      s.wr = [scratch] ∧
      pk.Disjoint scratch ∧ digest.Disjoint scratch ∧ sig.Disjoint scratch ∧
      (s.gpr .x3).toNat + 8192 ≤ 2 ^ 64 ∧ TblHeldG s [scratch]
  post s s' := (s'.gpr .x0).setWidth 32 = if vfG s.mem (s.gpr .x0) (s.gpr .x1) (s.gpr .x2) then 1 else 0
  pub s₁ s₂ := s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧ s₁.gpr .x2 = s₂.gpr .x2 ∧
    s₁.gpr .x3 = s₂.gpr .x3 ∧ s₁.sp = s₂.sp ∧ s₁.syms P256Joint.p256v.tsym = s₂.syms P256Joint.p256v.tsym

/-- The shared contract's precondition, from its facts. -/
theorem spec_preG {s : State}
    (hrd : s.rd = [⟨s.gpr .x0, 65⟩, ⟨s.gpr .x1, 32⟩, ⟨s.gpr .x2, 64⟩,
      ⟨s.syms P256Joint.p256v.tsym, 8 * P256Joint.p256v.combWords.length⟩])
    (hw : s.wr = [⟨s.gpr .x3, 8192⟩])
    (h1 : Region.Disjoint ⟨s.gpr .x0, 65⟩ ⟨s.gpr .x3, 8192⟩)
    (h2 : Region.Disjoint ⟨s.gpr .x1, 32⟩ ⟨s.gpr .x3, 8192⟩)
    (h3 : Region.Disjoint ⟨s.gpr .x2, 64⟩ ⟨s.gpr .x3, 8192⟩)
    (f0 : (s.gpr .x0).toNat + 65 ≤ 2 ^ 64) (f1 : (s.gpr .x1).toNat + 32 ≤ 2 ^ 64)
    (f2 : (s.gpr .x2).toNat + 64 ≤ 2 ^ 64) (f3 : (s.gpr .x3).toNat + 8192 ≤ 2 ^ 64)
    (ht : TblHeldG s [⟨s.gpr .x3, 8192⟩])
    (hal : (s.syms P256Joint.p256v.tsym).toNat % 64 = 0) :
    (Proof.Ecdsa.verifyContract Spec.Ecdsa.P256.inst (AArch64.abi.withConsts P256Joint.p256v.combConsts)).pre s := by
  sig_pre [Spec.Ecdsa.P256.inst, Proof.Ecdsa.verifyContract, Proof.Ecdsa.verifySig,
    Spec.P256.curve, Spec.Ecdsa.scratchWords, AArch64.abi, AArch64.argRegs, p256v_combConsts,
    Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow]
  obtain ⟨held, fit, hdw⟩ := ht
  exact ⟨by rw [hrd]; rfl, held, fit, by rw [hw]; exact hdw, hal, by rw [hrd]; rfl, hw, h1, h2, h3, f0, f1, f2,
    f3⟩

/-- A state satisfying the precondition: the table at `0x100000`. -/
def satStateG : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 0x2000 | .x2 => 0x3000 | .x3 => 0x8000 | _ => 0
  sp := 0x20000
  mem := satMemG
  rd := [⟨0x1000, 65⟩, ⟨0x2000, 32⟩, ⟨0x3000, 64⟩, ⟨0x100000, 16384⟩]
  wr := [⟨0x8000, 8192⟩]
  syms _ := 0x100000

theorem sat_specG :
    (Proof.Ecdsa.verifyContract Spec.Ecdsa.P256.inst (AArch64.abi.withConsts P256Joint.p256v.combConsts)).pre
      satStateG := by
  have hl := p256v_combWords_length
  have held : ∀ i < P256Joint.p256v.combWords.length, satStateG.mem.readW (satStateG.syms P256Joint.p256v.tsym +
      BitVec.ofNat 64 (8 * i)) 64 = P256Joint.p256v.combWords.getD i 0 := satMemG_held
  refine spec_preG (by rw [hl]; rfl) rfl (Region.disjoint_of_sep (by decide))
    (Region.disjoint_of_sep (by decide)) (Region.disjoint_of_sep (by decide)) (by decide) (by decide)
    (by decide) (by decide) ⟨held, ?_, ?_⟩ (by decide)
  all_goals rw [hl]
  · decide
  · simp only [List.mem_singleton]
    rintro r rfl; exact Region.disjoint_of_sep (by decide)

theorem impliesG : verifyGAArch64.Implies
    (Proof.Ecdsa.verifyContract Spec.Ecdsa.P256.inst (AArch64.abi.withConsts P256Joint.p256v.combConsts)) where
  pre s h := by
    sig_pre [Spec.Ecdsa.P256.inst, Proof.Ecdsa.verifyContract, Proof.Ecdsa.verifySig,
      Spec.P256.curve, Spec.Ecdsa.scratchWords, AArch64.abi, AArch64.argRegs, p256v_combConsts,
      Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow] at h
    obtain ⟨hd, hheld, hfit, hdw, -, ht, hw, h1, h2, h3, -, -, -, h4⟩ := h
    refine ⟨?_, hw, h1, h2, h3, h4, hheld, hfit, by rw [hw] at hdw; exact hdw⟩
    rw [← List.take_append_drop (s.rd.length - 1) s.rd, ht, hd]; rfl
  post := by
    sig_implies_post [Spec.Ecdsa.P256.inst, Proof.Ecdsa.verifyContract,
      Proof.Ecdsa.verifySig, Spec.P256.curve, Spec.Ecdsa.scratchWords, AArch64.abi,
      AArch64.argRegs, p256v_combConsts, Abi.withConsts, verifyGAArch64, vfG]
  pub s₁ s₂ _ _ h := by
    sig_pub [Spec.Ecdsa.P256.inst, Proof.Ecdsa.verifyContract, Proof.Ecdsa.verifySig,
      Spec.P256.curve, Spec.Ecdsa.scratchWords, AArch64.abi, AArch64.argRegs, p256v_combConsts,
      Abi.withConsts] at h
    obtain ⟨hsp, hsy, -, h0, h1, h2, h3⟩ := h
    exact ⟨h0, h1, h2, h3, hsp, hsy⟩
  sat := ⟨satStateG, sat_specG⟩

theorem jacPublicG_of_spec {s₁ s₂ : State}
    (pub : (Proof.Ecdsa.verifyContract Spec.Ecdsa.P256.inst
      (AArch64.abi.withConsts P256Joint.p256v.combConsts)).pub s₁ s₂) :
    JacPublicG s₁ s₂ := by
  sig_pub [Spec.Ecdsa.P256.inst,Proof.Ecdsa.verifyContract,Proof.Ecdsa.verifySig,
    Spec.P256.curve,Spec.Ecdsa.scratchWords,AArch64.abi,AArch64.argRegs,p256v_combConsts,
    Abi.withConsts] at pub
  obtain ⟨hsp,hsy,inputs,h0,h1,h2,h3⟩ := pub
  refine ⟨⟨hsp,fun r hr => ?_⟩,hsy,?_,?_,?_⟩
  · simp only [Taint.mem_ofRegs,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  all_goals
    have eqBytes := (List.map_inj_right (fun (a b : BitVec 8) h => BitVec.eq_of_toNat_eq h)).mp inputs
    have parts := List.append_inj eqBytes (by simp only [List.length_append,Weierstrass.length_bytesAt])
    have front := List.append_inj parts.1 (by simp only [Weierstrass.length_bytesAt])
  · exact front.1
  · exact front.2
  · exact parts.2

/-- The precondition the proofs are written against. -/
theorem vpreG_of {s : State} (h : verifyGAArch64.pre s) : VPreG s := by
  obtain ⟨h1,h2,h3,h4,h5,h6,held,fit,hdw⟩ := h
  exact ⟨h1,h2,h3,h4,h5,h6,⟨by rw [h1]; simp,held,fit,hdw _ (by simp)⟩⟩

end VG.Proof.Ecdsa.Verify.AArch64

end

end

/-! ## `JacAbi` -/

-- Formerly `VerifiedGarbage/Proof/Ecdsa/Verify/AArch64/NafMain.lean`, which only this module imported.

@[expose] public section

/-! ## `JointAbi` -/

section

namespace VG.Proof.Ecdsa.Verify.AArch64
open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64
open VG.Proof.Ecdsa.AArch64

private theorem jointVerify_abi : abiK P256Joint.verify = true := by lit_decide

end VG.Proof.Ecdsa.Verify.AArch64

end

/-! ## `AllocatedAbi` -/

section

/-! The allocated verifier temporarily uses x26–x28 and x30. Its ABI proof
uses the actual save/restore contracts, rather than declaring those registers
syntactically untouched by the optimized arithmetic. -/
namespace VG.Proof.Ecdsa.Verify.AArch64
open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64
open VG.Proof.Ecdsa.AArch64 VG.Proof.Weierstrass.AArch64

private structure OldSafe (c : Prog isa) : Prop where
  untouched : KeepsUntouched c
  callsKeep : CallsKeepN c

private theorem callsKeep_seq {a b : Prog isa} : CallsKeepN (.seq a b) ↔ CallsKeepN a ∧ CallsKeepN b := by
  simp only [CallsKeepN, Code.calls, List.all_append, Bool.and_eq_true]

private theorem OldSafe.left {a b : Prog isa} (h : OldSafe (.seq a b)) : OldSafe a :=
  ⟨(Bool.and_eq_true_iff.mp h.untouched).1,(callsKeep_seq.mp h.callsKeep).1⟩

private theorem OldSafe.right {a b : Prog isa} (h : OldSafe (.seq a b)) : OldSafe b :=
  ⟨(Bool.and_eq_true_iff.mp h.untouched).2,(callsKeep_seq.mp h.callsKeep).2⟩

private theorem OldSafe.seq {a b : Prog isa} (ha : OldSafe a) (hb : OldSafe b) : OldSafe (.seq a b) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨ha.untouched,hb.untouched⟩,callsKeep_seq.mpr ⟨ha.callsKeep,hb.callsKeep⟩⟩

private theorem oldSafe : OldSafe P256Joint.verify := ⟨abiK_untouched jointVerify_abi,abiK_callsKeep jointVerify_abi⟩

private theorem before_safe : OldSafe (beforeInverse p256) := by
  have h := oldSafe
  exact h.left.seq (h.right.left.seq (h.right.right.left.seq (h.right.right.right.left.seq
    (h.right.right.right.right.left.seq (h.right.right.right.right.right.left.seq ⟨rfl,rfl⟩)))))

private theorem uv_safe : OldSafe (Cfg.uv p256) := oldSafe.right.right.right.right.right.right.right.left

private theorem tail_safe : OldSafe (Cfg.tail p256) := oldSafe.right.right.right.right.right.right.right.right.right

private theorem OldSafe.keeps {c : Prog isa} {s t : State} {tr : List Leak} (h : OldSafe c)
    (he : Exec isa c s tr t) : ∀ r∈VG.Proof.Ecdsa.AArch64.untouched,t.gpr r=s.gpr r :=
  untouched_keepN he h.callsKeep h.untouched

 theorem allocatedVerify_keepsV : P256Allocated.verify.allInstrs keepsV=true := by lit_decide

/-- Actual restoration, together with the existing saved-register result, suffices for the ABI. -/
theorem allocated_abiPreserved_of {s t : State} {tr : List Leak}
    (he : Exec isa P256Allocated.verify s tr t)
    (hsv : ∀ r∈Cfg.saved.map Prod.fst,t.gpr r=s.gpr r)
    (hu : ∀ r∈untouched,t.gpr r=s.gpr r) : abiPreserved s t := by
  refine ⟨fun r hr => ?_,Exec.sp he,Exec.preservedV he allocatedVerify_keepsV⟩
  by_cases hh : r∈untouched
  · exact hu r hh
  · apply hsv r
    revert hh
    revert r
    decide

/-- Compose the two restored arithmetic stages with the unchanged surrounding code. -/
theorem allocatedVerify_extra_preserved (hc : CfgOk p256)
    (hprefix : ∀ s,VPreG s → WP isa allocatedPrefix s fun t => ∃ g,Mid p256 s (s.gpr .x3) g t)
    (hinverse : ∀ s₀ s,InverseInput p256 s₀ (s₀.gpr .x3) s →
      WP isa P256Allocated.inverse s fun t => ∀ r∈untouched,t.gpr r=s.gpr r)
    (hpoints : ∀ s₀ g s,VPreG s₀ → Mid p256 s₀ (s₀.gpr .x3) g s →
      WP isa P256Allocated.points s fun t => ∀ r∈untouched,t.gpr r=s.gpr r)
    {s s' : State} {tr : List Leak} (hp : VPreG s)
    (he : Exec isa P256Allocated.verify s tr s') : ∀ r∈untouched,s'.gpr r=s.gpr r := by
  obtain ⟨a,b,tp,tq,tt,ep,eq,et,_⟩ := allocatedVerify_cut he
  obtain ⟨i,j,ti,tj,tu,ei,ej,eu,_⟩ := allocatedPrefix_cut ep
  obtain ⟨_,_,ebi,ib⟩ := beforeInverse_ok hc hp
  obtain ⟨_,rfl⟩ := ei.det ebi
  obtain ⟨_,_,einv,ki⟩ := hinverse s i ib
  obtain ⟨_,rfl⟩ := ej.det einv
  obtain ⟨_,_,em,g,hm⟩ := hprefix s hp
  obtain ⟨_,rfl⟩ := ep.det em
  obtain ⟨_,_,ept,kp⟩ := hpoints s g a hp hm
  obtain ⟨_,rfl⟩ := eq.det ept
  intro r hr
  exact (tail_safe.keeps et r hr).trans ((kp r hr).trans ((uv_safe.keeps eu r hr).trans
    ((ki r hr).trans (before_safe.keeps ei r hr))))

 theorem allocatedVerify_a64_of_wp
    (correct : ∀ s,VPreG s → WP isa P256Allocated.verify s fun t =>
      (∀ r∈Cfg.saved.map Prod.fst,t.gpr r=s.gpr r) ∧ VPost p256 s t)
    (restored : ∀ {s t : State} {tr : List Leak},VPreG s →
      Exec isa P256Allocated.verify s tr t → ∀ r∈untouched,t.gpr r=s.gpr r)
    (s : State) (hs : verifyGAArch64.pre s) :
    ∃ tr t,Exec isa P256Allocated.verify s tr t ∧ abiPreserved s t ∧ verifyGAArch64.post s t := by
  have hp := vpreG_of hs
  obtain ⟨tr,t,he,hsv,hpost⟩ := correct s hp
  exact ⟨tr,t,he,allocated_abiPreserved_of he hsv (restored hp he),hpost⟩

end VG.Proof.Ecdsa.Verify.AArch64

end

/-! ## `JointCorrect` -/

/-! ## `JointVerified` -/

/-! ## `Verified` -/

section

/-!
# Verified Jacobian P-256 verification on AArch64

The Jacobian comb and sparse signed-window multiplications satisfy the existing
verification contract. Table addresses and exceptional-point branches depend
only on the public key, digest and signature declared public by that contract.
-/

end

end

end

/-! ### `Ecdsa.Verify.AArch64.AllocatedScalars`, which only this module used -/

section

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ecdsa.AArch64 VG.Proof.Ecdh.AArch64
open VG.Impl.Ecdh.AArch64 (PX PY)
open VG.Impl.Ecdsa.Verify.AArch64 (SM' EM' RM' UM VM U V)

variable {c : Cfg}

/-- The checks of `r` and `s`, `w = s^(n-2)`, `u` and `v`. -/
theorem mid_with_inverse_ok (hc : CfgOk c)
    (inverse : Prog isa) (rs : List Reg) (W : List (Nat × Nat))
    (h0r : Reg.x0∉rs) (hfixed : FixedOk c W)
    (hsep : ∀ {i},i<45 → i∉[ACC,TMP] → ∀ w∈W,
      c.sl i+8*c.n≤w.1 ∨ w.1+w.2≤c.sl i)
    (hbound : ∀ w∈W,w.1+w.2≤size)
    (hinverse : ∀ {s : State} {base : Addr},Scr s base size →
      ModOkA c.MN' size c.C.n s.mem base → wordsVal s.mem base (c.sl KM) c.n<c.C.n →
      WP isa inverse s fun t => KeepRegs rs s t ∧ Unch base W s.mem t.mem ∧
        wordsVal t.mem base (c.sl ACC) c.n<c.C.n ∧
        toM c.C.n (2^(64*c.n)) (wordsVal t.mem base (c.sl ACC) c.n)=
          toM c.C.n (2^(64*c.n)) (wordsVal s.mem base (c.sl KM) c.n)^(c.C.n-2)) {s₀ : State} {base : Addr} {g : Reg → BitVec 64} {s : State}
    (hF : Front c s₀ base g s) {rest : Prog isa} {Q : State → Prop}
    (h : ∀ s', Mid c s₀ base g s' → WP isa rest s' Q) :
    WP isa (.seq (Impl.Ecdsa.Verify.AArch64.Cfg.scalars c) (.seq inverse
      (.seq (Impl.Ecdsa.Verify.AArch64.Cfg.uv c) rest))) s Q := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hF.scr.nowrap
  obtain hnR := unitMod_pow_two hc.n_odd (64 * c.n)
  have hn3 := hc.n_ge
  have F := hF.fixed
  obtain hf : c.sl FLAG + 8 ≤ size := by have := sl_le c h7 (i := FLAG) (by decide); omega_arith
  obtain hr2lt : ∀ {m : Mem}, wordsVal m base (c.sl R2N) c.n = 2 ^ (64 * c.n) * 2 ^ (64 * c.n) % c.C.n →
      wordsVal m base (c.sl R2N) c.n < c.C.n := fun h => by rw [h]; exact Nat.mod_lt _ (by omega_arith)
  rw [scalars_eq]
  -- The checks.
  refine WP.seq (WP.seq ?_)
  rw [WP.block_append_iff]
  refine WP.mono_syms (checkRange_ok c hF.scr h0 (sl_le c h7 (i := K) (by decide)) (sl_le c h7 (i := MN) (by decide))
    hf (sl_mod8 c K) (sl_mod8 c MN) (sl_mod8 c FLAG)) fun s₁ ⟨f₁, k₁, O₁⟩ sy₁ => ?_
  obtain hs₁ := hF.scr.of_keepRegs k₁ (by decide)
  obtain v₁ : ∀ {i}, i < 45 → i ≠ FLAG → sv c base s₁ i = sv c base s i := fun hi hf =>
    sv_flag O₁ h0 h7 hn hi hf
  refine WP.mono_syms (checkRange_ok c hs₁ h0 (sl_le c h7 (i := PT) (by decide)) (sl_le c h7 (i := MN) (by decide))
    hf (sl_mod8 c PT) (sl_mod8 c MN) (sl_mod8 c FLAG)) fun s₂ ⟨f₂, k₂, O₂⟩ sy₂ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  obtain v₂ : ∀ {i}, i < 45 → i ≠ FLAG → sv c base s₂ i = sv c base s i := fun hi hf =>
    (sv_flag O₂ h0 h7 hn hi hf).trans (v₁ hi hf)
  obtain U₂ : Unch base [(c.sl FLAG, 8)] s.mem s₂.mem := by
    have := O₁.unch.trans O₂.unch
    exact this.mono fun w hw => by simpa using hw
  obtain F₂ := F.unch h7 hn fixedOk_flag U₂
  obtain flag₂ : word s₂.mem base (c.sl FLAG) =
      mask (KeyOk c s₀ ∧ (0 < sigR c s₀ ∧ sigR c s₀ < c.C.n) ∧ (0 < sigS c s₀ ∧ sigS c s₀ < c.C.n)) := by
    have hk : wordsVal s.mem base (c.sl K) c.n = sigR c s₀ := hF.k
    have hmn : wordsVal s.mem base (c.sl MN) c.n = c.C.n := F.mn
    obtain hpt₁ : wordsVal s₁.mem base (c.sl PT) c.n = sigS c s₀ := (v₁ (by decide) (by decide)).trans hF.pt
    obtain hmn₁ : wordsVal s₁.mem base (c.sl MN) c.n = c.C.n := (v₁ (by decide) (by decide)).trans F.mn
    rw [f₂, f₁, hF.flag, mask_and, mask_and, hmn₁, hmn, hk, hpt₁]
    simp only [and_assoc]
  -- `s R mod n`.
  refine WP.mono_syms (mulN_ok hc hs₂ (modN_of hc F₂.mn) (o := SM') (a := PT) (b := R2N) (by decide) (by decide)
    (by decide) (hr2lt F₂.r2n) (by decide)) fun s₃ ⟨hs₃, M₃, g₃, rd₃, wr₃, U₃, v₃, lt₃, e₃⟩ sy₃ => ?_
  obtain F₃ := F₂.unch h7 hn (fixedOk_slW (by decide)) U₃
  obtain sm₃ : toM c.C.n (2 ^ (64 * c.n)) (sv c base s₃ SM') = Fin.ofNat c.C.n (sigS c s₀) := by
    rw [toM_r2 hnR (by rw [e₃, show sv c base s₂ R2N = _ from F₂.r2n]), v₂ (by decide) (by decide), hF.pt]
  -- `w = s^(n-2)`.
  refine WP.seq (WP.mono_syms (hinverse hs₃ M₃ lt₃)
    fun s₄ ⟨K₄, U₄, lt₄, v₄⟩ sy₄ => ?_)
  obtain hs₄ := hs₃.of_keepRegs K₄ h0r
  obtain F₄ := F₃.unch h7 hn hfixed U₄
  obtain e₄ : ∀ {i}, i < 45 → i ∉ [ACC, TMP] → sv c base s₄ i = sv c base s₃ i := fun hi hl =>
    sv_unch U₄ h7 hn hi (hsep hi hl)
  obtain w₄ : toM c.C.n (2 ^ (64 * c.n)) (sv c base s₄ ACC) = Fin.ofNat c.C.n (sigS c s₀) ^ (c.C.n - 2) := by
    rw [← sm₃]; exact v₄
  -- `u` and `v`.
  rw [uv_eq]
  refine WP.seq ?_
  refine WP.seq (WP.mono_syms (mulN_ok hc hs₄ (modN_of hc F₄.mn) (o := EM') (a := D) (b := R2N) (by decide)
    (by decide) (by decide) (hr2lt F₄.r2n) (by decide)) fun s₅ ⟨hs₅, M₅, g₅, rd₅, wr₅, U₅, v₅, lt₅, e₅⟩ sy₅ => ?_)
  obtain F₅ := F₄.unch h7 hn (fixedOk_slW (by decide)) U₅
  refine WP.seq (WP.mono_syms (mulN_ok hc hs₅ M₅ (o := RM') (a := K) (b := R2N) (by decide)
    (by decide) (by decide) (hr2lt F₅.r2n) (by decide)) fun s₆ ⟨hs₆, M₆, g₆, rd₆, wr₆, U₆, v₆, lt₆, e₆⟩ sy₆ => ?_)
  obtain F₆ := F₅.unch h7 hn (fixedOk_slW (by decide)) U₆
  obtain acc₆ : sv c base s₆ ACC = sv c base s₄ ACC := by
    rw [v₆ (by decide) (by decide) (by decide), v₅ (by decide) (by decide) (by decide)]
  refine WP.seq (WP.mono_syms (mulN_ok hc hs₆ M₆ (o := UM) (a := EM') (b := ACC) (by decide)
    (by decide) (by decide) (acc₆ ▸ lt₄) (by decide)) fun s₇ ⟨hs₇, M₇, g₇, rd₇, wr₇, U₇, v₇, lt₇, e₇⟩ sy₇ => ?_)
  obtain F₇ := F₆.unch h7 hn (fixedOk_slW (by decide)) U₇
  obtain acc₇ : sv c base s₇ ACC = sv c base s₄ ACC := by
    rw [v₇ (by decide) (by decide) (by decide), acc₆]
  refine WP.seq (WP.mono_syms (mulN_ok hc hs₇ M₇ (o := VM) (a := RM') (b := ACC) (by decide)
    (by decide) (by decide) (acc₇ ▸ lt₄) (by decide))
    fun s₈ ⟨hs₈, M₈, g₈, rd₈, wr₈, U₈, v₈, lt₈, e₈⟩ sy₈ => ?_)
  obtain F₈ := F₇.unch h7 hn (fixedOk_slW (by decide)) U₈
  refine WP.seq (WP.mono_syms (mulN_ok hc hs₈ M₈ (o := U) (a := UM) (b := ONE) (by decide)
    (by decide) (by decide) (by rw [show sv c base s₈ ONE = 1 from F₈.one]; omega_arith) (by decide))
    fun s₉ ⟨hs₉, M₉, g₉, rd₉, wr₉, U₉, v₉, lt₉, e₉⟩ sy₉ => ?_)
  obtain F₉ := F₈.unch h7 hn (fixedOk_slW (by decide)) U₉
  refine WP.mono_syms (mulN_ok hc hs₉ M₉ (o := V) (a := VM) (b := ONE) (by decide)
    (by decide) (by decide) (by rw [show sv c base s₉ ONE = 1 from F₉.one]; omega_arith) (by decide))
    fun s₁₀ ⟨hs₁₀, M₁₀, g₁₀, rd₁₀, wr₁₀, U₁₀, v₁₀, lt₁₀, e₁₀⟩ sy₁₀ => h s₁₀ ?_
  obtain F₁₀ := F₉.unch h7 hn (fixedOk_slW (by decide)) U₁₀
  -- What changed: the flag and `midW`.
  obtain UW : Unch base ([(c.sl FLAG, 8)] ++ W ++ slW c midW) s.mem s₁₀.mem := by
    refine (U₂.trans (U₃.trans (U₄.trans (U₅.trans (U₆.trans (U₇.trans (U₈.trans (U₉.trans
      U₁₀)))))))).mono fun w hw => ?_
    simp only [List.mem_append, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hw ⊢
    grind
  obtain hmw : ∀ i, i ∉ midW → i ∉ [ACC, TMP] := fun i hl h => hl (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide)
  obtain a : ∀ {i}, i < 45 → i ∉ midW → i ≠ FLAG → sv c base s₁₀ i = sv c base s i := fun hi hl hf =>
    sv_unch UW h7 hn hi (apart_append (apart_append (apart_flag h0 hf) (hsep hi (hmw _ hl)))
      (apart_slW hl))
  -- The values.
  obtain d₄ : sv c base s₄ D = dig c s₀ >>> c.sh := by
    rw [e₄ (by decide) (by decide), v₃ (by decide) (by decide) (by decide), v₂ (by decide) (by decide), hF.d]
  obtain k₄ : sv c base s₄ K = sigR c s₀ := by
    rw [e₄ (by decide) (by decide), v₃ (by decide) (by decide) (by decide), v₂ (by decide) (by decide), hF.k]
  obtain em₆ : toM c.C.n (2 ^ (64 * c.n)) (sv c base s₆ EM') = Fin.ofNat c.C.n (dig c s₀ >>> c.sh) := by
    rw [v₆ (i := EM') (by decide) (by decide) (by decide),
      toM_r2 hnR (by rw [e₅, show sv c base s₄ R2N = _ from F₄.r2n]), d₄]
  obtain rm₆ : toM c.C.n (2 ^ (64 * c.n)) (sv c base s₆ RM') = Fin.ofNat c.C.n (sigR c s₀) := by
    rw [toM_r2 hnR (by rw [e₆, show sv c base s₅ R2N = _ from F₅.r2n]),
      v₅ (i := K) (by decide) (by decide) (by decide), k₄]
  obtain um₈ : toM c.C.n (2 ^ (64 * c.n)) (sv c base s₈ UM) =
      Fin.ofNat c.C.n (dig c s₀ >>> c.sh) * Fin.ofNat c.C.n (sigS c s₀) ^ (c.C.n - 2) := by
    rw [v₈ (i := UM) (by decide) (by decide) (by decide), toM_mul hnR e₇, em₆, acc₆, w₄]
  obtain vm₈ : toM c.C.n (2 ^ (64 * c.n)) (sv c base s₈ VM) =
      Fin.ofNat c.C.n (sigR c s₀) * Fin.ofNat c.C.n (sigS c s₀) ^ (c.C.n - 2) := by
    rw [toM_mul hnR e₈, v₇ (i := RM') (by decide) (by decide) (by decide), rm₆, acc₇, w₄]
  obtain U' : Unch base (W ++ slW c midW) s₂.mem s₁₀.mem := by
    refine (U₃.trans (U₄.trans (U₅.trans (U₆.trans (U₇.trans (U₈.trans (U₉.trans
      U₁₀))))))).mono fun w hw => ?_
    simp only [List.mem_append, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hw ⊢
    grind
  refine ⟨hs₁₀, by rw [wr₁₀, wr₉, wr₈, wr₇, wr₆, wr₅, K₄.wr, wr₃, k₂.wr, k₁.wr, hF.wr],
    by rw [rd₁₀, rd₉, rd₈, rd₇, rd₆, rd₅, K₄.rd, rd₃, k₂.rd, k₁.rd, hF.rd], F₁₀,
    by rw [a (i := RX) (by decide) (by decide) (by decide), hF.rx],
    by rw [a (i := RY) (by decide) (by decide) (by decide), hF.ry],
    by rw [a (i := RZ) (by decide) (by decide) (by decide), hF.rz], ?_,
    by rw [a (i := PX) (by decide) (by decide) (by decide)]; exact hF.px_lt,
    by rw [a (i := PY) (by decide) (by decide) (by decide)]; exact hF.py_lt,
    by rw [a (i := PX) (by decide) (by decide) (by decide)]; exact hF.px,
    by rw [a (i := PY) (by decide) (by decide) (by decide)]; exact hF.py,
    by rw [v₁₀ (by decide) (by decide) (by decide), v₉ (by decide) (by decide) (by decide),
      v₈ (by decide) (by decide) (by decide), v₇ (by decide) (by decide) (by decide)]; exact lt₆,
    by rw [v₁₀ (by decide) (by decide) (by decide), v₉ (by decide) (by decide) (by decide),
      v₈ (by decide) (by decide) (by decide), v₇ (by decide) (by decide) (by decide), rm₆],
    by rw [v₁₀ (by decide) (by decide) (by decide)]; exact lt₉,
    by rw [v₁₀ (i := U) (by decide) (by decide) (by decide),
      toM_one_mul hnR (by rw [e₉, show sv c base s₈ ONE = 1 from F₈.one]), um₈],
    lt₁₀,
    by rw [toM_one_mul hnR (by rw [e₁₀, show sv c base s₉ ONE = 1 from F₉.one]),
      v₉ (i := VM) (by decide) (by decide) (by decide), vm₈], ?_,
    by rw [sy₁₀, sy₉, sy₈, sy₇, sy₆, sy₅, sy₄, sy₃, sy₂, sy₁, hF.syms],
    by rw [a (i := K) (by decide) (by decide) (by decide), hF.k]⟩
  · have he : word s₁₀.mem base (c.sl FLAG)=word s₂.mem base (c.sl FLAG) := by
      apply U'.word
      · intro w hw
        obtain h := apart_append (hsep (i:=FLAG) (by decide) (by decide))
          (apart_slW (c:=c) (l:=midW) (i:=FLAG) (by decide)) w hw
        rcases h with h | h
        · exact Or.inl (by omega_arith)
        · exact Or.inr h
      · have := sl_le c h7 (i:=FLAG) (by decide); omega_arith
    rw [he]
    exact flag₂
  · refine unch_whole (hF.unch.trans UW) fun w hw => ?_
    simp only [List.mem_append] at hw
    rcases hw with hw | (hw | hw) | hw
    · rw [List.mem_singleton.mp hw]; exact Nat.le_of_eq (Nat.zero_add _)
    · exact flag_le h0 h7 w hw
    · exact hbound w hw
    · exact slW_le h7 (by decide) w hw

end VG.Proof.Ecdsa.Verify.AArch64

end

end

/-! ## `AllocatedInverse` -/

@[expose] public section

section

namespace VG.Proof.Ecdsa.Verify.AArch64
open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64
open VG.Proof.Ecdsa.AArch64 VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64

/-- The wider inverse workspace remains within the existing 8 KB scratch buffer. -/
theorem allocatedInverse_fixed : FixedOk p256 invAllocatedOuterW := by unfold FixedOk; decide +kernel

theorem allocatedInverse_apart : ∀ i<45,i∉[ACC,TMP] → ∀ w∈invAllocatedOuterW,
    p256.sl i+8*p256.n≤w.1 ∨ w.1+w.2≤p256.sl i := by decide +kernel

theorem allocatedInverse_bound : ∀ w∈invAllocatedOuterW,w.1+w.2≤size := by decide

/-- P-256's powers' modulus modulo `n` is `MN'`: its inversions are inline. -/
theorem p256_invM (hI : InvSounds) {base : Addr} {m : Mem} (hm : ModOkA p256.MN' size p256.C.n m base) :
    ModOkA invAllocatedCfg.M size p256.C.n m base :=
  modOkA_inv (p256_ok hI) hm (.inr rfl) rfl rfl

theorem allocatedInverse_ok (hI : InvSounds) (hT : InvToM p256.C.n)
    {s : State} {base : Addr} (hs : Scr s base size)
    (hm : ModOkA p256.MN' size p256.C.n s.mem base)
    (hx : wordsVal s.mem base (p256.sl KM) p256.n<p256.C.n) :
    WP isa P256Allocated.inverse s fun t =>
      KeepRegs invAllocatedOuterRegs s t ∧ Unch base invAllocatedOuterW s.mem t.mem ∧
      wordsVal t.mem base (p256.sl ACC) p256.n<p256.C.n ∧
      toM p256.C.n (2^(64*p256.n)) (wordsVal t.mem base (p256.sl ACC) p256.n)=
        toM p256.C.n (2^(64*p256.n)) (wordsVal s.mem base (p256.sl KM) p256.n)^(p256.C.n-2) :=
  invAllocated_inverse_ok (by decide) VG.Proof.P256.n_prime hT
    (invLayN (p256_ok hI)) (unitMod_pow_two (p256_ok hI).n_odd _) hs (p256_invM hI hm) hx
    ((p256_ok hI).inv_n (by decide)).2

theorem allocatedMid_ok (hI : InvSounds) (hT : InvToM p256.C.n)
    {s₀ : State} {base : Addr} {g : Reg → BitVec 64} {s : State}
    (hf : Front p256 s₀ base g s) {rest : Prog isa} {Q : State → Prop}
    (h : ∀ t,Mid p256 s₀ base g t → WP isa rest t Q) :
    WP isa (.seq (Cfg.scalars p256) (.seq P256Allocated.inverse
      (.seq (Cfg.uv p256) rest))) s Q :=
  mid_with_inverse_ok (p256_ok hI) P256Allocated.inverse invAllocatedOuterRegs invAllocatedOuterW
    (by decide) allocatedInverse_fixed (fun hi hh => allocatedInverse_apart _ hi hh)
    allocatedInverse_bound (allocatedInverse_ok hI hT) hf h

theorem allocatedPrefix_ok (hI : InvSounds) (hT : InvToM p256.C.n)
    {s : State} (hp : VPreG s) :
    WP isa allocatedPrefix s fun t => ∃ g,Mid p256 s (s.gpr .x3) g t := by
  exact front_ok (p256_ok hI) hp.front fun g _ _ hf =>
    allocatedMid_ok hI hT hf fun _ hm => WP.block_nil ⟨g,hm⟩

theorem allocatedInverse_relCT (hI : InvSounds) (hT : InvToM p256.C.n)
    (s₀ t₀ : State) (hp : JacPublicG s₀ t₀) :
    RelCT isa (InversePair s₀ t₀) P256Allocated.inverse
      (AArch64.Taint.Agree (Taint.ofRegs [.x0])) := by
  intro s t ts tt s' t' ⟨hs,ht,hsp⟩ es et
  have hx := hs.eq (p256_ok hI) hp ht
  exact invAllocated_inverse_relCT (by decide) VG.Proof.P256.n_prime hT
    (invLayN (p256_ok hI)) (unitMod_pow_two (p256_ok hI).n_odd _)
    hs.lt ((p256_ok hI).inv_n (by decide)).2 _ _ _ _ _ _
    ⟨hs.scr,ht.scr,hsp,p256_invM hI hs.mod,p256_invM hI ht.mod,rfl,hx.symm⟩ es et

theorem allocatedUv_ct : FieldCT (Cfg.uv p256) := by jac_field_ct

end VG.Proof.Ecdsa.Verify.AArch64

end

/-! ## `AllocatedPreserved` -/

section

namespace VG.Proof.Ecdsa.Verify.AArch64
open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64
open VG.Proof.Ecdsa.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64

/-- Both allocated stages restore the additional callee-saved registers before
returning to the unchanged verifier stages. -/
theorem allocatedVerify_restored (hL : Law Spec.P256.curve) (hO : PrimeOrder Spec.P256.curve) (hI : InvSounds)
    (hTInv : InvToM p256.C.n)
    (hTcomb : CombOkW Spec.P256.curve 9 1 Impl.P256.p256G9 Impl.P256.p256G9Start)
    {s t : State} {tr : List Leak} (hp : VPreG s)
    (he : Exec isa P256Allocated.verify s tr t) : ∀ r∈untouched,t.gpr r=s.gpr r := by
  refine allocatedVerify_extra_preserved (p256_ok hI)
    (fun _ h => allocatedPrefix_ok hI hTInv h) ?_
    (fun _ _ _ h m => Allocated.points_untouched (p256_ok hI) hL hO hTcomb h m) hp he
  intro s₀ a ha
  refine WP.mono (allocatedInverse_ok hI hTInv ha.scr ha.mod ha.lt) fun b hb r hr => ?_
  exact hb.1.gpr r ((show ∀ r∈untouched,r∉invAllocatedOuterRegs from by decide) r hr)

end VG.Proof.Ecdsa.Verify.AArch64

end

/-! ## `AllocatedVerified` -/

section

namespace VG.Proof.Ecdsa.Verify.AArch64
open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64
open VG.Proof.Ecdsa.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64

theorem allocatedVerify_ok (hL : Law Spec.P256.curve) (hO : PrimeOrder Spec.P256.curve) (hI : InvSounds)
    (hN : InvToM p256.C.n)
    (hT : CombOkW Spec.P256.curve 9 1 Impl.P256.p256G9 Impl.P256.p256G9Start)
    {s : State} (h : VPreG s) :
    WP isa P256Allocated.verify s fun t =>
      (∀ r∈Cfg.saved.map Prod.fst,t.gpr r=s.gpr r) ∧ VPost p256 s t := by
  apply verify_of_joint_inverse (p256_ok hI) hL P256Allocated.inverse P256Allocated.points
    P256Allocated.verify (allocatedMid_ok hI hN) rfl ?_ h
  intro s₀ base g s hm ht P hp hr
  exact WP.mono (Allocated.points_ok (p256_ok hI) hL hO hT hm ht hp hr)
    fun _ ⟨hf,hrep,_⟩ => ⟨hf,hrep⟩

/-- The allocated verifier satisfies the existing correctness, ABI and public-input contract. -/
theorem allocatedVerify_verified (hL : Law Spec.P256.curve) (hO : PrimeOrder Spec.P256.curve) (hI : InvSounds)
    (hN : InvToM p256.C.n)
    (hT : CombOkW Spec.P256.curve 9 1 Impl.P256.p256G9 Impl.P256.p256G9Start) :
    Verified AArch64.target P256Allocated.verify
      (Proof.Ecdsa.verifyContract Spec.Ecdsa.P256.inst (AArch64.abi.withConsts P256Joint.p256v.combConsts)) := by
  refine ⟨fun s hs => ?_,?_,impliesG.sat⟩
  · obtain ⟨tr,t,he,ha,hp⟩ := allocatedVerify_a64_of_wp
      (fun _ hp => allocatedVerify_ok hL hO hI hN hT hp)
      (fun hp he => allocatedVerify_restored hL hO hI hN hT hp he) s (impliesG.pre _ hs)
    exact ⟨tr,t,he,ha,impliesG.post s t hs hp⟩
  · intro s₁ s₂ t₁ t₂ s₁' s₂' pre₁ pre₂ pub e₁ e₂
    exact allocatedVerify_ct_of_points (fun _ hp => allocatedPrefix_ok hI hN hp)
      (allocatedPrefix_ct (p256_ok hI) (allocatedInverse_relCT hI hN) allocatedUv_ct)
      (fun _ _ ps pt => Allocated.allocatedPoints_relCT Allocated.raw_correct (p256_ok hI) hL hO hT ps pt)
      jointTail_ct _ _ _ _ _ _ (vpreG_of (impliesG.pre _ pre₁)) (vpreG_of (impliesG.pre _ pre₂))
      (jacPublicG_of_spec pub) e₁ e₂


/-- `vg_ecdsa_p256_verify`, taking the hash function's output: the
verification above, run on the `len` bytes of the hash
(`Hash.verifyHash_verified_cons`). -/
theorem allocatedVerifyHash_verified (hL : Law Spec.P256.curve) (hO : PrimeOrder Spec.P256.curve) (hI : InvSounds)
    (hN : InvToM p256.C.n)
    (hT : CombOkW Spec.P256.curve 9 1 Impl.P256.p256G9 Impl.P256.p256G9Start) :
    Verified AArch64.target
      (Impl.Ecdsa.AArch64.VerifyHash.verifyHash Spec.Ecdsa.P256.inst.curve.len false P256Allocated.verify)
      (Spec.Ecdsa.P256.inst.verifyHashContract (AArch64.abi.withConsts P256Joint.p256v.combConsts) 80) :=
  Hash.verifyHash_verified_cons Proof.Ecdsa.Verify.p256_len (by decide) (allocatedVerify_verified hL hO hI hN hT)
    (by taint_decide) (Hash.hashSat_cons (by decide) sat_specG (by decide) fun r hr => by
      simp only [satStateG, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide))

/-- `vg_ecdsa_p256_verify` as emitted, cleanup included
(`P256Allocated.Fn.verifyHash`): it meets its contract in constant time and
returns without secret residue. What the cleanup needs of the code
(`Scrub.scrubSide`) is evaluated here, by the kernel. -/
theorem allocatedVerifyHash_scrubbed (hL : Law Spec.P256.curve) (hO : PrimeOrder Spec.P256.curve) (hI : InvSounds)
    (hN : InvToM p256.C.n)
    (hT : CombOkW Spec.P256.curve 9 1 Impl.P256.p256G9 Impl.P256.p256G9Start) :
    VerifiedScrubbed AArch64.target P256Allocated.Fn.verifyHash
      (Spec.Ecdsa.P256.inst.verifyHashContract (AArch64.abi.withConsts P256Joint.p256v.combConsts) 80) 32 :=
  AArch64.Scrub.verifiedScrubbedAll (api := Spec.Ecdsa.P256.verifyHashApi)
    { code := Impl.Ecdsa.AArch64.VerifyHash.verifyHash Spec.Ecdsa.P256.inst.curve.len false P256Allocated.verify
      verified := allocatedVerifyHash_verified hL hO hI hN hT } _
    (Proof.EcKey.AArch64.Scrub.verifyHashOk_consts _ _ _) (by dsimp only; lit_decide)

end VG.Proof.Ecdsa.Verify.AArch64

end
