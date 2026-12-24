module

public import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
public import VerifiedGarbage.Impl.Ecdsa.P384.X86_64
public import VerifiedGarbage.Spec.EcKey.P384
public import VerifiedGarbage.Spec.Ecdh.Generic
import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
import VerifiedGarbage.Proof.Weierstrass.X86_64.P384Literals
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.P384Literals
meta import VerifiedGarbage.Impl.Fe48.X86_64.P384Window
import VerifiedGarbage.Impl.Weierstrass.X86_64.DoubleIn
meta import VerifiedGarbage.Impl.Scrub.X86_64.Fn
meta import VerifiedGarbage.Spec.EcKey.P384
public import VerifiedGarbage.Proof.Ecdh.X86_64.Main
import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Proof.Weierstrass.PrimeOrder
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
public import VerifiedGarbage.Proof.Ecdh.X86_64.WinJacA
public import VerifiedGarbage.Proof.Ecdh.X86_64.WinJacOdd
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.VerifiedAdx
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Win
import VerifiedGarbage.Proof.Weierstrass.X86_64.MxcsrInline
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
meta import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Ecdh.X86_64.Main

/-!
# ECDH over P-384 on x86-64 with AVX512_IFMA, and with AVX2: `Verified`

As `Verified.lean`, for `p384x` (`p384` multiplying modulo `p` with BMI2 and
ADX) and code whose window method's loop is in vectors:
`mulQP384Vec_ok` is `mulQJE_with` (`WinJacOdd.lean`) with `vwindow_ok`
(`Proof/Fe48/X86_64/P384Win.lean`) for its window method, which also writes the
vectors' part of the working space and what its inversion does (`eV`).
-/

@[expose] public section

namespace VG.Proof.Ecdh.X86_64.P384

open VG VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.Ecdh.X86_64
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdsa.X86_64.P384

variable {A : Impl.Fe48.X86_64.Vec}

/-- The window method's working space for P-384 leaves the vectors' part (`VLay`). -/
theorem vLay (hI : Weierstrass.X86_64.InvSounds) :
    Proof.Fe48.X86_64.P384.VLay (jwQO p384x) size A where
  lay := jwLayQO (p384x_ok hI) (Or.inr rfl)
  n6 := rfl
  sz := by decide
  sl := by decide +kernel
  tmp := by decide
  mo := by decide
  bits := by decide
  ry := by decide
  dy := by decide
  imm := by decide
  tv := by decide
  tt := by decide
  mt := by decide
  wz := by cases A <;> decide
  xmo := by cases A <;> decide +kernel
  xro := by cases A <;> decide +kernel
  xbits := by cases A <;> decide +kernel
  xtbl := by cases A <;> decide +kernel
  xr := by cases A <;> decide +kernel

/-- The inversion of the table, for the odd windows' configuration. -/
theorem invSpecJO {c : Cfg} (hc : CfgOk c) (h6 : c.n = 6) (hi : c.inverse ≠ none) {base : Addr}
    (hb : ∀ w ∈ invJACallW c, (jwQO c).bits + 5 * (jwQO c).J ≤ w.1 ∨ w.1 + w.2 ≤ (jwQO c).bits) :
    Weierstrass.X86_64.InvSpecJ (jwQO c) c.C base size (Impl.Ecdh.X86_64.Cfg.invJACall c) (invJACallW c) where
  ok := (invSpecJACall hc h6 hi).ok
  w := (invSpecJACall hc h6 hi (base := base)).w
  bits := hb

theorem p_ltO {c : Cfg} (hc : CfgOk c) : c.C.p < 2 ^ (64 * (jwQO c).M.n) := hc.p_lt

theorem oneO {c : Cfg} (hc : CfgOk c) :
    Weierstrass.toM c.C.p (2 ^ (64 * (jwQO c).M.n)) (jwQO c).one = 1 := by
  show Weierstrass.toM c.C.p (2 ^ (64 * c.n)) (c.mont 1) = 1
  rw [toM_cmont hc]; rfl

/-- What the window method writes besides its slots. -/
def eV (A : Impl.Fe48.X86_64.Vec) : List (Nat × Nat) :=
  (2240, 1296) :: (4096, 3840) :: (880, 96) :: (invJACallW p384x ++ Proof.Fe48.X86_64.P384.xz A)

theorem vW : Proof.Fe48.X86_64.P384.VW (jwQO p384x) (eV A) (invJACallW p384x) A where
  v := ⟨List.mem_cons_self, fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h)))⟩
  t := List.mem_cons_of_mem _ List.mem_cons_self
  d := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  i := fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
  mo := by cases A <;> decide +kernel
  ro := by cases A <;> decide +kernel
  bits := by cases A <;> decide +kernel
  it := by decide +kernel

theorem n_lt2 : 2 ^ (64 * p384x.n) + 2 * p384x.C.n ≤ 2 * 32 ^ (Impl.Ecdh.X86_64.Cfg.jwinJ p384x - 1) := by
  decide +kernel

/-- What the multiplication writes keeps the constants, `d` and the flag (`MulW`). -/
theorem mulQP384Vec_w (hI : Weierstrass.X86_64.InvSounds) : MulW p384x (mulQJW p384x ++ eV A) where
  fixed := (mulQJ_w (p384x_ok hI)).fixed.append (by cases A <;> (unfold FixedOk; decide))
  d := apart_append (mulQJ_w (p384x_ok hI)).d (by cases A <;> decide)
  flag := apart_append (mulQJ_w (p384x_ok hI)).flag (by cases A <;> decide)

end VG.Proof.Ecdh.X86_64.P384
