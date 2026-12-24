module

public import VerifiedGarbage.Impl.NatPairs
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Fprog
public import VerifiedGarbage.Proof.Weierstrass.Jac
import VerifiedGarbage.Proof.Weierstrass.AArch64.JacAdd
public import VerifiedGarbage.Proof.Weierstrass.AArch64.JacWindowLayout
import VerifiedGarbage.Proof.Weierstrass.Comb
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec

/-! ### `Weierstrass.AArch64.JacTreeArithmetic`, which the modules that import this one used -/

section

/-! Tree precomputation: even multiples double a previous table entry;
odd multiples add the original public point to the accumulator. -/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64
open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Proof.Mont.AArch64 VG.Proof.Mont Spec.Weierstrass
open VG.Proof.Ed25519.AArch64 (Keeps read_x)

theorem keeps_prog {M : Mod} {base : Addr} {W : List Nat} {s t : State} {rs : List Reg}
    (h : Keeps rs s t) (hr : ∀ r ∈ rs, r ∈ clob M.n) : ProgKeep M base W s t :=
  ⟨fun r hn => h.gpr r (fun hh => hn (hr r hh)),h.rd,h.wr,h.sp,fun _ _ _ => congrFun h.mem _⟩

end VG.Proof.Weierstrass.AArch64

end

end

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64
open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Proof.Mont.AArch64 VG.Proof.Mont Spec.Weierstrass

theorem nafNeg_ok {K : WinCfg} {C : Curve} {base : Addr} {size : Nat}
    {Sl : Nat → Prop} (hL : Lay K.M size Sl) (hAl : Aligned K.M Sl)
    (_hm : UnitMod C.p (2^(64*K.M.n))) {V : List Nat} {E : Nat → Fe C} {s : State}
    (hi : Inv K.M base size C.p Sl V E s)
    (hV : ∀ x∈[K.E.x,K.E.y,K.E.z,K.zero],x∈V)
    (hxy : K.E.x≠K.E.y) (hzy : K.E.z≠K.E.y) (hz : E K.zero=0)
    {P : Point C} (hp : InvJ C (E K.E.x) (E K.E.y) (E K.E.z) P) :
    WP isa (.block (VG.Impl.Mont.AArch64.sub K.M K.E.y K.zero K.E.y)) s fun t =>
      ProgKeep K.M base [K.E.y] s t ∧
      Inv K.M base size C.p Sl V (Fun.update E K.E.y (-E K.E.y)) t ∧
      InvJ C ((Fun.update E K.E.y (-E K.E.y)) K.E.x)
        ((Fun.update E K.E.y (-E K.E.y)) K.E.y)
        ((Fun.update E K.E.y (-E K.E.y)) K.E.z) (negPt P) := by
  have hs : ∀ x∈(FOp.sub K.E.y K.zero K.E.y).out::(FOp.sub K.E.y K.zero K.E.y).ins,Sl x := by
    intro x hx; apply hi.sl x; apply hV x
    simp only [FOp.out,FOp.ins,List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
    grind
  have hv : ∀ x∈(FOp.sub K.E.y K.zero K.E.y).ins,x∈V := by
    intro x hx; apply hV x
    simp only [FOp.ins,List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
    grind
  refine WP.mono (subRaw_ok hL hAl hi hs hv) fun t ⟨kt,it⟩ => ?_
  have he : FOp.run (.sub K.E.y K.zero K.E.y) E=Fun.update E K.E.y (-E K.E.y) := by
    simp only [FOp.run,hz]; congr 1
  rw [he] at it
  refine ⟨progKeep_of_op kt (by simp),it.sub (fun _ hx => List.mem_cons_of_mem _ hx),?_⟩
  simpa only [Fun.update_of_ne hxy,Fun.update_of_ne hzy,Fun.update_self] using hp.negY

end VG.Proof.Weierstrass.AArch64
