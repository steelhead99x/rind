module
public import VerifiedGarbage.Proof.Weierstrass.JacMul
public import VerifiedGarbage.Proof.Weierstrass.X86_64.NafTableTimingInit

import VerifiedGarbage.Proof.Weierstrass.X86_64.NafTableTimingStep
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombDigit
import VerifiedGarbage.Impl.Weierstrass.Layout.Point
import VerifiedGarbage.Proof.Framework.RelCTAssoc

/-! Public table construction has equal traces for equal input field values. -/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64
open VG VG.X86_64 VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64
open VG.Proof.Mont VG.Proof.Mont.X86_64 Spec.Weierstrass

theorem nafTable_relCT {K : WinCfg} {C : Curve} {base : Addr} {size : Nat}
    (hL : NafLay K size) (hJ : 1≤K.J ∧ 4*K.J≤64*K.M.n+4) (hm : UnitMod C.p (2^(64*K.M.n)))
    (ht : K.tbl<2^31) (hOne : K.one<C.p) {dbl : RcbSlots → Pt → Pt → List FOp} (hc : NafTableChecks K dbl) {E : Nat → Fe C}
    (hds : JDblShape dbl := by exact jdblShape_dblJMul) :
    RelCT isa (FieldPair K.M base size C.p (·∈nafSlots K) (winRo K) E)
      (Naf.table K dbl).inline (NafTablePair K C base size 8) := by
  let I := fun j s t => 1≤j ∧ j≤7 ∧ NafTablePair K C base size (8-j) s t
  have step : ∀ j, RelCT isa (I j) (Naf.tableStep K dbl).inline (fun s t =>
      eval .b s=eval .b t ∧
      (eval .b s=some false → NafTablePair K C base size 8 s t) ∧
      (eval .b s=some true → ∃ n<j, I n s t)) := by
    intro j
    by_cases hj : 1≤j
    · by_cases hj7 : j≤7
      · refine (nafTable_step_relCT hL hJ hm ht hOne (m:=8-j) (by omega_using [hj]) hc hds).mono
          (P':=I j) (fun _ _ h => h.2.2) ?_
        intro s t ⟨hp,cs,ct⟩
        refine ⟨cs.trans ct.symm,fun he => ?_,fun he => ?_⟩
        · change s.cf=some false at he
          have hn := of_decide_eq_false (Option.some.inj (cs.symm.trans he))
          have hj1 : j=1 := by omega_using [hj, hn]
          subst j
          exact hp
        · change s.cf=some true at he
          have hy := of_decide_eq_true (Option.some.inj (cs.symm.trans he))
          refine ⟨j-1,by omega_using [hj],by omega_using [hy],by omega_using [hj7],?_⟩
          rw [show 8-(j-1)=8-j+1 from by omega_using [hj, hj7]]
          exact hp
      · exact RelCT.of_false (fun _ _ h => hj7 h.2.1)
    · exact RelCT.of_false (fun _ _ h => hj h.1)
  unfold Naf.table
  simp only [Code.inline]
  apply RelCT.assoc
  apply RelCT.seq (nafTable_init_relCT hL hm hc hds)
  exact (RelCT.loop I step 7).mono (fun _ _ hp => ⟨by decide,by decide,hp⟩) (fun _ _ h => h)

end VG.Proof.Weierstrass.X86_64
