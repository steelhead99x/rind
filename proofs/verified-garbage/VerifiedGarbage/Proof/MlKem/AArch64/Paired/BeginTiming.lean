module

public import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Begin
import VerifiedGarbage.Proof.MlKem.AArch64.Rej8Constants
import VerifiedGarbage.Proof.MlKem.AArch64.Noise.Cover
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Output
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import Std.Tactic.BVDecide.Normalize.Prop
meta import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Begin
meta import VerifiedGarbage.Proof.MlKem.AArch64.Rej8Constants
meta import VerifiedGarbage.Proof.MlKem.AArch64.Noise.Cover
meta import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Output
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Framework.AArch64.Syms
meta import Std.Tactic.BVDecide.Normalize.Prop
import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AArch64.VectorCaller
meta import VerifiedGarbage.Proof.Framework.AArch64.VectorCaller
import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Framework.RegSet
import VerifiedGarbage.Proof.Sha3.AArch64.Neon.X2Sums
meta import VerifiedGarbage.Proof.Sha3.AArch64.Neon.X2Sums
meta import VerifiedGarbage.Proof.Framework.RegSet
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Memory
meta import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Memory
public import VerifiedGarbage.Proof.Framework.AArch64.TaintEraseOff
public import VerifiedGarbage.Proof.MlKem.AArch64.Paired.NextBlock
public import VerifiedGarbage.Impl.MlKem.AArch64.Paired
public import VerifiedGarbage.Proof.MlKem.AArch64.Paired.FullInit
meta import VerifiedGarbage.Proof.Framework.AArch64.TaintEraseOff
meta import VerifiedGarbage.Proof.MlKem.AArch64.Paired.NextBlock
meta import VerifiedGarbage.Impl.MlKem.AArch64.Paired
meta import VerifiedGarbage.Proof.MlKem.AArch64.Paired.FullInit
import VerifiedGarbage.Proof.Sha3.AArch64.Neon.X2Lit
meta import VerifiedGarbage.Proof.Sha3.AArch64.Neon.X2Lit
public import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Reject
public import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Continue
public import VerifiedGarbage.Proof.MlKem.AArch64.Rej8Zero
import VerifiedGarbage.Proof.Framework.TaintSumGeneric
meta import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Continue
meta import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Reject
meta import VerifiedGarbage.Proof.MlKem.AArch64.Rej8Zero
meta import VerifiedGarbage.Proof.Framework.TaintSumGeneric

/-! ### `MlKem.AArch64.Paired.RejectTiming`, which this module and modules that import it used -/

section

/-! ### `MlKem.AArch64.Paired.Trace`, which this module and modules that import it used -/

section

/-! # Constant-time scalar wrappers around the public rejection loop -/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Paired
open VG VG.AArch64 VG.Proof.MlKem.AArch64
open VG.Impl.MlKem.AArch64

theorem rejectEntry_ct (buf out : Nat) : ConstantTime isa (fun _ => True)
    (VG.AArch64.Taint.Agree (Taint.ofRegs [])) (.block (rejectEntry buf out)) := by
  unfold rejectEntry ptrTo
  split <;> exact VG.Taint.constantTime (A := taint) (Taint.ofRegs [])
    (fun _ _ _ _ h => h) (hc := .block []) rfl

theorem continueEntry_ct : ConstantTime isa (fun _ => True)
    (VG.AArch64.Taint.Agree (Taint.ofRegs [])) (.block continueEntry) := by
  unfold continueEntry
  exact VG.Taint.constantTime (A := taint) (Taint.ofRegs [])
    (fun _ _ _ _ h => h) (hc := .block []) rfl

theorem moveFlag_ct (flag : Reg) : ConstantTime isa (fun _ => True)
    (VG.AArch64.Taint.Agree (Taint.ofRegs [])) (.block [mov flag .x0]) := by
  cases flag <;> exact VG.Taint.constantTime (A := taint) (Taint.ofRegs [])
    (fun _ _ _ _ h => h) (hc := .block []) rfl

theorem loadCheckpoint_ct (slot : Nat) : ConstantTime isa (fun _ => True)
    (VG.AArch64.Taint.Agree (Taint.ofRegs [.x19]))
    (.block [.ldr .x .x3 .x19 slot,.ldr .x .x4 .x19 (slot+8)]) :=
  VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x19]) (fun _ _ _ _ h => h) (hc := .block []) rfl

/-- Loading and storing a cursor at `x1`, whose address is public. -/
theorem cursor_ct : ConstantTime isa (fun _ => True)
    (VG.AArch64.Taint.Agree (Taint.ofRegs [.x1])) (.block [.ldr .x .x3 .x1 0,.ldr .x .x4 .x1 8]) :=
  VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x1]) (fun _ _ _ _ h => h) (hc := .block []) rfl

theorem storeCursor_ct : ConstantTime isa (fun _ => True)
    (VG.AArch64.Taint.Agree (Taint.ofRegs [.x1])) (.block [.str .x .x3 .x1 0,.str .x .x4 .x1 8]) :=
  VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x1]) (fun _ _ _ _ h => h) (hc := .block []) rfl

theorem zeroSuffix_ct (w16 : Bool) : ConstantTime isa (fun _ => True)
    (VG.AArch64.Taint.Agree (Taint.ofRegs [.x3,.x4])) (Rej8.zeroSuffix w16) := by
  cases w16 <;> exact VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x3,.x4]) (fun _ _ _ _ h => h) (by taint_decide)

end VG.Proof.MlKem.AArch64.Paired

end

end

@[expose] public section
namespace VG.Proof.MlKem.AArch64.Paired
open VG VG.AArch64 VG.Proof.MlKem.AArch64 VG.Spec.MlKem VG.Proof.MlKem

 theorem exec_post {c : Prog isa} {s t : State} {tr : List Leak} {Q : State→Prop}
    (h : WP isa c s Q) (e : Exec isa c s tr t) : Q t := by
  obtain ⟨_,u,eu,hu⟩ := h
  obtain ⟨_,rfl⟩ := Exec.det e eu
  exact hu

theorem segment_entry_relCT {w16 : Bool} (L : List Zq) (N : Nat) (B : Nat→Byte) (bP aP : Addr)
    (hN : 0<N) (hm : N%4=0) :
    RelCT isa (fun s u => Rej8.EntryW w16 L N B bP aP s ∧ Rej8.EntryW w16 L N B bP aP u ∧
      s.sp=u.sp ∧ s.gpr .x16=u.gpr .x16) (Impl.MlKem.AArch64.Rej8.rejLoop w16)
      (fun s u => s.sp=u.sp) := by
  intro s u tr ur s' u' h es eu
  obtain ⟨ht,hs,hu⟩ := Rej8.segment_relCT h.1 h.2.1 h.2.2.1 h.2.2.2 hN hm
    s u tr ur s' u' ⟨rfl,rfl⟩ es eu
  exact ⟨ht,hs.keep.sp.trans (h.2.2.1.trans hu.keep.sp.symm)⟩

theorem reject_relCT {w16 : Bool} {s u : State} {buf out : Nat} (hb : buf<4096) (ho : out<65536)
    {flag : Reg} (hf : flag≠.x3 ∧ flag≠.x4) {B : Nat→Byte}
    (ps : Rej8.EnvW w16 168 B (s.gpr .x19+BitVec.ofNat 64 buf) (s.gpr .x28+BitVec.ofNat 64 out) s)
    (pu : Rej8.EnvW w16 168 B (u.gpr .x19+BitVec.ofNat 64 buf) (u.gpr .x28+BitVec.ofNat 64 out) u)
    (cs : Rej8.Constants s) (cu : Rej8.Constants u)
    (hsp : s.sp=u.sp) (h19 : s.gpr .x19=u.gpr .x19) (h28 : s.gpr .x28=u.gpr .x28)
    (h16 : s.gpr .x16=u.gpr .x16) :
    RelCT isa (fun a b => a=s ∧ b=u) (Impl.MlKem.AArch64.Paired.reject buf out flag w16)
      (fun a b => RejectPostW w16 B (s.gpr .x28+BitVec.ofNat 64 out) flag s a ∧
        RejectPostW w16 B (u.gpr .x28+BitVec.ofNat 64 out) flag u b) := by
  have start : RelCT isa (fun a b => a=s ∧ b=u) (.block (rejectEntry buf out))
      (fun a b => Rej8.EntryW w16 [] 168 B (s.gpr .x19+BitVec.ofNat 64 buf)
        (s.gpr .x28+BitVec.ofNat 64 out) a ∧
        Rej8.EntryW w16 [] 168 B (s.gpr .x19+BitVec.ofNat 64 buf)
        (s.gpr .x28+BitVec.ofNat 64 out) b ∧ a.sp=b.sp ∧ a.gpr .x16=b.gpr .x16) := by
    intro a b tr ur a' b' h ea eb
    rcases h with ⟨ha,hb'⟩
    subst a; subst b
    have ht := rejectEntry_ct buf out s u tr ur a' b' trivial trivial
      (agree_of hsp (by simp)) ea eb
    obtain ⟨ka,ha⟩ := exec_post (rejectEntry_ok s hb ho ps cs) ea
    obtain ⟨kb,hb⟩ := exec_post (rejectEntry_ok u hb ho pu cu) eb
    refine ⟨ht,ha,?_,ka.sp.trans (hsp.trans kb.sp.symm),?_⟩
    · simpa only [h19,h28] using hb
    · rw [ka.get .x16,kb.get .x16,h16]
  have trace : RelCT isa (fun a b => a=s ∧ b=u)
      (Impl.MlKem.AArch64.Paired.reject buf out flag w16) (fun _ _=>True) := by
    refine RelCT.seq start (RelCT.seq (segment_entry_relCT [] 168 B _ _ (by decide) (by decide)) ?_)
    intro a b tr ur a' b' h ea eb
    exact ⟨moveFlag_ct flag a b tr ur a' b' trivial trivial (agree_of h (by simp)) ea eb,trivial⟩
  intro a b tr ur a' b' h ea eb
  rcases h with ⟨ha,hb'⟩
  subst a; subst b
  exact ⟨(trace s u tr ur a' b' ⟨rfl,rfl⟩ ea eb).1,
    exec_post (reject_ok s hb ho hf ps cs) ea,exec_post (reject_ok u hb ho hf pu cu) eb⟩

end VG.Proof.MlKem.AArch64.Paired

end

end

/-! ### `MlKem.AArch64.Paired.SqueezeTiming`, which this module and modules that import it used -/

section

/-! # Public-address timing for paired and singleton SHAKE128 generation -/
@[expose] public section
namespace VG.Proof.MlKem.AArch64.Paired
variable {sha3 : Bool}
open VG VG.AArch64 VG.Impl.MlKem.AArch64

theorem ct_eraseOff_eq {c d : Prog isa} (rs : List Reg)
    (he : Code.eraseOff c=d) {hc : VG.Taint.Hint taint.T}
    (h : (taint.check (Taint.ofRegs rs) d hc).isSome=true) :
    ConstantTime isa (fun _ => True) (VG.AArch64.Taint.Agree (Taint.ofRegs rs)) c :=
  VG.Taint.constantTime (A := taint) (Taint.ofRegs rs) (fun _ _ _ _ h => h)
    (Taint.isSome_check_of_eraseOff he h)

/-- `ct_eraseOff_eq` by the vector-aware analysis. -/
theorem vct_eraseOff_eq {c d : Prog isa} (rs : List Reg)
    (he : Code.eraseOff c=d) {hc : VG.Taint.Hint VectorTaint.T}
    (h : (VectorTaint.taint.check (VectorTaint.ofRegs rs) d hc).isSome=true) :
    ConstantTime isa (fun _ => True) (VG.AArch64.Taint.Agree (Taint.ofRegs rs)) c :=
  VectorTaint.constantTime (Taint.ofRegs rs) (fun _ _ _ _ h => h)
    (VectorTaint.isSome_check_of_eraseOff he h)

theorem init_ct (sb ss a b k : Nat) : ConstantTime isa (fun _ => True)
    (VG.AArch64.Taint.Agree (Taint.ofRegs [.x28]))
    (.block (Impl.MlKem.AArch64.Paired.init sb ss a b k)) := by
  unfold Impl.MlKem.AArch64.Paired.init ptrTo
  split <;> exact VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x28])
    (fun _ _ _ _ h => h) (hc := .block []) rfl

theorem initCall_ct (sb ss a b k : Nat) : ConstantTime isa (fun _ => True)
    (VG.AArch64.Taint.Agree (Taint.ofRegs [.x28])) (Impl.MlKem.AArch64.Paired.initCall sb ss a b k) := by
  by_cases hs : ss<4096 <;> by_cases hb : sb<4096
  · exact ct_eraseOff_eq [.x28] (d := Code.eraseOff (Impl.MlKem.AArch64.Paired.initCall 0 0 0 0 1))
      (by simp only [Impl.MlKem.AArch64.Paired.initCall,ptrTo,ite_eq_left hs,ite_eq_left hb]; rfl) (by taint_decide)
  · exact ct_eraseOff_eq [.x28] (d := Code.eraseOff (Impl.MlKem.AArch64.Paired.initCall 4096 0 0 0 1))
      (by simp only [Impl.MlKem.AArch64.Paired.initCall,ptrTo,ite_eq_left hs,ite_eq_right hb]; rfl) (by taint_decide)
  · exact ct_eraseOff_eq [.x28] (d := Code.eraseOff (Impl.MlKem.AArch64.Paired.initCall 0 4096 0 0 1))
      (by simp only [Impl.MlKem.AArch64.Paired.initCall,ptrTo,ite_eq_right hs,ite_eq_left hb]; rfl) (by taint_decide)
  · exact ct_eraseOff_eq [.x28] (d := Code.eraseOff (Impl.MlKem.AArch64.Paired.initCall 4096 4096 0 0 1))
      (by simp only [Impl.MlKem.AArch64.Paired.initCall,ptrTo,ite_eq_right hs,ite_eq_right hb]; rfl) (by taint_decide)

theorem nextBlock_ct : ConstantTime isa (fun _ => True)
    (VG.AArch64.Taint.Agree (Taint.ofRegs [.x19])) (nextBlock sha3) := by
  cases sha3
  -- With the call written out, the checks read the literal of the paired Keccak's code
  -- (`X2.code false`, `X2.code true`), which they do not look for behind `nextBlock`.
  · exact VectorTaint.constantTime (Taint.ofRegs [.x19]) (fun _ _ _ _ h => h)
      (by unfold nextBlock Impl.Sha3.AArch64.Neon.X2.call; taint_decide)
  · exact VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x19])
      (fun _ _ _ _ h => h) (by unfold nextBlock Impl.Sha3.AArch64.Neon.X2.call; taint_decide)

end VG.Proof.MlKem.AArch64.Paired

end

end

/-! ### `MlKem.AArch64.Paired.InitialTiming`, which only this module used -/

section

@[expose] public section
namespace VG.Proof.MlKem.AArch64.Paired
open VG VG.AArch64 VG.Spec.MlKem VG.Proof.MlKem
open VG.Impl.MlKem.AArch64

theorem rejectStart_ct (a b : Nat) : ConstantTime isa (fun _=>True) (VG.AArch64.Taint.Agree (Taint.ofRegs []))
    (.block (Paired.rejectStart a b)) := by
  unfold Paired.rejectStart ptrTo
  split <;> split <;> exact VG.Taint.constantTime (A:=taint) (Taint.ofRegs []) (fun _ _ _ _ h=>h) (hc:=.block []) rfl

theorem link_ct : ConstantTime isa (fun _=>True) (VG.AArch64.Taint.Agree (Taint.ofRegs [.x19]))
    (.block [.str .x .x30 .x19 1664]) :=
  VG.Taint.constantTime (A:=taint) (Taint.ofRegs [.x19]) (fun _ _ _ _ h=>h) (hc:=.block []) rfl

theorem unlink_ct : ConstantTime isa (fun _=>True) (VG.AArch64.Taint.Agree (Taint.ofRegs [.x19]))
    (.block [.ldr .x .x30 .x19 1664]) :=
  VG.Taint.constantTime (A:=taint) (Taint.ofRegs [.x19]) (fun _ _ _ _ h=>h) (hc:=.block []) rfl

theorem constants_ct : ConstantTime isa (fun _=>True) (VG.AArch64.Taint.Agree (Taint.ofRegs [.x19]))
    (.block Rej8.rejConsts) :=
  VG.Taint.constantTime (A:=taint) (Taint.ofRegs [.x19]) (fun _ _ _ _ h=>h) (by taint_decide)

theorem oneEntry_ct : ConstantTime isa (fun _=>True) (VG.AArch64.Taint.Agree (Taint.ofRegs []))
    (.block oneEntry) :=
  VG.Taint.constantTime (A:=taint) (Taint.ofRegs []) (fun _ _ _ _ h=>h) (hc:=.block []) rfl

theorem initialEnd_ct : ConstantTime isa (fun _=>True) (VG.AArch64.Taint.Agree (Taint.ofRegs []))
    (.block [mov .x6 .x22]) :=
  VG.Taint.constantTime (A:=taint) (Taint.ofRegs []) (fun _ _ _ _ h=>h) (hc:=.block []) rfl

theorem oneTail_ct : ConstantTime isa (fun _=>True) (VG.AArch64.Taint.Agree (Taint.ofRegs [.x1]))
    (.block (oneStore ++ oneNext)) :=
  VG.Taint.constantTime (A:=taint) (Taint.ofRegs [.x1]) (fun _ _ _ _ h=>h) (hc:=.block []) rfl

/-- An iteration of `rejectBoth` from a stream ready at the same place in both runs. -/
theorem oneBody_relCT {w16 : Bool} {t v : State} {B : Nat→Byte}
    (pt : OneReadyR w16 B t) (pv : OneReadyR w16 B v) (sp : t.sp=v.sp) (h20 : t.gpr .x20=v.gpr .x20)
    (h21 : t.gpr .x21=v.gpr .x21) (h1 : t.gpr .x1=v.gpr .x1) (h16 : t.gpr .x16=v.gpr .x16) :
    RelCT isa (fun x y=>x=t ∧ y=v) (oneBody w16) (fun _ _=>True) := by
  change RelCT isa _ (.seq (.block oneEntry) (.seq (Rej8.rejLoop w16) (.block (oneStore ++ oneNext)))) _
  refine RelCT.seq (R:=fun x y : State=>Rej8.EntryW w16 [] 168 B (t.gpr .x20) (t.gpr .x21) x ∧
    Rej8.EntryW w16 [] 168 B (t.gpr .x20) (t.gpr .x21) y ∧ x.sp=y.sp ∧ x.gpr .x16=y.gpr .x16 ∧
    x.gpr .x1=y.gpr .x1) ?_ ?_
  · intro x y tx ty x' y' h ex ey
    rcases h with ⟨rfl,rfl⟩
    obtain ⟨kx,px⟩ := exec_post (oneEntry_ok pt) ex
    obtain ⟨ky,py⟩ := exec_post (oneEntry_ok pv) ey
    refine ⟨oneEntry_ct x y tx ty x' y' trivial trivial (agree_of sp (by simp)) ex ey,px,
      by rw [h20,h21]; exact py,kx.sp.trans (sp.trans ky.sp.symm),
      by rw [kx.get .x16,ky.get .x16,h16],by rw [kx.get .x1,ky.get .x1,h1]⟩
  refine RelCT.seq (R:=fun x y : State=>x.sp=y.sp ∧ x.gpr .x1=y.gpr .x1) ?_ ?_
  · intro x y tx ty x' y' h ex ey
    obtain ⟨ht,hx,hy⟩ := Rej8.segment_relCT h.1 h.2.1 h.2.2.1 h.2.2.2.1 (by decide) (by decide)
      x y tx ty x' y' ⟨rfl,rfl⟩ ex ey
    exact ⟨ht,hx.keep.sp.trans (h.2.2.1.trans hy.keep.sp.symm),
      by rw [hx.keep.get .x1,hy.keep.get .x1,h.2.2.2.2]⟩
  · intro x y tx ty x' y' h ex ey
    exact ⟨oneTail_ct x y tx ty x' y' trivial trivial
      (agree_of h.1 (by intro r hr; rw [List.mem_singleton.mp hr]; exact h.2)) ex ey,trivial⟩

/-- Between the iterations of `rejectBoth` (for the trace): the second stream ready. -/
def InitialMid (w16 : Bool) (B : Nat→Byte) (p oB : Addr) (s t : State) : Prop :=
  Keep initialRegs s t ∧ Rej8.Constants t ∧ t.gpr .x20=p+BitVec.ofNat 64 904 ∧ t.gpr .x21=oB ∧
    t.gpr .x1=p+BitVec.ofNat 64 1696 ∧ Rej8.EnvW w16 168 B (p+BitVec.ofNat 64 904) oB t

theorem initialMid_of {w16 : Bool} {s u : State} {A B : Spec.Sha3.State} {p oA oB table : Addr}
    (h : LoopReady w16 A B p oA oB table s) (hu : OnePostW w16 (shakeStream A) s u) :
    InitialMid w16 (shakeStream B) p oB s u := by
  obtain ⟨kt,_,ct,t20,t21,t23,t1,_,ea,eb⟩ := h.inv
  have sA : Region.Sub ⟨p+BitVec.ofNat 64 1680,16⟩ ⟨p,2048⟩ := Offset.sub_base _ (by decide)
  have hf : Frame [polyRegion oA,⟨p+BitVec.ofNat 64 1680,16⟩] s.mem u.mem := by
    have := hu.frame; rw [t1,t21] at this; exact this
  refine ⟨hu.keep.mono,hu.constants,by rw [hu.x20,t20,ptr_add],by rw [hu.x21,t23],
    by rw [hu.x1,t1,ptr_add],?_⟩
  refine eb.frame hu.keep.rd hu.keep.wr (hu.keep.get .x16) hf ?_ ?_
  · simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    exact ⟨(h.pre.da.sub_right (Offset.sub_base _ (by decide))).symm,
      Offset.disjoint p (d:=904) (n:=508) (e:=1680) (k:=16) (by decide) (by decide) (by decide)⟩
  · intro mask hm
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    exact ⟨ea.tableDisj mask hm,(h.pre.dt mask hm).sub_right sA⟩

theorem initial_relCT {w16 : Bool} {s u : State} {A B : Spec.Sha3.State} {p oA oB table : Addr}
 (hs : LoopReady w16 A B p oA oB table s) (hu : LoopReady w16 A B p oA oB table u) (sp : s.sp=u.sp) :
 RelCT isa (fun x y=>x=s ∧ y=u) (initialCode w16) (fun _ _=>True) := by
  let M := fun (r : State) => InitialMid w16 (shakeStream B) p oB r
  let I : Nat → State → State → Prop := fun n t v =>
    (n=2 ∧ t=s ∧ v=u) ∨ (n=1 ∧ M s t ∧ M u v)
  have ready0 {r : State} (hr : LoopReady w16 A B p oA oB table r) : OneReadyR w16 (shakeStream A) r := by
    obtain ⟨kt,_,ct,t20,t21,_,t1,_,ea,_⟩ := hr.inv
    refine ⟨by rw [t20,t21]; exact ea,ct,?_,?_,?_⟩
    · rw [t1]; exact Noise.inScratch hr.pre.scratch (by decide) (by decide)
    · rw [t1,BitVec.add_assoc]; exact Noise.inScratch (off:=1688) hr.pre.scratch (by decide) (by decide)
    · rw [t1,t21]; exact hr.pre.da.sub_right (Offset.sub_base _ (by decide))
  have ready1 {r t : State} (hr : LoopReady w16 A B p oA oB table r) (ht : M r t) : OneReadyR w16 (shakeStream B) t := by
    obtain ⟨kt,ct,t20,t21,t1,eb⟩ := ht
    refine ⟨by rw [t20,t21]; exact eb,ct,?_,?_,?_⟩
    · rw [t1,kt.wr]; exact Noise.inScratch hr.pre.scratch (by decide) (by decide)
    · rw [t1,kt.wr,BitVec.add_assoc]; exact Noise.inScratch (off:=1704) hr.pre.scratch (by decide) (by decide)
    · rw [t1,t21]; exact hr.pre.db.sub_right (Offset.sub_base _ (by decide))
  have loop : RelCT isa (I 2) (.loop (oneBody w16) (.nonzero .x .x6)) (fun t v=>t.sp=v.sp) := by
    refine RelCT.loop (M:=isa) I (fun n => ?_) 2
    intro t v tt tv t' v' hI et ev
    rcases hI with ⟨rfl,rfl,rfl⟩|⟨rfl,it,iv⟩
    · have hs' := hs.inv
      have hu' := hu.inv
      have tq := oneBody_relCT (ready0 hs) (ready0 hu) sp
        (by rw [hs'.2.2.2.1,hu'.2.2.2.1]) (by rw [hs'.2.2.2.2.1,hu'.2.2.2.2.1])
        (by rw [hs'.2.2.2.2.2.2.1,hu'.2.2.2.2.2.2.1]) (by rw [hs.tablePtr,hu.tablePtr])
        _ _ tt tv t' v' ⟨rfl,rfl⟩ et ev
      have pt := exec_post (oneBody_ok (ready0 hs)) et
      have pv := exec_post (oneBody_ok (ready0 hu)) ev
      have e6 : ∀ {r w' : State}, LoopReady w16 A B p oA oB table r → OnePostW w16 (shakeStream A) r w' →
          isa.eval (.nonzero .x .x6) w'=some true := by
        intro r w' hr hw'
        rw [eval_nonzero,hw'.x6,hr.inv.2.2.2.2.2.2.1,hr.pre.ptr,x6_after]; rfl
      refine ⟨tq.1,by rw [e6 hs pt,e6 hu pv],fun h => (by rw [e6 hs pt] at h; cases h),
        fun _ => ⟨1,by decide,.inr ⟨rfl,initialMid_of hs pt,initialMid_of hu pv⟩⟩⟩
    · have tq := oneBody_relCT (ready1 hs it) (ready1 hu iv) (it.1.sp.trans (sp.trans iv.1.sp.symm))
        (by rw [it.2.2.1,iv.2.2.1]) (by rw [it.2.2.2.1,iv.2.2.2.1])
        (by rw [it.2.2.2.2.1,iv.2.2.2.2.1]) (by rw [it.1.get .x16,iv.1.get .x16,hs.tablePtr,hu.tablePtr])
        t v tt tv t' v' ⟨rfl,rfl⟩ et ev
      have pt := exec_post (oneBody_ok (ready1 hs it)) et
      have pv := exec_post (oneBody_ok (ready1 hu iv)) ev
      have e6 : ∀ {r w w' : State}, LoopReady w16 A B p oA oB table r → M r w →
          OnePostW w16 (shakeStream B) w w' → isa.eval (.nonzero .x .x6) w'=some false := by
        intro r w w' hr hw hw'
        rw [eval_nonzero,hw'.x6,hw.2.2.2.2.1,hw.1.get .x19,hr.pre.ptr,x6_after]; rfl
      refine ⟨tq.1,by rw [e6 hs it pt,e6 hu iv pv],
        fun _ => pt.keep.sp.trans (it.1.sp.trans (sp.trans (iv.1.sp.symm.trans pv.keep.sp.symm))),
        fun h => (by rw [e6 hs it pt] at h; cases h)⟩
  refine RelCT.seq (loop.mono (fun _ _ h => .inl ⟨rfl,h.1,h.2⟩) fun _ _ h => h) ?_
  intro t v tt tv t' v' h et ev
  exact ⟨initialEnd_ct t v tt tv t' v' trivial trivial (agree_of h (by simp)) et ev,trivial⟩

/-- A call that keeps `x30` leaks what its code does, from its entry, and the address it is kept at. -/
theorem linked_relCT {name : String} {c : Prog isa} {s u : State} {p : Addr} {P Q : State → Prop}
    (s19 : s.gpr .x19=p) (u19 : u.gpr .x19=p) (sp : s.sp=u.sp)
    (sw : InRegions s.wr (p+BitVec.ofNat 64 1664) 8) (uw : InRegions u.wr (p+BitVec.ofNat 64 1664) 8)
    (hP : ∀ t, Keep linkRegs s t → t.mem=s.mem.writeW (p+BitVec.ofNat 64 1664) (s.gpr .x30) → t.syms=s.syms → P t)
    (hQ : ∀ t, Keep linkRegs u t → t.mem=u.mem.writeW (p+BitVec.ofNat 64 1664) (u.gpr .x30) → t.syms=u.syms → Q t)
    (wP : ∀ t, P t → WP isa c t fun v => v.gpr .x19=p ∧ v.sp=s.sp)
    (wQ : ∀ t, Q t → WP isa c t fun v => v.gpr .x19=p ∧ v.sp=u.sp)
    (hc : ∀ t v, P t → Q v → RelCT isa (fun x y=>x=t ∧ y=v) c (fun _ _=>True)) :
    RelCT isa (fun x y=>x=s ∧ y=u) (Impl.MlKem.AArch64.Paired.linked name c) (fun _ _=>True) := by
  have store : ∀ {r : State}, r.gpr .x19=p → InRegions r.wr (p+BitVec.ofNat 64 1664) 8 →
      WP isa (.block [.str .x .x30 .x19 1664]) r fun t =>
        Keep linkRegs r t.callEntry ∧ t.callEntry.mem=r.mem.writeW (p+BitVec.ofNat 64 1664) (r.gpr .x30) ∧
          t.callEntry.syms=r.syms ∧ t.gpr .x19=p ∧ t.sp=r.sp := by
    intro r r19 rw'
    have save : WP isa (.block [.str .x .x30 .x19 1664]) r fun s₁ =>
        MemTo r s₁ (r.mem.writeW (p+BitVec.ofNat 64 1664) (r.gpr .x30)) :=
      wp_strx (a := p+BitVec.ofNat 64 1664) ⟨by decide,by decide⟩ (by rw [r19]) rw' fun s₁ h₁ => wp_nil h₁
    refine WP.mono_syms save fun s₁ h₁ y₁ => ?_
    have kl : Keep linkRegs s₁ s₁.callEntry :=
      ⟨fun r hr => State.callEntry_gpr s₁ hr,rfl,rfl,rfl,fun _ _ => rfl⟩
    exact ⟨(h₁.keep.trans kl).mono (by simp),h₁.mem,y₁,by rw [h₁.gpr,r19],h₁.sp⟩
  refine RelCT.seq (R:=fun x y : State=>P x.callEntry ∧ Q y.callEntry) ?_ (RelCT.seq
    (R:=fun x y : State=>x.sp=y.sp ∧ x.gpr .x19=y.gpr .x19) ?_ ?_)
  · intro x y tx ty x' y' h ex ey
    rcases h with ⟨rfl,rfl⟩
    obtain ⟨kx,mx,sx,_⟩ := exec_post (store s19 sw) ex
    obtain ⟨ky,my,sy,_⟩ := exec_post (store u19 uw) ey
    exact ⟨link_ct x y tx ty x' y' trivial trivial
      (agree_of sp (by intro r hr; rw [List.mem_singleton.mp hr,s19,u19])) ex ey,hP _ kx mx sx,hQ _ ky my sy⟩
  · intro x y tx ty x' y' h ex ey
    cases ex with
    | call hx bx rx =>
      cases ey with
      | call hy bly ry =>
        rw [call_callEntry] at hx hy
        cases Option.some.inj hx
        cases Option.some.inj hy
        cases ret_eq rx
        cases ret_eq ry
        have px := exec_post (wP _ h.1) bx
        have py := exec_post (wQ _ h.2) bly
        exact ⟨by rw [(hc _ _ h.1 h.2 _ _ _ _ _ _ ⟨rfl,rfl⟩ bx bly).1],
          by rw [px.2,py.2,sp],by rw [px.1,py.1]⟩
  · intro x y tx ty x' y' h ex ey
    exact ⟨unlink_ct x y tx ty x' y' trivial trivial
      (agree_of h.1 (by intro r hr; rw [List.mem_singleton.mp hr]; exact h.2)) ex ey,trivial⟩

/-- **The first three blocks' rejection** leaks only public pointers and the streams. -/
theorem parse_relCT {w16 : Bool} {s u : State} {A B : Spec.Sha3.State} {oa ob : Nat} {p outA outB table : Addr}
    (hoa : oa<65536) (hob : ob<65536) (hs : ParseReady A B oa ob p outA outB table s)
    (hu : ParseReady A B oa ob p outA outB table u) (sp : s.sp=u.sp) :
    RelCT isa (fun x y=>x=s ∧ y=u) (Paired.rejectBoth oa ob w16) (fun _ _=>True) := by
  let R := fun (r t : State)=>Only [.x21,.x23,.x20,.x1,.x22] r t ∧ t.gpr .x20=r.gpr .x19+BitVec.ofNat 64 400 ∧
        t.gpr .x21=r.gpr .x28+BitVec.ofNat 64 oa ∧ t.gpr .x23=r.gpr .x28+BitVec.ofNat 64 ob ∧
        t.gpr .x1=r.gpr .x19+BitVec.ofNat 64 1680 ∧ t.gpr .x22=1 ∧ t.syms=r.syms
  -- the function's entry: what the constants' block establishes from it
  let E := fun (r e : State)=>e.gpr .x19=p ∧ e.sp=r.sp ∧ WP isa (.block Rej8.rejConsts) e fun v=>
    Keep [.x9,.x16] e v ∧ LoopReady w16 A B p outA outB table v
  have entry : ∀ {r t : State}, ParseReady A B oa ob p outA outB table r → R r t → ∀ e, Keep linkRegs t e →
      e.mem=t.mem.writeW (p+BitVec.ofNat 64 1664) (t.gpr .x30) → e.syms=t.syms → E r e := by
    intro r t hr ⟨kt,t20,t21,t23,t1,t22,sy⟩ e ke me se
    exact ⟨(ke.get .x19).trans ((kt.get .x19).trans hr.ptr),ke.sp.trans kt.sp,
      WP.mono (loopReady_ok (w16 := w16) hr kt t20 t21 t23 t1 t22 ke me (se.trans sy))
        fun v ⟨kv,_,_,_,hv⟩ => ⟨kv,hv⟩⟩
  have body : ∀ {r e : State}, E r e →
      WP isa (.seq (.block Rej8.rejConsts) (initialCode w16)) e fun v => v.gpr .x19=p ∧ v.sp=r.sp := by
    intro r e ⟨e19,es,he⟩
    refine WP.seq (WP.mono he fun v ⟨kv,hv⟩ => WP.mono (initial_ok hv.pre hv.inv) fun t ht => ?_)
    exact ⟨(ht.keep.get .x19).trans hv.pre.ptr,ht.keep.sp.trans (kv.sp.trans es)⟩
  refine RelCT.seq (R:=fun x y : State=>R s x ∧ R u y) ?_ ?_
  · intro x y tx ty x' y' h ex ey
    rcases h with ⟨rfl,rfl⟩
    obtain ⟨kx,x20,x21,x23,x1,x22,sx⟩ := exec_post (WP.mono_syms (R := R x) (rejectStart_ok hoa hob)
      fun t ⟨k,a,b,c,d,e⟩ sy => ⟨k,a,b,c,d,e,sy⟩) ex
    obtain ⟨ky,y20,y21,y23,y1,y22,sy⟩ := exec_post (WP.mono_syms (R := R y) (rejectStart_ok hoa hob)
      fun t ⟨k,a,b,c,d,e⟩ sy => ⟨k,a,b,c,d,e,sy⟩) ey
    exact ⟨rejectStart_ct oa ob x y tx ty x' y' trivial trivial (agree_of sp (by simp)) ex ey,
      ⟨kx,x20,x21,x23,x1,x22,sx⟩,⟨ky,y20,y21,y23,y1,y22,sy⟩⟩
  intro x y tx ty x' y' h ex ey
  have hx := h.1
  have hy := h.2
  have rel : RelCT isa (fun a b=>a=x ∧ b=y) (Paired.linked ("vg_mlkem_reject_both" ++ if w16 then "_w16" else "")
      (.seq (.block Rej8.rejConsts) (initialCode w16))) (fun _ _=>True) := by
    refine linked_relCT (P := E s) (Q := E u) ((hx.1.get .x19).trans hs.ptr) ((hy.1.get .x19).trans hu.ptr)
      (hx.1.sp.trans (sp.trans hy.1.sp.symm)) (by rw [hx.1.wr]; exact hs.slot) (by rw [hy.1.wr]; exact hu.slot)
      (entry hs hx) (entry hu hy) (fun t ht => by rw [hx.1.sp]; exact body ht) (fun t ht => by rw [hy.1.sp]; exact body ht)
      fun a b ha hb => ?_
    refine RelCT.seq (R:=fun c d : State=>LoopReady w16 A B p outA outB table c ∧
      LoopReady w16 A B p outA outB table d ∧ c.sp=d.sp) ?_ ?_
    · intro c d tc td c' d' hcd ec ed
      rcases hcd with ⟨rfl,rfl⟩
      have pc := exec_post ha.2.2 ec
      have pd := exec_post hb.2.2 ed
      exact ⟨constants_ct c d tc td c' d' trivial trivial
        (agree_of (by rw [ha.2.1,hb.2.1,sp]) (by intro r hr; rw [List.mem_singleton.mp hr,ha.1,hb.1])) ec ed,
        pc.2,pd.2,by rw [pc.1.sp,pd.1.sp,ha.2.1,hb.2.1,sp]⟩
    · intro c d tc td c' d' hcd ec ed
      exact initial_relCT hcd.1 hcd.2.1 hcd.2.2 c d tc td c' d' ⟨rfl,rfl⟩ ec ed
  exact rel x y tx ty x' y' ⟨rfl,rfl⟩ ex ey

end VG.Proof.MlKem.AArch64.Paired

end

end

/-! # The initial paired matrix parse observes only the public seed -/
@[expose] public section
namespace VG.Proof.MlKem.AArch64.Paired
variable {sha3 : Bool}
open VG VG.AArch64 VG.Proof.MlKem

def prepareCode (sha3 : Bool) (sb ss a b k : Nat) : Prog isa :=
 .seq (.block (Impl.MlKem.AArch64.Paired.init sb ss a b k)) (Impl.MlKem.AArch64.Paired.squeeze sha3)

structure BeginInput (sb ss oa ob : Nat) (p seed outA outB table : Addr) (s : State) : Prop where
 ptr : s.gpr .x28+BitVec.ofNat 64 ss=p
 seedPtr : s.gpr .x28+BitVec.ofNat 64 sb=seed
 outLeft : s.gpr .x28+BitVec.ofNat 64 oa=outA
 outRight : s.gpr .x28+BitVec.ofNat 64 ob=outB
 readable : ∀j<4,InRegions (s.rd++s.wr) (seed+BitVec.ofNat 64 (8*j)) 8
 separate : (Region.mk seed 32).Disjoint ⟨p,2048⟩
 context : Context p outA outB table s
 symbol : s.syms "VG_MLKEM_REJ_SHUFFLE"=table

structure Prepared (A B : Spec.Sha3.State) (oa ob : Nat) (p outA outB table : Addr) (s t : State) : Prop where
 keep : Keep startRegs s t
 ready : ParseReady A B oa ob p outA outB table t

theorem prepare_ok {s : State} {p seed outA outB table : Addr} {sb ss a b k oa ob : Nat}
    (hss : ss<65536) (hsb : sb+32≤32768) (h8 : sb%8=0)
    (h : BeginInput sb ss oa ob p seed outA outB table s) :
    WP isa (prepareCode sha3 sb ss a b k) s
      (Prepared (seedState s.mem seed a k) (seedState s.mem seed b k) oa ob p outA outB table s) :=
  WP.mono_syms (start_ok (sha3 := sha3) (a:=a) (b:=b) (k:=k) hss hsb h8
    h.ptr h.seedPtr h.readable h.context.scratch h.separate) fun u ⟨ku,fu,_,u19,_,_,buA,buB⟩ sy =>
    ⟨ku,h.context.frame ku.rd ku.wr (fu.mono (by simp [stepWrites])),u19,by rw [ku.get .x28]; exact h.outLeft,
      by rw [ku.get .x28]; exact h.outRight,by rw [sy]; exact h.symbol,fun i hi => buA.byte hi,fun i hi => buB.byte hi⟩

theorem prepare_ct (sb ss a b k : Nat) : ConstantTime isa (fun _=>True)
    (VG.AArch64.Taint.Agree (Taint.ofRegs [.x28])) (prepareCode sha3 sb ss a b k) := by
  cases sha3
  · by_cases hs : ss<4096
    · -- The call of the paired Keccak by its summary (`X2Sums.erased`).
      obtain ⟨hc, h⟩ : ∃ hc, (VectorTaint.taint.check (VectorTaint.ofRegs [.x28])
          (Code.eraseOff (prepareCode false 0 0 0 0 1)) hc).isSome = true := by
        taint_decide_sum [VG.Proof.Sha3.AArch64.Neon.X2Sums.erased]
      exact vct_eraseOff_eq [.x28]
        (by simp only [prepareCode,Impl.MlKem.AArch64.Paired.init,Impl.MlKem.AArch64.ptrTo,ite_eq_left hs]; rfl) h
    · -- The call of the paired Keccak by its summary (`X2Sums.erased`).
      obtain ⟨hc, h⟩ : ∃ hc, (VectorTaint.taint.check (VectorTaint.ofRegs [.x28])
          (Code.eraseOff (prepareCode false 0 4096 0 0 1)) hc).isSome = true := by
        taint_decide_sum [VG.Proof.Sha3.AArch64.Neon.X2Sums.erased]
      exact vct_eraseOff_eq [.x28]
        (by simp only [prepareCode,Impl.MlKem.AArch64.Paired.init,Impl.MlKem.AArch64.ptrTo,ite_eq_right hs]; rfl) h
  · by_cases hs : ss<4096
    · apply ct_eraseOff_eq [.x28]
        (d:=Code.eraseOff (prepareCode true 0 0 0 0 1))
        (by simp only [prepareCode,Impl.MlKem.AArch64.Paired.init,Impl.MlKem.AArch64.ptrTo,ite_eq_left hs]; rfl)
      taint_decide
    · apply ct_eraseOff_eq [.x28]
        (d:=Code.eraseOff (prepareCode true 0 4096 0 0 1))
        (by simp only [prepareCode,Impl.MlKem.AArch64.Paired.init,Impl.MlKem.AArch64.ptrTo,ite_eq_right hs]; rfl)
      taint_decide
theorem begin_relCT {w16 : Bool} {s u : State} {p seed outA outB table : Addr} {sb ss a b k oa ob : Nat}
    (hss : ss<65536) (hsb : sb+32≤32768) (h8 : sb%8=0) (hoa : oa<65536) (hob : ob<65536)
    (ps : BeginInput sb ss oa ob p seed outA outB table s) (pu : BeginInput sb ss oa ob p seed outA outB table u)
    (sp : s.sp=u.sp) (base : s.gpr .x28=u.gpr .x28)
    (seedA : seedState s.mem seed a k=seedState u.mem seed a k)
    (seedB : seedState s.mem seed b k=seedState u.mem seed b k) :
    RelCT isa (fun t v=>t=s ∧ v=u) (beginCode sha3 sb ss a b k oa ob w16)
      (fun t v=>BeginPostW w16 (seedState s.mem seed a k) (seedState s.mem seed b k) p outA outB table s t ∧
        BeginPostW w16 (seedState u.mem seed a k) (seedState u.mem seed b k) p outA outB table u v) := by
  let R := fun t v : State=>Prepared (seedState s.mem seed a k) (seedState s.mem seed b k) oa ob p outA outB table s t ∧
    Prepared (seedState u.mem seed a k) (seedState u.mem seed b k) oa ob p outA outB table u v
  have start : RelCT isa (fun t v=>t=s ∧ v=u) (prepareCode sha3 sb ss a b k) R := by
    intro t v tr ur t' v' h et ev
    rcases h with ⟨ht,hv⟩; subst t; subst v
    exact ⟨prepare_ct (sha3 := sha3) sb ss a b k s u tr ur t' v' trivial trivial
      (agree_of sp (by intro r hr; rw [List.mem_singleton.mp hr]; exact base)) et ev,
      exec_post (prepare_ok (sha3 := sha3) hss hsb h8 ps) et,exec_post (prepare_ok (sha3 := sha3) hss hsb h8 pu) ev⟩
  have grouped : RelCT isa (fun t v=>t=s ∧ v=u)
      (.seq (prepareCode sha3 sb ss a b k) (Impl.MlKem.AArch64.Paired.rejectBoth oa ob w16)) (fun _ _=>True) := by
    refine RelCT.seq start ?_
    intro t v tr ur t' v' h et ev
    exact parse_relCT hoa hob h.1.ready (by rw [seedA,seedB]; exact h.2.ready)
      (h.1.keep.sp.trans (sp.trans h.2.keep.sp.symm)) t v tr ur t' v' ⟨rfl,rfl⟩ et ev
  have trace : RelCT isa (fun t v=>t=s ∧ v=u) (beginCode sha3 sb ss a b k oa ob w16) (fun _ _=>True) :=
    RelCT.assoc grouped
  intro t v tr ur t' v' h et ev
  rcases h with ⟨ht,hv⟩; subst t; subst v
  exact ⟨(trace s u tr ur t' v' ⟨rfl,rfl⟩ et ev).1,
    exec_post (begin_ok (sha3 := sha3) hss hsb h8 hoa hob ps.ptr ps.seedPtr ps.outLeft ps.outRight ps.readable ps.separate ps.context ps.symbol) et,
    exec_post (begin_ok (sha3 := sha3) hss hsb h8 hoa hob pu.ptr pu.seedPtr pu.outLeft pu.outRight pu.readable pu.separate pu.context pu.symbol) ev⟩

end VG.Proof.MlKem.AArch64.Paired
