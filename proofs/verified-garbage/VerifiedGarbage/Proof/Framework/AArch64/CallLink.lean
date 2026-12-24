module

public import VerifiedGarbage.Proof.Framework.AArch64.Call
public import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
public import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.AArch64.Exec
public import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd

-- separate module: a framework rule for the ciphers' shared block functions.

/-!
# Calls that keep the link in a register, on AArch64

A call of a leaf (`viaReg`, `viaVec`, `Impl/CallLink/AArch64.lean`) runs the
leaf's code from a state with the link in the register, and the linkage
registers unknown (`viaReg_wp`, `viaVec_wp`), and keeps `x30`
(`viaReg_keeps_link`, `viaVec_keeps_link`).
-/

@[expose] public section

namespace VG.AArch64.CallLink

open VG VG.AArch64.RegUpd

/-- A leaf writes neither the link nor the registers `rs`. -/
def Leaf (rs : List Reg) (c : Prog isa) : Prop :=
  c.noCalls = true ∧ c.allInstrs (fun i => (Reg.x30 :: rs).all fun r => !clobbers i r) = true

theorem leaf_gpr {rs : List Reg} {c : Prog isa} (h : Leaf rs c) {r : Reg} (hr : r ∈ Reg.x30 :: rs)
    {s s' : State} {t : List Leak} (e : Exec isa c s t s') : s'.gpr r = s.gpr r := by
  obtain hc := h.2
  rw [Code.allInstrs_eq] at hc
  refine Exec.gpr (fun i hi => ?_) e (.inl h.1)
  simpa using List.all_eq_true.mp (List.all_eq_true.mp hc i hi) r hr

/-- A call of a leaf, from its code's execution. -/
theorem WP.callLeaf {rs : List Reg} {name : String} {c : Prog isa} (hl : Leaf rs c) {s : State}
    {Q : State → Prop} (h : WP isa c s.callEntry Q) :
    WP isa (.call name c) s fun u => Q u ∧ ∀ r ∈ rs, r ∉ linkRegs → u.gpr r = s.gpr r := by
  obtain ⟨t, u, e, q⟩ := h
  obtain g : ∀ r ∈ Reg.x30 :: rs, u.gpr r = s.callEntry.gpr r := fun r hr => leaf_gpr hl hr e
  obtain ret : isa.ret s.callEntry u = some u := by
    simp only [isa, VG.AArch64.ret, g .x30 List.mem_cons_self, ↓reduceIte]
  exact ⟨_, u, Exec.call (call_callEntry s) e ret, q, fun r hr hn =>
    (g r (List.mem_cons_of_mem _ hr)).trans (State.callEntry_gpr s hn)⟩

theorem run_mov (s : State) (d n : Reg) :
    runBlock isa [.addImm .x d n 0] s = some (s.write .x d (s.gpr n)) := by
  simp only [runBlock_cons, exec_addImm_x (by decide : 0 < 4096), State.read, BitVec.setWidth_eq,
    BitVec.add_zero, runStep_some, runBlock_nil]

theorem run_dup (s : State) (v : VReg) (r : Reg) :
    runBlock isa [.vop (.dup .d2 v r)] s = some (s.setV v (ofVDwords (s.gpr r) (s.gpr r))) := by
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, VOp.eval, Option.map_some]

theorem run_umov (s : State) (r : Reg) (v : VReg) :
    runBlock isa [.umov .x r v 0] s = some (s.write .x r ((s.v v).extractLsb' 0 64)) := by
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, Size.bits, Nat.zero_mul, Nat.mul_zero,
    show (0 : Nat) < 128 by decide, ite_true]

theorem ofVDwords_low (x : BitVec 64) : (ofVDwords x x).extractLsb' 0 64 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ofVDwords, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
    Nat.zero_add, ite_true]

/-- What a block ends in, from its run. -/
theorem of_run {p : List Instr} {s u s' : State} {t : List Leak} (h : runBlock isa p s = some u)
    (e : Exec isa (.block p) s t s') : s' = u := by
  obtain ⟨t', u', e', hu⟩ : WP isa (.block p) s (fun x => x = u) := WP.of_runBlock ⟨u, h, rfl⟩
  rw [← hu]
  exact (Exec.det e e').2

/-- A call that keeps the link in a register its callee does not write. -/
noncomputable def linkCall : Prog isa → Bool
  | .seq (.block [.addImm .x r .x30 0]) (.seq (.call _ b) (.block [.addImm .x .x30 q 0])) =>
    r == q && !linkRegs.contains r && b.allInstrs (fun i => !clobbers i r)
  | .seq (.block [.vop (.dup .d2 v .x30)]) (.seq (.call _ b) (.block [.umov .x .x30 w 0])) =>
    v == w && b.allInstrs (fun i => !vclobbers i v)
  | _ => false

/-- The code keeps `x30`: no instruction writes it, but around calls that
keep it in a register (`linkCall`). -/
noncomputable def linkSafe : Prog isa → Bool
  | .block is => is.all fun i => !clobbers i .x30
  | .seq a b => linkCall (.seq a b) || (linkSafe a && linkSafe b)
  | .ite _ a b => linkSafe a && linkSafe b
  | .loop b _ => linkSafe b
  | _ => false

kernel_fn linkSafe

end VG.AArch64.CallLink
