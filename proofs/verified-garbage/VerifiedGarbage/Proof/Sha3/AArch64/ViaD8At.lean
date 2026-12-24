module

public import VerifiedGarbage.Proof.Sha3.AArch64.CallD8
public import VerifiedGarbage.Impl.Sha3.AArch64.ViaD8
public import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
public import VerifiedGarbage.Proof.Framework.Semantics
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.AArch64.LaneSave
public import VerifiedGarbage.Proof.Framework.AArch64.LaneRestore
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
public import VerifiedGarbage.Proof.Framework.AArch64.Call
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
public import VerifiedGarbage.Proof.Framework.AArch64.CallWipeConsts

/-!
# Calls of a function made calls by its address in `d8`

`Code.viaD8At n c` is `c` with each call of the function `n` made a call by
the address in `d8` (`umov x16, v8.d[0]`, then `blr x16`, one candidate):
the code of a caller that is the same for every implementation of `n` it
calls. Where `d8` holds `n`'s address (`D8 n`) and `c` writes no `v8`, so
that it still does at each call, each run of `c` is one of `c` made so
(`Exec.toD8`), from the same state to the same state: `blr` enters `n` from
the state the call does, `x16` aside, which the call overwrites. So code
verified against a contract `k` is verified made so against
`Contract.d8 n k` (`Verified.viaD8At`), constant time included: a run of it
leaks what the run of `c` does, with `n`'s address, which two runs agree on,
at each call (`Exec.ofD8`), at the same places in two runs whose runs of `c`
leak the same, since what code leaks tells where each part of it ends
(`Exec.prefix`).
-/

-- separate module: the framework for any caller of a function by `d8`, which SM4-GCM's and AES-GCM's
-- functions build on, apart from their proofs, which are slow to rebuild.

@[expose] public section

namespace VG.Proof.Sha3.AArch64

open VG VG.AArch64 VG.Impl.Sha3.AArch64

/-! ## The registers along a run -/

/-- Instruction `i` writes none of the registers `L` gives. -/
def NoVW (L : List (String × VReg)) (i : Instr) : Prop := ∀ p ∈ L, vclobbers i p.2 = false

/-- Each register `L` gives holds, in its low 64 bits, the address of the
function `L` pairs it with. -/
def DL (L : List (String × VReg)) (s : State) : Prop := ∀ p ∈ L, (s.v p.2).extractLsb' 0 64 = s.syms p.1

/-- The contract `k` of code that calls the functions `L` names by the
addresses in the registers `L` gives: from states where they hold them, and
for runs that agree on them. -/
def Contract.dL (L : List (String × VReg)) (k : Contract isa) : Contract isa :=
  ⟨fun s => k.pre s ∧ DL L s, k.post, fun s t => k.pub s t ∧ ∀ p ∈ L, s.syms p.1 = t.syms p.1, k.retExt⟩

theorem lookup_mem {L : List (String × VReg)} {m : String} {v : VReg} (h : L.lookup m = some v) :
    (m, v) ∈ L := by
  induction L with
  | nil => cases h
  | cons p L ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.lookup] at h
    split at h
    · rename_i hm
      cases h
      simp only [beq_iff_eq] at hm
      subst hm
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

theorem D8_iff (n : String) (s : State) : D8 n s ↔ DL [(n, .v8)] s := by
  simp only [D8, DL, List.mem_singleton, forall_eq]

theorem call_syms {s s' : State} (h : isa.call s = some s') : s'.syms = s.syms := by
  simp only [isa, call, Option.some.injEq] at h
  subst h; rfl

theorem push_syms {i : Instr} {s s' : State} (h : isa.push i s = some s') : s'.syms = s.syms := by
  cases i <;> simp only [isa, push, reduceCtorEq] at h
  all_goals split at h <;> cases h
  all_goals rfl

/-- The registers keep the addresses through code that writes none of them. -/
theorem DL.exec {L : List (String × VReg)} {c : Prog isa} {s s' : State} {t : List Leak}
    (e : Exec isa c s t s') (hv : ∀ i ∈ instrs c, NoVW L i) (h : DL L s) : DL L s' := fun p hp => by
  rw [Exec.vec (fun i hi => hv i hi p hp) e, Exec.syms e]; exact h p hp

theorem DL.call {L : List (String × VReg)} {s s' : State} (hc : isa.call s = some s') (h : DL L s) :
    DL L s' := fun p hp => by rw [call_vec hc, call_syms hc]; exact h p hp

theorem DL.push {L : List (String × VReg)} {i : Instr} {s s' : State} (hc : isa.push i s = some s')
    (h : DL L s) : DL L s' := fun p hp => by rw [push_vec hc, push_syms hc]; exact h p hp

/-- A call enters its callee from the same state whatever `x16` held. -/
theorem callEntry_write_x16 (s : State) (x : BitVec 64) : (s.write .x .x16 x).callEntry = s.callEntry := by
  unfold State.callEntry
  congr 1
  funext r
  by_cases h30 : r = .x30
  · simp only [h30, ↓reduceIte]; rfl
  · by_cases h16 : r = .x16
    · simp only [h16, ↓reduceIte, reduceCtorEq]; rfl
    · simp only [h30, h16, ↓reduceIte]
      split
      · rfl
      · exact RegUpd.gpr_write_of_ne _ _ _ h16

theorem umov_run (v : VReg) (s : State) :
    execBlock isa [.umov .x .x16 v 0] s = some (s.write .x .x16 (laneOf s v 0), []) := by
  simp only [execBlock, isa, exec_umov (s := s) (r := .x16) (v := v) (l := 0) (by decide),
    Option.map_some, addrs, List.map_nil, List.append_nil]

/-- The run of `callDV v n b` from a state where `v` holds `n`'s address,
from the run of the call of `n`. -/
theorem Exec.callByD {v : VReg} {n : String} {b : Prog isa} {s s₁ s₂ s' : State} {t : List Leak}
    (hd : (s.v v).extractLsb' 0 64 = s.syms n) (hc : isa.call s = some s₁) (e : Exec isa b s₁ t s₂)
    (hr : isa.ret s₁ s₂ = some s') :
    Exec isa (callDV v n b) s (.addr (s.syms n) :: t) s' := by
  have hl : laneOf s v 0 = s.syms n := hd
  have hi : isa.icall (.blr .x16) (s.write .x .x16 (laneOf s v 0)) =
      some (isa.fnAddr (s.write .x .x16 (laneOf s v 0)) n) := by
    show some ((s.write .x .x16 (laneOf s v 0)).gpr .x16) = some ((s.write .x .x16 (laneOf s v 0)).syms n)
    rw [RegUpd.gpr_write_self, hl]; rfl
  have hc' : isa.call (s.write .x .x16 (laneOf s v 0)) = some s₁ := by
    rw [show isa.call (s.write .x .x16 (laneOf s v 0)) = some (s.write .x .x16 (laneOf s v 0)).callEntry
      from rfl, callEntry_write_x16]
    exact hc
  have e' := Exec.seq (Exec.block (umov_run v s)) (Exec.icall (next := .block []) hi hc' e hr)
  simp only [isa, addrs, List.map_nil, List.nil_append, List.append_nil] at e'
  exact e'

/-- **The run of `c` made to call the functions `L` names by their registers**,
from a run of `c`. -/
theorem Exec.toDL {L : List (String × VReg)} {c : Prog isa} {s s' : State} {t : List Leak}
    (e : Exec isa c s t s') (hv : ∀ i ∈ instrs c, NoVW L i) (hd : DL L s) :
    ∃ t', Exec isa (Code.viaDAt L c) s t' s' := by
  induction e with
  | block h => exact ⟨_, Exec.block h⟩
  | seq e₁ e₂ ih₁ ih₂ =>
    have hv₁ : ∀ i ∈ instrs _, NoVW L i := fun i hi => hv i (List.mem_append_left _ hi)
    have hv₂ : ∀ i ∈ instrs _, NoVW L i := fun i hi => hv i (List.mem_append_right _ hi)
    obtain ⟨_, e₁'⟩ := ih₁ hv₁ hd
    obtain ⟨_, e₂'⟩ := ih₂ hv₂ (DL.exec e₁ hv₁ hd)
    exact ⟨_, Exec.seq e₁' e₂'⟩
  | iteT hc _ ih =>
    obtain ⟨_, e'⟩ := ih (fun i hi => hv i (List.mem_append_left _ hi)) hd
    exact ⟨_, Exec.iteT hc e'⟩
  | iteF hc _ ih =>
    obtain ⟨_, e'⟩ := ih (fun i hi => hv i (List.mem_append_right _ hi)) hd
    exact ⟨_, Exec.iteF hc e'⟩
  | loopExit _ hc ih =>
    obtain ⟨_, e'⟩ := ih hv hd
    exact ⟨_, Exec.loopExit e' hc⟩
  | loopNext e₁ hc _ ih₁ ih₂ =>
    obtain ⟨_, e₁'⟩ := ih₁ hv hd
    obtain ⟨_, e₂'⟩ := ih₂ hv (DL.exec e₁ hv hd)
    exact ⟨_, Exec.loopNext e₁' hc e₂'⟩
  | @call m b _ _ _ _ _ hc _ hr ih =>
    obtain ⟨_, e'⟩ := ih hv (DL.call hc hd)
    cases hl : L.lookup m with
    | some v =>
      exact ⟨_, by simp only [Code.viaDAt, hl]; exact Exec.callByD (hd _ (lookup_mem hl)) hc e' hr⟩
    | none => exact ⟨_, by simp only [Code.viaDAt, hl]; exact Exec.call hc e' hr⟩
  | frame hp _ hq ih =>
    obtain ⟨_, e'⟩ := ih (fun i hi => hv i (by simp [instrs, hi])) (DL.push hp hd)
    exact ⟨_, Exec.frame hp e' hq⟩
  | icall h₁ h₂ e h₃ _ => exact ⟨_, Exec.icall h₁ h₂ e h₃⟩
  | icallNext h₁ h₂ e _ => exact ⟨_, Exec.icallNext h₁ h₂ e⟩

/-! ## Where a run's leaks end -/

/-- Whether code makes no indirect call. -/
def Code.icallFree : Prog isa → Bool
  | .block _ => true
  | .seq a b => icallFree a && icallFree b
  | .ite _ a b => icallFree a && icallFree b
  | .loop b _ => icallFree b
  | .call _ b => icallFree b
  | .frame _ b _ => icallFree b
  | .icall .. => false

/-- How many addresses an instruction leaks does not depend on the state. -/
theorem addrs_length (i : Instr) (s₁ s₂ : State) : (addrs i s₁).length = (addrs i s₂).length := by
  cases i <;> rfl

theorem execBlock_length {is : List Instr} {s₁ s₂ s₁' s₂' : State} {t₁ t₂ : List Leak}
    (h₁ : execBlock isa is s₁ = some (s₁', t₁)) (h₂ : execBlock isa is s₂ = some (s₂', t₂)) :
    t₁.length = t₂.length := by
  induction is generalizing s₁ s₂ s₁' s₂' t₁ t₂ with
  | nil =>
    simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at h₁ h₂
    rw [← h₁.2, ← h₂.2]
  | cons i is ih =>
    simp only [execBlock] at h₁ h₂
    split at h₁ <;> rename_i heq₁
    · cases h₁
    split at h₂ <;> rename_i heq₂
    · cases h₂
    obtain ⟨⟨a₁, r₁⟩, ha₁, e₁⟩ := Option.map_eq_some_iff.mp h₁
    obtain ⟨⟨a₂, r₂⟩, ha₂, e₂⟩ := Option.map_eq_some_iff.mp h₂
    simp only [Prod.mk.injEq] at e₁ e₂
    rw [← e₁.2, ← e₂.2, List.length_append, List.length_append, List.length_map, List.length_map,
      addrs_length i _ s₂, ih ha₁ ha₂]

/-- **What a run of code without indirect calls leaks tells where it ends**:
of two runs, whose leaks followed by others are the same, the two leak the
same. -/
theorem Exec.prefix {c : Prog isa} (hc : Code.icallFree c = true) {s₁ s₂ s₁' s₂' : State} {t₁ t₂ : List Leak}
    (e₁ : Exec isa c s₁ t₁ s₁') (e₂ : Exec isa c s₂ t₂ s₂') {u₁ u₂ : List Leak} (h : t₁ ++ u₁ = t₂ ++ u₂) :
    t₁ = t₂ := by
  induction e₁ generalizing s₂ s₂' t₂ u₁ u₂ with
  | block h₁ =>
    cases e₂ with
    | block h₂ => exact (List.append_inj h (execBlock_length h₁ h₂)).1
  | seq _ _ ih₁ ih₂ =>
    simp only [Code.icallFree, Bool.and_eq_true] at hc
    cases e₂ with
    | seq f₁ f₂ =>
      rw [List.append_assoc, List.append_assoc] at h
      have ha := ih₁ hc.1 f₁ h
      rw [ha] at h
      rw [ha, ih₂ hc.2 f₂ (List.append_cancel_left h)]
  | iteT _ _ ih =>
    simp only [Code.icallFree, Bool.and_eq_true] at hc
    cases e₂ with
    | iteT _ f => simp only [List.cons_append, List.cons.injEq, true_and] at h; rw [ih hc.1 f h]
    | iteF _ _ => simp only [List.cons_append, List.cons.injEq, Leak.branch.injEq] at h; exact absurd h.1 (by decide)
  | iteF _ _ ih =>
    simp only [Code.icallFree, Bool.and_eq_true] at hc
    cases e₂ with
    | iteT _ _ => simp only [List.cons_append, List.cons.injEq, Leak.branch.injEq] at h; exact absurd h.1 (by decide)
    | iteF _ f => simp only [List.cons_append, List.cons.injEq, true_and] at h; rw [ih hc.2 f h]
  | loopExit _ _ ih =>
    simp only [Code.icallFree] at hc
    cases e₂ with
    | loopExit f _ =>
      simp only [List.append_assoc, List.singleton_append] at h
      rw [ih hc f h]
    | loopNext f _ _ =>
      simp only [List.append_assoc, List.cons_append] at h
      have hb := ih hc f h
      rw [hb] at h
      simp only [List.append_cancel_left_eq, List.cons.injEq, Leak.branch.injEq] at h
      exact absurd h.1 (by decide)
  | loopNext _ _ _ ih₁ ih₂ =>
    have hc' := hc
    simp only [Code.icallFree] at hc
    cases e₂ with
    | loopExit f _ =>
      simp only [List.append_assoc, List.cons_append] at h
      have hb := ih₁ hc f h
      rw [hb] at h
      simp only [List.append_cancel_left_eq, List.cons.injEq, Leak.branch.injEq] at h
      exact absurd h.1 (by decide)
    | loopNext f _ f' =>
      simp only [List.append_assoc, List.cons_append] at h
      have hb := ih₁ hc f h
      rw [hb] at h
      simp only [List.append_cancel_left_eq, List.cons.injEq, true_and] at h
      rw [hb, ih₂ hc' f' h]
  | call _ _ _ ih =>
    simp only [Code.icallFree] at hc
    cases e₂ with
    | call _ f _ =>
      simp only [List.map_nil, List.nil_append, List.append_nil] at h ⊢
      exact ih hc f h
  | frame _ _ _ ih =>
    simp only [Code.icallFree] at hc
    cases e₂ with
    | frame _ f _ =>
      simp only [List.append_assoc] at h
      have hA := List.append_inj h (by simp only [List.length_map]; exact addrs_length _ _ _)
      have hT := ih hc f hA.2
      rw [hT] at hA
      have hB := List.append_inj (List.append_cancel_left hA.2)
        (by simp only [List.length_map]; exact addrs_length _ _ _)
      rw [hA.1, hT, hB.1]
  | icall => simp only [Code.icallFree, Bool.false_eq_true] at hc
  | icallNext => simp only [Code.icallFree, Bool.false_eq_true] at hc

/-! ## Runs of the code made so are runs of the code -/

/-- A run of `callDV v n b`: the call of `n` from the state it starts in, the
address of `n` leaked first. -/
theorem Exec.callDV_inv {v : VReg} {n : String} {b : Prog isa} {s s' : State} {t : List Leak}
    (e : Exec isa (callDV v n b) s t s') :
    ∃ s₁ s₂ tb, isa.call s = some s₁ ∧ Exec isa b s₁ tb s₂ ∧ isa.ret s₁ s₂ = some s' ∧
      t = .addr (s.syms n) :: tb := by
  unfold callDV at e
  cases e with
  | seq e₁ e₂ =>
    cases e₁ with
    | block hu =>
      rw [umov_run, Option.some.injEq, Prod.mk.injEq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      cases e₂ with
      | icall _ hc fb hr =>
        refine ⟨_, _, _, ?_, fb, hr, ?_⟩
        · show some s.callEntry = some _
          rw [← callEntry_write_x16 s (laneOf s v 0)]; exact hc
        · simp only [addrs, List.map_nil, List.nil_append, List.append_nil]; rfl

/-- **A run of `c` made to call the functions `L` names by their registers is
a run of `c`**, from and to the same states. -/
theorem Exec.ofDL₁ {L : List (String × VReg)} : ∀ (c : Prog isa), Code.icallFree c = true →
    (∀ i ∈ instrs c, NoVW L i) → ∀ {s s' : State} {t' : List Leak},
    Exec isa (Code.viaDAt L c) s t' s' → DL L s → ∃ t, Exec isa c s t s'
  | .block is, _, _, _, _, _, e, _ => ⟨_, e⟩
  | .seq a b, hc, hv, _, _, _, e, hd => by
    simp only [Code.icallFree, Bool.and_eq_true] at hc
    cases e with
    | seq e₁ e₂ =>
      have hv₁ : ∀ i ∈ instrs a, NoVW L i := fun i hi => hv i (List.mem_append_left _ hi)
      obtain ⟨_, o₁⟩ := Exec.ofDL₁ a hc.1 hv₁ e₁ hd
      obtain ⟨_, o₂⟩ := Exec.ofDL₁ b hc.2 (fun i hi => hv i (List.mem_append_right _ hi)) e₂ (DL.exec o₁ hv₁ hd)
      exact ⟨_, Exec.seq o₁ o₂⟩
  | .ite cd a b, hc, hv, _, _, _, e, hd => by
    simp only [Code.icallFree, Bool.and_eq_true] at hc
    cases e with
    | iteT h e =>
      obtain ⟨_, o⟩ := Exec.ofDL₁ a hc.1 (fun i hi => hv i (List.mem_append_left _ hi)) e hd
      exact ⟨_, Exec.iteT h o⟩
    | iteF h e =>
      obtain ⟨_, o⟩ := Exec.ofDL₁ b hc.2 (fun i hi => hv i (List.mem_append_right _ hi)) e hd
      exact ⟨_, Exec.iteF h o⟩
  | .loop b cd, hc, hv, s, s', t', e, hd => by
    simp only [Code.icallFree] at hc
    change Exec isa (.loop (Code.viaDAt L b) cd) s t' s' at e
    have ihb := fun {s s' : State} {t' : List Leak} (e : Exec isa (Code.viaDAt L b) s t' s') (hd : DL L s) =>
      Exec.ofDL₁ b hc hv e hd
    generalize hK : (Code.loop (Code.viaDAt L b) cd : Prog isa) = K at e
    induction e with
    | loopExit f h =>
      cases hK
      obtain ⟨_, o⟩ := ihb f hd
      exact ⟨_, Exec.loopExit o h⟩
    | loopNext f h _ _ ihr =>
      cases hK
      obtain ⟨_, o⟩ := ihb f hd
      obtain ⟨_, r⟩ := ihr (DL.exec o hv hd) rfl
      exact ⟨_, Exec.loopNext o h r⟩
    | _ => cases hK
  | .call m b, hc, hv, s, s', t', e, hd => by
    simp only [Code.icallFree] at hc
    cases hl : L.lookup m with
    | some v =>
      have e' : Exec isa (callDV v m (Code.viaDAt L b)) s t' s' := by
        simp only [Code.viaDAt, hl] at e; exact e
      obtain ⟨s₁, _, _, hcall, fb, hr, -⟩ := Exec.callDV_inv e'
      obtain ⟨_, o⟩ := Exec.ofDL₁ b hc hv fb (DL.call hcall hd)
      exact ⟨_, Exec.call hcall o hr⟩
    | none =>
      have e' : Exec isa (.call m (Code.viaDAt L b)) s t' s' := by
        simp only [Code.viaDAt, hl] at e; exact e
      cases e' with
      | call hcall fb hr =>
        obtain ⟨_, o⟩ := Exec.ofDL₁ b hc hv fb (DL.call hcall hd)
        exact ⟨_, Exec.call hcall o hr⟩
  | .frame i b j, hc, hv, _, _, _, e, hd => by
    simp only [Code.icallFree] at hc
    cases e with
    | frame hp fb hq =>
      obtain ⟨_, o⟩ := Exec.ofDL₁ b hc (fun i hi => hv i (by simp [instrs, hi])) fb (DL.push hp hd)
      exact ⟨_, Exec.frame hp o hq⟩
  | .icall .., hc, _, _, _, _, _, _ => by simp only [Code.icallFree, Bool.false_eq_true] at hc

/-! ## Two runs leak the same if the runs of the code do -/

/-- The run of the code that a run of it made so is: from the same state, to
the same state. -/
theorem Exec.ofDL_det {L : List (String × VReg)} {c : Prog isa} (hc : Code.icallFree c = true)
    (hv : ∀ i ∈ instrs c, NoVW L i) {s s' s'' : State} {t' t : List Leak}
    (e : Exec isa (Code.viaDAt L c) s t' s') (o : Exec isa c s t s'') (hd : DL L s) : s'' = s' := by
  obtain ⟨_, x⟩ := Exec.ofDL₁ c hc hv e hd
  exact (Exec.det o x).2

/-- The runs agree on the functions' addresses through code. -/
theorem syms_exec {L : List (String × VReg)} {c : Prog isa} {s₁ s₂ s₁' s₂' : State} {t₁ t₂ : List Leak}
    (p₁ : Exec isa c s₁ t₁ s₁') (p₂ : Exec isa c s₂ t₂ s₂') (hy : ∀ p ∈ L, s₁.syms p.1 = s₂.syms p.1) :
    ∀ p ∈ L, s₁'.syms p.1 = s₂'.syms p.1 := by
  rw [Exec.syms p₁, Exec.syms p₂]; exact hy

/-- **Two runs of `c` made to call the functions `L` names by their
registers, from states where they hold their addresses, leak the same if the
runs of `c` do**: each leaks what that run of `c` does, with those addresses,
which the runs agree on, at the same places. -/
theorem Exec.ofDL₂ {L : List (String × VReg)} : ∀ (c : Prog isa), Code.icallFree c = true →
    (∀ i ∈ instrs c, NoVW L i) → ∀ {s₁ s₂ s₁' s₂' : State} {t₁' t₂' t₁ t₂ : List Leak},
    Exec isa (Code.viaDAt L c) s₁ t₁' s₁' → Exec isa (Code.viaDAt L c) s₂ t₂' s₂' → DL L s₁ → DL L s₂ →
    (∀ p ∈ L, s₁.syms p.1 = s₂.syms p.1) → Exec isa c s₁ t₁ s₁' → Exec isa c s₂ t₂ s₂' → t₁ = t₂ → t₁' = t₂'
  | .block is, _, _, _, _, _, _, _, _, _, _, e₁, e₂, _, _, _, o₁, o₂, h => by
    rw [(Exec.det e₁ o₁).1, (Exec.det e₂ o₂).1]; exact h
  | .seq a b, hc, hv, _, _, _, _, _, _, _, _, e₁, e₂, hd₁, hd₂, hy, o₁, o₂, h => by
    simp only [Code.icallFree, Bool.and_eq_true] at hc
    have hva : ∀ i ∈ instrs a, NoVW L i := fun i hi => hv i (List.mem_append_left _ hi)
    have hvb : ∀ i ∈ instrs b, NoVW L i := fun i hi => hv i (List.mem_append_right _ hi)
    cases e₁ with
    | seq f₁ g₁ =>
    cases e₂ with
    | seq f₂ g₂ =>
    cases o₁ with
    | seq p₁ q₁ =>
    cases o₂ with
    | seq p₂ q₂ =>
    obtain rfl := Exec.ofDL_det hc.1 hva f₁ p₁ hd₁
    obtain rfl := Exec.ofDL_det hc.1 hva f₂ p₂ hd₂
    have hA := Exec.prefix hc.1 p₁ p₂ h
    rw [hA] at h
    have hB := List.append_cancel_left h
    rw [Exec.ofDL₂ a hc.1 hva f₁ f₂ hd₁ hd₂ hy p₁ p₂ hA,
      Exec.ofDL₂ b hc.2 hvb g₁ g₂ (DL.exec p₁ hva hd₁) (DL.exec p₂ hva hd₂) (syms_exec p₁ p₂ hy) q₁ q₂ hB]
  | .ite cd a b, hc, hv, _, _, _, _, _, _, _, _, e₁, e₂, hd₁, hd₂, hy, o₁, o₂, h => by
    simp only [Code.icallFree, Bool.and_eq_true] at hc
    have hva : ∀ i ∈ instrs a, NoVW L i := fun i hi => hv i (List.mem_append_left _ hi)
    have hvb : ∀ i ∈ instrs b, NoVW L i := fun i hi => hv i (List.mem_append_right _ hi)
    cases e₁ with
    | iteT c₁ f₁ =>
      cases o₁ with
      | iteF c₁' _ => rw [c₁] at c₁'; cases c₁'
      | iteT _ p₁ =>
        cases e₂ with
        | iteF c₂ _ =>
          cases o₂ with
          | iteT c₂' _ => rw [c₂] at c₂'; cases c₂'
          | iteF _ _ => simp only [List.cons.injEq, Leak.branch.injEq] at h; exact absurd h.1 (by decide)
        | iteT c₂ f₂ =>
          cases o₂ with
          | iteF c₂' _ => rw [c₂] at c₂'; cases c₂'
          | iteT _ p₂ =>
            simp only [List.cons.injEq, true_and] at h ⊢
            exact Exec.ofDL₂ a hc.1 hva f₁ f₂ hd₁ hd₂ hy p₁ p₂ h
    | iteF c₁ f₁ =>
      cases o₁ with
      | iteT c₁' _ => rw [c₁] at c₁'; cases c₁'
      | iteF _ p₁ =>
        cases e₂ with
        | iteT c₂ _ =>
          cases o₂ with
          | iteF c₂' _ => rw [c₂] at c₂'; cases c₂'
          | iteT _ _ => simp only [List.cons.injEq, Leak.branch.injEq] at h; exact absurd h.1 (by decide)
        | iteF c₂ f₂ =>
          cases o₂ with
          | iteT c₂' _ => rw [c₂] at c₂'; cases c₂'
          | iteF _ p₂ =>
            simp only [List.cons.injEq, true_and] at h ⊢
            exact Exec.ofDL₂ b hc.2 hvb f₁ f₂ hd₁ hd₂ hy p₁ p₂ h
  | .loop b cd, hc, hv, s₁, s₂, s₁', s₂', t₁', t₂', t₁, t₂, e₁, e₂, hd₁, hd₂, hy, o₁, o₂, h => by
    simp only [Code.icallFree] at hc
    have ihb := fun {s₁ s₂ s₁' s₂' : State} {t₁' t₂' t₁ t₂ : List Leak}
      (e₁ : Exec isa (Code.viaDAt L b) s₁ t₁' s₁') (e₂ : Exec isa (Code.viaDAt L b) s₂ t₂' s₂')
      (hd₁ : DL L s₁) (hd₂ : DL L s₂) (hy : ∀ p ∈ L, s₁.syms p.1 = s₂.syms p.1) (o₁ : Exec isa b s₁ t₁ s₁')
      (o₂ : Exec isa b s₂ t₂ s₂') (h : t₁ = t₂) => Exec.ofDL₂ b hc hv e₁ e₂ hd₁ hd₂ hy o₁ o₂ h
    change Exec isa (.loop (Code.viaDAt L b) cd) s₁ t₁' s₁' at e₁
    change Exec isa (.loop (Code.viaDAt L b) cd) s₂ t₂' s₂' at e₂
    generalize hK : (Code.loop (Code.viaDAt L b) cd : Prog isa) = K at e₁ e₂
    induction e₁ generalizing s₂ s₂' t₂' t₁ t₂ with
    | loopExit f₁ c₁ =>
      cases hK
      cases o₁ with
      | loopNext p₁ c₁' _ =>
        rw [Exec.ofDL_det hc hv f₁ p₁ hd₁, c₁] at c₁'; cases c₁'
      | loopExit p₁ _ =>
        cases e₂ with
        | loopExit f₂ c₂ =>
          cases o₂ with
          | loopNext p₂ c₂' _ => rw [Exec.ofDL_det hc hv f₂ p₂ hd₂, c₂] at c₂'; cases c₂'
          | loopExit p₂ _ =>
            have hb := Exec.prefix hc p₁ p₂ h
            rw [ihb f₁ f₂ hd₁ hd₂ hy p₁ p₂ hb]
        | loopNext f₂ c₂ _ =>
          cases o₂ with
          | loopExit p₂ c₂' => rw [Exec.ofDL_det hc hv f₂ p₂ hd₂, c₂] at c₂'; cases c₂'
          | loopNext p₂ _ _ =>
            have hb := Exec.prefix hc p₁ p₂ h
            rw [hb, List.append_cancel_left_eq] at h
            simp at h
      | _ => skip
    | loopNext f₁ c₁ r₁ _ ihr =>
      cases hK
      cases o₁ with
      | loopExit p₁ c₁' =>
        rw [Exec.ofDL_det hc hv f₁ p₁ hd₁, c₁] at c₁'; cases c₁'
      | loopNext p₁ _ q₁ =>
        obtain rfl := Exec.ofDL_det hc hv f₁ p₁ hd₁
        cases e₂ with
        | loopExit f₂ c₂ =>
          cases o₂ with
          | loopNext p₂ c₂' _ => rw [Exec.ofDL_det hc hv f₂ p₂ hd₂, c₂] at c₂'; cases c₂'
          | loopExit p₂ _ =>
            have hb := Exec.prefix hc p₁ p₂ h
            rw [hb, List.append_cancel_left_eq] at h
            simp at h
        | loopNext f₂ c₂ r₂ =>
          cases o₂ with
          | loopExit p₂ c₂' => rw [Exec.ofDL_det hc hv f₂ p₂ hd₂, c₂] at c₂'; cases c₂'
          | loopNext p₂ _ q₂ =>
            obtain rfl := Exec.ofDL_det hc hv f₂ p₂ hd₂
            have hb := Exec.prefix hc p₁ p₂ h
            rw [hb, List.append_cancel_left_eq, List.cons.injEq] at h
            rw [ihb f₁ f₂ hd₁ hd₂ hy p₁ p₂ hb,
              ihr _ _ _ _ _ (DL.exec p₁ hv hd₁) (DL.exec p₂ hv hd₂) (syms_exec p₁ p₂ hy) q₁ q₂ h.2 rfl r₂]
    | _ => cases hK
  | .call m b, hc, hv, s₁, s₂, s₁', s₂', t₁', t₂', t₁, t₂, e₁, e₂, hd₁, hd₂, hy, o₁, o₂, h => by
    simp only [Code.icallFree] at hc
    cases o₁ with
    | call hco₁ p₁ hro₁ =>
    cases o₂ with
    | call hco₂ p₂ hro₂ =>
    simp only [List.map_nil, List.nil_append, List.append_nil] at h
    have hyc : ∀ {r₁ r₂ : State}, isa.call s₁ = some r₁ → isa.call s₂ = some r₂ →
        ∀ p ∈ L, r₁.syms p.1 = r₂.syms p.1 := fun h₁ h₂ => by
      rw [call_syms h₁, call_syms h₂]; exact hy
    cases hl : L.lookup m with
    | some v =>
      have e₁' : Exec isa (callDV v m (Code.viaDAt L b)) s₁ t₁' s₁' := by
        simp only [Code.viaDAt, hl] at e₁; exact e₁
      have e₂' : Exec isa (callDV v m (Code.viaDAt L b)) s₂ t₂' s₂' := by
        simp only [Code.viaDAt, hl] at e₂; exact e₂
      obtain ⟨r₁, q₁, _, hc₁, fb₁, hr₁, rfl⟩ := Exec.callDV_inv e₁'
      obtain ⟨r₂, q₂, _, hc₂, fb₂, hr₂, rfl⟩ := Exec.callDV_inv e₂'
      rw [hc₁, Option.some.injEq] at hco₁
      rw [hc₂, Option.some.injEq] at hco₂
      subst hco₁ hco₂
      obtain rfl := Exec.ofDL_det hc hv fb₁ p₁ (DL.call hc₁ hd₁)
      obtain rfl := Exec.ofDL_det hc hv fb₂ p₂ (DL.call hc₂ hd₂)
      rw [hy _ (lookup_mem hl), Exec.ofDL₂ b hc hv fb₁ fb₂ (DL.call hc₁ hd₁) (DL.call hc₂ hd₂)
        (hyc hc₁ hc₂) p₁ p₂ h]
    | none =>
      have e₁' : Exec isa (.call m (Code.viaDAt L b)) s₁ t₁' s₁' := by
        simp only [Code.viaDAt, hl] at e₁; exact e₁
      have e₂' : Exec isa (.call m (Code.viaDAt L b)) s₂ t₂' s₂' := by
        simp only [Code.viaDAt, hl] at e₂; exact e₂
      cases e₁' with
      | call hc₁ fb₁ hr₁ =>
      cases e₂' with
      | call hc₂ fb₂ hr₂ =>
      rw [hc₁, Option.some.injEq] at hco₁
      rw [hc₂, Option.some.injEq] at hco₂
      subst hco₁ hco₂
      obtain rfl := Exec.ofDL_det hc hv fb₁ p₁ (DL.call hc₁ hd₁)
      obtain rfl := Exec.ofDL_det hc hv fb₂ p₂ (DL.call hc₂ hd₂)
      simp only [List.map_nil, List.nil_append, List.append_nil]
      exact Exec.ofDL₂ b hc hv fb₁ fb₂ (DL.call hc₁ hd₁) (DL.call hc₂ hd₂) (hyc hc₁ hc₂) p₁ p₂ h
  | .frame i b j, hc, hv, s₁, s₂, s₁', s₂', t₁', t₂', t₁, t₂, e₁, e₂, hd₁, hd₂, hy, o₁, o₂, h => by
    simp only [Code.icallFree] at hc
    have hvb : ∀ i ∈ instrs b, NoVW L i := fun i' hi => hv i' (by simp [instrs, hi])
    cases e₁ with
    | frame hp₁ fb₁ hq₁ =>
    cases e₂ with
    | frame hp₂ fb₂ hq₂ =>
    cases o₁ with
    | frame hpo₁ p₁ hqo₁ =>
    cases o₂ with
    | frame hpo₂ p₂ hqo₂ =>
    rw [hp₁, Option.some.injEq] at hpo₁
    rw [hp₂, Option.some.injEq] at hpo₂
    subst hpo₁ hpo₂
    obtain rfl := Exec.ofDL_det hc hvb fb₁ p₁ (DL.push hp₁ hd₁)
    obtain rfl := Exec.ofDL_det hc hvb fb₂ p₂ (DL.push hp₂ hd₂)
    simp only [List.append_assoc] at h ⊢
    have hA := List.append_inj h (by simp only [List.length_map]; exact addrs_length _ _ _)
    have hT := Exec.prefix hc p₁ p₂ hA.2
    rw [hT] at hA
    rw [hA.1, Exec.ofDL₂ b hc hvb fb₁ fb₂ (DL.push hp₁ hd₁) (DL.push hp₂ hd₂)
      (by rw [push_syms hp₁, push_syms hp₂]; exact hy) p₁ p₂ hT, List.append_cancel_left hA.2]
  | .icall .., hc, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp only [Code.icallFree, Bool.false_eq_true] at hc

/-- **Code verified against `k` that writes none of the registers `L` gives
and calls no function by its address is verified made to call the functions
`L` names by the addresses in those registers**, against `k` from states
where they hold them, for runs that agree on them. -/
theorem Verified.viaDAt {L : List (String × VReg)} {c : Prog isa} {k : Contract isa}
    (h : Verified target c k) (hc : Code.icallFree c = true)
    (hv : ∀ i ∈ instrs c, NoVW L i) (hsat : ∃ s, (Contract.dL L k).pre s) :
    Verified target (Code.viaDAt L c) (Contract.dL L k) := by
  obtain ⟨hok, hct, -⟩ := h
  refine ⟨fun s ⟨hp, hd⟩ => ?_, fun s₁ s₂ t₁' t₂' s₁' s₂' ⟨hp₁, hd₁⟩ ⟨hp₂, hd₂⟩ ⟨hpub, hy⟩ e₁ e₂ => ?_, hsat⟩
  · obtain ⟨t, s', e, ha, hq⟩ := hok s hp
    obtain ⟨t', e'⟩ := Exec.toDL e hv hd
    exact ⟨t', s', e', ha, hq⟩
  · obtain ⟨t₁, o₁⟩ := Exec.ofDL₁ c hc hv e₁ hd₁
    obtain ⟨t₂, o₂⟩ := Exec.ofDL₁ c hc hv e₂ hd₂
    exact Exec.ofDL₂ c hc hv e₁ e₂ hd₁ hd₂ hy o₁ o₂ (hct _ _ _ _ _ _ hp₁ hp₂ hpub o₁ o₂)

/-- `Verified.viaDAt` of one function, by `d8`. -/
theorem Verified.viaD8At {n : String} {c : Prog isa} {k : Contract isa}
    (h : Verified target c k) (hc : Code.icallFree c = true)
    (hv : ∀ i ∈ instrs c, vclobbers i .v8 = false) (hsat : ∃ s, (Contract.d8 n k).pre s) :
    Verified target (Code.viaD8At n c) (Contract.d8 n k) := by
  obtain ⟨hok, hct, hs⟩ := Verified.viaDAt (L := [(n, .v8)]) h hc
    (fun i hi p hp => by rw [List.mem_singleton.mp hp]; exact hv i hi)
    (let ⟨s, hp, hd⟩ := hsat; ⟨s, hp, (D8_iff n s).mp hd⟩)
  refine ⟨fun s ⟨hp, hd⟩ => hok s ⟨hp, (D8_iff n s).mp hd⟩,
    fun s₁ s₂ t₁ t₂ s₁' s₂' ⟨hp₁, hd₁⟩ ⟨hp₂, hd₂⟩ ⟨hpub, hy⟩ e₁ e₂ =>
      hct s₁ s₂ t₁ t₂ s₁' s₂' ⟨hp₁, (D8_iff n s₁).mp hd₁⟩ ⟨hp₂, (D8_iff n s₂).mp hd₂⟩
        ⟨hpub, by simp only [List.mem_singleton, forall_eq]; exact hy⟩ e₁ e₂, hsat⟩

/-! ## The cleanup

What the cleanup needs of code made to call the functions `L` names by their
registers (`scrubSide`) is what it needs of the code, and of
`umov x16, v.d[0]` for each register `v` and `blr x16`; the functions it
calls indirectly are those `L` names, whose addresses the contract makes
public. -/

theorem instrs_viaDAt (L : List (String × VReg)) (c : Prog isa) {i : Instr}
    (h : i ∈ instrs (Code.viaDAt L c)) :
    i ∈ instrs c ∨ (∃ p ∈ L, i = .umov .x .x16 p.2 0) ∨ i = .blr .x16 := by
  induction c with
  | block is => exact .inl h
  | seq a b iha ihb =>
    simp only [Code.viaDAt, instrs, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases iha h with h | h
      exacts [.inl (.inl h), .inr h]
    · rcases ihb h with h | h
      exacts [.inl (.inr h), .inr h]
  | ite cd a b iha ihb =>
    simp only [Code.viaDAt, instrs, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases iha h with h | h
      exacts [.inl (.inl h), .inr h]
    · rcases ihb h with h | h
      exacts [.inl (.inr h), .inr h]
  | loop b cd ih => exact ih h
  | call m b ih =>
    simp only [Code.viaDAt] at h
    split at h
    · rename_i v hl
      simp only [callDV, instrs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h
      exacts [.inr (.inl ⟨(m, v), lookup_mem hl, h⟩), .inr (.inr h), ih h]
    · exact ih h
  | frame i' b j ih =>
    simp only [Code.viaDAt, instrs, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
      or_assoc] at h ⊢
    rcases h with h | h | h
    · exact .inl h
    · rcases ih h with h | h
      exacts [.inr (.inl h), .inr (.inr (.inr h))]
    · exact .inr (.inr (.inl h))
  | icall _ _ _ _ _ _ => exact .inl h

theorem instrs_viaD8At (n : String) (c : Prog isa) {i : Instr} (h : i ∈ instrs (Code.viaD8At n c)) :
    i ∈ instrs c ∨ i = .umov .x .x16 .v8 0 ∨ i = .blr .x16 := by
  rcases instrs_viaDAt _ c h with h | ⟨p, hp, rfl⟩ | h
  · exact .inl h
  · rw [List.mem_singleton.mp hp]; exact .inr (.inl rfl)
  · exact .inr (.inr h)

theorem depth_viaDAt (L : List (String × VReg)) (c : Prog isa) :
    (Code.viaDAt L c).aarch64Depth = c.aarch64Depth := by
  induction c with
  | call m b ih =>
    simp only [Code.viaDAt]
    split
    · simp only [callDV, Code.aarch64Depth, ih, Nat.zero_max, Nat.max_zero]
    · simp only [Code.aarch64Depth, ih]
  | _ => simp only [Code.viaDAt, Code.aarch64Depth, *]

theorem depth_viaD8At (n : String) (c : Prog isa) : (Code.viaD8At n c).aarch64Depth = c.aarch64Depth :=
  depth_viaDAt _ c

theorem inames_viaDAt {L : List (String × VReg)} {c : Prog isa} (hc : Code.icallFree c = true) :
    ∀ m ∈ AArch64.Scrub.inames (Code.viaDAt L c), m ∈ L.map (·.1) := by
  induction c with
  | block is => intro m hm; cases hm
  | seq a b iha ihb | ite _ a b iha ihb =>
    simp only [Code.icallFree, Bool.and_eq_true] at hc
    intro m hm
    simp only [Code.viaDAt, AArch64.Scrub.inames, List.mem_append] at hm
    exact hm.elim (iha hc.1 m) (ihb hc.2 m)
  | loop b _ ih | frame _ b _ ih => exact ih hc
  | call m' b ih =>
    intro m hm
    simp only [Code.viaDAt] at hm
    split at hm
    · rename_i v hl
      simp only [callDV, AArch64.Scrub.inames, List.nil_append, List.append_nil, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact List.mem_map.mpr ⟨(m, v), lookup_mem hl, rfl⟩
      · exact ih hc m hm
    · exact ih hc m hm
  | icall _ _ _ _ _ _ => simp only [Code.icallFree, Bool.false_eq_true] at hc

theorem inames_viaD8At {n : String} {c : Prog isa} (hc : Code.icallFree c = true) :
    ∀ m ∈ AArch64.Scrub.inames (Code.viaD8At n c), m = n := fun m hm => by
  simpa using inames_viaDAt (L := [(n, .v8)]) hc m hm

open VG.AArch64.Scrub VG.Impl.Scrub.AArch64 in
/-- Code with its cleanup meets its contract in constant time and returns
without secret residue, from what the cleanup needs of it (`scrubSide`), for
any tables: the functions it calls indirectly have the same addresses in two
runs that agree on what is public (`hsy`). -/
theorem verifiedScrubbed_ofSide {c : Prog isa} {k : Contract isa} {W rb : Nat} {cl : Clear}
    {ts : List (String × List FnTable)} (hv : Verified target c k) (hok : ScrubAllOk k W rb)
    (hs : scrubSide c W rb cl ts = true) (hW : 0 < W)
    (hsy : ∀ s₁ s₂, k.pub s₁ s₂ → ∀ m ∈ inames c, s₁.syms m = s₂.syms m) :
    VerifiedScrubbed target (scrubAll W rb cl c) k rb := by
  refine ⟨Verified.scrubAllOfV hv hok hs, ?_, fun ty _ h => by cases ty <;> cases h⟩
  obtain ⟨hwf, hkp, hdit, hrb⟩ := keeps_of_side hs
  have h := hs
  simp only [scrubSide, Nat.pos_iff_ne_zero.mp hW, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  exact noResidue_scrubAll hwf hkp hv ⟨hW, h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2⟩ hok.sp h.1.1.1.1.1.2 hdit hsy hrb

theorem icallFree_of_inames {c : Prog isa} (h : AArch64.Scrub.inames c = []) : Code.icallFree c = true := by
  induction c with
  | block is => rfl
  | seq a b iha ihb | ite _ a b iha ihb =>
    simp only [AArch64.Scrub.inames, List.append_eq_nil_iff] at h
    simp only [Code.icallFree, iha h.1, ihb h.2, Bool.and_self]
  | loop b _ ih | call _ b ih | frame _ b _ ih => exact ih h
  | icall _ _ _ _ _ _ => simp only [AArch64.Scrub.inames, List.cons_append, reduceCtorEq] at h

open VG.AArch64.Scrub VG.Impl.Scrub.AArch64 in
/-- Code the cleanup clearing `⟨allGprs, allVecs, []⟩` is for calls nothing
indirectly and writes no `v8`, which that cleanup leaves. -/
theorem of_side {F : Prog isa} {W rb : Nat} (hs : scrubSide F W rb ⟨allGprs, allVecs, []⟩ [] = true)
    (hW : 0 < W) : Code.icallFree F = true ∧ ∀ i ∈ instrs F, vclobbers i .v8 = false := by
  simp only [scrubSide, Nat.pos_iff_ne_zero.mp hW, ↓reduceIte, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, ht⟩, -⟩, -⟩, hi⟩, -⟩ := hs
  refine ⟨icallFree_of_inames ?_, fun i hi' => ?_⟩
  · unfold tablesCall at ht
    cases hn : inames F with
    | nil => rfl
    | cons m ms => rw [hn, List.all_cons] at ht; simp [tableFns] at ht
  · rw [Code.allInstrs_eq, List.all_eq_true] at hi
    have := hi i hi'
    simp only [sideI_eq, vkeeps_ofList, Bool.and_eq_true, List.all_eq_true] at this
    simpa using this.2 .v8 (by decide)

open VG.AArch64.Scrub VG.Impl.Scrub.AArch64 in
/-- `scrubSide` of a function that calls `F`, made to call `n` by `d8`, by
`entryD8 n`, with the cleanup `clearD8` over 16 more bytes, from `F`'s with
the cleanup that leaves `v8`: with `n` the function of a table. -/
theorem scrubSide_entryD8 {n core : String} {F : Prog isa} {W rb : Nat}
    (hs : scrubSide F W rb ⟨allGprs, allVecs, []⟩ [] = true) (hW : 0 < W) (hW' : W + 16 < 4096) :
    scrubSide (entryD8 n core (Code.viaD8At n F)) (W + 16) rb clearD8 [("", [⟨"", "", [n], []⟩])] = true := by
  obtain ⟨hc, -⟩ := of_side hs hW
  have hW16 : W + 16 ≠ 0 := Nat.succ_ne_zero _
  simp only [scrubSide, Nat.pos_iff_ne_zero.mp hW, hW16, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hs ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨-, h2⟩, h3⟩, -⟩, h5⟩, -⟩, h7⟩, -⟩ := hs
  refine ⟨⟨⟨⟨⟨⟨⟨hW', by rw [Nat.add_mod_right]; exact h2⟩, ?_⟩, ?_⟩, h5⟩, by decide⟩, ?_⟩, ?_⟩
  · simp only [entryD8, Code.aarch64Depth, depth_viaD8At, Instr.frameUnits, Nat.zero_max, Nat.max_zero]
    rw [Nat.mul_add]
    exact Nat.add_le_add_right h3 16
  · unfold tablesCall
    rw [List.all_eq_true]
    intro f hf
    simp only [entryD8, inames, List.nil_append, List.append_nil] at hf
    rw [inames_viaD8At hc f hf]
    simp [tableFns]
  · rw [Code.allInstrs_eq, List.all_eq_true] at h7 ⊢
    intro i hi
    simp only [entryD8, enterD8, leaveD8, instrs, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false, List.cons_append, List.nil_append, or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | hi | rfl | rfl | rfl | rfl
    any_goals rfl
    rcases instrs_viaD8At n F hi with h | rfl | rfl
    · exact sideI_mono (fun q hq => hq)
        (by decide : ∀ w ∈ keptV clearD8, w ∈ keptV ⟨allGprs, allVecs, []⟩) (h7 i h)
    all_goals rfl
  · rfl

theorem args_setV {ws : List Nat} {vals : State → List (BitVec 64)} (h : abi.args ws = some vals)
    (s : State) (r : VReg) (x : BitVec 128) : vals (s.setV r x) = vals s := by
  simp only [abi] at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h

/-- `Contract.d8` of a contract under `abi` is satisfiable where the contract
is: its precondition does not read `v8`. -/
theorem Contract.d8_sat_of {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {st : Nat}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} {n : String}
    (h : ∃ s, (sig.contract abi pre post wa st leak).pre s) :
    ∃ s, (Contract.d8 n (sig.contract abi pre post wa st leak)).pre s := by
  obtain ⟨s, hs⟩ := h
  refine Contract.d8_sat (s := s) ?_
  simp only [Sig.contract] at hs ⊢
  revert hs
  split
  · exact id
  · rename_i vals heq
    rw [args_setV heq]
    exact id

/-- A contract under `abi.withFns [n]` is satisfiable where that under `abi`
is: `withFns` adds only to the public data. -/
theorem sat_withFns {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {st : Nat}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} {n : String}
    (h : ∃ s, (sig.contract abi pre post wa st leak).pre s) :
    ∃ s, (sig.contract (abi.withFns [n]) pre post wa st leak).pre s := h

end VG.Proof.Sha3.AArch64
