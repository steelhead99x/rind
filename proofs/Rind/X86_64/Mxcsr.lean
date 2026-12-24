module
public import Rind.X86_64.Asm
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubChecks
import VerifiedGarbage.Proof.Framework.Inline
import VerifiedGarbage.Proof.Framework.X86_64.Abi
@[expose] public section

/-! # Programs that never load MXCSR return with the caller's -/

open VG VG.X86_64 rind.x86_64.asm

namespace rind.x86_64.mxcsr

/-- A check that this instruction leaves MXCSR alone. -/
def keeps : Ins → Bool
  | .vg i => !loadsMxcsr i
  | .push _ | .pop _ | .aluRsp .. | .leaRsp _ | .lea .. | .leaSym .. | .inc _ | .jmpAlign _
  | .orMem .. | .storeImm .. | .vpcmpeqq .. | .cmpByteZero _ | .shrd32Self .. | .xload ..
  | .movdqaLoad .. | .movdqaStore ..
  | .vmovdqaLoad .l128 .. | .vmovdqaStore .l128 .. => true
  | _ => false

private theorem move {s u : S} {v : Addr} (h : Rind.X86_64.moveSp s v = some u) :
    u.vg.mxcsr = s.vg.mxcsr := by
  simp only [Rind.X86_64.moveSp, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, h⟩ := h
  split at h
  · cases h; rfl
  split at h <;> cases h; rfl

private theorem guard_some {α} {a : Option α} {b : α} {P : Prop} [Decidable P] :
    (if P then a else none) = some b ↔ P ∧ a = some b := by split <;> simp_all

private theorem instr_keeps {s u : S} {i : Ins} (hi : keeps i = true)
    (h : Rind.X86_64.exec i s = some u) : u.vg.mxcsr = s.vg.mxcsr := by
  cases i <;> try contradiction
  case vg =>
    simp only [Rind.X86_64.exec, Option.map_eq_some_iff] at h
    obtain ⟨_, e, rfl⟩ := h
    exact exec_mxcsr (by simpa [keeps] using hi) e
  case leaRsp => exact move h
  case aluRsp =>
    simp only [Rind.X86_64.exec, guard_some, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, h⟩ := h
    have m := move h; exact m
  case push =>
    rw [Rind.X86_64.exec] at h
    split at h <;> [contradiction; skip]
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, State.store64, guard_some, Option.some.injEq] at h
    obtain ⟨_, e, _, ⟨_, rfl⟩, rfl⟩ := h
    have m := move e; exact m
  case' vmovdqaLoad l _ _ => cases l <;> try contradiction
  case' vmovdqaStore l _ _ => cases l <;> try contradiction
  case pop =>
    rw [Rind.X86_64.exec] at h
    split at h <;> [contradiction; skip]
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, _, e, rfl⟩ := h
    have m := move e; exact m
  case lea | leaSym =>
    rw [Rind.X86_64.exec] at h
    split at h <;> cases h; rfl
  case jmpAlign | inc | vpcmpeqq => cases h; rfl
  all_goals
    simp only [Rind.X86_64.exec, guard_some, Option.map_eq_some_iff, State.store64, State.store128, Option.some.injEq] at h
    first
    | obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := h; rfl
    | obtain ⟨_, _, ⟨_, rfl⟩, rfl⟩ := h; rfl
    | obtain ⟨_, _, _, rfl⟩ := h; rfl

/-- A program whose instructions pass the check returns with the caller's MXCSR. -/
theorem kept {c : Prog I} (hc : c.allInstrs keeps = true) (calls : c.noCalls = true) {s u : S} {t : List Leak}
    (e : Exec I c s t u) : u.vg.mxcsr = s.vg.mxcsr := by
  rw [Code.allInstrs_eq, List.all_eq_true] at hc
  exact Exec.keep (M := I) (·.vg.mxcsr) instr_keeps (fun _ h => nomatch h) hc (.inl calls) e

end rind.x86_64.mxcsr
