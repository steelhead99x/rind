module
public import Rind.Aarch64.Asm
public import VerifiedGarbage.Impl.Scrub.AArch64.Writes
public import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.AArch64.Inline
import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
import VerifiedGarbage.Proof.Framework.AArch64.ResidueTaint
@[expose] public section

/-! A block changes only the registers its instructions name, so a proof of
what it stores needs no separate account of what it keeps. -/

open VG VG.AArch64

namespace rind.aarch64.asm

/-- The instruction writes only the registers listed, memory and the flags. -/
def writesOnly (vs : List VReg) (gs : List Reg) : Ins → Bool
  | .vg (.ldpq ..) => false
  | .vg i => (dsts i).all (· ∈ gs) && (vdstOf i).all (· ∈ vs) && !i.writesDit
  | .ldpQ r r' .. => r ∈ vs && r' ∈ vs
  | .stpQ .. | .nop => true
  | _ => false

private theorem frame_ins {vs : List VReg} {gs : List Reg} {i : Ins} {s u : S} (h : writesOnly vs gs i = true)
    (e : Rind.AArch64.exec i s = some u) : Frame s u vs gs := by
  cases i with
  | vg i =>
    obtain ⟨g, run, rfl⟩ := Option.map_eq_some_iff.mp e
    have pair : ∀ a b n o, i ≠ .ldpq a b n o := by rintro _ _ _ _ rfl; cases h
    have checks : ((dsts i).all (· ∈ gs) && (vdstOf i).all (· ∈ vs) && !i.writesDit) = true := by
      cases i <;> first | exact h | exact (pair _ _ _ _ rfl).elim
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at checks
    obtain ⟨⟨general, vector⟩, dit⟩ := checks
    have keeps : ∀ r ∉ vs, vclobbers i r = false := fun r hr => by
      unfold vclobbers
      split
      · exact (pair _ _ _ _ rfl).elim
      · refine beq_eq_false_iff_ne.mpr fun hd => hr ?_
        simpa [hd] using vector
    obtain ⟨rd, wr, sp, -⟩ := exec_regions run
    exact ⟨fun r hr => exec_gpr (clobbers_eq_false fun m => hr (general r m)) run, fun r hr => exec_vec (keeps r hr) run, sp,
      by simp only [others, exec_dit dit run, rd, wr, (RTaint.exec_ud run).1, exec_syms run], rfl⟩
  | ldpQ r r' =>
    simp only [writesOnly, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Rind.AArch64.exec, Rind.AArch64.ldQ, Option.map_eq_some_iff, Option.bind_eq_some_iff,
      Option.ite_none_right_eq_some, Option.ite_none_left_eq_some] at e
    obtain ⟨_, _, ⟨_, _, _, _, _, rfl⟩, rfl⟩ := e
    refine ⟨fun _ _ => rfl, fun x hx => ?_, rfl, rfl, rfl⟩
    simp [show x ≠ r from fun e => hx (e ▸ h.1), show x ≠ r' from fun e => hx (e ▸ h.2)]
  | nop => obtain rfl := Option.some.inj e; exact .refl ..
  | stpQ =>
    simp only [Rind.AArch64.exec, Rind.AArch64.stQ, Option.map_eq_some_iff, Option.bind_eq_some_iff,
      VG.AArch64.State.store, Option.ite_none_right_eq_some, Option.some.injEq] at e
    obtain ⟨_, ⟨_, ⟨_, rfl⟩, _, rfl⟩, rfl⟩ := e
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl⟩
  | _ => cases h

theorem block_frame {vs : List VReg} {gs : List Reg} : ∀ {is : List Ins} {s u : S} {t : List Leak},
    is.all (writesOnly vs gs) = true → Exec I (.block is) s t u → Frame s u vs gs
  | [], _, _, _, _, .block run => by obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj run); exact .refl ..
  | i :: is, s, u, _, h, .block run => by
    simp only [execBlock] at run
    split at run
    · cases run
    next v first =>
    obtain ⟨⟨w, t⟩, rest, same⟩ := Option.map_eq_some_iff.mp run
    obtain ⟨rfl, -⟩ := Prod.mk.inj same
    rw [List.all_cons, Bool.and_eq_true] at h
    exact (frame_ins h.1 first).trans (block_frame h.2 (.block rest))

end rind.aarch64.asm
