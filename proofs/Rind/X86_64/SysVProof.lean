module
public import Rind.CallDescProof
public import Rind.X86_64.SysV
@[expose] public section

/-! Every description has a possible entry state and a possible result. -/

open VG VG.X86_64
namespace rind.x86_64.sysv
open abi
open asm (S I)

variable {α : Type} [Layout α] (d : CallDesc α)

theorem entry_satisfiable : ∃ s, Entry d s := by
  obtain ⟨g, m, passed⟩ := d.passed_satisfiable
  let g' := Function.update g .rsp (BitVec.ofNat 64 d.stack)
  have sp : g' .rsp = BitVec.ofNat 64 d.stack := Function.update_self ..
  let s : S := {
    lo := 0
    vg := { gpr := g', cf := none, zf := none, sf := none, of := none, mem := m
            rd := refs d.args g', wr := (if d.stack = 0 then [] else [⟨g' .rsp, 0⟩]) ++ refMuts d.args g' } }
  refine ⟨s, ?_, ?_, rfl, rfl⟩
  · change d.Passed g' (g' .rsp) m
    rw [sp]
    exact passed.congr fun a ha => Function.update_of_ne (d.rsp a ha) _ _
  · change 0 + d.stack ≤ (g' .rsp).toNat
    rw [sp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt d.fits.1]; omega

theorem possible {rust : Aeneas.Std.Result α} {code : Prog I} :
    (∃ s, (d.call rust code).entry s) ∧ ∀ s u, ∃ r, (d.call rust code).output s u r :=
  ⟨entry_satisfiable d, fun _ _ => d.returned_satisfiable _ _⟩

theorem usize_possible {d : CallDesc Unit} {rust : Aeneas.Std.Result Aeneas.Std.Usize} {code : Prog I} {reg : Reg} :
    (∃ s, (d.usize rust code reg).entry s) ∧ ∀ s u, ∃ r, (d.usize rust code reg).output s u r := by
  refine ⟨entry_satisfiable d, fun _ u => ?_⟩
  by_cases zero : u.vg.gpr reg = 0
  · exact ⟨0#usize, iff_of_true rfl zero⟩
  · exact ⟨1#usize, iff_of_false (by simp) zero⟩

end rind.x86_64.sysv
