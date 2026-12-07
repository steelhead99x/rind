module
public import Rind.X86_64.Sqr8xTri
public import Rind.X86_64.Sqr8xShift
public import Rind.X86_64.Sqr8xRed
public import Rind.X86_64.Sqr8xMontProof
@[expose] public section

/-!
# rind's `bn_sqr8x_internal` and `bn_sqr8x_mont`, proven

`bn_sqr8x_internal_correct`: the routine `RindIsa/X86_64/Sqr8x.lean` gives as `prog`, which `admin/prove lean`
checks is the machine code of rind's naked function `low::x86_64::mont::bn_sqr8x_internal` as rind's Linux release
build emits it, run in rind's extension of VG's x86_64 model from a state `InPre` holds of, terminates in one that
`InPost` relates it to, on the trace `internalTrace` of its width, pointers, and frame alone: the triangle
(`Sqr8xTri`) leaves the cross products in the frame, the shift and add (`Sqr8xShift`) `a²`, and the reduction
(`Sqr8xRed`) its Montgomery reduction.

`bn_sqr8x_mont_correct`: so `bn_sqr8x_mont`, which calls it, meets `Sqrx8xMontProof`'s contract from a state
`Sqr8xMontProof`'s `Pre8` holds of, with no hypothesis. Every theorem rests only on Lean's three axioms.
-/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.mul4x rind.x86_64.sqrx8x

namespace rind.x86_64.sqr8x

/-- Runs `e` after the sequence `a`, `b`, `c`, `d`, nesting it innermost, after `d`. -/
theorem exec_seq4 {a b c d e : Prog I} {s s₁ s₂ : S} {t t' : List Leak}
    (h : Exec I (.seq a (.seq b (.seq c d))) s t s₁) (h' : Exec I e s₁ t' s₂) :
    Exec I (.seq a (.seq b (.seq c (.seq d e)))) s (t ++ t') s₂ := by
  cases h with
  | seq h₁ h₂ =>
    cases h₂ with
    | seq h₂ h₃ =>
      cases h₃ with
      | seq h₃ h₄ =>
        simp only [List.append_assoc]
        exact Exec.seq h₁ (Exec.seq h₂ (Exec.seq h₃ (Exec.seq h₄ h')))

/-- Runs `c` after `a` and `b`, re-nesting their sequence. -/
theorem exec_seq2 {a b c : Prog I} {s s₁ s₂ : S} {t t' : List Leak}
    (h : Exec I (.seq a b) s t s₁) (h' : Exec I c s₁ t' s₂) : Exec I (.seq a (.seq b c)) s (t ++ t') s₂ := by
  cases h with
  | seq h₁ h₂ => rw [List.append_assoc]; exact Exec.seq h₁ (Exec.seq h₂ h')

/-- `bn_sqr8x_internal`'s trace: the triangle's, `triEnd`'s, the shift and add's, then the reduction's. -/
def internalTrace (k : Nat) (ap np fp : Addr) : List Leak :=
  triTrace k ap np fp ++ ((triEndATrace k ap np fp ++ triEndBTrace k ap np fp) ++
    (shiftTrace k ap np fp ++ redTrace k ap np fp))

/-- `bn_sqr8x_internal` meets its contract. -/
theorem bn_sqr8x_internal_correct : sqr8xmont.Internal internalTrace := by
  intro s₀ k ap np fp a n n0 hI
  obtain ⟨s₁, s₂, hx₁, hx₂, hT⟩ := tri_ok s₀ k ap np fp a n n0 hI
  obtain ⟨s₃, s₄, hx₃, hx₄, hR⟩ := shift_ok s₀ s₂ k ap np fp a n n0 hT
  obtain ⟨s₅, hx₅, hP⟩ := red_ok s₀ s₄ k ap np fp a n n0 _ hI.nEnd hR
  have hblk : execBlock I Rind.X86_64.Sqr8x.triEnd s₁ =
      some (s₃, triEndATrace k ap np fp ++ triEndBTrace k ap np fp) := by
    rw [triEnd_split, execBlock_append, hx₂]; simp [hx₃]
  refine ⟨s₅, exec_seq4 hx₁ (Exec.seq (Exec.block hblk) (exec_seq2 hx₄ hx₅)), ?_⟩
  exact ⟨hP.mont, hP.rax, hP.rdi, hP.r9, hP.rbp, hP.keeps, hP.frame⟩

end rind.x86_64.sqr8x

/-- info: 'rind.x86_64.sqr8x.bn_sqr8x_internal_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.sqr8x.bn_sqr8x_internal_correct

namespace rind.x86_64.sqr8xmont

/-- The routine computes the Montgomery square of its argument, keeping what the System V ABI and its contract
require; its trace depends only on its arguments and the stack pointer; and some state meets its precondition. -/
theorem bn_sqr8x_mont_correct :
    (∀ s, Pre8 s → ∃ t s', Exec I Rind.X86_64.Sqr8xMont.prog s t s' ∧ sqrx8xmont.Post s s') ∧
      ConstantTime I Pre8 sqrx8xmont.Pub Rind.X86_64.Sqr8xMont.prog ∧ ∃ s, Pre8 s :=
  bn_sqr8x_mont_correct_of _ sqr8x.bn_sqr8x_internal_correct

end rind.x86_64.sqr8xmont

/-- info: 'rind.x86_64.sqr8xmont.bn_sqr8x_mont_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.sqr8xmont.bn_sqr8x_mont_correct
