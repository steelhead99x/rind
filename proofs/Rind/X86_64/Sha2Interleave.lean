module
public import Rind.X86_64.Sha2Core
@[expose] public section

/-!
# Separating the scalar rounds from the SIMD schedule

Until the last store the two instruction streams share only read access
to memory and the table pointer. Project away the trace here. The taint
proof checks the addresses in the original order, including that store.
-/

open VG VG.X86_64 Rind.X86_64.Sha2 rind.x86_64.asm

namespace rind.x86_64.sha2asm

theorem runs_cons {i : Ins} {l : List Ins} {s u : S} :
    Runs (i :: l) s u ↔ ∃ w, Rind.X86_64.exec i s = some w ∧ Runs l w u := by
  unfold Runs
  simp only [execBlock]
  cases Rind.X86_64.exec i s with
  | none => simp
  | some w => cases execBlock I l w <;> simp

theorem runs_nil {s u : S} : Runs [] s u ↔ s = u := by simp [Runs, execBlock]

/-- Take the vector register file from the schedule and the rest from the rounds. -/
def combine (s v : S) : S :=
  { s with vg := { s.vg with xmm := v.vg.xmm, ymmHi := v.vg.ymmHi, zmmHi := v.vg.zmmHi } }

private def shared (s : S) := (s.vg.gpr .rbp, s.vg.mem, s.vg.rd, s.vg.wr)

private def scalar : Ins → Bool
  | .vg (.mov32 d (.reg _)) | .vg (.alu32 .add d _) | .vg (.alu32 .xor d _)
  | .vg (.alu32 .and d _) | .vg (.shift32 .ror d _) | .shrd32Self d _ => d != .rbp
  | _ => false

private def simd : Ins → Bool
  | .vg (.xop (.bin ..)) | .vg (.xop (.shift ..)) | .vg (.xop (.palignr ..))
  | .vg (.xop (.pshufd ..)) | .vg (.vop (.vbin ..)) | .vg (.vop (.vshift ..))
  | .vg (.vop (.vpalignr ..)) | .vg (.vop (.vpshufd ..)) => true
  | .movdqaLoad _ ⟨.rbp, none, _, _⟩ | .vg (.vbinLoad _ .l128 _ _ ⟨.rbp, none, _, _⟩) => true
  | _ => false

private theorem scalar_step {i : Ins} {s u : S} (v : S)
    (hi : scalar i) (h : Rind.X86_64.exec i s = some u) :
    Rind.X86_64.exec i (combine s v) = some (combine u v) ∧ shared u = shared s := by
  unfold scalar at hi
  split at hi <;> simp only [bne_iff_ne, Bool.false_eq_true] at hi
  all_goals
    simp only [Rind.X86_64.exec, VG.X86_64.exec, execAlu32, execShift32] at h ⊢
    try first
      | rename_i src
        rw [show readSrc32 (combine s v).vg src = readSrc32 s.vg src by cases src <;> rfl]
        cases he : readSrc32 s.vg src <;> rw [he] at h
      | split at h <;> rename_i hh <;> simp only [hh, ↓reduceIte]
  all_goals
    first
    | contradiction
    | cases h
      exact ⟨rfl, by simp [shared, State.setReg32, Ne.symm hi]⟩

private theorem simd_step {i : Ins} {s v w : S} (ha : shared s = shared v)
    (hi : simd i) (h : Rind.X86_64.exec i v = some w) :
    Rind.X86_64.exec i (combine s v) = some (combine s w) ∧ shared w = shared v := by
  unfold simd at hi
  split at hi <;> try contradiction
  all_goals
    first
    | exact (by cases h; exact ⟨rfl, rfl⟩)
    | simp only [shared, Prod.mk.injEq] at ha
      obtain ⟨hb, hm, hr, hw⟩ := ha
      simp only [Rind.X86_64.exec, VG.X86_64.exec, State.ea, State.load128, combine, hb, hm, hr, hw] at h ⊢
      rename_i disp
      by_cases hal : (v.vg.gpr .rbp + BitVec.ofInt 64 disp).toNat % 16 = 0 <;>
        by_cases hl : InRegions (v.vg.rd ++ v.vg.wr) (v.vg.gpr .rbp + BitVec.ofInt 64 disp) 16 <;>
        simp only [hal, hl, ↓reduceIte, Option.map_some, Option.map_none, Option.some.injEq] at h ⊢ <;>
        first | contradiction | (subst w; exact ⟨rfl, rfl⟩)

private theorem shuffle (l : List Ins) {s v a b : S} (ha : shared s = shared v)
    (ok : l.all fun i => scalar i || simd i)
    (hs : Runs (l.filter scalar) s a) (hv : Runs (l.filter (fun i => !scalar i)) v b) :
    Runs l (combine s v) (combine a b) := by
  induction l generalizing s v with
  | nil => simp only [List.filter_nil, runs_nil] at hs hv; subst a b; exact runs_nil.mpr rfl
  | cons i l ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true] at ok
    cases hi : scalar i <;> simp only [List.filter_cons, hi, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, runs_cons] at hs hv
    · obtain ⟨w, he, h⟩ := hv
      obtain ⟨hx, hy⟩ := simd_step ha (ok.1.resolve_left (by simp [hi])) he
      exact runs_cons.mpr ⟨_, hx, ih (ha.trans hy.symm) ok.2 hs h⟩
    · obtain ⟨w, he, h⟩ := hs
      obtain ⟨hx, hy⟩ := scalar_step v hi he
      exact runs_cons.mpr ⟨_, hx, ih (hy.trans ha) ok.2 h hv⟩

def fourRounds (p : Path) (j : Nat) : List Ins :=
  (List.range 4).flatMap fun i => vectorRound p (4*j+i)

def vectorOps (p : Path) (j : Nat) : List Ins :=
  (if p = .avx then scheduleAvx j else scheduleSsse3 j).dropLast

def saveQuad (p : Path) (j : Nat) : Ins :=
  if p = .avx then .vmovdqaStore .l128 (m .rsp (16*j)) .xmm6
  else .movdqaStore (m .rsp (16*j)) .xmm6

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000 in
theorem group_run (p : Path) (hp : p = .avx ∨ p = .ssse3) (j : Fin 4) {s a b u : S}
    (hs : Runs (fourRounds p j) s a) (hv : Runs (vectorOps p j) s b)
    (hstore : Runs [saveQuad p j] (combine a b) u) : Runs (vectorGroup p j) s u := by
  have shape : ∀ k : Fin 4, let l := (vectorGroup p k).dropLast
      (l.all fun i => scalar i || simd i) = true ∧ l.filter scalar = fourRounds p k ∧
      l.filter (fun i => !scalar i) = vectorOps p k ∧ vectorGroup p k = l ++ [saveQuad p k] := by
    rcases hp with rfl | rfl <;> decide +kernel
  obtain ⟨ok, h₁, h₂, h₃⟩ := shape j
  rw [← h₁] at hs
  rw [← h₂] at hv
  have h := shuffle _ rfl ok hs hv
  rw [h₃]
  exact h.append hstore

end rind.x86_64.sha2asm
