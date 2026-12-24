module
public import Rind.X86_64.Kraken.Grounded
public import Rind.X86_64.CompareAsm

/-! The two constant-time comparisons, in the linked text. The byte loop's
text tests once, at its head, so its JE decides the complement of the JNE the
source ends each pass with. -/

@[expose] public section
namespace Rind.X86_64.Ground
open rind.x86_64

private theorem kept {s t : State} {rs U} (h : compare.CompareFrame (fed s U) t rs) :
    compare.CompareFrame s (fed t s.vg.unknowns) rs :=
  { h with others := congrArg (fun (a, b, c, d, e, f, _, g) => (a, b, c, d, e, f, s.vg.unknowns, g)) h.others }

theorem ct_compare_16 :
    Grounded {} Compare.fixed compare.FixedPre compare.FixedPost :=
  grounded (by decide +kernel) rfl ⟨fun _ h => { h with }, fun _ h => { h with frame := kept h.frame }⟩
    (start := compare.witness) ⟨⟨⟩, by decide +kernel⟩ (leaf rfl)
    compare.ct_compare_16_correct.1

theorem ct_compare_bytes : Grounded {} Compare.bytes compare.Pre compare.Post :=
  grounded (by decide +kernel) rfl ⟨fun _ h => { h with }, fun _ h => { h with frame := kept h.frame }⟩
    (start := compare.witness) ⟨⟨⟨rfl, rfl⟩, rfl⟩, by decide +kernel⟩ (leaf rfl) compare.ct_compare_bytes_correct.1

/-- RAX is zero exactly when the machine's two pairs of registers were equal. -/
theorem ct_compare_16_rax (S : Site {} (library Compare.fixed) (text Compare.fixed)) {s : State} {k : MachineData}
    (h : Enters S Compare.fixed s k) :
    Eventually (step1 S.program.toExecutable)
      (fun out => out.pc = S.stop ∧ (out.data.regs.get64 .rax = 0 ↔
        k.regs.get64 .rax = k.regs.get64 .rdx ∧ k.regs.get64 .rcx = k.regs.get64 .r8)) ⟨k, S.start⟩ := by
  apply eventually_weaken _ _ _ _ _ (ct_compare_16.correct S h ⟨⟩)
  rintro out ⟨t, post, pc, _, _, result⟩
  refine ⟨pc, ?_⟩
  rw [show out.data.regs.get64 .rax = t.vg.gpr .rax from result.gpr .rax,
    show k.regs.get64 .rax = s.vg.gpr .rax from h.same.gpr .rax,
    show k.regs.get64 .rdx = s.vg.gpr .rdx from h.same.gpr .rdx,
    show k.regs.get64 .rcx = s.vg.gpr .rcx from h.same.gpr .rcx,
    show k.regs.get64 .r8 = s.vg.gpr .r8 from h.same.gpr .r8]
  rw [BitVec.toNat_eq, BitVec.toNat_eq (x := s.vg.gpr .rax), BitVec.toNat_eq (x := s.vg.gpr .rcx)]
  exact post.equal

/-- AL is zero exactly when the two buffers were equal. -/
theorem ct_compare_bytes_rax (S : Site {} (library Compare.bytes) (text Compare.bytes)) {s : State} {k : MachineData}
    (h : Enters S Compare.bytes s k) (pre : compare.Pre s) :
    Eventually (step1 S.program.toExecutable)
      (fun out => out.pc = S.stop ∧ ((out.data.regs.get64 .rax).toNat % 256 = 0 ↔
        compare.prefixAt s .rdi (compare.count s) = compare.prefixAt s .rsi (compare.count s)))
      ⟨k, S.start⟩ := by
  apply eventually_weaken _ _ _ _ _ (ct_compare_bytes.correct S h pre)
  rintro out ⟨t, post, pc, _, _, result⟩
  refine ⟨pc, ?_⟩
  rw [show out.data.regs.get64 .rax = t.vg.gpr .rax from result.gpr .rax]
  exact post.equal

/-- info: 'Rind.X86_64.Ground.ct_compare_16_rax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ct_compare_16_rax

/-- info: 'Rind.X86_64.Ground.ct_compare_bytes_rax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ct_compare_bytes_rax

/-- info: 'Rind.X86_64.Ground.ct_compare_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ct_compare_bytes

end Rind.X86_64.Ground
