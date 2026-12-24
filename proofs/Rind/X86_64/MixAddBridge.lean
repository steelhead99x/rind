module
public import Rind.X86_64.Abi
public import Rind.X86_64.MixAddProof
public import Rind.X86_64.SysVProof
@[expose] public section

/-! The generic call rule gives the mixed additions' proofs their entry state
and turns the output's z into Rust's. -/

open Aeneas Aeneas.Std Result VG VG.X86_64 rind.abi rind.x86_64.sysv Rind.X86_64.MixAdd
namespace rind.x86_64.mixAdd

variable {n k : Usize}

/-- The limbs that a proof observes are the ones whose bytes memory holds. -/
theorem observed {a : Std.Array U64 n} {s u : S} {r : Reg} {l : Nat}
    (h : memoryBytes u.vg.mem (base s r) l = bytes a) {off c : Nat} (fit : off + c ≤ n.val) :
    observe s u (cells r off c) = ((a.val.drop off).take c).map (·.bv) := by
  refine List.ext_getElem (by simp [observe, cells]; omega) fun i h1 h2 => ?_
  have hi : i < c := by simpa [observe, cells] using h1
  simp only [observe, cells, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
  exact (BitVec.setWidth_eq _).trans (read_words h (off + i) (by simp; omega))

/-- A proof of the block gives the z that Rust sees. -/
theorem z_spec {w : Bool} {f : Field} {p3 p1 : Std.Array U64 n} {p2 : Std.Array U64 k} {d : CallDesc (Std.Array U64 n)}
    {rust : Result (Std.Array U64 n)} {prog : Prog asm.I} (sound : abi.Sound (d.call rust prog))
    (hn : n.val = 3 * limbs w) (hk : k.val = 2 * limbs w)
    (args : d.args = [(.rdi, .refMut (bytes p3) 8), (.rsi, .ref (bytes p1) 8), (.rdx, .ref (bytes p2) 8)])
    (stack : d.stack = size w)
    (clobbers : d.clobbers = [.r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15, .rax, .rcx, .rdi, .rdx, .rsi])
    (correct : ∀ s, Pre w s → ∃ t u, Exec asm.I prog s t u ∧ Post w f s u) :
    rust ⦃ r => Seen w f (p1.val.map (·.bv)) ((p2.val.take (limbs w)).map (·.bv))
      (((r.val.drop (2 * limbs w)).take (limbs w)).map (·.bv)) ⦄ := by
  refine sound _ fun s ⟨⟨regs, apart, shared⟩, room, rd, wr⟩ => ?_
  have wide : 8 * limbs w = width w := by cases w <;> rfl
  have own : d.owned s.vg.gpr (s.vg.gpr .rsp) = [reserve w s, output w s] := by
    simp [Operands.owned, refMuts, args, stack, reserve, available, cursor, output, hn, ← wide]; omega
  have reads : refs d.args s.vg.gpr = [input₁ w s, input₂ w s] := by
    simp [refs, args, input₁, input₂, hn, hk, ← wide]; omega
  have writes : refMuts d.args s.vg.gpr = [output w s] := (List.cons.inj own).2
  rw [own] at apart shared
  rw [reads] at rd shared
  rw [writes, stack, ite_eq_right (by cases w <;> decide)] at wr
  rw [args] at regs
  simp only [List.forall_mem_cons, Arg.At] at regs
  obtain ⟨-, ⟨jac, -⟩, ⟨aff, -⟩, -⟩ := regs
  obtain ⟨t, u, run, p⟩ := correct s ⟨rd, wr, stack ▸ room, (shared _ (.head _) _ (.head _)).symm,
    (shared _ (.tail _ (.head _)) _ (.head _)).symm, (List.pairwise_cons.mp apart).1 _ (.head _)⟩
  have rest := p.rest
  simp only [preserved, Prod.mk.injEq] at rest
  obtain ⟨x, y, z, yh, zh, mx, -, -, masks⟩ := rest
  refine ⟨t, u, run, ⟨fun r hr => p.regs r fun m => hr ?_, fun _ => by rw [x, y, z], fun _ => by rw [yh, zh],
    fun _ => masks, mx, own ▸ p.mem⟩, fun r out => ?_⟩
  · rw [clobbers]; revert m; cases r <;> decide
  change bytes r = contents _ (refMuts d.args s.vg.gpr) at out
  rw [writes, contents, List.flatMap_singleton] at out
  have seen := p.seen
  rw [left, right, result, observed (a := p1) jac (by omega), observed (a := p2) (by cases w <;> exact aff) (by omega),
    observed (a := r) out.symm (by omega)] at seen
  rwa [List.drop_zero, List.drop_zero, List.take_of_length_le (by simp [hn])] at seen

theorem p256_z (p3 p1 : Std.Array U64 12#usize) (p2 : Std.Array U64 8#usize) :
    low.x86_64.p256_montjmixadd.p256_montjmixadd p3 p1 p2 ⦃ r => Seen false p256 (p1.val.map (·.bv))
      ((p2.val.take 4).map (·.bv)) (((r.val.drop 8).take 4).map (·.bv)) ⦄ :=
  z_spec (sysv_x86_64_call.mixadd (.p256 p3 p1 p2)) rfl rfl rfl rfl rfl p256_correct.1

theorem p256_alt_z (p3 p1 : Std.Array U64 12#usize) (p2 : Std.Array U64 8#usize) :
    low.x86_64.p256_montjmixadd_alt.p256_montjmixadd_alt p3 p1 p2 ⦃ r => Seen false p256Alt (p1.val.map (·.bv))
      ((p2.val.take 4).map (·.bv)) (((r.val.drop 8).take 4).map (·.bv)) ⦄ :=
  z_spec (sysv_x86_64_call.mixadd (.p256_alt p3 p1 p2)) rfl rfl rfl rfl rfl p256_alt_correct.1

theorem p384_z (p3 p1 : Std.Array U64 18#usize) (p2 : Std.Array U64 12#usize) :
    low.x86_64.p384_montjmixadd.p384_montjmixadd p3 p1 p2 ⦃ r => Seen true p384 (p1.val.map (·.bv))
      ((p2.val.take 6).map (·.bv)) (((r.val.drop 12).take 6).map (·.bv)) ⦄ :=
  z_spec (sysv_x86_64_call.mixadd (.p384 p3 p1 p2)) rfl rfl rfl rfl rfl p384_correct.1

theorem p384_alt_z (p3 p1 : Std.Array U64 18#usize) (p2 : Std.Array U64 12#usize) :
    low.x86_64.p384_montjmixadd_alt.p384_montjmixadd_alt p3 p1 p2 ⦃ r => Seen true p384Alt (p1.val.map (·.bv))
      ((p2.val.take 6).map (·.bv)) (((r.val.drop 12).take 6).map (·.bv)) ⦄ :=
  z_spec (sysv_x86_64_call.mixadd (.p384_alt p3 p1 p2)) rfl rfl rfl rfl rfl p384_alt_correct.1

end rind.x86_64.mixAdd
