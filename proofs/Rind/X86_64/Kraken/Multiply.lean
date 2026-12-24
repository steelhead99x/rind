module
public import Rind.X86_64.Kraken.Alu

@[expose] public section
namespace Rind.X86_64.Ground

/-- All four unspecified flags are arbitrary. Only CF and OF survive. -/
theorem productFlags {s : Cpu} {k : MachineData} (h : Related s k)
    (overflow sf zf af pf : Bool) :
    Related (s.setFlags (some overflow) (some overflow) none none)
      { k with status := { cf := overflow, of := overflow, sf, zf, af, pf } } :=
  { h with
    cf := fun _ e => Option.some.inj e
    of := fun _ e => Option.some.inj e
    zf := fun _ e => by cases e
    sf := fun _ e => by cases e }

theorem imul (d r : Gpr) : Refines (.imul d r)
    (.regular .W64 .W64 (.imul none (.reg (g d)) (.reg (g r)))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.execImul, Option.some.injEq, BitVec.ofInt_mul,
    BitVec.ofInt_toInt] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, Operation.interp, RegOrMem.interp,
    Operand.interp, MachineData.set, h.read64]
  intro sf zf af pf
  exact ⟨trivial, rfl, rfl, (productFlags h _ sf zf af pf).write d _⟩

theorem imul3 (d r : Gpr) (v : BitVec 32) : Refines (.imul3 d r v)
    (.regular .W64 .W64 (.imul (some (.reg (g d))) (.reg (g r)) (.imm (immediate .W64 v)))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.execImul3, Option.some.injEq, BitVec.ofInt_mul,
    BitVec.ofInt_toInt] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, Operation.interp, RegOrMem.interp,
    Operand.interp, MachineData.set, h.read64, immediate, ConstExpr.interp!, ↓reduceIte,
    Int64.toBitVec_ofBitVec, BitVec.truncate, BitVec.setWidth_eq]
  intro sf zf af pf
  exact ⟨trivial, rfl, rfl, (productFlags h _ sf zf af pf).write d _⟩

theorem imul32 (d r : Gpr) : RindRefines (.imul32 d r)
    (.regular .W64 .W32 (.imul none (.reg (g d .W32)) (.reg (g r .W32)))) := by
  intro s t k h e
  simp only [exec, Option.some.injEq, BitVec.ofInt_mul, BitVec.ofInt_toInt] at e
  subst t
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, Operation.interp, RegOrMem.interp,
    Operand.interp, MachineData.set, h.read]
  intro sf zf af pf
  exact ⟨trivial, rfl, rfl, (productFlags h _ sf zf af pf).write32 d _⟩

theorem mulOverflow (a b : BitVec 64) :
    ((a * b).unsigned != a.unsigned * b.unsigned) =
      (BitVec.ofNat 64 (a.toNat * b.toNat / 2^64) != 0) := by
  have bound := Nat.mul_lt_mul_of_lt_of_lt a.isLt b.isLt
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne, bne_iff_ne, Ne, Ne, ← BitVec.toNat_inj]
  simp only [BitVec.unsigned, ← Int.natCast_mul, BitVec.toNat_mul, BitVec.toNat_ofNat,
    show (0 : BitVec 64).toNat = 0 from rfl]
  omega

theorem mul (r : Gpr) : Refines (.mul r)
    (.regular .W64 .W64 (.mul (.reg (g r)))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.execMul, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  have rax : k.regs.get (.low .rax .W64) = s.gpr .rax := h.read64 .rax
  simp only [Instr.interp, Kraken.Effects.All, Operation.interp, RegOrMem.interp, h.read64,
    rax]
  erw [mulOverflow]
  simp only [BitVec.unsigned, Int.shiftRight_eq_div_pow, ← Int.natCast_mul, ← Int.natCast_ediv,
    BitVec.ofInt_natCast]
  intro sf zf af pf
  exact ⟨trivial, rfl, rfl, ((productFlags h _ sf zf af pf).write .rax _).write .rdx _⟩

end Rind.X86_64.Ground
