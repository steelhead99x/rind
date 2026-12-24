module
public import Rind.AssemblyAxiom
public import Rind.Abi
public import Rind.Aarch64.FunsExternal
public import Rind.Spec
public import Rind.Aarch64.AsmLayout
public import Rind.Aarch64.RegisterLayout
public import Rind.Aarch64.SailCallLayout
@[expose] public section

open Aeneas Aeneas.Std VG VG.AArch64 Rind.AssemblyAxiom

namespace rind.aarch64.compare

/-- The register operands come from the Rust wrapper. Its two native-endian
words per block are little-endian on both byte-checked targets. The result is
read only as zero or not: a 32-bit `usize` could not equal every register, so
equating them would make the call's rule prove `usize` has 64 bits. -/
def fixedBinding (a₀ a₁ b₀ b₁ out : Reg) (a b : Std.Array U8 16#usize) (s s' : asm.S)
    (r : Usize) : Binding :=
  { entry := []
    frame := [∀ i, i ∉ ([] : List VReg) → s'.vg.v i = s.vg.v i,
      ∀ i, i ∉ [a₀, a₁] → s'.vg.gpr i = s.vg.gpr i,
      registers.others s'.vg = registers.others s.vg, s'.x29 = s.x29]
    reads := [
      ⟨Nat, (s.vg.gpr .x0).toNat, (s.vg.gpr a₀).toNat, spec.leNat (a.val.take 8)⟩,
      ⟨Nat, (s.vg.gpr .x1).toNat, (s.vg.gpr a₁).toNat, spec.leNat (a.val.drop 8)⟩,
      ⟨Nat, (s.vg.gpr .x2).toNat, (s.vg.gpr b₀).toNat, spec.leNat (b.val.take 8)⟩,
      ⟨Nat, (s.vg.gpr .x3).toNat, (s.vg.gpr b₁).toNat, spec.leNat (b.val.drop 8)⟩,
      ⟨Prop, (s'.vg.gpr .x0).toNat = 0, (s'.vg.gpr out).toNat = 0, r.val = 0⟩]
    premises := []
    pub := [] }

end rind.aarch64.compare
