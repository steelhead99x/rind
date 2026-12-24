module
public import Rind.Aarch64.CompareSail
public import Rind.Aarch64.CompareBinding
@[expose] public section

open Aeneas Aeneas.Std VG VG.AArch64 Rind.AssemblyAxiom

namespace rind.aarch64.compare

/-- The two borrows allow the same prefix length, even when they alias.
`Post.bound` proves that returning x3 as a u8 loses no bits. -/
def bytesBinding (left right len acc out : Reg) (a b : Slice U8) (s s' : asm.S) (r : U8) : Binding :=
  let n := (s.vg.gpr len).toNat
  let k := min a.length b.length
  { entry := [s.vg.rd = [⟨s.vg.gpr left, n⟩, ⟨s.vg.gpr right, n⟩], s.vg.wr = [], s.vg.gpr acc = 0]
    frame := [∀ i, i ∉ [left, right, len, acc, .x4, .x5] → s'.vg.gpr i = s.vg.gpr i,
      ∀ i, i ∉ ([] : List VReg) → s'.vg.v i = s.vg.v i,
      s'.vg.sp = s.vg.sp, asm.others s'.vg = asm.others s.vg, s'.x29 = s.x29, s'.vg.mem = s.vg.mem,
      (s'.vg.gpr out).toNat < 256]
    reads := [
      ⟨List VG.Byte, prefixAt s .x0 (count s), prefixAt s left n, (a.val.take k).map (·.bv)⟩,
      ⟨List VG.Byte, prefixAt s .x1 (count s), prefixAt s right n, (b.val.take k).map (·.bv)⟩,
      ⟨Nat, (s'.vg.gpr .x3).toNat % 256, (s'.vg.gpr out).toNat % 256, r.val⟩]
    premises := []
    pub := [⟨_, s.vg.gpr left⟩, ⟨_, s.vg.gpr right⟩, ⟨_, s.vg.gpr len⟩] }

end rind.aarch64.compare
