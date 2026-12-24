module
public import Rind.AssemblyAxiom
public import Rind.X86_64.CompareAsm
public import Rind.X86_64.FunsExternal
@[expose] public section

open Aeneas Aeneas.Std VG VG.X86_64 Rind.AssemblyAxiom

namespace rind.x86_64.compare

/-- The two borrows allow the same prefix length, even when they alias.
`Post.bound` proves that returning RAX as a u8 loses no bits. -/
def bytesBinding (left right len acc out : Reg) (a b : Slice U8) (s s' : asm.S) (r : U8) : Binding :=
  let n := (s.vg.gpr len).toNat
  let k := min a.length b.length
  { entry := [s.vg.rd = [⟨s.vg.gpr left, n⟩, ⟨s.vg.gpr right, n⟩], s.vg.wr = [], s.vg.gpr acc = 0]
    frame := [∀ i, i ∉ [left, right, len, acc, .rcx, .r8] → s'.vg.gpr i = s.vg.gpr i,
      asm.others s'.vg = asm.others s.vg, s'.vg.wr = s.vg.wr, s'.vg.xmm = s.vg.xmm,
      s'.lo = s.lo, s'.vg.mem = s.vg.mem, s'.k = s.k, (s'.vg.gpr out).toNat < 256]
    reads := [
      ⟨List VG.Byte, prefixAt s .rdi (count s), prefixAt s left n, (a.val.take k).map (·.bv)⟩,
      ⟨List VG.Byte, prefixAt s .rsi (count s), prefixAt s right n, (b.val.take k).map (·.bv)⟩,
      ⟨Nat, (s'.vg.gpr .rax).toNat % 256, (s'.vg.gpr out).toNat % 256, r.val⟩]
    premises := []
    pub := [⟨_, s.vg.gpr left⟩, ⟨_, s.vg.gpr right⟩, ⟨_, s.vg.gpr len⟩] }

end rind.x86_64.compare
