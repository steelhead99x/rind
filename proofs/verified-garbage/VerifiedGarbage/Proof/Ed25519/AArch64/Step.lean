module

public import VerifiedGarbage.TCB.AArch64.Isa
public import VerifiedGarbage.Proof.Framework.Semantics
import VerifiedGarbage.Proof.Ed25519.Word64
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd

/-! Short symbolic executions for four-word A64 arithmetic. -/

@[expose] public section

namespace VG.Proof.Ed25519.AArch64
open VG VG.AArch64

structure Keeps (rs : List Reg) (s t : State) : Prop where
  gpr : ∀ r, r ∉ rs → t.gpr r = s.gpr r
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp

theorem Keeps.trans {rs : List Reg} {s t u : State} (h : Keeps rs s t) (k : Keeps rs t u) :
    Keeps rs s u :=
  ⟨fun r hr => (k.gpr r hr).trans (h.gpr r hr), k.mem.trans h.mem,
    k.rd.trans h.rd, k.wr.trans h.wr, k.sp.trans h.sp⟩

theorem Keeps.mono {rs rs' : List Reg} {s t : State} (h : Keeps rs s t)
    (inc : ∀ r ∈ rs, r ∈ rs') : Keeps rs' s t :=
  ⟨fun r hr => h.gpr r (fun hmem => hr (inc r hmem)), h.mem, h.rd, h.wr, h.sp⟩

theorem read_x (s : State) (r : Reg) : s.read .x r = s.gpr r := by
  simp only [State.read, BitVec.setWidth_eq]

end VG.Proof.Ed25519.AArch64
