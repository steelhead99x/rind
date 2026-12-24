module
public import Rind.X86_64.AsmLayout
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm
namespace rind.x86_64.point

/-- Only ZMM0–15 and flags are unrestricted. The GPR frame also keeps RCX. -/
def other (s : S) := (s.vg.ymmH, s.vg.zmmHiH, s.vg.mxcsr, s.vg.unknowns, s.vg.syms, s.lo, s.k)

def coeff (m : Mem) (a : Addr) (i : Nat) := (m.read (a + BitVec.ofNat 64 (4*i)) 4).toInt
def input (s : S) (r : Reg) := coeff s.vg.mem (s.vg.gpr r)
def src (s : S) (r : Reg) (n : Nat) : Region := ⟨s.vg.gpr r, 1024*n⟩
def out (s : S) : Region := ⟨s.vg.gpr .rdi, 1024⟩
/-- Rust passes the whole table, of which the code reads the first 64 bytes. -/
def table (s : S) (n : Nat) : Region := ⟨s.vg.gpr .rcx, if n = 1 then 64 else 2496⟩
def words (m : Mem) (a : Addr) := (List.range 16).map fun k => m.read (a + BitVec.ofNat 64 (4*k)) 4

end rind.x86_64.point
