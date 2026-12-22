module
public import Rind.AssemblyAxiom
public import Rind.Aarch64.FunsExternal
public import Rind.Aarch64.BnMontLayout
public import Rind.Aarch64.BnMontSailLayout
public import Rind.Spec
@[expose] public section

open Aeneas Aeneas.Std VG VG.AArch64 Rind.AssemblyAxiom
open rind.aarch64.asm rind.aarch64.bn rind.mont rind.spec

namespace rind.aarch64.montBinding

def call (z x y m : Slice U64) (n0 : U64) := low.aarch64.mont.mul_mont z x y m n0

/-- The mutable borrow excludes the shared slices and the caller's inverse
word. AAPCS64 supplies aligned scratch below SP. On Linux and Apple targets
user addresses leave room for the two flag-setting pointer additions. -/
def binding (outReg xReg yReg mReg invReg kReg : Reg)
    (z x y m : Slice U64) (n0 : U64) (s u : S) (r : Slice U64) : Binding :=
  let g := s.vg.gpr
  let k := (g kReg).toNat
  let frame : Region := ⟨s.vg.sp - BitVec.ofNat 64 (16*k+128), 16*k+128⟩
  let dst := arr (g outReg) k
  let inputs := [arr (g xReg) k, arr (g yReg) k, arr (g mReg) k, arr (g invReg) 1]
  let value (mem : Mem) (reg : Reg) := val (fun i => mem.read (g reg + BitVec.ofNat 64 (8*i)) 8) k
  let p := args s
  { entry := [k % 4 = 0 → (g xReg).toNat + 32 < 2^64 ∧ (g mReg).toNat + 32 < 2^64,
      s.vg.sp.toNat % 16 = 0, InRegions s.vg.wr frame.base frame.len, InRegions s.vg.wr dst.base dst.len]
      ++ inputs.map (fun a => InRegions (s.vg.rd ++ s.vg.wr) a.base a.len)
      ++ [frame.Disjoint dst] ++ inputs.flatMap (fun a => [frame.Disjoint a, dst.Disjoint a])
    frame := [Preserved s u, u.vg.sp = s.vg.sp, u.x29 = s.x29] ++
      [.x19, .x20, .x21, .x22, .x23, .x24].map (fun reg => u.vg.gpr reg = g reg) ++
      [u.vg.gpr .x0 = 1,
       ∀ a, ¬frame.Contains a 1 → ¬dst.Contains a 1 → u.vg.mem a = s.vg.mem a]
    reads := [⟨Nat, p.k, k, m.length⟩,
      ⟨Nat, val (p.a s) p.k, value s.vg.mem xReg, wordsNat x.val⟩,
      ⟨Nat, val (p.b s) p.k, value s.vg.mem yReg, wordsNat y.val⟩,
      ⟨Nat, val (p.n s) p.k, value s.vg.mem mReg, wordsNat m.val⟩,
      ⟨Nat, (p.w s).toNat, (s.vg.mem.read (g invReg) 8).toNat, n0.val⟩,
      ⟨Nat, val (words u.vg.mem p.z) p.k, value u.vg.mem outReg, wordsNat r.val⟩]
    premises := [x.length = m.length, y.length = m.length, z.length = m.length]
    pub := [⟨Args, ⟨g outReg, g xReg, g yReg, g mReg, g invReg, s.vg.sp, k⟩⟩] }

end rind.aarch64.montBinding
