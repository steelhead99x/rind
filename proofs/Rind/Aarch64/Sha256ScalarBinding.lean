module
public import Rind.AssemblyAxiom
public import Rind.Aarch64.FunsExternal
public import Rind.Aarch64.Sha256ScalarAsm
@[expose] public section

open Aeneas Aeneas.Std Rind.AssemblyAxiom VG VG.AArch64

namespace rind.aarch64.sha256Scalar

/-!
The Rust borrow separates the mutable digest from the blocks and K256.
The stack has a 128-byte save area above 16 bytes of spill slots. The
binding keeps both the nonempty and the byte-size premises in the axiom.

```rust
unsafe fn compress_nohw(state: &mut [u32; 8], blocks: &[u8]) {
    // SAFETY: `blocks` is `len / 64` readable blocks, at least one.
    unsafe {
        asm_call!(unsafe extern "C" sha256_block_data_order_nohw(state, blocks.as_ptr(), blocks.len() / 64))
    }
}

```
-/

def wrapperCall (state : Std.Array U32 8#usize) (blocks : Slice U8) :=
  low.aarch64.sha256.compress_nohw state blocks

def binding (stateReg blocksReg countReg : Reg) (blockBytes : Nat)
    (state : Std.Array U32 8#usize) (blocks : Slice U8)
    (s s' : Rind.AArch64.State) (r : Std.Array U32 8#usize) : Binding :=
  let p := s.vg.gpr stateReg
  let inp := s.vg.gpr blocksReg
  let size := blockBytes * (s.vg.gpr countReg).toNat
  let k := s.vg.syms Rind.AArch64.Sha256Hw.kName
  let sp := s.vg.sp - 128 - 16
  let stateAt (m : Mem) := (List.range 8).map fun j => m.read (p + BitVec.ofNat 64 (4*j)) 4
  let blockWord (i j : Nat) := inp + BitVec.ofNat 64 (blockBytes*i) + BitVec.ofNat 64 (4*j)
  let blockAt (i : Nat) :=
    if i < (s.vg.gpr countReg).toNat then (List.range 16).map fun j =>
      rind.spec.be32 (s.vg.mem (blockWord i j)) (s.vg.mem (blockWord i j + 1))
        (s.vg.mem (blockWord i j + 2)) (s.vg.mem (blockWord i j + 3))
    else []
  { entry := [s.vg.sp.toNat % 16 = 0, InRegions s.vg.wr p 32, InRegions s.vg.wr sp 144,
      InRegions (s.vg.rd ++ s.vg.wr) inp size, InRegions (s.vg.rd ++ s.vg.wr) k 260,
      Mem.Sep p 32 sp 144, Mem.Sep inp size sp 144, Mem.Sep k 260 sp 144,
      Mem.Sep inp size p 32, Mem.Sep k 260 p 32,
      ∀ j ≤ 64, s.vg.mem.read (k + BitVec.ofNat 64 (4*j)) 4 = (rind.spec.s2n.constants ++ [0])[j]!]
    frame := [∀ x, ¬(x-p).toNat < 32 → ¬(x-sp).toNat < 144 → s'.vg.mem x = s.vg.mem x,
      abiPreserved s.vg s'.vg, s'.x29 = s.x29]
    reads := [⟨Nat, sha256Scalar.blocks s, (s.vg.gpr countReg).toNat, blocks.length / blockBytes⟩,
      ⟨List (BitVec 32), sha256hw.words8 s.vg.mem (output s), stateAt s.vg.mem, state.val.map (·.bv)⟩,
      ⟨List (BitVec 32), sha256hw.words8 s'.vg.mem (output s), stateAt s'.vg.mem, r.val.map (·.bv)⟩,
      ⟨Nat → List (BitVec 32), sha256hw.inputBlocks s, blockAt, fun i => if i < blocks.length / blockBytes then
        rind.spec.words (((blocks.val.map (·.bv)).drop (blockBytes * i)).take blockBytes) else []⟩]
    premises := [blocks.length % blockBytes = 0, blocks.length < 2 ^ 63]
    pub := [⟨_, p⟩, ⟨_, inp⟩, ⟨_, s.vg.gpr countReg⟩, ⟨_, s.vg.sp⟩, ⟨_, k⟩] }

/-- The scalar object check covers the terminating word too. -/
example : (Rind.AArch64.proven.filter
      (·.path == "rind::low::aarch64::sha256::sha256_block_data_order_nohw")).map (·.statics) =
    [[(Rind.AArch64.Sha256Hw.kName, "rind::low::aarch64::sha256::K256", rind.spec.s2n.constants ++ [0])]] := by
  decide

end rind.aarch64.sha256Scalar
