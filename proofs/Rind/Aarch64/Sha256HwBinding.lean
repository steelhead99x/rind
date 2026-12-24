module
public import Rind.AssemblyAxiom
public import Rind.Aarch64.FunsExternal
public import Rind.Aarch64.Sha256HwAsm
@[expose] public section

open Aeneas Aeneas.Std Rind.AssemblyAxiom VG VG.AArch64

namespace rind.aarch64.sha256hw

/-!
`admin/prove` checks the Rust call, including the byte slice's 64-byte stride.
The Rust borrow keeps the 32-byte state distinct from the shared blocks and
from the routine's table and stack. The AAPCS64 stack frame is 16 bytes.

```rust
unsafe fn compress_hw(_: HaveCryptoExt, state: &mut [u32; 8], blocks: &[u8]) {
    // SAFETY: `blocks` is `len / 64` readable blocks, at least one, and the
    // token proves the CPU has the SHA-256 instructions.
    unsafe {
        asm_call!(unsafe extern "C" sha256_block_data_order_hw(state, blocks.as_ptr(), blocks.len() / 64))
    }
}

```
-/

def wrapperCall (c : low.aarch64.cpu.HaveCryptoExt) (state : Std.Array U32 8#usize)
    (blocks : Slice U8) := low.aarch64.sha256.compress_hw c state blocks

def binding (stateReg blocksReg countReg : Reg) (blockBytes : Nat)
    (_c : low.aarch64.cpu.HaveCryptoExt) (state : Std.Array U32 8#usize)
    (blocks : Slice U8) (s s' : Rind.AArch64.State) (r : Std.Array U32 8#usize) : Binding :=
  let h : Region := ⟨s.vg.gpr stateReg, 32⟩
  let input : Region := ⟨s.vg.gpr blocksReg, blockBytes * (s.vg.gpr countReg).toNat⟩
  let table : Region := ⟨s.vg.syms Rind.AArch64.Sha256Hw.kName, 256⟩
  let stack : Region := ⟨s.vg.sp - 16, 16⟩
  let stateAt (m : Mem) := (List.range 8).map fun j =>
    m.read (s.vg.gpr stateReg + BitVec.ofNat 64 (4 * j)) 4
  let blockWord (i j : Nat) := s.vg.gpr blocksReg + BitVec.ofNat 64 (blockBytes * i) + BitVec.ofNat 64 (4 * j)
  let blockAt (i : Nat) :=
    if i < (s.vg.gpr countReg).toNat then (List.range 16).map fun j =>
      rind.spec.be32 (s.vg.mem (blockWord i j)) (s.vg.mem (blockWord i j + 1))
        (s.vg.mem (blockWord i j + 2)) (s.vg.mem (blockWord i j + 3))
    else []
  { entry := [s.vg.sp.toNat % 16 = 0, s.vg.rd = [input, table], s.vg.wr = [h, stack],
      ∀ a ∈ [h, input, table], a.Disjoint stack,
      ∀ j < 64, s.vg.mem.read (table.base + BitVec.ofNat 64 (4 * j)) 4 = rind.spec.s2n.constants[j]!]
    frame := [∀ a, ¬ h.Contains a 1 → ¬ stack.Contains a 1 → s'.vg.mem a = s.vg.mem a,
      (∀ r ∈ [.x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x30],
        s'.vg.gpr r = s.vg.gpr r) ∧ s'.vg.sp = s.vg.sp ∧
        (∀ r ∈ [.v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15],
          (s'.vg.v r).extractLsb' 0 64 = (s.vg.v r).extractLsb' 0 64),
      s'.x29 = s.x29]
    reads := [⟨Prop, s.vg.gpr .x2 ≠ 0, s.vg.gpr countReg ≠ 0, blocks.length / blockBytes ≠ 0⟩,
      ⟨Nat, (s.vg.gpr .x2).toNat, (s.vg.gpr countReg).toNat, blocks.length / blockBytes⟩,
      ⟨List (BitVec 32), words8 s.vg.mem (s.vg.gpr .x0), stateAt s.vg.mem, state.val.map (·.bv)⟩,
      ⟨List (BitVec 32), words8 s'.vg.mem (s.vg.gpr .x0), stateAt s'.vg.mem, r.val.map (·.bv)⟩,
      ⟨Nat → List (BitVec 32), inputBlocks s, blockAt, fun i => if i < blocks.length / blockBytes then
        rind.spec.words (((blocks.val.map (·.bv)).drop (blockBytes * i)).take blockBytes) else []⟩]
    premises := [blocks.length % blockBytes = 0, blocks.length < 2 ^ 63]
    pub := [⟨_, s.vg.gpr stateReg⟩, ⟨_, s.vg.gpr blocksReg⟩, ⟨_, s.vg.gpr countReg⟩,
      ⟨_, s.vg.sp⟩, ⟨_, s.vg.syms Rind.AArch64.Sha256Hw.kName⟩] }

/-- The entry condition's table is the one `admin/prove lean` byte-checks:
the registry lists `K256` with all 64 constants. -/
example : (Rind.AArch64.proven.filter
      (·.path == "rind::low::aarch64::sha256::sha256_block_data_order_hw")).map (·.statics) =
    [[(Rind.AArch64.Sha256Hw.kName, "rind::low::aarch64::sha256::K256", rind.spec.s2n.constants)]] := by
  decide

end rind.aarch64.sha256hw
