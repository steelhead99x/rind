module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Aarch64.FunsExternal
public import Rind.Aarch64.SailMachineLayout
public import Rind.Aarch64.Sha1Layout
@[expose] public section

/-!
# AAPCS64 bindings for aws-lc's SHA-1 routines

Each wrapper passes the state at x0, the blocks at x1 and their count at x2.
These two opaque adapters are the only Rust calls the bindings assume. The
translated `sha1_compress_blocks` calls them only with whole blocks, at least
one.

```rust
unsafe fn compress_hw(_: HaveCryptoExt, state: &mut [u32; 5], blocks: &[u8]) {
    // SAFETY: `blocks` is `len / 64` readable blocks, at least one, and the
    // token proves the CPU has the SHA-1 instructions.
    unsafe {
        asm_call!(unsafe extern "C" sha1_block_data_order_hw(state, blocks.as_ptr(), blocks.len() / 64))
    }
}

unsafe fn compress_nohw(state: &mut [u32; 5], blocks: &[u8]) {
    // SAFETY: `blocks` is `len / 64` readable blocks, at least one.
    unsafe {
        asm_call!(unsafe extern "C" sha1_block_data_order_nohw(state, blocks.as_ptr(), blocks.len() / 64))
    }
}

```
-/

open Aeneas Aeneas.Std VG ArmPilot ArmPilot.Routine

namespace rind.aarch64.sha1
open rind.aarch64.sha1Nohw (digest)

/-- The symbol the hardware routine's ADRP and ADD load. -/
def tableName : String := "sha1_CONST"

/-- The scalar release symbol, which `Sha1NohwCheck.lean` compares. It has no relocations. -/
def nohwObject : Object := ⟨some (sha1Nohw.words.map (·.toNat), [])⟩

/-- The crypto-extension release symbol and its two relocations, which `Sha1HwCheck.lean`
compares. -/
def hwObject : Object := ⟨some (sha1Hw.words.map (·.toNat), sha1Hw.relocs tableName)⟩

/-- The borrowed arguments: five native-endian words, then the input's bytes. -/
structure Arguments (state : Std.Array U32 5#usize) (blocks : Slice U8) (a : Machine) : Prop where
  state : digest a (a.x 0) = state.val.map (·.bv)
  input : (elements (a.x 1) 1 blocks.length).map a.mem = blocks.val.map (·.bv)
  count : (a.x 2).toNat = blocks.length / 64

def nohwCall (state : Std.Array U32 5#usize) (blocks : Slice U8) :
    MachineCall (Std.Array U32 5#usize) where
  rust := low.aarch64.sha1.compress_nohw state blocks
  code := nohwObject
  entry s := LoadedCode s.image nohwObject s.cpu.pc ∧ Arguments state blocks s.cpu ∧ sha1Nohw.Pre s.cpu
  frame s u := Preserves (sha1Nohw.writable s.cpu) s.cpu u.cpu
  output s u r := digest u.cpu (s.cpu.x 0) = r.val.map (·.bv)

/-- `Pre` also has memory hold the static `CONST` where the image resolves its symbol. -/
def hwCall (c : low.aarch64.cpu.HaveCryptoExt) (state : Std.Array U32 5#usize) (blocks : Slice U8) :
    MachineCall (Std.Array U32 5#usize) where
  rust := low.aarch64.sha1.compress_hw c state blocks
  code := hwObject
  entry s := LoadedCode s.image hwObject s.cpu.pc ∧ Arguments state blocks s.cpu ∧
    sha1Hw.Pre s.cpu (s.image.symbols tableName)
  frame s u := Preserves (sha1Hw.writable s.cpu) s.cpu u.cpu
  output s u r := digest u.cpu (s.cpu.x 0) = r.val.map (·.bv)

end rind.aarch64.sha1
