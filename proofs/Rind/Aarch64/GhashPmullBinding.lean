module
public import Rind.Aarch64.VpaesBinding
public import Rind.Aarch64.GhashPmullLayout
@[expose] public section

/-!
# AAPCS64 bindings for rind's PMULL GHASH

Key setup reads the 16-byte key and writes the table's twelve pairs of
words, zeroed on entry. GHASH folds whole blocks into the hash in place.
These two opaque adapters are the only Rust calls the bindings assume.

```rust
pub(super) unsafe fn init_asm(htable: &mut [[u64; 2]; 12], h: &[u8; 16]) {
    // SAFETY: `htable` and `h` have the sizes the routine writes and reads.
    unsafe { asm_call!(unsafe extern "C" gcm_init_pmull(htable, h)) }
}

pub(super) unsafe fn ghash_asm(xi: &mut [u8; 16], htable: &[[u64; 2]; 12], input: &[[u8; 16]]) {
    // SAFETY: `input` is `input.len()` readable blocks.
    unsafe { asm_call!(unsafe extern "C" gcm_ghash_pmull(xi, htable, input.as_ptr(), input.len())) }
}

```
-/

open Aeneas Aeneas.Std Result rind.vale rind.simd
open VG rind.aarch64.asm Rind.AArch64.GhashPmull

namespace rind.aarch64.ghashPmull
open rind.aarch64.aes.low.aarch64.ghash_pmull
open rind.aarch64.ghashNeon (pair Input)

/-- `PmullTable`'s twelve pairs of words. -/
abbrev Htable := Std.Array (Std.Array U64 2#usize) 12#usize

/-- `PmullTable::new` passes its zeroed table at x0 and the key at x1. -/
def initCall (h : vpaes.Block) : ArmPilot.Routine.SailCall Htable where
  rust := init_asm (Std.Array.repeat 12#usize (Std.Array.repeat 2#usize 0#u64)) h
  code := init
  entry s := InitPre s ∧ s.vg.mem.read (s.vg.gpr .x1) 16 = loadBytes h.val
  frame s u := VG.AArch64.abiPreserved s.vg u.vg ∧ u.x29 = s.x29 ∧
    abi.Outside [⟨s.vg.gpr .x0, 192⟩] s.vg.mem u.vg.mem
  output s u r := ∀ i < 12, pair r.val[i]! = u.vg.mem.read (s.vg.gpr .x0 + BitVec.ofNat 64 (16 * i)) 16

/-- The hash at x0, the table at x1, and x3 blocks at x2. -/
structure Arguments (xi : vpaes.Block) (t : Htable) (bs : Slice vpaes.Block) (s : S) : Prop where
  wr : InRegions s.vg.wr (s.vg.gpr .x0) 16
  xi : s.vg.mem.read (s.vg.gpr .x0) 16 = loadBytes xi.val
  table : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x1) 192
  powers : ∀ i < 12, s.vg.mem.read (s.vg.gpr .x1 + BitVec.ofNat 64 (16 * i)) 16 = pair t.val[i]!
  input : Input (s.vg.rd ++ s.vg.wr) s.vg.mem (s.vg.gpr .x2) (bs.val.map fun b => blockBE b.val)
  count : (s.vg.gpr .x3).toNat = bs.length

def ghashCall (xi : vpaes.Block) (t : Htable) (bs : Slice vpaes.Block) :
    ArmPilot.Routine.SailCall vpaes.Block where
  rust := ghash_asm xi t bs
  code := prog
  entry := Arguments xi t bs
  frame s u := VG.AArch64.abiPreserved s.vg u.vg ∧ u.x29 = s.x29 ∧
    abi.Outside [⟨s.vg.gpr .x0, 16⟩] s.vg.mem u.vg.mem
  output s u r := loadBytes r.val = u.vg.mem.read (s.vg.gpr .x0) 16

end rind.aarch64.ghashPmull
