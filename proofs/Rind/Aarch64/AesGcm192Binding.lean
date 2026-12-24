module
public import Rind.Abi
public import Rind.Aarch64.VpaesBinding
public import Rind.Aarch64.AesGcm192Layout
public import Rind.Aarch64.SailCallLayout
@[expose] public section

/-!
# The AAPCS64 binding for rind's copies of aws-lc's AES-192-GCM kernels

The two adapters pass each kernel one address for its input and output.

```rust
        unsafe fn $name(
            blocks: &mut [[u8; 16]],
            tag: &mut [u8; 16],
            ivec: &mut [u8; 16],
            keys: &[RoundKey; 13],
            htable: &[[u64; 2]; 12],
        ) {
            let (inout, len) = (blocks.as_mut_ptr(), blocks.len());
            // SAFETY: `inout` is `len` blocks to read and write in place, and
            // the others are separate borrows.
            unsafe {
                asm_call!(unsafe extern "C" $asm(inout, len * 128, inout, tag, ivec, keys, htable));
            }
        }

```
-/

namespace rind.aarch64.gcm8x192
open Aeneas Aeneas.Std VG rind.simd rind.aarch64.asm rind.aarch64.aes
open low.aarch64.aes_gcm

/-- The wrapper passes the same address for input and output. The other
arguments are the original bytes and lanes of the supplied Rust objects. -/
structure Arguments (blocks : Slice (Std.Array U8 16#usize)) (tag ivec : Std.Array U8 16#usize)
    (keys : Std.Array (Std.Array U8 16#usize) 13#usize)
    (htable : Std.Array (Std.Array U64 2#usize) 12#usize) (s : S) : Prop where
  input : ∀ i < blocks.length, block s.vg.mem (s.vg.gpr .x0) i = loadBytes blocks.val[i]!.val
  xi : s.vg.mem.read (s.vg.gpr .x3) 16 = loadBytes tag.val
  ctr : s.vg.mem.read (s.vg.gpr .x4) 16 = loadBytes ivec.val
  keys : ∀ i < 13, block s.vg.mem (s.vg.gpr .x5) i = loadBytes keys.val[i]!.val
  table : ∀ i < 12, block s.vg.mem (s.vg.gpr .x6) i = ghashNeon.pair htable.val[i]!
  bits : s.vg.gpr .x1 = BitVec.ofNat 64 (128 * blocks.length)
  fit : (s.vg.gpr .x0).toNat + 16 * blocks.length < 2 ^ 64
  inPlace : s.vg.gpr .x2 = s.vg.gpr .x0
  sp : s.vg.sp.toNat % 16 = 0
  rd : s.vg.rd = [keysR s, tableR s]
  wr : s.vg.wr = [bufR s blocks.length, xiR s, ivecR s, frameR s]
  frame : ∀ r ∈ [bufR s blocks.length, xiR s, ivecR s, keysR s, tableR s], r.Disjoint (frameR s)
  buf : ∀ r ∈ [xiR s, ivecR s, keysR s, tableR s], (bufR s blocks.length).Disjoint r
  ivec : ∀ r ∈ [xiR s, tableR s], (ivecR s).Disjoint r

/-- Rust observes the blocks, tag and counter at their entry addresses. -/
def invocation (enc : Bool) (blocks : Slice (Std.Array U8 16#usize)) (tag ivec : Std.Array U8 16#usize)
    (keys : Std.Array (Std.Array U8 16#usize) 13#usize)
    (htable : Std.Array (Std.Array U64 2#usize) 12#usize) : ArmPilot.Routine.SailCall KernelOut where
  rust := (if enc then aes192_gcm_enc else aes192_gcm_dec) blocks tag ivec keys htable
  code := kernelProg enc
  entry := Arguments blocks tag ivec keys htable
  frame := fun s u => VG.AArch64.abiPreserved s.vg u.vg ∧ u.x29 = s.x29 ∧
    ∀ a, ¬ (bufR s blocks.length).Contains a 1 → ¬ (xiR s).Contains a 1 → ¬ (ivecR s).Contains a 1 →
      ¬ (frameR s).Contains a 1 → u.vg.mem a = s.vg.mem a
  output := fun s u r => r.1.length = blocks.length ∧
    (∀ i < blocks.length, loadBytes r.1.val[i]!.val = block u.vg.mem (s.vg.gpr .x0) i) ∧
    loadBytes r.2.1.val = u.vg.mem.read (s.vg.gpr .x3) 16 ∧
    loadBytes r.2.2.val = u.vg.mem.read (s.vg.gpr .x4) 16

end rind.aarch64.gcm8x192
