module
public import Rind.Armv7.Blockwise
public import Rind.HolSha1
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# SHA-1 compression on armv7

`low::arm::sha_armv4::sha1_compress_blocks` runs aws-lc's `sha1-armv4-large`
assembly: the crypto extension's routine where the CPU has it, else the NEON
routine where it has NEON, else the integer one.
`SHA1_BLOCK_DATA_ORDER_HW_SUBROUTINE_CORRECT`,
`SHA1_BLOCK_DATA_ORDER_NEON_SUBROUTINE_CORRECT`, and
`SHA1_BLOCK_DATA_ORDER_NOHW_SUBROUTINE_CORRECT` in
`proofs/hol-light/armv7/sha1_armv4.ml` prove that each computes
`proofs/hol-light/sha1_spec.ml`'s FIPS 180-4 block function, which
`Rind.HolSha1` transliterates. `admin/prove hol-light armv7` checks the
theorems against the bytes in rind's release build.

The restatements trust that each wrapper passes the state, data, and block
count in the theorem's registers. The mutable state and message slice
borrow live Rust objects, which do not wrap or overlap the code or each
other, and the state, a `[u32; 5]`, is 4-byte aligned. A slice spans at most
`isize::MAX` bytes on armv7, so its block count times 64 fits in 32 bits.
The call sets LR to an A32 or Thumb return address. The crypto extension's,
NEON, and integer routines keep a frame in the 64, 120, and 360 bytes below
the stack pointer, which the AAPCS keeps 4-byte aligned; those bytes lie in
the stack, so they do not wrap or overlap the code, the state, or the
message. The NEON theorem takes the code's base, `sha1_block_data_order_nohw`,
16-byte aligned, which the source's `.align 5` before that routine gives. For
each routine HOL Light also proves that the code, state and message
addresses, block count, incoming stack pointer and caller's return address
determine its trace through return.
-/

namespace rind.armv7

/-- The crypto-extension subroutine adds at least one whole block, reading
message words big-endian and state words little-endian. -/
@[step]
axiom sha1_block_data_order_hw_spec (token : low.arm.cpu.HaveCryptoExt)
    (state : Std.Array U32 5#usize) (blocks : Slice U8)
    (hm : blocks.length % 64 = 0) (hn : blocks.length ≠ 0) (hlen : blocks.length < 2 ^ 32) :
    low.arm.sha_armv4.sha1_compress_hw token state blocks ⦃ r =>
      words r.val = holSha1.hashBlocks
        (fun i => rind.spec.words (((bv blocks.val).drop (64 * i)).take 64))
        (words state.val) (blocks.length / 64) ⦄

/-- The NEON subroutine, as the crypto extension's. -/
@[step]
axiom sha1_block_data_order_neon_spec (token : low.arm.cpu.HaveNeon)
    (state : Std.Array U32 5#usize) (blocks : Slice U8)
    (hm : blocks.length % 64 = 0) (hn : blocks.length ≠ 0) (hlen : blocks.length < 2 ^ 32) :
    low.arm.sha_armv4.sha1_compress_neon token state blocks ⦃ r =>
      words r.val = holSha1.hashBlocks
        (fun i => rind.spec.words (((bv blocks.val).drop (64 * i)).take 64))
        (words state.val) (blocks.length / 64) ⦄

/-- The integer subroutine, as the crypto extension's. -/
@[step]
axiom sha1_block_data_order_nohw_spec
    (state : Std.Array U32 5#usize) (blocks : Slice U8)
    (hm : blocks.length % 64 = 0) (hn : blocks.length ≠ 0) (hlen : blocks.length < 2 ^ 32) :
    low.arm.sha_armv4.sha1_compress_nohw state blocks ⦃ r =>
      words r.val = holSha1.hashBlocks
        (fun i => rind.spec.words (((bv blocks.val).drop (64 * i)).take 64))
        (words state.val) (blocks.length / 64) ⦄

/-- The SHA-1 dispatch compresses the blocks on every CPU, whichever routine
its checks pick. -/
theorem sha1_compress_blocks_spec
    (hc : ∃ o, low.arm.cpu.HaveCryptoExt.check = ok o)
    (hv : ∃ o, low.arm.cpu.HaveNeon.check = ok o)
    (state : Std.Array U32 5#usize) (blocks : Slice U8)
    (hm : blocks.length % 64 = 0) (hlen : blocks.length < 2 ^ 32) :
    low.arm.sha_armv4.sha1_compress_blocks state blocks ⦃ r =>
      words r.val = (rind.spec.blocks 64 (bv blocks.val)).foldl sha1.compress (words state.val) ⦄ := by
  obtain ⟨c, hc⟩ := hc
  obtain ⟨v, hv⟩ := hv
  have done : ∀ r : Std.Array U32 5#usize,
      words r.val = holSha1.hashBlocks
        (fun i => rind.spec.words (((bv blocks.val).drop (64 * i)).take 64))
        (words state.val) (blocks.length / 64) →
      words r.val = (rind.spec.blocks 64 (bv blocks.val)).foldl sha1.compress (words state.val) := by
    intro r hr
    rw [hr]
    simpa [bv] using holSha1.hashBlocks_eq (words state.val) (by simp [words]) (bv blocks.val)
  unfold low.arm.sha_armv4.sha1_compress_blocks
  step*
  · have he : blocks.val = [] := by
      rw [← List.length_eq_zero_iff]
      simp_all
    rw [he, show bv ([] : List U8) = [] from rfl, blocks_nil]
    simp
  · rw [hc]
    cases c with
    | some token =>
      step with sha1_block_data_order_hw_spec as ⟨r, hr⟩
      exact done r hr
    | none =>
      rw [hv]
      cases v with
      | some token =>
        step with sha1_block_data_order_neon_spec as ⟨r, hr⟩
        exact done r hr
      | none =>
        step with sha1_block_data_order_nohw_spec as ⟨r, hr⟩
        exact done r hr

end rind.armv7
