module
public import Rind.Armv7.Blockwise
public import Rind.S2nSha256
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# SHA-256 compression on armv7

`low::arm::sha_armv4::sha256_compress_blocks` runs aws-lc's `sha256-armv4`
assembly: the crypto extension's routine where the CPU has it, else the NEON
routine where it has NEON, else the integer one.
`SHA256_BLOCK_DATA_ORDER_HW_SUBROUTINE_CORRECT`,
`SHA256_BLOCK_DATA_ORDER_NEON_SUBROUTINE_CORRECT`, and
`SHA256_BLOCK_DATA_ORDER_NOHW_SUBROUTINE_CORRECT` in
`proofs/hol-light/armv7/sha256_armv4.ml` prove that each computes
s2n-bignum's FIPS 180-4 block function. `admin/prove hol-light armv7` checks
the theorems against the bytes in rind's release build.

The restatements trust that each wrapper passes the state, data, and block
count in the theorem's registers. The mutable state and message slice
borrow live Rust objects, which do not wrap or overlap the code or each
other, and the state, a `[u32; 8]`, is 4-byte aligned. A slice spans at most
`isize::MAX` bytes on armv7, so its block count times 64 fits in 32 bits.
The call sets LR to an A32 or Thumb return address. The NEON and integer
routines keep a frame in the 136 and 112 bytes below the stack pointer,
which the AAPCS keeps 4-byte aligned; those bytes lie in the stack, so they
do not wrap or overlap the code, the state, or the message. The NEON
routine's aligned loads of K256 need the code 16-byte aligned, which the
source's `.align 5` before K256 gives. For each routine HOL Light also
proves that the code, state and message addresses, block count, incoming
stack pointer and caller's return address determine its trace through return.
-/

namespace rind.armv7

/-- The crypto-extension subroutine adds at least one whole block, reading
message words big-endian and state words little-endian. -/
@[step]
axiom sha256_block_data_order_hw_spec (token : low.arm.cpu.HaveCryptoExt)
    (state : Std.Array U32 8#usize) (blocks : Slice U8)
    (hm : blocks.length % 64 = 0) (hn : blocks.length ≠ 0) (hlen : blocks.length < 2 ^ 32) :
    low.arm.sha_armv4.sha256_compress_hw token state blocks ⦃ r =>
      words r.val = s2n.hashBlocks
        (fun i => rind.spec.words (((bv blocks.val).drop (64 * i)).take 64))
        (words state.val) (blocks.length / 64) ⦄

/-- The NEON subroutine, as the crypto extension's. -/
@[step]
axiom sha256_block_data_order_neon_spec (token : low.arm.cpu.HaveNeon)
    (state : Std.Array U32 8#usize) (blocks : Slice U8)
    (hm : blocks.length % 64 = 0) (hn : blocks.length ≠ 0) (hlen : blocks.length < 2 ^ 32) :
    low.arm.sha_armv4.sha256_compress_neon token state blocks ⦃ r =>
      words r.val = s2n.hashBlocks
        (fun i => rind.spec.words (((bv blocks.val).drop (64 * i)).take 64))
        (words state.val) (blocks.length / 64) ⦄

/-- The integer subroutine, as the crypto extension's. -/
@[step]
axiom sha256_block_data_order_nohw_spec
    (state : Std.Array U32 8#usize) (blocks : Slice U8)
    (hm : blocks.length % 64 = 0) (hn : blocks.length ≠ 0) (hlen : blocks.length < 2 ^ 32) :
    low.arm.sha_armv4.sha256_compress_nohw state blocks ⦃ r =>
      words r.val = s2n.hashBlocks
        (fun i => rind.spec.words (((bv blocks.val).drop (64 * i)).take 64))
        (words state.val) (blocks.length / 64) ⦄

/-- The SHA-256 dispatch compresses the blocks on every CPU, whichever
routine its checks pick. -/
theorem sha256_compress_blocks_spec
    (hc : ∃ o, low.arm.cpu.HaveCryptoExt.check = ok o)
    (hv : ∃ o, low.arm.cpu.HaveNeon.check = ok o)
    (state : Std.Array U32 8#usize) (blocks : Slice U8)
    (hm : blocks.length % 64 = 0) (hlen : blocks.length < 2 ^ 32) :
    low.arm.sha_armv4.sha256_compress_blocks state blocks ⦃ r =>
      words r.val = (rind.spec.blocks 64 (bv blocks.val)).foldl sha256.compress (words state.val) ⦄ := by
  obtain ⟨c, hc⟩ := hc
  obtain ⟨v, hv⟩ := hv
  have done : ∀ r : Std.Array U32 8#usize,
      words r.val = s2n.hashBlocks
        (fun i => rind.spec.words (((bv blocks.val).drop (64 * i)).take 64))
        (words state.val) (blocks.length / 64) →
      words r.val = (rind.spec.blocks 64 (bv blocks.val)).foldl sha256.compress (words state.val) := by
    intro r hr
    rw [hr]
    simpa [bv] using s2n.hashBlocks_eq (words state.val) (by simp [words]) (bv blocks.val)
  unfold low.arm.sha_armv4.sha256_compress_blocks
  step*
  · have he : blocks.val = [] := by
      rw [← List.length_eq_zero_iff]
      simp_all
    rw [he, show bv ([] : List U8) = [] from rfl, blocks_nil]
    simp
  · rw [hc]
    cases c with
    | some token =>
      step with sha256_block_data_order_hw_spec as ⟨r, hr⟩
      exact done r hr
    | none =>
      rw [hv]
      cases v with
      | some token =>
        step with sha256_block_data_order_neon_spec as ⟨r, hr⟩
        exact done r hr
      | none =>
        step with sha256_block_data_order_nohw_spec as ⟨r, hr⟩
        exact done r hr

end rind.armv7
