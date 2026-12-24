module
public import Rind.Aarch64.Blockwise
public import Rind.Aarch64.Generated.Sha256Hw
public import Rind.Aarch64.Generated.Sha256Scalar
public import Rind.S2nSha256
public import Rind.Sha2Lemmas
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# SHA-256's block function on AArch64

The two generated wrapper axioms come from `Sha256Sail`, which lifts the
assembly theorems in `Sha256HwAsm` and `Sha256ScalarAsm` to Arm's Sail model.
`Sha256Witness` shows that every call they admit has an entry state and a
result. Both routines compute s2n-bignum's
`sha256_hash_blocks`, which `S2nSha256` proves implements FIPS 180-4.
Each theorem also proves the trace depends only on the argument registers,
stack pointer and table address. The scalar routine saves 144 bytes below
the stack pointer, feeds forward after each block, and reads K256's final
zero. The hardware routine saves 16 bytes, writes back once and reads
only the constants. Rust's mutable borrow keeps the state distinct from
the input and the table. The AAPCS64 stack is aligned and disjoint.

`admin/prove lean` checks each routine against the Linux release object,
including relocations and the words read from K256, then checks the
argument registers and stride against the Rust calls. `admin/apple-bytes`
compares Apple's copy and `admin/prove vg` cosimulates the instructions
and branch conditions except the linker-filled ADRP/ADD and final RET.
-/

namespace rind.aarch64

/-- `sha256_block_data_order_hw_correct`: for `n` blocks, at least one, the
state's eight words, read little-endian, become `sha256_hash_blocks` of the
blocks, each's words read big-endian, from them. -/
@[step]
theorem sha256_block_data_order_hw_spec (c : low.aarch64.cpu.HaveCryptoExt)
    (state : Std.Array U32 8#usize) (blocks : Slice U8)
    (hm : blocks.length % 64 = 0) (hn : blocks.length ≠ 0) (hs : blocks.length < 2 ^ 63) :
    low.aarch64.sha256.compress_hw c state blocks ⦃ r =>
      words r.val = s2n.hashBlocks (fun i => rind.spec.words (((bv blocks.val).drop (64 * i)).take 64))
        (words state.val) (blocks.length / 64) ⦄ :=
  WP.spec_mono (sha256_block_data_order_hw_spec_generated c state blocks hm hs (by omega)) fun _ hr =>
    hr.trans (sha256hw.hashBlocks_congr _ (by intro i hi; simp [hi, bv]))

/-- The byte-length bound comes from the slice. The scalar assembly
compares the input pointer with its one-past-end address. -/
@[step]
theorem sha256_block_data_order_nohw_spec (state : Std.Array U32 8#usize) (blocks : Slice U8)
    (hm : blocks.length % 64 = 0) (hn : blocks.length ≠ 0) (hs : blocks.length < 2 ^ 63) :
    low.aarch64.sha256.compress_nohw state blocks ⦃ r =>
      words r.val = s2n.hashBlocks (fun i => rind.spec.words (((bv blocks.val).drop (64 * i)).take 64))
        (words state.val) (blocks.length / 64) ⦄ :=
  WP.spec_mono (sha256_block_data_order_nohw_spec_generated state blocks hm hs (by omega) (by omega))
    fun _ hr => hr.trans (sha256hw.hashBlocks_congr _ (by intro i hi; simp [hi, bv]))

/-- Either CPU check result selects a verified routine. Empty input
leaves the digest unchanged before the check. -/
theorem sha256_compress_blocks_spec (hc : ∃ c, low.aarch64.cpu.HaveCryptoExt.check = ok c)
    (h : Std.Array U32 8#usize) (s : Slice U8) (hl : s.length % 64 = 0) (hs : s.length < 2 ^ 63) :
    low.aarch64.sha256.sha256_compress_blocks h s ⦃ h' =>
      words h'.val = (blocks 64 (bv s.val)).foldl sha256.compress (words h.val) ⦄ := by
  obtain ⟨c, hc⟩ := hc
  unfold low.aarch64.sha256.sha256_compress_blocks
  step*
  · have hs : s.val = [] := by
      rw [← List.length_eq_zero_iff]; simp_all
    rw [hs, show bv ([] : List U8) = [] from rfl, blocks]
    simp
  · rw [hc]
    cases c
    · step with sha256_block_data_order_nohw_spec as ⟨r, hr⟩
      rw [hr]
      simpa [bv] using s2n.hashBlocks_eq (words h.val) (by simp [words]) (bv s.val)
    · step with sha256_block_data_order_hw_spec as ⟨r, hr⟩
      rw [hr]
      simpa [bv] using s2n.hashBlocks_eq (words h.val) (by simp [words]) (bv s.val)

end rind.aarch64
