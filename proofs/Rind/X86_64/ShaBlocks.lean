module
public import Rind.X86_64.Blockwise
public import Rind.X86_64.Sha256Shaext
import Rind.X86_64.Generated.S2nBignum
import Rind.X86_64.Generated.Sha256Avx
import Rind.X86_64.Generated.Sha256Ssse3
import Rind.X86_64.Generated.Sha256Nohw
import Rind.X86_64.HolBindings
import Rind.X86_64.Sha1Bridge
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# SHA-1 and SHA-256's block functions on x86_64

SHA-256's routines on the SHA extensions are proven: `Rind.X86_64.Sha256Shaext`
derives their contracts from generated axioms and proves the finish's padding. So is
OpenSSL's AVX2 routine, `sha256_block_data_order_avx2`, which rind runs on CPUs
with AVX2, BMI1, and BMI2 but not the SHA extensions: its HOL Light proof
`SHA256_AVX2_SUBROUTINE_CORRECT_WORDS`, in
`proofs/hol-light/x86_64/sha256_block_data_order_avx2.ml` at rind's commit, that
rind's naked function, as rind's Linux build emits it, computes s2n-bignum's
`sha256_hash_blocks`, from awslabs/s2n-bignum#415 as rind's fork carries it, is
the source of the generated axiom for `sha256_compress_blocks_avx2`
around it, which this model translates for `x86_64-unknown-linux-gnu`. `admin/apple-bytes`
checks that Apple's copy holds the same code and reads the same constants.
The generated contracts for aws-lc's AVX, SSSE3 and integer routines
come from `Sha2Proof`. Aeneas translates their length checks and empty
returns. All SHA-256 paths therefore need only entry and dispatch to
succeed.

SHA-1's integer routine is proven through `Rind.X86_64.Sha1Bridge`, whose call
describes a slice no longer than Rust allows, so the SHA-1 theorems bound the
input's length. `Sha1Blocks` still assumes its other tiers.
-/

namespace rind.x86_64

/-- What the SHA-1 theorems assume of the code below rind's padding on
x86_64: each routine without a proof computes FIPS 180-4's block function, or
pads and compresses as FIPS 180-4 does on the SHA extensions, the CPU dispatch
picks a routine, and the entry checks pass. None reads an input. -/
structure Sha1Blocks : Prop where
  entry : ∃ e, low.entry.Entry.new_secret = ok e
  held : low.entry.Entry.assert_held = ok ()
  path : ∃ p, low.x86_64.sha1_mux.path = ok p
  shaext : ∀ t, Compresses sha1.compress fun h b => low.x86_64.sha1.sha1_compress_blocks_shaext h b t
  avx2 : ∀ t, Compresses sha1.compress fun h b => low.x86_64.sha1.sha1_compress_blocks_avx2 h b t
  avx : ∀ t, Compresses sha1.compress fun h b => low.x86_64.sha1.sha1_compress_blocks_avx h b t
  ssse3 : ∀ t, Compresses sha1.compress fun h b => low.x86_64.sha1.sha1_compress_blocks_ssse3 h b t
  /-- The padded compression on the SHA extensions: `m` padded and closed by
  `length`. -/
  padded : ∀ t h (m : Slice U8) (length : Std.Array U8 8#usize),
    low.x86_64.sha1.sha1_compress_padded_shaext h m length t ⦃ h' =>
      words h'.val = (blocks 64 (bv (m.val ++ [128#u8] ++
        List.replicate (padZeros 64 8 m.length) 0#u8 ++ length.val))).foldl sha1.compress
          (words h.val) ⦄

/-- `SHA256_AVX2_SUBROUTINE_CORRECT_WORDS`: for `n` blocks, at least one, whose `i`th
block's `j`th word, read big-endian, is the `j`th word of `m i`, the state's
eight words, read little-endian, become `sha256_hash_blocks m state n`; for none,
the function returns before the routine. The theorem's hypotheses hold for every
call the function allows: `state` and `blocks` are distinct allocations, neither
overlapping the code, the table, or the 1656 bytes from the 1648 below the stack
pointer, where the routine keeps its frame, through the return address; `blocks`
and the 64 bytes after it end below 2^64, as x86_64's user addresses do; the
stack pointer is at least 1648, as page zero is never mapped; the linker places
the table, which `K256`'s type aligns to 64 bytes, within the reach of the
instructions that address it. The generator reads the pointers
and block count from the call. -/
theorem sha256_compress_blocks_avx2_spec (t : low.x86_64.cpu.HaveAvx2)
    (state : Std.Array U32 8#usize) (blocks : Slice U8) (hm : blocks.length % 64 = 0) :
    low.x86_64.sha256.sha256_compress_blocks_avx2 state blocks t ⦃ r =>
      words r.val = s2n.hashBlocks (fun i => rind.spec.words (((bv blocks.val).drop (64 * i)).take 64))
        (words state.val) (blocks.length / 64) ⦄ := by
  apply WP.spec_mono (sha256_block_data_order_avx2_generated state blocks t hm)
  intro r h
  split at h
  · rename_i he
    rw [h, he]
    rfl
  · rw [shaStateWords _ (s2n.length_hashBlocks _ _ (by simp) _)] at h
    exact h

/-- The AVX2 block function compresses every whole block. -/
theorem sha256_compress_blocks_avx2_compresses (t : low.x86_64.cpu.HaveAvx2) :
    Compresses sha256.compress fun h b => low.x86_64.sha256.sha256_compress_blocks_avx2 h b t := by
  intro h b hl
  apply WP.spec_mono (sha256_compress_blocks_avx2_spec t h b hl)
  intro r hr
  rw [hr]
  simpa [bv] using s2n.hashBlocks_eq (words h.val) (by simp [words]) (bv b.val)

private theorem sha256_fold (H : List (BitVec 32)) (b : Slice U8) :
    ((List.range (b.length / 64)).map fun i => if i < b.length / 64 then
      rind.spec.words (bv ((b.val.drop (64*i)).take 64)) else []).foldl (sha2asm.compress .scalar256) H =
    (blocks 64 (bv b.val)).foldl sha256.compress H := by
  rw [s2n.blocks_eq, bv_length, show b.val.length = b.length by rfl]
  have eq : ((List.range (b.length / 64)).map fun i => if i < b.length / 64 then
      rind.spec.words (bv ((b.val.drop (64*i)).take 64)) else []) =
      ((List.range (b.length / 64)).map fun i =>
        rind.spec.words (((bv b.val).drop (64*i)).take 64)) := by
    apply List.map_congr_left
    intro i hi
    rw [ite_eq_left (List.mem_range.mp hi)]
    simp [bv]
  erw [eq, List.foldl_map, List.foldl_map]
  rfl

theorem sha256_avx_compresses (t : low.x86_64.cpu.HaveAvx) :
    Compresses sha256.compress fun h b => low.x86_64.sha256.sha256_compress_blocks_avx h b t := by
  intro h input hl
  unfold low.x86_64.sha256.sha256_compress_blocks_avx
  step*
  · simp_all [bv, blocks_nil]
  · have hn : input.length ≠ 0 := by rwa [ne_eq, ← b1_post]
    have pos : input.length / 64 ≠ 0 := by omega
    apply WP.spec_mono (sha256_block_data_order_avx_spec_generated h input t hl pos)
    intro r hr
    exact hr.trans (sha256_fold (words h.val) input)

theorem sha256_ssse3_compresses (t : low.x86_64.cpu.HaveSsse3) :
    Compresses sha256.compress fun h input => low.x86_64.sha256.sha256_compress_blocks_ssse3 h input t := by
  intro h input hl
  unfold low.x86_64.sha256.sha256_compress_blocks_ssse3
  step*
  · simp_all [bv, blocks_nil]
  · have hn : input.length ≠ 0 := by rwa [ne_eq, ← b1_post]
    have pos : input.length / 64 ≠ 0 := by omega
    apply WP.spec_mono (sha256_block_data_order_ssse3_spec_generated h input t hl pos)
    intro r hr
    exact hr.trans (sha256_fold (words h.val) input)

theorem sha256_nohw_compresses :
    Compresses sha256.compress low.x86_64.sha256.sha256_compress_blocks_nohw := by
  intro h input hl
  unfold low.x86_64.sha256.sha256_compress_blocks_nohw
  step*
  · simp_all [bv, blocks_nil]
  · have hn : input.length ≠ 0 := by rwa [ne_eq, ← b1_post]
    have pos : input.length / 64 ≠ 0 := by omega
    apply WP.spec_mono (sha256_block_data_order_nohw_spec_generated h input hl pos)
    intro r hr
    exact hr.trans (sha256_fold (words h.val) input)

/-- The entry checks pass and CPU dispatch selects a path. -/
structure Sha256Blocks : Prop where
  entry : ∃ e, low.entry.Entry.new_secret = ok e
  held : low.entry.Entry.assert_held = ok ()
  path : ∃ p, low.x86_64.sha256_mux.path = ok p

theorem sha256_compress_blocks_spec (hb : Sha256Blocks) :
    Compresses sha256.compress low.x86_64.sha256_mux.sha256_compress_blocks := by
  intro h b hl
  obtain ⟨p, hp⟩ := hb.path
  unfold low.x86_64.sha256_mux.sha256_compress_blocks
  rw [hp]
  cases p with
  | Shaext t => exact (by simpa using sha256_compress_blocks_shaext_compresses t h b hl)
  | Avx t => exact (by simpa using sha256_avx_compresses t h b hl)
  | Avx2 t => exact (by simpa using sha256_compress_blocks_avx2_compresses t h b hl)
  | Ssse3 t => exact (by simpa using sha256_ssse3_compresses t h b hl)
  | Nohw => exact (by simpa using sha256_nohw_compresses h b hl)

/-- SHA-256's block function as `Sha256State` calls it. -/
theorem sha256_block_spec (hb : Sha256Blocks) : Compresses sha256.compress mid.sha2.Sha256State.compress := by
  intro h b hl
  unfold mid.sha2.Sha256State.compress
  rw [hb.held]
  simpa using sha256_compress_blocks_spec hb h b hl

theorem sha1_nohw_compresses (h : Std.Array U32 5#usize) (input : Slice U8) (hl : input.length % 64 = 0)
    (hs : input.length < 2 ^ 63) :
    low.x86_64.sha1.sha1_compress_blocks_nohw h input ⦃ h' =>
      words h'.val = (blocks 64 (bv input.val)).foldl sha1.compress (words h.val) ⦄ := by
  unfold low.x86_64.sha1.sha1_compress_blocks_nohw
  step*
  · simp_all [bv, blocks_nil]
  · have hn : input.length ≠ 0 := by rwa [ne_eq, ← b1_post]
    exact sha1.compress_nohw_spec h input hl (by omega) hs

/-- Every tier the dispatch picks compresses the whole blocks. -/
theorem sha1_compress_blocks_spec (hb : Sha1Blocks) (h : Std.Array U32 5#usize) (b : Slice U8)
    (hl : b.length % 64 = 0) (hs : b.length < 2 ^ 63) :
    low.x86_64.sha1_mux.sha1_compress_blocks h b ⦃ h' =>
      words h'.val = (blocks 64 (bv b.val)).foldl sha1.compress (words h.val) ⦄ := by
  obtain ⟨p, hp⟩ := hb.path
  unfold low.x86_64.sha1_mux.sha1_compress_blocks
  rw [hp]
  cases p with
  | Shaext t => exact (by simpa using hb.shaext t h b hl)
  | Avx2 t => exact (by simpa using hb.avx2 t h b hl)
  | Avx t => exact (by simpa using hb.avx t h b hl)
  | Ssse3 t => exact (by simpa using hb.ssse3 t h b hl)
  | Nohw => exact (by simpa using sha1_nohw_compresses h b hl hs)

/-- SHA-1's block function as `Sha1State` calls it. -/
theorem sha1_block_spec (hb : Sha1Blocks) (h : Std.Array U32 5#usize) (b : Slice U8)
    (hl : b.length % 64 = 0) (hs : b.length < 2 ^ 63) :
    mid.sha1.Sha1State.compress h b ⦃ h' =>
      words h'.val = (blocks 64 (bv b.val)).foldl sha1.compress (words h.val) ⦄ := by
  unfold mid.sha1.Sha1State.compress
  rw [hb.held]
  simpa using sha1_compress_blocks_spec hb h b hl hs

/-- SHA-1's padded last blocks. -/
theorem sha1_compress_padded_spec (hb : Sha1Blocks) (P : List U8) (state : Std.Array U32 5#usize)
    (message : Slice U8) (length : Std.Array U8 8#usize)
    (hR : Absorbed sha1.compress sha1.H0 P state) (hm : message.length < 2 ^ 63) :
    low.x86_64.sha1_mux.sha1_compress_padded state message length ⦃ h' =>
      Absorbed sha1.compress sha1.H0
        (P ++ message.val ++ [128#u8] ++ List.replicate (padZeros 64 8 message.length) 0#u8 ++
          length.val) h' ⦄ := by
  have fallback :
      (do
        let (blocks, rest) ← low.generic.blockwise.split_tail 64#usize 8#usize message
        let b ← core.slice.Slice.is_empty blocks
        let state1 ← if b then ok state else low.x86_64.sha1_mux.sha1_compress_blocks state blocks
        let a := Std.Array.repeat 64#usize 0#u8
        let last := Std.Array.repeat 2#usize a
        let (s, _) ← low.generic.blockwise.pad rest length last
        low.x86_64.sha1_mux.sha1_compress_blocks state1 s) ⦃ h' =>
        Absorbed sha1.compress sha1.H0
          (P ++ message.val ++ [128#u8] ++ List.replicate (padZeros 64 8 message.length) 0#u8 ++
            length.val) h' ⦄ := by
    step with split_tail_spec (N := 64#usize) (L := 8#usize) message (by decide) (by scalar_tac)
      (by decide) as ⟨bl, re, hs1, hs2, hs3, hs4⟩
    exact compress_tail_spec low.x86_64.sha1_mux.sha1_compress_blocks
      (Absorbed sha1.compress sha1.H0) (P.length + message.length + 9 + 64) (2 ^ 63 - 1)
      (fun p s b hR hl _ hs => by
        apply WP.spec_mono (sha1_compress_blocks_spec hb s b hl (by omega))
        intro h' hh
        exact absorbed_append hR hl hh)
      P message bl re length state hR (by decide) (by scalar_tac) (by decide) ⟨hs1, hs2, hs3, hs4⟩
      (by have h64 : (64#usize).val = 64 := by simp
          have h8 : (8#usize).val = 8 := by simp
          have := padZeros_lt (64#usize).val (8#usize).val message.length (by omega)
          omega)
      (by decide) (by omega)
  obtain ⟨p, hp⟩ := hb.path
  unfold low.x86_64.sha1_mux.sha1_compress_padded
  rw [hp]
  cases p with
  | Shaext t =>
    simp only [bind_ok]
    apply WP.spec_mono (hb.padded t state message length)
    intro h' hh
    have hm := pad_mod (N := 64) (L := 8) message.length (by decide)
    have := absorbed_append hR (b := message.val ++ [128#u8] ++
      List.replicate (padZeros 64 8 message.length) 0#u8 ++ length.val)
      (by simp [Slice.length] at hm ⊢; omega) hh
    simpa only [List.append_assoc] using this
  | Avx2 _ => simp only [bind_ok]; exact fallback
  | Avx _ => simp only [bind_ok]; exact fallback
  | Ssse3 _ => simp only [bind_ok]; exact fallback
  | Nohw => simp only [bind_ok]; exact fallback

/-- SHA-256's padded last blocks, on the routines that do not finish a hash
themselves. -/
theorem sha256_compress_padded_spec (hb : Sha256Blocks) (P : List U8) (state : Std.Array U32 8#usize)
    (message : Slice U8) (length : Std.Array U8 8#usize)
    (hR : Absorbed sha256.compress sha256.H0 P state) :
    low.x86_64.sha256_mux.sha256_compress_padded state message length ⦃ h' =>
      Absorbed sha256.compress sha256.H0
        (P ++ message.val ++ [128#u8] ++ List.replicate (padZeros 64 8 message.length) 0#u8 ++
          length.val) h' ⦄ := by
  have tail : ∀ blocks rest : Slice U8, blocks.length % (64#usize).val = 0 ∧
      blocks.val ++ rest.val = message.val ∧ rest.length + 1 + (8#usize).val ≤ 2 * (64#usize).val ∧
      padZeros (64#usize).val (8#usize).val rest.length =
        padZeros (64#usize).val (8#usize).val message.length →
      (do
        let b ← core.slice.Slice.is_empty blocks
        let state1 ← if b then ok state else low.x86_64.sha256_mux.sha256_compress_blocks state blocks
        let a := Std.Array.repeat 64#usize 0#u8
        let last := Std.Array.repeat 2#usize a
        let (s, _) ← low.generic.blockwise.pad rest length last
        low.x86_64.sha256_mux.sha256_compress_blocks state1 s) ⦃ h' =>
        Absorbed sha256.compress sha256.H0
          (P ++ message.val ++ [128#u8] ++ List.replicate (padZeros 64 8 message.length) 0#u8 ++
            length.val) h' ⦄ :=
    fun blocks rest hs => compress_tail_spec low.x86_64.sha256_mux.sha256_compress_blocks
      (Absorbed sha256.compress sha256.H0) (P.length + message.length + 9 + 64) Usize.max
      (fun p s b hR hl _ _ => by
        apply WP.spec_mono (sha256_compress_blocks_spec hb s b hl)
        intro h' hh
        exact absorbed_append hR hl hh)
      P message blocks rest length state hR (by decide) (by scalar_tac) (by decide) hs
      (by have h64 : (64#usize).val = 64 := by simp
          have h8 : (8#usize).val = 8 := by simp
          have := padZeros_lt (64#usize).val (8#usize).val message.length (by omega)
          omega)
      (by scalar_tac) message.property
  unfold low.x86_64.sha256_mux.sha256_compress_padded
  step with split_tail_spec (N := 64#usize) (L := 8#usize) message (by decide) (by scalar_tac)
    (by decide) as ⟨bl, re, hs1, hs2, hs3, hs4⟩
  exact tail bl re ⟨hs1, hs2, hs3, hs4⟩

/-- The routines that do not finish a hash: the padded last blocks, then the
digest's encoding. -/
theorem sha256_finish_padded_spec (hb : Sha256Blocks) (P : List U8) (state : Std.Array U32 8#usize)
    (message : Slice U8) (length : Std.Array U8 8#usize)
    (hR : Absorbed sha256.compress sha256.H0 P state) :
    (do
      let state1 ← low.x86_64.sha256_mux.sha256_compress_padded state message length
      low.generic.blockwise.sha256_digest state1) ⦃ r =>
        bv r.val = sha256Finished P message.val length.val ⦄ := by
  step with sha256_compress_padded_spec hb P state message length hR as ⟨h', hh'⟩
  apply WP.spec_mono (sha256_digest_spec h')
  intro r hr
  rw [hr, hh'.1]
  rfl

/-- SHA-256's digest of what `state` has absorbed followed by `message`. -/
theorem sha256_finish_spec (hb : Sha256Blocks) (P : List U8) (state : Std.Array U32 8#usize)
    (message : Slice U8) (length : Std.Array U8 8#usize)
    (hR : Absorbed sha256.compress sha256.H0 P state) :
    low.x86_64.sha256_mux.sha256_finish state message length ⦃ r =>
      bv r.val = sha256Finished P message.val length.val ⦄ := by
  obtain ⟨p, hp⟩ := hb.path
  unfold low.x86_64.sha256_mux.sha256_finish
  rw [hp]
  cases p with
  | Shaext t =>
    simp only [bind_ok]
    apply WP.spec_mono (sha256_finish_shaext_spec t state message length)
    intro r hr
    have := sha256Finished_split (b := []) (rest := message.val) (length := length.val) hR
      (by simp)
    rw [hr]
    simpa [Slice.length] using this
  | Avx t => simp only [bind_ok]; exact sha256_finish_padded_spec hb P state message length hR
  | Avx2 t => simp only [bind_ok]; exact sha256_finish_padded_spec hb P state message length hR
  | Ssse3 t => simp only [bind_ok]; exact sha256_finish_padded_spec hb P state message length hR
  | Nohw => simp only [bind_ok]; exact sha256_finish_padded_spec hb P state message length hR

end rind.x86_64
