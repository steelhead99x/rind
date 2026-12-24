module
public import Rind.Aarch64.Sha256Hw
public import Rind.Aarch64.Sha1Sail
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# SHA-1 and SHA-256's block functions on aarch64

`Rind.Aarch64.Sha1Sail` and `Rind.Aarch64.Sha256Hw` prove both dispatches for
either CPU check result.
`Rind.X86_64.ShaBlocks` states the same names for x86_64.
-/

namespace rind.aarch64

/-- What the SHA-256 theorems assume on aarch64: the CPU feature
check returns and the entry checks pass. None
reads an input. -/
structure Sha256Blocks : Prop where
  entry : ∃ e, low.entry.Entry.new_secret = ok e
  held : low.entry.Entry.assert_held = ok ()
  crypto : ∃ c, low.aarch64.cpu.HaveCryptoExt.check = ok c

/-- SHA-1's dispatch runs the same checks. -/
abbrev Sha1Blocks : Prop := Sha256Blocks

/-- SHA-256's block function as `Sha256State` calls it. -/
theorem sha256_block_spec (hb : Sha256Blocks) (h : Std.Array U32 8#usize) (b : Slice U8)
    (hl : b.length % 64 = 0) (hs : b.length < 2 ^ 63) :
    mid.sha2.Sha256State.compress h b ⦃ h' =>
      words h'.val = (blocks 64 (bv b.val)).foldl sha256.compress (words h.val) ⦄ := by
  unfold mid.sha2.Sha256State.compress
  rw [hb.held]
  simpa using sha256_compress_blocks_spec hb.crypto h b hl hs

/-- SHA-1's block function as `Sha1State` calls it. -/
theorem sha1_block_spec (hb : Sha1Blocks) (h : Std.Array U32 5#usize) (b : Slice U8)
    (hl : b.length % 64 = 0) (hs : b.length < 2 ^ 63) :
    mid.sha1.Sha1State.compress h b ⦃ h' =>
      words h'.val = (blocks 64 (bv b.val)).foldl sha1.compress (words h.val) ⦄ := by
  unfold mid.sha1.Sha1State.compress
  rw [hb.held]
  simpa using sha1.compress_blocks_spec hb.crypto h b hl hs

/-- SHA-1's padded last blocks. -/
theorem sha1_compress_padded_spec (hb : Sha1Blocks) (P : List U8) (state : Std.Array U32 5#usize)
    (message : Slice U8) (length : Std.Array U8 8#usize)
    (hR : Absorbed sha1.compress sha1.H0 P state) (hm : message.length < 2 ^ 63) :
    low.aarch64.sha1.sha1_compress_padded state message length ⦃ h' =>
      Absorbed sha1.compress sha1.H0
        (P ++ message.val ++ [128#u8] ++ List.replicate (padZeros 64 8 message.length) 0#u8 ++
          length.val) h' ⦄ := by
  unfold low.aarch64.sha1.sha1_compress_padded
  step with split_tail_spec (N := 64#usize) (L := 8#usize) message (by decide) (by scalar_tac)
    (by decide) as ⟨bl, re, hs1, hs2, hs3, hs4⟩
  exact compress_tail_spec low.aarch64.sha1.sha1_compress_blocks (Absorbed sha1.compress sha1.H0)
    (P.length + message.length + 9 + 64) (2 ^ 63 - 1)
    (fun p s b hR hl _ hs => by
      apply WP.spec_mono (sha1.compress_blocks_spec hb.crypto s b hl (by omega))
      intro h' hh
      exact absorbed_append hR hl hh)
    P message bl re length state hR (by decide) (by scalar_tac) (by decide) ⟨hs1, hs2, hs3, hs4⟩
    (by have h64 : (64#usize).val = 64 := by simp
        have h8 : (8#usize).val = 8 := by simp
        have := padZeros_lt (64#usize).val (8#usize).val message.length (by omega)
        omega)
    (by decide) (by omega)

/-- SHA-256's padded last blocks. -/
theorem sha256_compress_padded_spec (hb : Sha256Blocks) (P : List U8) (state : Std.Array U32 8#usize)
    (message : Slice U8) (length : Std.Array U8 8#usize)
    (hR : Absorbed sha256.compress sha256.H0 P state) (hm : message.length < 2 ^ 63) :
    low.aarch64.sha256.sha256_compress_padded state message length ⦃ h' =>
      Absorbed sha256.compress sha256.H0
        (P ++ message.val ++ [128#u8] ++ List.replicate (padZeros 64 8 message.length) 0#u8 ++
          length.val) h' ⦄ := by
  unfold low.aarch64.sha256.sha256_compress_padded
  step with split_tail_spec (N := 64#usize) (L := 8#usize) message (by decide) (by scalar_tac)
    (by decide) as ⟨bl, re, hs1, hs2, hs3, hs4⟩
  exact compress_tail_spec low.aarch64.sha256.sha256_compress_blocks (Absorbed sha256.compress sha256.H0)
    (P.length + message.length + 9 + 64) (2 ^ 63 - 1)
    (fun p s b hR hl _ hs => by
      apply WP.spec_mono (sha256_compress_blocks_spec hb.crypto s b hl (by omega))
      intro h' hh
      exact absorbed_append hR hl hh)
    P message bl re length state hR (by decide) (by scalar_tac) (by decide) ⟨hs1, hs2, hs3, hs4⟩
    (by have h64 : (64#usize).val = 64 := by simp
        have h8 : (8#usize).val = 8 := by simp
        have := padZeros_lt (64#usize).val (8#usize).val message.length (by omega)
        omega)
    (by decide) (by omega)

/-- SHA-256's digest of what `state` has absorbed followed by `message`. -/
theorem sha256_finish_spec (hb : Sha256Blocks) (P : List U8) (state : Std.Array U32 8#usize)
    (message : Slice U8) (length : Std.Array U8 8#usize)
    (hR : Absorbed sha256.compress sha256.H0 P state) (hm : message.length < 2 ^ 63) :
    low.aarch64.sha256.sha256_finish state message length ⦃ r =>
      bv r.val = sha256Finished P message.val length.val ⦄ := by
  unfold low.aarch64.sha256.sha256_finish
  step with sha256_compress_padded_spec hb P state message length hR as ⟨h', hh'⟩
  apply WP.spec_mono (sha256_digest_spec h')
  intro r hr
  rw [hr, hh'.1]
  rfl

end rind.aarch64
