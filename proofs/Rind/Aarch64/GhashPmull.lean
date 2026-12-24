module
public import Rind.Aarch64.Aes.Funs
public import Rind.Aarch64.Abi
public import Rind.Aarch64.GhashPmullSail
public import Rind.Aarch64.VpaesFfi
public import Rind.GhashSpec
public import Rind.GcmSpec
public import Rind.Aarch64.AesGcmBytes
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd Polynomial

/-!
# rind's PMULL GHASH

`PmullTable::new` and `PmullTable::ghash` call the assembly
`Rind.Aarch64.GhashPmullAsm` proves: the table is s2n-bignum's `htable8` of
the twisted key, which its AES-GCM kernels also take, and GHASH is SP
800-38D's. Short AES-GCM multiplies by the same table.
-/

local notation "P" => Polynomial (ZMod 2)

set_option maxRecDepth 20000

namespace rind.aarch64.pmull
open rind.aarch64.aes

/-! ## The table `PmullTable::new` builds -/

open VG rind.s2n rind.aarch64.asm rind.aarch64.ghashPmull
open rind.aarch64.vpaes (Block frame_abi)
open rind.aarch64.ghashNeon (pair readBE read_write_self)

/-- A table for the GHASH key `H`: the twelve entries of s2n-bignum's
`htable8`, H to H^8 and their middle terms. -/
def TableFor (H : P) (t : low.aarch64.ghash.PmullTable) : Prop :=
  ∃ h, toPoly h = H ∧ t.htable.val.map pair = htable8 (ghashTwist h)

theorem pair_wordsOf (x : BitVec 128) : pair (wordsOf x) = x := by
  change hi x ++ lo x = x
  simp only [hi, lo]
  bv_decide

theorem wordsOf_pair (w : Std.Array U64 2#usize) : wordsOf (pair w) = w := by
  have hl : w.val.length = 2 := w.property
  obtain ⟨a, b, h⟩ := List.length_eq_two.mp hl
  apply Std.Array.ext
  change [(⟨lo (pair w)⟩ : U64), ⟨hi (pair w)⟩] = w.val
  simp only [pair, h, List.getElem!_cons_succ, List.getElem!_cons_zero, lo_append, hi_append]

/-- A table written out in Lean, for hypothesis witnesses. -/
theorem table_exists (h : BitVec 128) (tok : low.aarch64.cpu.HaveCryptoExt) : ∃ t, TableFor (toPoly h) t :=
  ⟨⟨Std.Array.make 12#usize ((htable8 (ghashTwist h)).map wordsOf) (by simp [htable8, htable4]), none, ⟨none, tok⟩⟩,
    h, rfl, by rw [Std.Array.make_val, List.map_map]; exact List.map_id'' pair_wordsOf _⟩

theorem init_spec (h : Block) :
    low.aarch64.ghash_pmull.init_asm (Std.Array.repeat 12#usize (Std.Array.repeat 2#usize 0#u64)) h
      ⦃ t => t.val.map pair = htable8 (ghashTwist (blockBE h.val)) ⦄ := by
  refine aapcs64_call.ghashpmull (.init h) _ ?_
  rintro s ⟨pre, key⟩
  obtain ⟨t, u, run, post⟩ := init_sail.1 () s pre
  refine ⟨t, u, run, ⟨frame_abi post.2 (by decide) (by decide), post.2.x29, fun x hx => ?_⟩, fun r hr => ?_⟩
  · rw [post.1]
    exact stores_other _ _ _ _ (rind.asm.outside (hx ⟨s.vg.gpr .x0, 192⟩ (by simp)))
  · apply List.ext_getElem (by simp [htable8, htable4])
    intro i hi hi'
    have hi : i < 12 := hi'
    have := hr i hi
    rw [post.powers i hi, readBE, key, getElem!_pos r.val i (by simpa using hi)] at this
    rw [List.getElem_map]
    exact this

theorem pmull_new_spec (h : Std.U128) (tok : low.aarch64.cpu.HaveCryptoExt)
    (o : Option low.aarch64.cpu.HaveSha3) (ho : low.aarch64.cpu.HaveSha3.check = ok o) :
    ∃ t, low.aarch64.ghash.PmullTable.new h tok = ok t ∧ TableFor (toPoly h.bv) t ∧ t.eight_way = o ∧
      t.vg = ⟨none, tok⟩ := by
  obtain ⟨t, ht, hv⟩ := vpaes.ok_of_spec (init_spec (core.num.U128.to_be_bytes h))
  rw [blockBE_to_be] at hv
  exact ⟨⟨t, o, ⟨none, tok⟩⟩, by simp [low.aarch64.ghash.PmullTable.new, lift, ht, ho,
    low.aarch64.aes_gcm_vg.LazyVgKey.new], ⟨_, rfl, hv⟩, rfl, rfl⟩

/-- `GhashTable::new` on a CPU with the crypto extension builds a PMULL table
of the key's powers, with `eight_way` what the SHA3 check found and the cell
`LazyVgKey::new` makes. -/
theorem ghash_table_new_spec (h : Std.U128) (tok : low.aarch64.cpu.HaveCryptoExt)
    (htok : low.aarch64.cpu.HaveCryptoExt.check = ok (some tok))
    (o : Option low.aarch64.cpu.HaveSha3) (ho : low.aarch64.cpu.HaveSha3.check = ok o) :
    ∃ t, low.aarch64.ghash.GhashTable.new h = ok (.Pmull t) ∧ TableFor (toPoly h.bv) t ∧ t.eight_way = o ∧
      t.vg = ⟨none, tok⟩ := by
  obtain ⟨t, ht, hf, he, hc⟩ := pmull_new_spec h tok o ho
  exact ⟨t, by simp [low.aarch64.ghash.GhashTable.new, htok, ht], hf, he, hc⟩

/-- The wrapper returns the hash of no blocks unchanged. -/
theorem ghash_spec (h : BitVec 128) (t : low.aarch64.ghash.PmullTable)
    (ht : t.htable.val.map pair = htable8 (ghashTwist h)) (xi : Block) (bs : Slice Block)
    (hn : 16 * bs.length < 2 ^ 63) :
    low.aarch64.ghash.PmullTable.ghash t xi bs ⦃ r =>
      blockBE r.val = nistGhash h (blockBE xi.val) (bs.val.map fun b => blockBE b.val) ⦄ := by
  unfold low.aarch64.ghash.PmullTable.ghash
  simp only [core.slice.Slice.is_empty, bind_ok]
  split
  · rename_i e
    have : bs.val = [] := List.eq_nil_of_length_eq_zero (by simpa [Slice.length] using e)
    simp [WP.spec_ok, this, nistGhash]
  · refine aapcs64_call.ghashpmull (.ghash xi t.htable bs hn) _ ?_
    intro s args
    have pre : Pre s h (bs.val.map fun b => blockBE b.val) :=
      { wr := args.wr, table := args.table, input := args.input,
        powers := fun i hi => by
          rw [args.powers i hi, getElem!_pos t.htable.val i (by simpa using hi)]
          simp only [← ht, List.getElem_map],
        count := by simpa [Slice.length] using args.count }
    obtain ⟨t', u, run, post, f⟩ := ghash_sail.1 (h, _) s pre
    refine ⟨t', u, run, ⟨frame_abi f (by decide) (by decide), f.x29, fun x hx => ?_⟩, fun r hr => ?_⟩
    · rw [post]
      exact rind.asm.write_other _ _ _ _ _ (rind.asm.outside (hx ⟨s.vg.gpr .x0, 16⟩ (by simp)))
    · rw [blockBE, hr, post, read_write_self, reverseBytesQuad32_involutive, readBE, args.xi]
      rfl

/-- The table's words are the ones the kernels' theorems name. -/
theorem htable8_eq (h : BitVec 128) (t : low.aarch64.ghash.PmullTable) (ht : TableFor (toPoly h) t) :
    t.htable.val = (htable8 (ghashTwist h)).map wordsOf := by
  obtain ⟨h', e, ht⟩ := ht
  rw [← toPoly_inj e, ← ht, List.map_map]
  exact (List.map_id'' wordsOf_pair _).symm

end rind.aarch64.pmull
