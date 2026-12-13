module
public import Rind.X86_64.AesGcmApi
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

/-!
# AES-GCM under any IV, with tags of any length

`AesGcm::encrypt_any` and `decrypt_any`, which `aead::gcm::Key` seals with
for an IV other than 96 bits, and opens with for such an IV or a tag shorter
than 16 bytes, on every tier
`AesGcmAead` covers: the counter block is `compute_iv_BE`'s, the GHASH of the
IV's padded blocks and its bit length unless the IV is 96 bits, the rest is
`tagged_from`, and a tag of `t` bytes is the first `t` of Vale's, as SP
800-38D's `MSB_t` truncates it. Both refuse what `check_gcm_iv` and
`check_gcm_lengths` do, leaving the buffer as it was.
-/

local notation "P" => Polynomial (ZMod 2)

namespace rind.x86_64

/-! ## The refusals -/

/-- `check_gcm_iv` refuses an empty IV or one of 2^61 bytes or more. -/
theorem check_gcm_iv_spec (iv : Slice U8) :
    mid.aes.check_gcm_iv iv ⦃ r =>
      r = if iv.length = 0 ∨ 2 ^ 61 ≤ iv.length then .Err .WrongLength else .Ok () ⦄ := by
  have hl := Slice.len_val iv
  have hb := usize_lt iv.len
  unfold mid.aes.check_gcm_iv
  step*
  all_goals
    have hc : i1.val = iv.length := by
      rw [i1_post, UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt hb, hl]
    have h2 : i2.val = 2 ^ 61 := by rw [i2_post]; simp [Nat.shiftLeft_eq, U64.size, U64.numBits]
  · rw [ite_eq_left (Or.inr (by scalar_tac))]
  · rw [ite_eq_right (by simp_all)]

/-! ## The counter block -/

/-- `initial_counter` on a table that hashes as GHASH, and whose lengths block
PCLMULQDQ hashes, is `compute_iv_BE`'s counter block, as `by8` loads it. -/
theorem initial_counter_spec (hLE : Quad32) (table : low.x86_64.ghash.GhashTable)
    (t : low.x86_64.ghash.Clmul) (hg : ClmulOf table t ∨ ∃ a, table = .Avx512 a ∧ a.vaes.lowPowers = t)
    (hgh : GhashOf (polyLE hLE) table) (ht : TableFor (polyLE hLE) t)
    (iv : Slice U8) (hiv : iv.length < 2 ^ 61) :
    low.x86_64.aes_gcm.initial_counter table iv ⦃ y0 =>
      loadBytes y0.val = reverseBytesQuad32 (computeIvBE hLE (bvs iv.val)) ⦄ := by
  unfold low.x86_64.aes_gcm.initial_counter
  by_cases h12 : iv.length = 12
  · obtain ⟨a, ha, hav⟩ := try_from_len 12#usize iv h12
    obtain ⟨y0, hcb, hy⟩ := counter_block_eq hLE a
    simp only [ha, bind_ok, hcb, WP.spec_ok]
    rw [hy, hav]
  · rw [try_from_ne 12#usize iv h12, bind_ok]
    obtain ⟨y, hy, hyp⟩ := hgh 0 iv.val
    simp only [low.x86_64.ghash.Ghash.new, low.x86_64.ghash.zero, core.core_arch.x86.sse2._mm_setzero_si128,
      bind_ok, low.x86_64.ghash.Ghash.add, hy]
    apply WP.spec_bind (add_lengths_spec ⟨table, y⟩ t (polyLE hLE) (small_toPoly _) ht hg 0#usize iv.len
      (by rw [Slice.len_val]; exact hiv))
    rintro g' ⟨-, hg'⟩
    simp only [low.x86_64.ghash.Ghash.tag, byte_reverse_eq, core.core_arch.x86.sse2._mm_xor_si128, load_zero,
      bind_ok, WP.spec_ok]
    have hz : mkfour 0 0 0 0 = (0 : BitVec 128) := by decide
    have hx : ∀ x : BitVec 128, x ^^^ 0 = x := fun x => by simp
    rw [load_store, hz, hx, computeIvBE_other _ _ (by simpa [bvs] using h12),
      reverseBytesQuad32_involutive]
    have := gcmHash_eq hLE [] iv.val g'.current (by
      have e0 : (0#usize).val = 0 := rfl
      rw [hg', hyp, toPoly_zero, padBlocks_nil, List.nil_append, Slice.len_val, List.length_nil,
        Nat.mul_zero, e0, Nat.mul_zero, Slice.length])
    exact this

/-! ## `encrypt_any` and `decrypt_any` -/

/-- On every tier, `tagged_from` ciphers the message from the counter after
`j0` and computes the tag from `j0`, for either direction, and the table
hashes as GHASH under the key; its PCLMULQDQ powers are what
`initial_counter` takes. -/
theorem GcmReady.tagged {alg : Algorithm} {kw : List (BitVec 32)} {g : mid.aes_gcm.AesGcm}
    (hg : GcmReady alg kw g) :
    ∃ hk t, g.key = .Hw hk ∧ HwKeyIs alg kw hk ∧ TableFor (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t ∧
      (ClmulOf g.gh t ∨ ∃ a, g.gh = .Avx512 a ∧ a.vaes.lowPowers = t) ∧
      GhashOf (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) g.gh ∧
      ∀ (ENC : Bool) (j0 : Quad32) (y0 : Std.Array U8 16#usize), loadBytes y0.val = reverseBytesQuad32 j0 →
        ∀ aad inout : Slice U8, inout.length < 2 ^ 61 →
        low.x86_64.aes_gcm.tagged_from ENC (.Hw hk) g.gh y0 aad inout ⦃ r =>
          r.2.length = inout.length ∧
          bvs r.2.val = gctrEncrypt (inc32 j0 1) (bvs inout.val) alg kw ∧
          bvs r.1.val = gctrEncrypt j0 (leQuad32ToBytes (gcmHash (aesEncrypt alg kw (mkfour 0 0 0 0))
            (bvs aad.val) (bvs (if ENC then r.2.val else inout.val)))) alg kw ⦄ := by
  rcases hg with ⟨hk, t, hkey, hhk, hgt, ht, -⟩ | hg
  · exact ⟨hk, t, hkey, hhk, ht, .inl hgt.clmulOf, hgt.clmulOf.ghashOf (small_toPoly _) ht,
      fun ENC j0 y0 hy aad inout hin => tagged_from_spec ENC hk alg kw hhk t ht _ hgt j0 y0 hy aad inout hin⟩
  · exact hg.tagged

/-- A slice of `tag` up to `n`, at most 16, is its first `n` bytes. -/
theorem index_tag (tag : Std.Array U8 16#usize) (n : Usize) (hn : n.val ≤ 16) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8)) tag
      { «end» := n } ⦃ s => s.val = tag.val.take n.val ∧ s.length = n.val ⦄ := by
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  apply WP.spec_mono (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec _ _
    (by simp [Std.Array.to_slice, Slice.length]; exact hn))
  rintro s ⟨h1, h2⟩
  refine ⟨?_, h2⟩
  rw [h1]; simp [Std.Array.to_slice, List.slice]

/-- `AesGcm::encrypt_any` on either tier: an empty IV, or an IV or AAD of
2^61 bytes or more, or a message past 2^36 - 32 bytes, is refused, and the
buffers left as they were; otherwise the ciphertext in place is AES-GCM's
under the IV, and `tag_out`, of at most 16 bytes, holds the first bytes of
its tag. -/
theorem aes_gcm_encrypt_any_spec (he : ∃ e, low.entry.Entry.new_secret = ok e) (alg : Algorithm)
    (kw : List (BitVec 32)) (g : mid.aes_gcm.AesGcm) (hg : GcmReady alg kw g)
    (iv aad inout tag_out : Slice U8) (htl : tag_out.length ≤ 16) :
    mid.aes_gcm.AesGcm.encrypt_any g iv aad inout tag_out ⦃ r =>
      if iv.length = 0 ∨ 2 ^ 61 ≤ iv.length ∨ 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length then
        r.1 = .Err .WrongLength ∧ r.2.1 = inout ∧ r.2.2 = tag_out
      else
        let out := gcmEncrypt alg (seqNat32ToSeqNat8LE kw) (bvs iv.val) (bvs inout.val) (bvs aad.val)
        r.1 = .Ok () ∧ r.2.1.length = inout.length ∧ r.2.2.length = tag_out.length ∧
          bvs r.2.1.val = out.1 ∧ bvs r.2.2.val = out.2.take tag_out.length ⦄ := by
  obtain ⟨e, he⟩ := he
  obtain ⟨hk, t, hkey, hhk, ht, hcl, hgh, htag⟩ := hg.tagged
  clear hg
  obtain ⟨key, gh⟩ := g
  simp only at hkey hcl hgh htag
  subst hkey
  unfold mid.aes_gcm.AesGcm.encrypt_any
  rw [he, bind_ok]
  apply WP.spec_bind (check_gcm_iv_spec iv)
  rintro r rfl
  by_cases hiv : iv.length = 0 ∨ 2 ^ 61 ≤ iv.length
  · simp only [hiv, ite_true, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact (WP.spec_ok _).2 (by simp_all; tauto)
  simp only [hiv, ite_false, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind (check_gcm_lengths_eq _ _)
  rintro r rfl
  rw [Slice.len_val, Slice.len_val]
  by_cases hl : 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length
  · simp only [hl, ite_true, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact (WP.spec_ok _).2 (by simp_all)
  simp only [hl, ite_false, bind_ok]
  have hiv' : iv.length < 2 ^ 61 := by omega
  apply WP.spec_bind (initial_counter_spec (aesEncrypt alg kw (mkfour 0 0 0 0)) gh t hcl hgh ht iv hiv')
  intro y0 hy
  apply WP.spec_bind (htag true _ y0 hy aad inout (by omega))
  rintro ⟨tag, out⟩ ⟨hlen, hout, htag⟩
  simp only [ite_true] at htag
  apply WP.spec_bind (index_tag tag tag_out.len (by rw [Slice.len_val]; exact htl))
  rintro s ⟨hs1, hs2⟩
  apply WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ tag_out s (by rw [hs2, Slice.len_val]))
  rintro s' rfl
  simp only [low.ct.public_slice, bind_ok, WP.spec_ok]
  simp only [hiv, or_false, ite_false]
  have ht' : bvs (tag.val.take tag_out.length) = (bvs tag.val).take tag_out.length := List.map_take ..
  refine ⟨trivial, hlen, by rw [hs2, Slice.len_val], ?_, ?_⟩
  · rw [hout]; simp only [gcmEncrypt, seqNat8ToSeqNat32LE_seqNat32ToSeqNat8LE]
  · rw [hs1, Slice.len_val, ht', htag]
    simp only [gcmEncrypt, seqNat8ToSeqNat32LE_seqNat32ToSeqNat8LE, ← hout]

/-- `AesGcm::decrypt_any` on either tier: refused as `encrypt_any` is, the
buffer left as it was; otherwise it succeeds exactly when `tag`, of at most 16
bytes, is the first bytes of AES-GCM's tag under the IV, leaving the plaintext
in place, and otherwise fails, leaving zeros. -/
theorem aes_gcm_decrypt_any_spec (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) (alg : Algorithm)
    (kw : List (BitVec 32)) (g : mid.aes_gcm.AesGcm) (hg : GcmReady alg kw g)
    (iv aad inout tag : Slice U8) (htl : tag.length ≤ 16) :
    mid.aes_gcm.AesGcm.decrypt_any g iv aad inout tag ⦃ r =>
      if iv.length = 0 ∨ 2 ^ 61 ≤ iv.length ∨ 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length then
        r.1 = .Err .WrongLength ∧ r.2 = inout
      else
        let out := gcmDecryptTrunc alg (seqNat32ToSeqNat8LE kw) (bvs iv.val) (bvs inout.val) (bvs aad.val)
          (bvs tag.val)
        if out.2 then r.1 = .Ok () ∧ bvs r.2.val = out.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate inout.length 0#u8 ⦄ := by
  obtain ⟨e, he⟩ := he
  obtain ⟨hk, t, hkey, hhk, ht, hcl, hgh, htag⟩ := hg.tagged
  clear hg
  obtain ⟨key, gh⟩ := g
  simp only at hkey hcl hgh htag
  subst hkey
  unfold mid.aes_gcm.AesGcm.decrypt_any
  rw [he, bind_ok]
  apply WP.spec_bind (check_gcm_iv_spec iv)
  rintro r rfl
  by_cases hiv : iv.length = 0 ∨ 2 ^ 61 ≤ iv.length
  · simp only [hiv, ite_true, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact (WP.spec_ok _).2 (by simp_all; tauto)
  simp only [hiv, ite_false, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind (check_gcm_lengths_eq _ _)
  rintro r rfl
  rw [Slice.len_val, Slice.len_val]
  by_cases hl : 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length
  · simp only [hl, ite_true, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact (WP.spec_ok _).2 (by simp_all)
  simp only [hl, ite_false, bind_ok]
  have hiv' : iv.length < 2 ^ 61 := by omega
  apply WP.spec_bind (initial_counter_spec (aesEncrypt alg kw (mkfour 0 0 0 0)) gh t hcl hgh ht iv hiv')
  intro y0 hy
  apply WP.spec_bind (htag false _ y0 hy aad inout (by omega))
  rintro ⟨want, out⟩ ⟨hlen, hout, htag⟩
  simp only [Bool.false_eq_true, ite_false] at htag
  apply WP.spec_bind (index_tag want tag.len (by rw [Slice.len_val]; exact htl))
  rintro s ⟨hs1, hs2⟩
  apply WP.spec_bind (ct_equal_spec hheld s tag)
  rintro b rfl
  simp only [hiv, or_false, ite_false]
  have ht' : bvs (want.val.take tag.length) = (bvs want.val).take tag.length := List.map_take ..
  have hb : ((gcmTag alg (seqNat32ToSeqNat8LE kw) (bvs iv.val) (bvs inout.val) (bvs aad.val)).take
      (bvs tag.val).length == bvs tag.val) = decide (s.val = tag.val) := by
    rw [← bvs_beq, hs1, Slice.len_val, ht', htag, List.length_map]
    simp only [gcmTag, seqNat8ToSeqNat32LE_seqNat32ToSeqNat8LE, Slice.length]
  have hp : (gcmDecryptTrunc alg (seqNat32ToSeqNat8LE kw) (bvs iv.val) (bvs inout.val) (bvs aad.val)
      (bvs tag.val)).1 = bvs out.val := by
    rw [hout]; simp only [gcmDecryptTrunc, gcmDecrypt, seqNat8ToSeqNat32LE_seqNat32ToSeqNat8LE]
  have h2 : (gcmDecryptTrunc alg (seqNat32ToSeqNat8LE kw) (bvs iv.val) (bvs inout.val) (bvs aad.val)
      (bvs tag.val)).2 = decide (s.val = tag.val) := hb
  rw [h2, hp]
  simp only [low.ct.into_public, bind_ok]
  by_cases hc : s.val = tag.val
  · simp only [hc, decide_true, ite_true, low.ct.public_slice, bind_ok, WP.spec_ok]
    exact ⟨trivial, trivial⟩
  · simp only [hc, decide_false, Bool.false_eq_true, ite_false]
    step*

end rind.x86_64
