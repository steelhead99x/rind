module
public import Rind.Armv7.ChaCha20Poly1305
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# `cipher::ChaCha20` on armv7

`ChaCha20::apply_keystream` refuses a buffer its 32-bit block counter cannot
cover from `counter`, and otherwise lays out HACL*'s state with
`low::arm::chacha20::ChaCha20::new` and XORs the keystream in with `cipher`,
which runs aws-lc's NEON routine from 192 bytes on a CPU with NEON and its
integer routine otherwise. `Rind.Armv7.ChaCha20Poly1305` proves the state
setup and `Rind.Armv7.ChaCha20Cipher` the dispatch over the restated HOL Light
theorems, so `apply_keystream_spec` rests on those theorems, the entry guard,
and the NEON check returning. The buffer is a live slice in armv7's 32-bit
address space, as the routines' theorems take it.
-/

namespace rind.armv7.chacha

/-- The counter's little-endian bytes, ahead of anything, read back as a word. -/
theorem le32_toLEBytes (x : BitVec 32) (N : List (BitVec 8)) :
    chacha20.le32 (x.toLEBytes ++ N)[0]! (x.toLEBytes ++ N)[1]! (x.toLEBytes ++ N)[2]!
      (x.toLEBytes ++ N)[3]! = x := by
  have hT : x.toLEBytes.length = 4 := by simp [BitVec.toLEBytes_length]
  obtain ⟨b0, b1, b2, b3, hb⟩ : ∃ b0 b1 b2 b3, x.toLEBytes = [b0, b1, b2, b3] := by
    match x.toLEBytes, hT with
    | [b0, b1, b2, b3], _ => exact ⟨_, _, _, _, rfl⟩
  have h : ∀ l, l = x.toLEBytes → (BitVec.fromLEBytes l).toNat = x.toNat := by
    rintro l rfl
    rw [BitVec.fromLEBytes_toLEBytes (by decide : 32 % 8 = 0) x, BitVec.toNat_cast]
  replace h := h _ hb.symm
  rw [hb]
  change chacha20.le32 b0 b1 b2 b3 = x
  exact BitVec.eq_of_toNat_eq h

/-- The 32-bit block counter `counter` covers `len` bytes, or the check fails. -/
theorem check_counter_spec (counter : U32) (len : Usize) :
    mid.chacha20.check_counter counter len ⦃ r =>
      r = if counter.val + (len.val + 63) / 64 ≤ 2 ^ 32 then .Ok () else .Err .WrongLength ⦄ := by
  unfold mid.chacha20.check_counter core.num.Usize.div_ceil
  simp only [lift, bind_ok, show ¬ (64#usize : Usize).val = 0 by decide, ↓reduceDIte]
  have h1 : (core.convert.num.FromU64U32.from counter : U64).val = counter.val :=
    core.convert.num.FromU64U32.from_val_eq counter
  have hb : len.val < 2 ^ 64 := by
    have := len.hmax
    rcases System.Platform.numBits_eq with h | h
    · simp_all [UScalarTy.Usize_numBits_eq]; omega
    · simp_all [UScalarTy.Usize_numBits_eq]
  have hm : (len.val + 64 - 1) / 64 % 2 ^ UScalarTy.U64.numBits = (len.val + 63) / 64 := by
    rw [UScalarTy.U64_numBits_eq]; apply Nat.mod_eq_of_lt; omega
  have hc := counter.hBounds
  step*
  all_goals simp only [h1, UScalar.cast_val_eq, UScalar.ofNatCore_val_eq] at *
  all_goals simp only [hm] at *
  all_goals have h4 : i4.val = 2 ^ 32 := by rw [i4_post]; simp [Nat.shiftLeft_eq, U64.size, U64.numBits]
  all_goals split_ifs <;> first | rfl | (exfalso; scalar_tac)

/-- ChaCha20: RFC 8439's encryption of the buffer under the key, the block
counter, and the nonce, if the counter covers it before it wraps; otherwise
`WrongLength`, with the buffer unchanged. -/
theorem apply_keystream_spec (he : ∃ e, low.entry.Entry.new_secret = ok e)
    {o : Option low.arm.cpu.HaveNeon} (ho : low.arm.cpu.HaveNeon.check = ok o)
    (k : mid.chacha20.ChaCha20) (nonce : Std.Array U8 12#usize) (counter : U32) (inout : Slice U8)
    (hl : inout.length < 2 ^ 32) :
    k.apply_keystream nonce counter inout ⦃ r inout' =>
      if counter.val + (inout.length + 63) / 64 ≤ 2 ^ 32 then
        r = .Ok () ∧
          bvs inout'.val = chacha20.encrypt (bvs k.key.val) counter.bv (bvs nonce.val) (bvs inout.val)
      else r = .Err .WrongLength ∧ inout' = inout ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold mid.chacha20.ChaCha20.apply_keystream
  simp only [he, bind_ok, low.ct.secret_slice, low.ct.public_slice]
  step with check_counter_spec counter inout.len as ⟨r, hr⟩
  rw [Slice.len_val] at hr
  by_cases hc : counter.val + (inout.length + 63) / 64 ≤ 2 ^ 32
  · rw [ite_eq_left hc] at hr
    subst hr
    simp only [hc, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step*
    have hT : counter.bv.toLEBytes.length = 4 := by simp [BitVec.toLEBytes_length]
    have hnl : nonce.val.length = 12 := nonce.property
    have hcn : (index_mut_back1 s5).val.map (·.bv) = counter.bv.toLEBytes ++ bvs nonce.val := by
      rw [s3_post2, s5_post, s4_post, s_post2, s2_post, s1_post]
      simp [List.setSlice!, a_post, hT, bvs, Function.comp_def, Array.repeat_val]
      rw [List.take_of_length_le (by rw [hT]), List.take_of_length_le (by simp [hnl])]
    step with new_spec k.key (index_mut_back1 s5) ho as ⟨cc, hneon, hctx⟩
    have hw : chacha20.words ((index_mut_back1 s5).val.map (·.bv)) =
        [counter.bv] ++ chacha20.words (bvs nonce.val) := by
      rw [words_counter_nonce _ (by simp), hcn, le32_toLEBytes, List.drop_left' hT]
    rw [hw, ← List.append_assoc] at hctx
    obtain ⟨hk, hn, hc0⟩ := chacha20poly1305.layout cc.ctx _ _ _ (by simp) (by simp [bvs]) hctx
    step with cipher_spec cc inout hl as ⟨cc', out, hneon', hlen, hct, hctx'⟩
    rw [hct, encrypt, hk, hn, hc0]
    rfl
  · rw [ite_eq_right hc] at hr
    subst hr
    simp only [hc, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨rfl, rfl⟩

end rind.armv7.chacha
