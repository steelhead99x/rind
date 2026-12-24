module
public import Rind.Portable.AesNohwCtr
public import Rind.Portable.AesNohwCbc
public import Rind.AesCtr32
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow rind.vale rind.simd rind.modes
set_option linter.dupNamespace false

/-!
# The portable AES keys

`low::portable::aes`'s keys, which hold the bitsliced round keys, and `low::portable::aes_ctr` over
them. `admin/prove` copies this module for the MCUs and for armv7, whose CPUs without NEON run it.
-/

namespace rind.portable
open rind.portable.aes.low.portable.aes rind.portable.aes.low.portable.aes_nohw rind.portable.low.portable.aes_nohw

variable {alg : Algorithm} {kw : List (BitVec 32)} {key : List (BitVec 8)} {k : Schedule}

private theorem ctr32_bytes (h : ScheduleIs alg kw k) (J : Quad32) (ivec : Block)
    (hiv : loadBytes ivec.val = reverseBytesQuad32 J) (blocks : Slice Block) :
    Schedule.ctr32 k ivec blocks ⦃ r => r.val.length = blocks.val.length ∧
      ∀ q < blocks.val.length, ∀ m < 16,
        r.val[q]!.val[m]!.bv = blocks.val[q]!.val[m]!.bv ^^^ ksByte alg kw J (16 * q + m) ⦄ := by
  apply WP.spec_mono (h.ctr32 J ivec hiv blocks)
  rintro r ⟨hl, hr⟩
  refine ⟨hl, fun q hq m hm => ?_⟩
  rw [← byte_load _ hm, ← byte_load _ hm, hr q hq, byte_xor, ksByte, show (16 * q + m) / 16 = q by omega,
    show (16 * q + m) % 16 = m by omega]

/-- Blocks and a tail as long as the ones `as_chunks_mut` gave out still fit the slice they came from. -/
private theorem chunks_fit {inout tail t : Slice U8} {blocks c : Slice Block}
    (hcl : blocks.length = inout.length / 16) (htl : tail.val = inout.val.drop (inout.length / 16 * 16))
    (hc : c.val.length = blocks.val.length) (ht : t.val.length = tail.val.length) :
    (c.val.flatMap (·.val) ++ t.val).length ≤ Usize.max := by
  have hmax := inout.property
  have hcl' : blocks.val.length = inout.val.length / 16 := hcl
  have htl' := congrArg List.length htl
  rw [List.length_drop, show inout.length = inout.val.length from rfl] at htl'
  rw [List.length_append, length_flatMapN, hc, ht]
  show 16 * _ + _ ≤ _
  omega

/-- `AesKey::ctr32` XORs GCTR's keystream into the message, whose last block may be partial. -/
theorem aes_key_ctr32_bytes (h : ScheduleIs alg kw k) (J : Quad32) (ivec : Block)
    (hiv : loadBytes ivec.val = reverseBytesQuad32 J) (inout : Slice U8) :
    AesKey.ctr32 k ivec inout ⦃ r => r.length = inout.length ∧
      ∀ j < inout.length, r.val[j]!.bv = inout.val[j]!.bv ^^^ ksByte alg kw J j ⦄ := by
  unfold AesKey.ctr32
  step with as_chunks_mut_spec 16#usize (by decide) inout as ⟨blocks, tail, back, hcl, hci, htl, hback⟩
  simp only [core.slice.Slice.is_empty, bind_ok, decide_eq_true_eq]
  split
  · rename_i hz
    have hz' : tail.val.length = 0 := hz
    step with ctr32_bytes h J ivec hiv blocks as ⟨blocks1, hl1, hb1⟩
    exact chunks_assemble (by decide) (ksByte alg kw J) inout blocks blocks1 tail tail hcl hci htl hl1 hb1 rfl
      (fun i hi => absurd (show i < tail.val.length from hi) (by omega)) _ (hback _ _ (chunks_fit hcl htl hl1 rfl))
  · step with batch_spec as ⟨n, hn⟩
    step as ⟨i3, hi3⟩
    step as ⟨whole, hw⟩
    step as ⟨blocks1, rest, back1, hbl1, hrl, hb1, hrest, hback1⟩
    have hbl : blocks.len.val = blocks.val.length := by simp
    have hwh : whole.val = blocks.val.length - blocks.val.length % batch := by rw [hw, hi3, hn, hbl]
    have hrl' : rest.val.length = blocks.val.length % batch := by
      rw [show rest.val.length = blocks.val.length - whole.val from hrl, hwh]; omega
    have hrb : rest.val.length < batch := by omega
    have htl' : tail.val.length = inout.val.length % 16 := by
      rw [htl, List.length_drop, show inout.length = inout.val.length from rfl]; omega
    have htb : tail.val.length < 16 := by omega
    step with ctr32_bytes h J ivec hiv blocks1 as ⟨blocks2, hl2, hb2⟩
    step as ⟨c3, h3⟩
    step as ⟨c2, h2⟩
    step as ⟨c1, h1⟩
    step as ⟨c0, h0⟩
    step as ⟨i4, hi4⟩
    simp only [lift, bind_ok]
    step as ⟨s, bk, hs, hsl, hbk⟩
    step as ⟨a, ha⟩
    step as ⟨s2, bk1, hs2, hs2l, hbk1⟩
    step as ⟨s4, hs4⟩
    step as ⟨a2, bk2, ha2, hbk2⟩
    step as ⟨s5, bk3, hs5, hs5l, hbk3⟩
    step as ⟨s6, hs6⟩
    step as ⟨i10, hi10⟩
    step as ⟨s7, bk4, hs7, hs7l, hbk4⟩
    have hiv' : loadBytes (bk a).val = reverseBytesQuad32 (inc32 J whole.val) := by
      have hc : (core.num.U32.wrapping_add i4 (UScalar.cast UScalarTy.U32 whole)).bv =
          lane32 J 0 + BitVec.ofNat 32 whole.val := by
        subst h0 h1 h2 h3
        rw [add_count, hi4]
        exact congrArg (· + _) (counter_word J ivec hiv)
      rw [inc32_eq, ← hc]
      have hav : a.val = (core.num.U32.wrapping_add i4 (UScalar.cast UScalarTy.U32 whole)).bv.toBEBytes.map
          (@UScalar.mk UScalarTy.U8) := by
        rw [ha]
        simp only [Array.to_slice, Slice.from_val, core.num.U32.to_be_bytes, Array.from_val, UScalarTy.U8_numBits_eq]
      have hal : a.val.length = 4 := by rw [ha]; simp [Array.to_slice]
      refine counter_block J ivec (bk a) _ a.val hiv hav fun i hi => ?_
      rw [hbk]
      split_ifs with hi12
      · exact List.getElem!_setSlice!_prefix _ _ _ _ hi12
      · exact List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by simp; omega⟩
    step with ctr32_bytes h (inc32 J whole.val) (bk a) hiv' s7 as ⟨s8, hl8, hb8⟩
    have h9 : rest.len.val ≤ (bk4 s8).to_slice.val.length := by simp [Array.to_slice]; omega
    step as ⟨s9, hs9, hs9l⟩
    step as ⟨rest1, hr1⟩
    step as ⟨a4, ha4⟩
    have h10 : tail.len.val ≤ a4.to_slice.val.length := by simp [Array.to_slice]; omega
    step as ⟨s10, hs10, hs10l⟩
    step as ⟨tail1, ht1⟩
    -- The last pass's blocks: the whole ones left, then the partial one.
    have hrl2 : rest.len.val = rest.val.length := by simp
    have htl2 : tail.len.val = tail.val.length := by simp
    have hcopy : (bk1 s4).val.length = batch := by simp
    have h7l : s7.val.length = rest.val.length + 1 := by rw [show s7.val.length = i10.val from hs7l, hi10, hrl2]
    have h7 : ∀ q ≤ rest.val.length, s7.val[q]! = if q < rest.val.length then rest.val[q]! else bk3 s6 := by
      intro q hq
      rw [hs7, List.getElem!_slice _ _ _ _ ⟨by simp; omega, by omega⟩, Nat.zero_add, hbk2, Std.Array.set_val_eq,
        getElem!_set _ _ _ (by omega), hrl2]
      by_cases e : q < rest.val.length
      · rw [ite_eq_left e, ite_eq_right (by omega), hbk1, hs4,
          List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by simp; omega⟩, Nat.sub_zero]
      · rw [ite_eq_right e, ite_eq_left (by omega)]
    have h8 : ∀ q ≤ rest.val.length, (bk4 s8).val[q]! = s8.val[q]! := by
      intro q hq
      rw [hbk4, List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by simp; omega⟩, Nat.sub_zero]
    have hr1l : rest1.val.length = rest.val.length := by rw [hr1, show s9.val.length = rest.len.val from hs9l, hrl2]
    have h1 : ∀ q < rest.val.length, rest1.val[q]! = s8.val[q]! := by
      intro q hq
      rw [hr1, hs9, Array.to_slice, Slice.from_val, List.getElem!_slice _ _ _ _ ⟨by simp; omega, by omega⟩, Nat.zero_add,
        h8 q (by omega)]
    have ht1l : tail1.val.length = tail.val.length := by rw [ht1, show s10.val.length = tail.len.val from hs10l, htl2]
    have ht : ∀ i < tail.val.length, tail1.val[i]! = s8.val[rest.val.length]!.val[i]! := by
      intro i hi
      have e4 : a4 = s8.val[rest.val.length]! := by
        rw [ha4, ← getElem!_pos, show rest1.len.val = rest.val.length by simp [hr1l], h8 _ le_rfl]
      rw [ht1, hs10, Array.to_slice, Slice.from_val, List.getElem!_slice _ _ _ _ ⟨by simp; omega, by omega⟩, Nat.zero_add, e4]
    have hb1l : blocks1.val.length = whole.val := hbl1
    obtain ⟨hbv, -⟩ := hback1 blocks2 rest1 (hl2.trans hb1l) (hr1l.trans hrl)
    have hble : whole.val + rest.val.length = blocks.val.length := by omega
    refine chunks_assemble (by decide) (ksByte alg kw J) inout blocks (back1 (blocks2, rest1)) tail tail1 hcl hci htl ?_ ?_
      ht1l ?_ _ (hback _ _ (chunks_fit hcl htl ?_ ht1l))
    · show (back1 (blocks2, rest1)).val.length = blocks.val.length
      rw [hbv, List.length_append]; omega
    · intro q hq m hm
      have hq' : q < blocks.val.length := hq
      have hm' : m < 16 := hm
      show _ = _ ^^^ ksByte alg kw J (16 * q + m)
      rw [hbv]
      by_cases e : q < whole.val
      · rw [getElem!_append_of_lt _ _ (by omega), hb2 q (by omega) m hm', hb1]
        simp [List.getElem!_eq_getElem?_getD, e]
      · rw [getElem!_append_of_ge _ _ (by omega), show blocks2.val.length = whole.val by omega, h1 _ (by omega),
          hb8 _ (by omega) m hm', h7 _ (by omega), ite_eq_left (by omega), ksByte_inc,
          show 16 * whole.val + (16 * (q - whole.val) + m) = 16 * q + m by omega, hrest]
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_drop, show whole.val + (q - whole.val) = q by omega]
    · intro i hi
      have hi' : i < tail.val.length := hi
      show _ = _ ^^^ ksByte alg kw J (16 * blocks.val.length + i)
      rw [ht i hi', hb8 _ (by omega) i (by omega), h7 _ le_rfl, ite_eq_right (by omega), ksByte_inc, hbk3, hs6,
        List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by simp; omega⟩, Nat.sub_zero,
        show 16 * whole.val + (16 * rest.val.length + i) = 16 * blocks.val.length + i by omega]
    · show (back1 (blocks2, rest1)).val.length = _
      rw [hbv, List.length_append]; omega

/-- `AesKey::ctr32` is GCTR from the counter block `ivec` holds. -/
theorem aes_key_ctr32_spec (h : ScheduleIs alg kw k) (J : Quad32) (ivec : Block)
    (hiv : loadBytes ivec.val = reverseBytesQuad32 J) (inout : Slice U8) :
    AesKey.ctr32 k ivec inout ⦃ r =>
      r.length = inout.length ∧ r.val.map (·.bv) = gctrEncrypt J (inout.val.map (·.bv)) alg kw ⦄ := by
  apply WP.spec_mono (aes_key_ctr32_bytes h J ivec hiv inout)
  rintro r ⟨hl, hr⟩
  have hl' : r.val.length = inout.val.length := hl
  refine ⟨hl, eq_gctr _ _ _ _ _ (by simpa using hl') fun j hj => ?_⟩
  have hj' : j < inout.val.length := by simpa using hj
  rw [getElem!_bvs _ (by omega), getElem!_bvs _ hj', hr j hj']

theorem key_words {key : Slice U8} (h : KeyLen alg key.length) : key.length = 4 * nk alg := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact h

/-- `AesKey::new` holds the round keys of a key of a length AES takes. -/
theorem aes_key_new_spec (alg : Algorithm) (key : Slice U8) (h : KeyLen alg key.length) :
    AesKey.new key ⦃ k => ScheduleIs alg (seqNat8ToSeqNat32LE (key.val.map (·.bv))) k ⦄ := by
  unfold AesKey.new
  step with new_spec alg key (key_words h) as ⟨nk, hk⟩
  step with KeyIs.schedule hk as ⟨s, hs⟩
  exact hs

/-- `AesDecKey::new` holds the same round keys, which decryption runs backwards. -/
theorem aes_dec_key_new_spec (alg : Algorithm) (key : Slice U8) (h : KeyLen alg key.length) :
    AesDecKey.new key ⦃ k => ScheduleIs alg (seqNat8ToSeqNat32LE (key.val.map (·.bv))) k ⦄ := by
  unfold AesDecKey.new
  step with new_spec alg key (key_words h) as ⟨nk, hk⟩
  step with KeyIs.schedule hk as ⟨s, hs⟩
  exact hs

/-- `AesKey::encrypt_block` is FIPS 197's cipher. -/
theorem aes_key_encrypt_block_spec (h : ScheduleIs alg kw k) (block : Block) :
    AesKey.encrypt_block k block ⦃ r => r = storeBytes (aesEncrypt alg kw (loadBytes block.val)) ⦄ :=
  h.encrypt_block block

/-- `AesDecKey::decrypt_block` is FIPS 197's inverse cipher. -/
theorem aes_dec_key_decrypt_block_spec (h : ScheduleIs alg kw k) (block : Block) :
    AesDecKey.decrypt_block k block ⦃ r => r = storeBytes (aesDecrypt alg kw (loadBytes block.val)) ⦄ :=
  h.decrypt_block block

/-- `AesKey::cbc_encrypt` is SP 800-38A's CBC encryption. -/
theorem aes_key_cbc_encrypt_spec (h : ScheduleIs alg (seqNat8ToSeqNat32LE key) k) (iv : Block) (blocks : Slice Block) :
    AesKey.cbc_encrypt k iv blocks ⦃ r => r.val.length = blocks.val.length ∧
      r.val.flatMap (fun b => b.val.map (·.bv)) =
        cbcEncrypt alg key (iv.val.map (·.bv)) (blocks.val.flatMap fun b => b.val.map (·.bv)) ⦄ :=
  h.cbc_encrypt iv blocks

/-- `AesDecKey::cbc_decrypt` is SP 800-38A's CBC decryption. -/
theorem aes_dec_key_cbc_decrypt_spec (h : ScheduleIs alg (seqNat8ToSeqNat32LE key) k) (iv : Block)
    (blocks : Slice Block) :
    AesDecKey.cbc_decrypt k iv blocks ⦃ r => r.val.length = blocks.val.length ∧
      r.val.flatMap (fun b => b.val.map (·.bv)) =
        cbcDecrypt alg key (iv.val.map (·.bv)) (blocks.val.flatMap fun b => b.val.map (·.bv)) ⦄ :=
  h.cbc_decrypt iv blocks

/-- `aes_ctr::apply` is SP 800-38A's CTR mode from the counter block of the nonce and the big-endian
`counter`, counting in its last 32 bits. -/
theorem portable_ctr_apply_spec (h : ScheduleIs alg (seqNat8ToSeqNat32LE key) k) (nonce : Array U8 12#usize)
    (counter : U32) (inout : Slice U8) :
    aes.low.portable.aes_ctr.apply k nonce counter inout ⦃ r => r.val.map (·.bv) =
      aesCtr alg key 32 (nonce.val.map (·.bv) ++ be32 counter.val) (inout.val.map (·.bv)) ⦄ := by
  unfold aes.low.portable.aes_ctr.apply
  step*
  have hiv : loadBytes (index_mut_back1 s5).val = leBytesToQuad32 (nonce.val.map (·.bv) ++ be32 counter.val) := by
    rw [s3_post2, s5_post, s4_post, s2_post, s1_post, s_post2, Array.val_to_slice, Array.val_to_slice,
      nonce_counter_write nonce a.val (by simp), load_nonce_counter nonce a.val counter a_post]
  apply WP.spec_mono (aes_key_ctr32_spec h _ _ (hiv.trans (reverseBytesQuad32_involutive _).symm) inout)
  rintro r ⟨-, hr⟩
  have hn : (nonce.val.map (·.bv)).length = 12 := by simp
  rw [hr, gctr_eq_aesCtr alg key _ hn]

end rind.portable
