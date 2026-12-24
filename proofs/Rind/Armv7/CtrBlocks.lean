module
public import Rind.Armv7.AesHw
public import Rind.Armv7.Aes.Funs
public import Rind.GcmCounter
public import Rind.Slice
@[expose] public section
open rind.armv7.aes
open Aeneas Aeneas.Std Result rind.vale rind.simd rind.modes

/-! The shared `generic::ctr::blocks` proof for both Arm translations.
`admin/prove` writes the AArch64 copy with that target's key, trait, and
longer length bound. -/

namespace rind.armv7

/-- A key whose `Ctr32` XORs in AES's keystream under `kw` from any counter
block, as the translated code constructs it at the start and again at the
tail. -/
def Ctr32Is {K : Type} (inst : low.generic.ctr.Ctr32 K) (alg : Algorithm) (kw : List (BitVec 32)) (k : K) : Prop :=
  ∀ (ivec : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize))
      (_hobj : 16 * blocks.length < 2 ^ 32),
    inst.ctr32 k ivec blocks ⦃ r => r.length = blocks.length ∧
      ∀ i < blocks.length, loadBytes r.val[i]!.val = loadBytes blocks.val[i]!.val ^^^
        aesEncrypt alg kw (reverseBytesQuad32 (inc32 (reverseBytesQuad32 (loadBytes ivec.val)) i)) ⦄

/-! ## Whole blocks and partial tails in CTR -/

/-- `ctr::blocks` on a key whose `Ctr32` is AES's XORs byte `j` with byte `j % 16` of the
cipher of counter block `j / 16`: the nonce, then the count from `counter`,
big-endian, modulo `2^32`. -/
theorem ctr_blocks_spec {K : Type} (inst : low.generic.ctr.Ctr32 K) (alg : Algorithm) (key : List (BitVec 8)) (k : K)
    (hk : Ctr32Is inst alg (seqNat8ToSeqNat32LE key) k) (nonce : Std.Array U8 12#usize) (counter : U32) (inout : Slice U8)
    (hobj : inout.length < 2 ^ 32) :
    low.generic.ctr.blocks inst k nonce counter inout ⦃ r =>
      r.length = inout.length ∧ ∀ j < inout.length, (r.val[j]!).bv = (inout.val[j]!).bv ^^^
        (leQuad32ToBytes (aesEncrypt alg (seqNat8ToSeqNat32LE key)
          (leBytesToQuad32 (bvs nonce.val ++ be32 ((counter.val + j / 16) % 2 ^ 32)))))[j % 16]! ⦄ := by
  have hin : inout.length ≤ Usize.max := Slice.length_ineq inout
  have hil : inout.val.length = inout.length := rfl
  have hnl : nonce.val.length = 12 := nonce.property
  simp only [Ctr32Is] at hk
  unfold low.generic.ctr.blocks
  step*
  all_goals try (
    have htl : tail.val.length ≤ 16 := by rw [blocks_post2, List.length_drop, hil]; omega
    simpa using htl)
  case _hobj => rw [show s11.length = 1 by simp [Slice.length, s11_post]]; omega
  all_goals
    have hivl : (index_mut_back1 s5).val = nonce.val ++ a.val := by
      rw [s3_post2, s5_post, s4_post, s2_post, s1_post, s_post2, Std.Array.val_to_slice,
        Std.Array.val_to_slice, nonce_counter_write nonce a.val (by rw [a_post]; exact toBEBytes_length counter)]
    have hiv : loadBytes (index_mut_back1 s5).val = leBytesToQuad32 (bvs nonce.val ++ be32 counter.val) := by
      rw [hivl, load_nonce_counter nonce a.val counter a_post]
    have hnb : blocks.val.length = inout.length / 16 := blocks_post
    have hnb1 : blocks1.val.length = inout.length / 16 := by rw [← hnb]; exact blocks1_post
    have hblk : ∀ j < 16 * (inout.length / 16), ((blocks1.val.flatMap (fun b : Std.Array U8 16#usize => b.val))[j]!).bv = (inout.val[j]!).bv ^^^
        (leQuad32ToBytes (aesEncrypt alg (seqNat8ToSeqNat32LE key)
          (leBytesToQuad32 (bvs nonce.val ++ be32 ((counter.val + j / 16) % 2 ^ 32)))))[j % 16]! := by
      intro j hj
      rw [getElem!_flatMap16 _ (by rw [hnb1]; exact hj)]
      have hi : j / 16 < blocks.length := by simp only [Slice.length]; rw [hnb]; omega
      have hx := blocks1_post1 (j / 16) hi
      rw [hiv, inc32_nonce_counter _ (by simp [hnl])] at hx
      rw [getElem_of_load_xor hx (Nat.mod_lt _ (by norm_num)),
        getElem!_pos blocks.val (j / 16) (by rw [hnb]; omega), blocks_post1 (j / 16) (by rw [hnb]; omega)]
      congr 2
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
        show j % 16 < 16 from Nat.mod_lt _ (by norm_num), ite_true, show j / 16 * 16 + j % 16 = j by omega]
  case h1 =>
    have htl0 : tail.val.length = 0 := by
      have : tail.length = 0 := by rwa [← b_post]
      exact this
    have hres : (as_chunks_mut_back (blocks1, tail)).val = blocks1.val.flatMap (fun b : Std.Array U8 16#usize => b.val) ++ tail.val :=
      blocks_post3 _ _ (by rw [List.length_append, length_flatMap16, hnb1, htl0]; omega)
    have hlen : inout.length = 16 * (inout.length / 16) := by
      rw [blocks_post2, List.length_drop, hil] at htl0; omega
    refine ⟨?_, fun j hj => ?_⟩
    · show (as_chunks_mut_back (blocks1, tail)).val.length = _
      rw [hres, List.length_append, length_flatMap16, hnb1, htl0]; omega
    · rw [hres, getElem!_append_left' _ _ (by rw [length_flatMap16, hnb1]; omega)]
      exact hblk j (by omega)
  · have htl : tail.val.length = inout.length - inout.length / 16 * 16 := by
      rw [blocks_post2, List.length_drop]
    have ht1 : tail1.val.length = tail.val.length := by
      rw [tail1_post]; exact s13_post1
    have hres : (as_chunks_mut_back (blocks1, tail1)).val =
        blocks1.val.flatMap (fun b : Std.Array U8 16#usize => b.val) ++ tail1.val :=
      blocks_post3 _ _ (by rw [List.length_append, length_flatMap16, hnb1, ht1, htl]; omega)
    have hs11 : s11.val.length = 1 := by rw [s11_post]; rfl
    have hs12 : s12.val.length = 1 := by rw [← hs11]; exact s12_post
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hs12
    have hfm : from_mut_back s12 = x := by rw [s11_post1, hx]; rfl
    have hx0 := s12_post1 0 (by simp only [Slice.length]; omega)
    rw [hx, s11_post] at hx0
    simp only [List.getElem!_cons_zero, s10_post] at hx0
    have hbuf : (index_mut_back3 tail).val = (Std.Array.repeat 16#usize 0#u8).val.setSlice! 0 tail.val :=
      s9_post2 tail
    have hc1 : counter1.val = (counter.val + inout.length / 16) % 2 ^ 32 := by
      rw [counter1_post, core.num.U32.wrapping_add_val_eq, i1_post, UScalar.cast_val_eq, Slice.len_val,
        show blocks1.length = inout.length / 16 from hnb1]
      simp only [UScalar.size, UScalarTy.numBits]
      omega
    have hiv3 : loadBytes (index_mut_back2 s8).val =
        leBytesToQuad32 (bvs nonce.val ++ be32 counter1.val) := by
      rw [s6_post2, s8_post, s7_post, Std.Array.val_to_slice, hivl,
        counter_rewrite _ _ _ hnl (by rw [a1_post]; exact toBEBytes_length counter1)
          (by rw [a_post]; exact toBEBytes_length counter),
        load_nonce_counter nonce a1.val counter1 a1_post]
    rw [hiv3, inc32_nonce_counter _ (by simp [hnl])] at hx0
    refine ⟨?_, fun j hj => ?_⟩
    · show (as_chunks_mut_back (blocks1, tail1)).val.length = _
      rw [hres, List.length_append, length_flatMap16, hnb1, ht1, htl]; omega
    · rw [hres]
      by_cases hjb : j < 16 * (inout.length / 16)
      · rw [getElem!_append_left' _ _ (by rw [length_flatMap16, hnb1]; omega)]
        exact hblk j hjb
      · have hm : j - 16 * (inout.length / 16) < tail.val.length := by omega
        have hjm : j % 16 = j - 16 * (inout.length / 16) := by omega
        have hjd : j / 16 = inout.length / 16 := by omega
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by rw [length_flatMap16, hnb1]; omega),
          ← List.getElem!_eq_getElem?_getD, length_flatMap16, hnb1, tail1_post, s13_post, hfm,
          List.getElem!_slice _ _ _ _ ⟨by simp; omega, by simp only [Slice.len_val, Slice.length]; omega⟩, Nat.zero_add, Std.Array.val_to_slice,
          getElem_of_load_xor hx0 (by omega), hbuf, tail_buf_byte _ (by omega) hm, blocks_post2, hjm, hjd,
          show (counter1.val + 0) % 2 ^ 32 = (counter.val + inout.length / 16) % 2 ^ 32 by
            rw [hc1]; omega]
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop,
          show inout.length / 16 * 16 + (j - 16 * (inout.length / 16)) = j by omega]

end rind.armv7
