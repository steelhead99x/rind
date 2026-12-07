module
public import Rind.X86_64.ChaCha20
public import Rind.VgChaCha20Glue
public import Rind.S2nChaCha20Poly1305
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# HACL*'s rounds over a message, `low::generic::chacha20::cipher`

x86_64 runs `cipher` where its CPU checks pick no vector routine.
`cipher_spec` proves it encrypts the buffer as RFC 8439 does, over
`Rind.X86_64.ChaCha20`'s proof of HACL*'s rounds.
-/

namespace rind.x86_64.generic

open vg (wordBytes length_wordBytes list4 list8 setSlice!_split length_setSlice! encrypt_two encrypt_nil
  chunk_step encrypt_one)

/-! ## The XOR loop -/

/-- The XOR loop, from `it.start` on. -/
theorem loop1_spec (it : core.ops.range.Range Usize) (xs ks : Slice U8) (hlen : ks.length = xs.length)
    (he : it.end.val = ks.length) (hs : it.start.val ≤ it.end.val) :
    low.generic.chacha20.cipher_loop0_loop0 it xs ks ⦃ r => r.length = xs.length ∧
      ∀ j < xs.length, r.val[j]!.bv =
        if it.start.val ≤ j then xs.val[j]!.bv ^^^ ks.val[j]!.bv else xs.val[j]!.bv ⦄ := by
  unfold low.generic.chacha20.cipher_loop0_loop0
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x => x.2.length = xs.length ∧ it.start.val ≤ x.1.start.val ∧ x.1.start.val ≤ x.1.end.val ∧
      x.1.end = it.end ∧ ∀ j < xs.length, x.2.val[j]!.bv =
        if it.start.val ≤ j ∧ j < x.1.start.val then xs.val[j]!.bv ^^^ ks.val[j]!.bv else xs.val[j]!.bv)
  · rintro ⟨it1, x⟩ ⟨h0, h1, h2, h3, h4⟩
    simp only at h0 h1 h2 h3 h4 ⊢
    unfold low.generic.chacha20.cipher_loop0_loop0.body
    by_cases hlt : it1.start.val < it1.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho', hst, hen⟩
      subst ho'
      have hi : it1.start.val < xs.length := by rw [h3] at hlt; omega
      step*
      have he' : it'.end.val = it1.end.val := by rw [hen]
      refine ⟨?_, by omega, by omega, by rw [hen, h3], fun j hj => ?_, by omega⟩
      · simp [s_post, h0]
      · have hx := h4 it1.start.val hi
        simp only [s_post, Slice.set_val_eq]
        by_cases hj' : j = it1.start.val
        · subst hj'
          have hxl : it1.start.val < x.val.length := by simp [h0, hi]
          have e1 : i1.bv = ks.val[it1.start.val]!.bv := by
            rw [i1_post, getElem!_pos ks.val it1.start.val (by rw [← Slice.length, hlen]; exact hi)]
          have e2 : i2.bv = xs.val[it1.start.val]!.bv := by
            rw [i2_post, ← getElem!_pos x.val it1.start.val hxl, hx]; simp
          simp [getElem!_def, List.getElem?_set_self hxl, i3_post1, e1, e2, hst, h1]
        · have hne : x.val[j]! = (x.val.set it1.start.val i3)[j]! := by
            simp [getElem!_def, List.getElem?_set_ne (Ne.symm hj')]
          rw [← hne, h4 j hj]
          simp only [hst]
          split_ifs <;> first | rfl | (exfalso; omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      have : it1.start.val = it.end.val := by rw [← h3]; omega
      simp only [WP.spec_ok]
      refine ⟨h0, fun j hj => ?_⟩
      rw [h4 j hj]
      have : j < it1.start.val := by omega
      simp [this]
  · exact ⟨rfl, le_refl _, hs, rfl, fun j _ => by simp⟩

/-- The XOR loop, from the start: the bytes XORed with the keystream's. -/
@[step]
theorem xor_loop_spec (it : core.ops.range.Range Usize) (xs ks : Slice U8) (hlen : ks.length = xs.length)
    (hs : it.start.val = 0) (he : it.end.val = ks.length) :
    low.generic.chacha20.cipher_loop0_loop0 it xs ks ⦃ r => r.length = xs.length ∧
      bvs r.val = List.zipWith (· ^^^ ·) (bvs xs.val) (bvs ks.val) ⦄ := by
  apply WP.spec_mono (loop1_spec it xs ks hlen he (by omega))
  rintro r ⟨hr, h⟩
  refine ⟨hr, List.ext_getElem (by simp [bvs, hr, hlen]) fun j hj1 hj2 => ?_⟩
  have hrl : r.val.length = xs.length := hr
  have hxl : xs.val.length = xs.length := rfl
  have hkl : ks.val.length = xs.length := hlen
  have hjr : j < r.val.length := by simpa [bvs] using hj1
  have hj : j < xs.length := by omega
  have hjk : j < ks.val.length := by omega
  simp only [bvs, List.getElem_map, List.getElem_zipWith]
  rw [← getElem!_pos r.val j hjr, ← getElem!_pos xs.val j (by omega),
    ← getElem!_pos ks.val j hjk, h j hj, hs]
  simp


/-! ## `cipher` -/

/-- The input words for block counter `c`. -/
def inputOf (key : Std.Array U32 8#usize) (cn : Std.Array U32 4#usize) (c : U32) : List U32 :=
  low.generic.chacha20.SIGMA.val ++ key.val ++ [c] ++ cn.val.drop 1

theorem keystream_inputOf (key : Std.Array U32 8#usize) (cn : Std.Array U32 4#usize) (c : U32) :
    (List.zipWith (· + ·) (chacha20.innerBlock^[10] ((inputOf key cn c).map (·.bv)))
        ((inputOf key cn c).map (·.bv))).flatMap BitVec.toLEBytes =
      chacha20.block (wordBytes key.val) c.bv (wordBytes (cn.val.drop 1)) := by
  simp only [inputOf, chacha20.block, wordBytes, vg.words_flatMap, List.map_append, SIGMA_bv,
    List.map_cons, List.append_assoc, List.cons_append, List.nil_append]

theorem length_inputOf (key : Std.Array U32 8#usize) (cn : Std.Array U32 4#usize) (c : U32) :
    (inputOf key cn c).length = 16 := by
  simp [inputOf]

theorem inputOf_set (key : Std.Array U32 8#usize) (cn : Std.Array U32 4#usize) (c x : U32) :
    (inputOf key cn c).set 12 x = inputOf key cn x := by
  simp [inputOf]

theorem inputOf_get (key : Std.Array U32 8#usize) (cn : Std.Array U32 4#usize) (c : U32) :
    (inputOf key cn c)[12]! = c := by
  simp [inputOf]


/-- `cipher`'s loop: if the bytes before `done` are encrypted, the rest are the
message's, and the state holds the block counter for `done`, the whole buffer
ends encrypted. -/
theorem cipher_loop0_spec (key : Std.Array U32 8#usize) (cn : Std.Array U32 4#usize)
    (msg : List (BitVec 8)) (buffer : Slice U8) (input : Std.Array U32 16#usize) (done : Usize)
    (hm : msg.length = buffer.length) (hd : done.val ≤ buffer.length)
    (hc : (done.val % 64 = 0 ∧ ∃ c : U32, input.val = inputOf key cn c ∧
        c.bv = cn.val[0]!.bv + BitVec.ofNat 32 (done.val / 64)) ∨
      done.val = buffer.length)
    (hpre : (bvs buffer.val).take done.val =
      chacha20.encrypt (wordBytes key.val) cn.val[0]!.bv (wordBytes (cn.val.drop 1)) (msg.take done.val))
    (hpost : (bvs buffer.val).drop done.val = msg.drop done.val) :
    low.generic.chacha20.cipher_loop0 buffer input done ⦃ r =>
      bvs r.val = chacha20.encrypt (wordBytes key.val) cn.val[0]!.bv (wordBytes (cn.val.drop 1)) msg ⦄ := by
  unfold low.generic.chacha20.cipher_loop0
  apply loop.spec_decr_nat (fun x => buffer.length - x.2.2.val)
    (fun x => x.1.length = buffer.length ∧ x.2.2.val ≤ buffer.length ∧
      ((x.2.2.val % 64 = 0 ∧ ∃ c : U32, x.2.1.val = inputOf key cn c ∧
          c.bv = cn.val[0]!.bv + BitVec.ofNat 32 (x.2.2.val / 64)) ∨
        x.2.2.val = buffer.length) ∧
      (bvs x.1.val).take x.2.2.val =
        chacha20.encrypt (wordBytes key.val) cn.val[0]!.bv (wordBytes (cn.val.drop 1)) (msg.take x.2.2.val) ∧
      (bvs x.1.val).drop x.2.2.val = msg.drop x.2.2.val)
  · rintro ⟨buf, inp, dn⟩ ⟨h0, h1, h2, h3, h4⟩
    simp only at h0 h1 h2 h3 h4 ⊢
    have hbl : buf.val.length = buf.length := rfl
    unfold low.generic.chacha20.cipher_loop0.body
    by_cases hlt : dn.val < buf.length
    · obtain ⟨h64, c, hinp, hc⟩ : dn.val % 64 = 0 ∧ ∃ c : U32, inp.val = inputOf key cn c ∧
          c.bv = cn.val[0]!.bv + BitVec.ofNat 32 (dn.val / 64) := by
        rcases h2 with h2 | h2
        · exact h2
        · omega
      step*
      split <;> step*
      all_goals try scalar_tac
      all_goals
        have hi3 : i3.val ≤ buf.length := by scalar_tac
        have hn64 : i3.val - dn.val ≤ 64 := by scalar_tac
        have hbm : (bvs buf.val).length = msg.length := by rw [bvs, List.length_map]; omega
        have hlen : buf.len.val = buf.length := by simp
        have hk32 : (wordBytes key.val).length = 32 := by simp [length_wordBytes]
        have hn12 : (wordBytes (cn.val.drop 1)).length = 12 := by simp [length_wordBytes]
        have hks : bvs ks.val = chacha20.block (wordBytes key.val) c.bv (wordBytes (cn.val.drop 1)) := by
          rw [← keystream_inputOf, ← hinp]; exact ks_post
        have hblk : bvs block.val = (msg.drop dn.val).take (i3.val - dn.val) := by
          rw [block_post]; simp [bvs, List.slice, ← h4, List.map_take, List.map_drop]
        have hk1 : bvs ks1.val = (bvs ks.val).take ks1.length := by
          rw [ks1_post1, ks1_post]; simp [bvs, List.slice, List.map_take]
        have hkb : ks1.val.length = block.val.length := by scalar_tac
        have hb := chunk_step (wordBytes key.val) (wordBytes (cn.val.drop 1)) (bvs buf.val) msg
          (bvs block1.val) cn.val[0]!.bv dn.val i3.val hbm (by omega)
          (by omega) (by simp [bvs, block1_post, block_post1]) (by omega) h3 h4 (by
            rw [block1_post1, hk1, show ks1.length = (bvs block.val).length by simp [bvs, hkb],
              vg.zipWith_take_length, hks, ← hc, hblk,
              encrypt_one _ _ _ _ hk32 hn12 (by simp only [List.length_take, List.length_drop]; omega)])
        simp only [block_post2, Slice.setSlice!_val, bvs, List.map_setSlice!] at hb ⊢
        have hd2 : done2.val = i3.val := by omega
        refine ⟨by simp [h0], by omega, ?_, by rw [hd2]; exact hb.1, by rw [hd2]; exact hb.2, by omega⟩
        by_cases hfull : done2.val = buffer.length
        · exact Or.inr hfull
        · have h64' : done2.val = dn.val + 64 := by omega
          refine Or.inl ⟨by omega, i6, by simp [a_post, hinp, inputOf_set], ?_⟩
          rw [i6_post, core.num.U32.wrapping_add_bv_eq, i5_post, ← getElem!_pos inp.val 12 (by simp), hinp,
            inputOf_get, hc, h64', show (dn.val + 64) / 64 = dn.val / 64 + 1 by omega, BitVec.ofNat_add,
            BitVec.add_assoc]
          rfl
    · simp only [Slice.len, show ¬ dn < buf.len from by scalar_tac, ite_false, WP.spec_ok]
      have hdn : dn.val = buffer.length := by omega
      have hl : (bvs buf.val).length = dn.val := by simp [bvs]; omega
      have hml : msg.length ≤ dn.val := by omega
      rw [← hl, List.take_length, hl, List.take_of_length_le hml] at h3
      exact h3
  · exact ⟨rfl, hd, hc, hpre, hpost⟩


/-- HACL*'s rounds, in rind's loop, encrypt the buffer as the Lean model's
`chacha20.encrypt` does, the block counter wrapping past 2^32 - 1 as that
model's does; the API refuses such a buffer before it gets here. -/
theorem cipher_spec (key : Std.Array U32 8#usize) (cn : Std.Array U32 4#usize) (buffer : Slice U8) :
    low.generic.chacha20.cipher key cn buffer ⦃ r =>
      bvs r.val = chacha20.encrypt (wordBytes key.val) cn.val[0]!.bv (wordBytes (cn.val.drop 1))
        (bvs buffer.val) ⦄ := by
  unfold low.generic.chacha20.cipher
  step*
  have hin : (index_mut_back2 s8).val = inputOf key cn cn.val[0]! := by
    obtain ⟨n0, n1, n2, n3, hn⟩ := list4 cn.val (by simp)
    have hs : low.generic.chacha20.SIGMA.val.length = 4 := by simp
    have hk : key.val.length = 8 := by simp
    rw [s6_post2, s3_post2, s_post2, s8_post, s7_post, s5_post, s4_post, s2_post, s1_post]
    simp only [Array.val_to_slice]
    rw [setSlice!_split _ _ _ (by simp), setSlice!_split _ _ _ (by simp [hk]),
      setSlice!_split _ _ _ (by simp [hs])]
    simp [inputOf, hn, hs, hk, List.take_append, List.drop_append, List.take_of_length_le]
  apply cipher_loop0_spec key cn (bvs buffer.val) buffer _ 0#usize (by simp [bvs]) (by simp)
    (Or.inl ⟨by simp, cn.val[0]!, hin, by simp⟩) (by simp [encrypt_nil]) (by simp)

end rind.x86_64.generic
