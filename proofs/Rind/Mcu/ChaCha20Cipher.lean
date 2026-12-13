module
public import Rind.Mcu.ChaCha20Generic
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

namespace rind.mcu.chacha
open vg (wordBytes length_wordBytes)

theorem words_loop_spec {B W : Usize} (bytes : Std.Array U8 B) (iter : core.ops.range.Range Usize)
    (ws : Std.Array U32 W) (F : List (BitVec 32)) (hB : B.val = 4 * W.val) (hs : iter.start.val ≤ W.val)
    (he : iter.end.val = W.val)
    (hF : (List.range' iter.start.val (W.val - iter.start.val)).foldl
      (fun l i => l.set i (chacha20.words (bvs bytes.val))[i]!) (ws.val.map (·.bv)) = F) :
    low.portable.chacha20.words_loop iter bytes ws ⦃ r => r.val.map (·.bv) = F ⦄ := by
  unfold low.portable.chacha20.words_loop
  apply loop.spec_decr_nat (fun x => W.val - x.1.start.val)
    (fun x => x.1.start.val ≤ W.val ∧ x.1.end.val = W.val ∧
      (List.range' x.1.start.val (W.val - x.1.start.val)).foldl
        (fun l i => l.set i (chacha20.words (bvs bytes.val))[i]!) (x.2.val.map (·.bv)) = F)
  · rintro ⟨it, ws⟩ ⟨hs, he, hF⟩
    simp only at hs he hF ⊢
    unfold low.portable.chacha20.words_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      have hb : (bytes.val.length) = B.val := bytes.property
      step*
      refine ⟨by agrind, by agrind, ?_, by agrind⟩
      have hr : List.range' it.start.val (W.val - it.start.val) =
          it.start.val :: List.range' it'.start.val (W.val - it'.start.val) := by
        rw [hst, show W.val - it.start.val = (W.val - (it.start.val + 1)) + 1 by agrind]
        rfl
      rw [hr, List.foldl_cons] at hF
      rw [← hF]
      congr 1
      simp only [a_post, Array.set_val_eq, List.map_set]
      congr 1
      rw [i9_post]
      refine (fromLEBytes_le32 i2 i4 i6 i8).trans ?_
      rw [words_getElem! _ _ (by simp [bvs]; agrind)]
      simp only [i2_post, i4_post, i6_post, i8_post, i7_post, i5_post, i3_post, i1_post, bv_getElem, bvs]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      have hW : it.start.val = W.val := by agrind
      simpa [hW] using hF
  · exact ⟨hs, he, hF⟩

@[step]
theorem words_spec {B : Usize} (W : Usize) (bytes : Std.Array U8 B) (hB : B.val = 4 * W.val) :
    low.portable.chacha20.words W bytes ⦃ r => r.val.map (·.bv) = chacha20.words (bvs bytes.val) ⦄ := by
  unfold low.portable.chacha20.words
  have hb : (bvs bytes.val).length = 4 * W.val := by simp [bvs, hB]
  have hw : (chacha20.words (bvs bytes.val)).length = W.val := by simp [chacha20.words, hb]
  step*
  apply words_loop_spec bytes _ _ _ hB (by simp) (by simp)
  rw [vg.foldl_set_range' _ _ _ _ (by simp)]
  apply List.ext_getElem (by simp [hw])
  intro i h1 h2
  simp [List.getElem_range', List.getElem?_eq_getElem h2]

/-- The initial state stores the input key, counter and nonce in little-endian words. -/
@[step]
theorem new_spec (key : Std.Array U8 32#usize) (counter_nonce : Std.Array U8 16#usize) :
    low.portable.chacha20.ChaCha20.new key counter_nonce ⦃ c =>
      wordBytes c.key.val = bvs key.val ∧ wordBytes c.counter_nonce.val = bvs counter_nonce.val ⦄ := by
  unfold low.portable.chacha20.ChaCha20.new
  step with words_spec 8#usize key (by simp) as ⟨k, hk⟩
  step with words_spec 4#usize counter_nonce (by simp) as ⟨cn, hcn⟩
  exact ⟨vg.wordBytes_of_words _ _ 8 (by simp [bvs]) hk, vg.wordBytes_of_words _ _ 4 (by simp [bvs]) hcn⟩

/-- The portable cipher XORs exactly the requested bytes, then advances
the counter past the last touched block. In particular a 32-byte one-time
key consumes the whole of block zero. -/
theorem cipher_spec (c : low.portable.chacha20.ChaCha20) (buffer : Slice U8) :
    c.cipher buffer ⦃ c' r =>
      r.length = buffer.length ∧
      bvs r.val = chacha20.encrypt (wordBytes c.key.val) c.counter_nonce.val[0]!.bv
        (wordBytes (c.counter_nonce.val.drop 1)) (bvs buffer.val) ∧
      c'.key = c.key ∧ c'.counter_nonce = c.counter_nonce.set 0#usize
        ⟨c.counter_nonce.val[0]!.bv + BitVec.ofNat 32 ((buffer.length + 63) / 64)⟩ ⦄ := by
  unfold low.portable.chacha20.ChaCha20.cipher
  refine WP.spec_bind (generic.cipher_spec c.key c.counter_nonce buffer) ?_
  intro b hb
  have hlen : b.length = buffer.length := by
    have h := congrArg List.length hb
    rw [vg.length_encrypt _ _ _ _ (by simp [length_wordBytes]) (by simp [length_wordBytes])] at h
    simpa [bvs, Slice.length] using h
  simp only [core.num.Usize.div_ceil, lift, show ¬ (64#usize : Usize).val = 0 by decide, ↓reduceDIte,
    bind_ok]
  step*
  refine ⟨hlen, hb, ?_⟩
  have hi : i = c.counter_nonce.val[0]! := by
    rw [i_post]; exact (getElem!_pos _ _ _).symm
  have hdiv : ((b.len.val + 64 - 1) / 64) = (buffer.length + 63) / 64 := by
    have : b.len.val = b.length := by simp [Slice.length]
    omega
  rw [a_post, hi]
  apply congrArg (fun x => c.counter_nonce.set 0#usize x)
  simp only [hdiv, core.num.U32.wrapping_add, UScalar.wrapping_add, UScalar.cast_bv_eq]
  apply UScalar.eq_of_val_eq
  simp only [UScalar.val, BitVec.toNat_add, BitVec.toNat_setWidth, UScalar.ofNatCore,
    BitVec.toNat_ofFin, BitVec.toNat_ofNat, UScalarTy.U32_numBits_eq]

end rind.mcu.chacha
