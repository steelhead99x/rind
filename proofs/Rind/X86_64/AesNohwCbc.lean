module
public import Rind.X86_64.AesNohwBlocks
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow rind.vale rind.simd rind.modes
set_option linter.dupNamespace false

/-! # The bitsliced AES's CBC mode

Encryption runs one block at a time. Decryption takes a batch, and saves the ciphertext
its blocks chain from, which decrypting in place overwrites.
-/

namespace rind.x86_64.low.x86_64.aes_nohw
open rind.x86_64.aes.low.x86_64.aes_nohw

variable {alg : Algorithm} {kw : List (BitVec 32)} {key : List (BitVec 8)} {s : Schedule}

private theorem bvs_eq (l : List Block) : (l.flatMap fun b => b.val.map (·.bv)) = (l.flatMap (·.val)).map (·.bv) := by
  rw [List.map_flatMap]

private theorem bytes_iv (iv : Block) : leQuad32ToBytes (loadBytes iv.val) = iv.val.map (·.bv) := by
  rw [loadBytes, leQuad32ToBytes_leBytesToQuad32 _ (by simp)]

/-- Encryption chains each block from the ciphertext before it. -/
theorem ScheduleIs.cbc_encrypt (h : ScheduleIs alg (seqNat8ToSeqNat32LE key) s) (iv : Block) (blocks : Slice Block) :
    Schedule.cbc_encrypt s iv blocks ⦃ r => r.val.length = blocks.val.length ∧
      r.val.flatMap (fun b => b.val.map (·.bv)) =
        cbcEncrypt alg key (iv.val.map (·.bv)) (blocks.val.flatMap fun b => b.val.map (·.bv)) ⦄ := by
  unfold Schedule.cbc_encrypt
  simp only
  have : Schedule.cbc_encrypt_loop { start := 0#usize, «end» := blocks.len } s blocks iv ⦃ r =>
      r.val.length = blocks.val.length ∧ ∀ i < blocks.val.length, loadBytes r.val[i]!.val =
        aesEncrypt alg (seqNat8ToSeqNat32LE key) (loadBytes blocks.val[i]!.val ^^^
          if i = 0 then loadBytes iv.val else loadBytes r.val[i - 1]!.val) ⦄ := by
    unfold Schedule.cbc_encrypt_loop
    apply loop.spec_decr_nat (fun x => blocks.val.length - x.1.start.val)
      (fun x => x.1.start.val ≤ blocks.val.length ∧ x.1.end.val = blocks.val.length ∧
        x.2.1.val.length = blocks.val.length ∧
        loadBytes x.2.2.val = (if x.1.start.val = 0 then loadBytes iv.val else loadBytes x.2.1.val[x.1.start.val - 1]!.val) ∧
        (∀ i < x.1.start.val, loadBytes x.2.1.val[i]!.val =
          aesEncrypt alg (seqNat8ToSeqNat32LE key) (loadBytes blocks.val[i]!.val ^^^
            if i = 0 then loadBytes iv.val else loadBytes x.2.1.val[i - 1]!.val)) ∧
        ∀ i, x.1.start.val ≤ i → x.2.1.val[i]! = blocks.val[i]!)
    · rintro ⟨it, st, prev⟩ ⟨hb, he, hl, hp, hd, hu⟩
      simp only at hb he hl hp hd hu ⊢
      unfold Schedule.cbc_encrypt_loop.body
      by_cases hlt : it.start.val < it.end.val
      · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
        subst ho
        step as ⟨a, ha⟩
        step as ⟨a1, bk, ha1, hbk⟩
        step with xor_block_spec a1 prev as ⟨a2, ha2⟩
        simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair]
        have hs1 : (bk a2).to_slice.val = [a2] := by simp [hbk, Array.to_slice, Std.Array.make]
        step with h.encrypt_batch (bk a2).to_slice (by simp [hs1]) as ⟨s1, hl1, hs1'⟩
        have h1 : s1.val.length = 1 := by rw [hl1, hs1]; rfl
        step as ⟨prev1, hprev⟩
        step as ⟨s2, hs2⟩
        have hf : ((bk a2).from_slice s1).val = s1.val := by simp [Std.Array.from_slice, h1]
        have hp1 : loadBytes prev1.val = aesEncrypt alg (seqNat8ToSeqNat32LE key) (loadBytes blocks.val[it.start.val]!.val ^^^
            loadBytes prev.val) := by
          have e : prev1 = s1.val[0]! := by
            simp only [hprev, hf]
            rw [getElem!_pos s1.val 0 (by omega)]
          rw [e, hs1' 0 (by simp [hs1]), hs1, List.getElem!_cons_zero, ha2, ← hu _ le_rfl, getElem!_pos st.val _ (by omega), ← ha, ha1]
          rfl
        have hen' : it'.end.val = it.end.val := by rw [hen]
        have get : ∀ i, s2.val[i]! = if it.start.val = i then prev1 else st.val[i]! := by
          intro i
          rw [hs2, Slice.set_val_eq, getElem!_set _ _ _ (by omega)]
        refine ⟨by omega, by omega, by simp [hs2, hl], ?_, ?_, ?_, by omega⟩
        · rw [ite_eq_right (by omega), get, ite_eq_left (by omega)]
        · intro i hi
          rw [get, get]
          by_cases e : it.start.val = i
          · subst e
            rw [ite_eq_left rfl, hp1, hp]
            by_cases h0 : it.start.val = 0
            · rw [ite_eq_left h0, ite_eq_left h0]
            · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right (by omega)]
          · rw [ite_eq_right e, ite_eq_right (show it.start.val ≠ i - 1 by omega), hd i (by omega)]
        · intro i hi
          rw [get, ite_eq_right (by omega), hu i (by omega)]
      · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
        subst ho
        simp only [WP.spec_ok]
        exact ⟨hl, fun i hi => hd i (by omega)⟩
    · simp
  apply WP.spec_mono this
  rintro r ⟨hl, hr⟩
  refine ⟨hl, ?_⟩
  rw [bvs_eq, bvs_eq, ← bytes_iv]
  exact cbc_encrypt_chain alg key _ (fun _ => rfl) blocks.val r.val _ hl hr

/-- `cbc_decrypt_batch` chains a batch from `prev`, and hands on its last ciphertext. -/
private theorem ScheduleIs.cbc_decrypt_batch (h : ScheduleIs alg kw s) (prev : Block) (blocks : Slice Block)
    (hn : blocks.val.length ≤ batch) :
    Schedule.cbc_decrypt_batch s prev blocks ⦃ p r => r.val.length = blocks.val.length ∧
      (∀ i < blocks.val.length, loadBytes r.val[i]!.val = aesDecrypt alg kw (loadBytes blocks.val[i]!.val) ^^^
        loadBytes (if i = 0 then prev else blocks.val[i - 1]!).val) ∧
      p = if blocks.val.length = 0 then prev else blocks.val[blocks.val.length - 1]! ⦄ := by
  unfold Schedule.cbc_decrypt_batch
  simp only
  step as ⟨t, back, ht, htl, hback⟩
  step as ⟨s1, hs1⟩
  step with h.decrypt_batch blocks hn as ⟨b1, hl1, hb1⟩
  have hcopy : ∀ i < blocks.val.length, (back s1).val[i]! = blocks.val[i]! := by
    intro i hi
    rw [hback, hs1, List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by simp; omega⟩, Nat.sub_zero]
  generalize back s1 = copy at hcopy
  unfold Schedule.cbc_decrypt_batch_loop
  apply loop.spec_decr_nat (fun x => blocks.val.length - x.1.start.val)
    (fun x => x.1.start.val ≤ blocks.val.length ∧ x.1.end.val = blocks.val.length ∧
      x.2.2.val.length = blocks.val.length ∧
      x.2.1 = (if x.1.start.val = 0 then prev else blocks.val[x.1.start.val - 1]!) ∧
      (∀ i < x.1.start.val, loadBytes x.2.2.val[i]!.val = aesDecrypt alg kw (loadBytes blocks.val[i]!.val) ^^^
        loadBytes (if i = 0 then prev else blocks.val[i - 1]!).val) ∧
      ∀ i, x.1.start.val ≤ i → x.2.2.val[i]! = b1.val[i]!)
  · rintro ⟨it, p, st⟩ ⟨hb, he, hl, hp, hd, hu⟩
    simp only at hb he hl hp hd hu ⊢
    unfold Schedule.cbc_decrypt_batch_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      step as ⟨a, bk, ha, hbk⟩
      step with xor_block_spec a p as ⟨a1, ha1⟩
      step as ⟨p', hp'⟩
      have hen' : it'.end.val = it.end.val := by rw [hen]
      refine ⟨by omega, by omega, by simp [hbk, hl], ?_, ?_, ?_, by omega⟩
      · rw [ite_eq_right (by omega), hst, Nat.add_sub_cancel, ← hcopy _ (by omega), hp', ← getElem!_pos]
      · intro i hi
        rw [hbk, Slice.set_val_eq, getElem!_set _ _ _ (by omega)]
        by_cases e : it.start.val = i
        · subst e
          rw [ite_eq_left rfl, ha1, ha, ← getElem!_pos, hu _ le_rfl, hb1 _ (by omega), hp]
        · rw [ite_eq_right e, hd i (by omega)]
      · intro i hi
        rw [hbk, Slice.set_val_eq, getElem!_set _ _ _ (by omega), ite_eq_right (by omega), hu i (by omega)]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      have e : it.start.val = blocks.val.length := by omega
      simp only [WP.spec_ok]
      exact ⟨hl, fun i hi => hd i (by omega), by rw [hp, e]⟩
  · simp [hl1]

private theorem ScheduleIs.cbc_decrypt_chunks (h : ScheduleIs alg kw s) (iv : Block)
    (c : Slice (Std.Array Block batch#usize)) :
    Schedule.cbc_decrypt_loop { start := 0#usize, «end» := c.len } s iv c ⦃ p r => r.val.length = c.val.length ∧
      (∀ q < batch * c.val.length, loadBytes r.val[q / batch]!.val[q % batch]!.val =
        aesDecrypt alg kw (loadBytes c.val[q / batch]!.val[q % batch]!.val) ^^^
          loadBytes (if q = 0 then iv else c.val[(q - 1) / batch]!.val[(q - 1) % batch]!).val) ∧
      p = if c.val.length = 0 then iv else c.val[(batch * c.val.length - 1) / batch]!.val[(batch * c.val.length - 1) % batch]! ⦄ := by
  unfold Schedule.cbc_decrypt_loop
  apply loop.spec_decr_nat (fun x => c.val.length - x.1.start.val)
    (fun x => x.1.start.val ≤ c.val.length ∧ x.1.end.val = c.val.length ∧ x.2.2.val.length = c.val.length ∧
      x.2.1 = (if x.1.start.val = 0 then iv else
        c.val[(batch * x.1.start.val - 1) / batch]!.val[(batch * x.1.start.val - 1) % batch]!) ∧
      (∀ q < batch * x.1.start.val, loadBytes x.2.2.val[q / batch]!.val[q % batch]!.val =
        aesDecrypt alg kw (loadBytes c.val[q / batch]!.val[q % batch]!.val) ^^^
          loadBytes (if q = 0 then iv else c.val[(q - 1) / batch]!.val[(q - 1) % batch]!).val) ∧
      ∀ i, x.1.start.val ≤ i → x.2.2.val[i]! = c.val[i]!)
  · rintro ⟨it, p, st⟩ ⟨hb, he, hl, hp, hd, hu⟩
    simp only at hb he hl hp hd hu ⊢
    unfold Schedule.cbc_decrypt_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      step as ⟨a, bk, ha, hbk⟩
      simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair]
      have hab : a.to_slice.val = a.val := by simp only [Array.to_slice, Slice.from_val]
      have hab' : a.val.length = batch := by simp
      step with h.cbc_decrypt_batch p a.to_slice (by rw [hab]; omega) as ⟨p', r, hrl, hr, hp'⟩
      rw [hab] at hrl hr hp'
      have hf : (a.from_slice r).val = r.val := by simp [Std.Array.from_slice, hrl]
      have e' : a = c.val[it.start.val]! := by rw [ha, ← getElem!_pos, hu _ le_rfl]
      have hen' : it'.end.val = it.end.val := by rw [hen]
      refine ⟨by omega, by omega, by simp [hbk, hl], ?_, ?_, ?_, by omega⟩
      · rw [hp', ite_eq_right (by omega), ite_eq_right (by omega), hab', e',
          show (batch * it'.start.val - 1) / batch = it.start.val by omega, show (batch * it'.start.val - 1) % batch = batch - 1 by omega]
      · intro q hq
        rw [hbk, Slice.set_val_eq, getElem!_set _ _ _ (by omega)]
        split_ifs with e e0 e0
        · rw [hf, hr (q % batch) (by omega), hp, ite_eq_left (by omega), ite_eq_left (by omega), e', e]
        · rw [hf, hr (q % batch) (by omega), hp, e', e]
          by_cases eb : q % batch = 0
          · rw [ite_eq_left eb, ite_eq_right (by omega), show batch * (q / batch) - 1 = q - 1 by omega]
          · rw [ite_eq_right eb, show (q - 1) / batch = q / batch by omega, show (q - 1) % batch = q % batch - 1 by omega]
        · rw [hd q (by omega), ite_eq_left e0]
        · rw [hd q (by omega), ite_eq_right e0]
      · intro i hi
        rw [hbk, Slice.set_val_eq, getElem!_set _ _ _ (by omega), ite_eq_right (by omega), hu i (by omega)]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      have e : it.start.val = c.val.length := by omega
      simp only [WP.spec_ok]
      exact ⟨hl, fun q hq => hd q (by omega), by rw [hp, e]⟩
  · simp

/-- Decryption chains each block from the ciphertext before it, across batches too. -/
theorem ScheduleIs.cbc_decrypt (h : ScheduleIs alg (seqNat8ToSeqNat32LE key) s) (iv : Block) (blocks : Slice Block) :
    Schedule.cbc_decrypt s iv blocks ⦃ r => r.val.length = blocks.val.length ∧
      r.val.flatMap (fun b => b.val.map (·.bv)) =
        cbcDecrypt alg key (iv.val.map (·.bv)) (blocks.val.flatMap fun b => b.val.map (·.bv)) ⦄ := by
  simp only [Schedule.cbc_decrypt, core.slice.Slice.is_empty, bind_ok, decide_eq_true_eq]
  -- Each output block, from the ciphertext and the block before it, is all `cbc_decrypt_chain` asks.
  suffices done : ∀ r : Slice Block, r.val.length = blocks.val.length → (∀ i < blocks.val.length,
      loadBytes r.val[i]!.val = aesDecrypt alg (seqNat8ToSeqNat32LE key) (loadBytes blocks.val[i]!.val) ^^^
        loadBytes (if i = 0 then iv else blocks.val[i - 1]!).val) →
      r.val.length = blocks.val.length ∧ r.val.flatMap (fun b => b.val.map (·.bv)) =
        cbcDecrypt alg key (iv.val.map (·.bv)) (blocks.val.flatMap fun b => b.val.map (·.bv)) by
    step with chunks_spec (n := batch#usize) (by decide) blocks as ⟨c, t, back, hp, htb, hback⟩
    have hlen : batch * c.val.length + t.val.length = blocks.val.length := by rw [← hp, length_chunks]; rfl
    step with h.cbc_decrypt_chunks iv c as ⟨p, c', hcl, hc', hp'⟩
    have get : ∀ (x : Slice (Std.Array Block batch#usize)) (y : List Block), x.val.length = c.val.length → ∀ i,
        (x.val.flatMap (·.val) ++ y)[i]! =
          if i < batch * c.val.length then x.val[i / batch]!.val[i % batch]! else y[i - batch * c.val.length]! := by
      intro x y hx i
      rw [getElem!_chunks (by decide), hx]; rfl
    split
    · rename_i hz
      have hz' : t.val.length = 0 := hz
      simp only [WP.spec_ok]
      apply done
      · rw [hback c' t (by omega), length_chunks]; show batch * _ + _ = _; omega
      · intro i hi
        rw [hback c' t (by omega), get _ _ hcl, ← hp, get _ _ rfl, get _ _ rfl, ite_eq_left (by omega),
          ite_eq_left (by omega), ite_eq_left (show i - 1 < _ by omega), hc' i (by omega)]
    · step with h.cbc_decrypt_batch p t (by omega) as ⟨_, t', htl, ht', _⟩
      apply done
      · rw [hback c' t' (by omega), length_chunks]; show batch * _ + _ = _; omega
      · intro i hi
        rw [hback c' t' (by omega), get _ _ hcl, ← hp, get _ _ rfl, get _ _ rfl]
        by_cases e : i < batch * c.val.length
        · rw [ite_eq_left e, ite_eq_left e, ite_eq_left (show i - 1 < _ by omega), hc' i e]
        rw [ite_eq_right e, ite_eq_right e, ht' _ (by omega), hp']
        by_cases e' : i = batch * c.val.length
        · rw [ite_eq_left (show i - _ = 0 by omega), ← e']
          by_cases e0 : i = 0
          · rw [ite_eq_left (by omega), ite_eq_left e0]
          · rw [ite_eq_right (by omega), ite_eq_right e0, ite_eq_left (by omega)]
        · rw [ite_eq_right (show i - _ ≠ 0 by omega), ite_eq_right (show i ≠ 0 by omega),
            ite_eq_right (show ¬ i - 1 < _ by omega), Nat.sub_right_comm]
  intro r hl hr
  refine ⟨hl, ?_⟩
  rw [bvs_eq, bvs_eq, ← bytes_iv]
  refine cbc_decrypt_chain alg key _ (fun _ => rfl) blocks.val r.val _ hl fun i hi => ?_
  rw [hr i hi]
  split_ifs <;> rfl

-- BEGIN x86_64
theorem KeyIs.cbc_encrypt {k : NohwKey} (h : KeyIs alg (seqNat8ToSeqNat32LE key) k) (iv : Block) (blocks : Slice Block) :
    NohwKey.cbc_encrypt k iv blocks ⦃ r => r.val.length = blocks.val.length ∧
      r.val.flatMap (fun b => b.val.map (·.bv)) =
        cbcEncrypt alg key (iv.val.map (·.bv)) (blocks.val.flatMap fun b => b.val.map (·.bv)) ⦄ :=
  WP.spec_bind h.schedule fun _ hs => hs.cbc_encrypt iv blocks

theorem KeyIs.cbc_decrypt {k : NohwKey} (h : KeyIs alg (seqNat8ToSeqNat32LE key) k) (iv : Block) (blocks : Slice Block) :
    NohwKey.cbc_decrypt k iv blocks ⦃ r => r.val.length = blocks.val.length ∧
      r.val.flatMap (fun b => b.val.map (·.bv)) =
        cbcDecrypt alg key (iv.val.map (·.bv)) (blocks.val.flatMap fun b => b.val.map (·.bv)) ⦄ :=
  WP.spec_bind h.schedule fun _ hs => hs.cbc_decrypt iv blocks
-- END x86_64

end rind.x86_64.low.x86_64.aes_nohw
