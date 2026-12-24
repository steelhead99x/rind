module
public import Rind.X86_64.AesNohwCipher
public import Rind.X86_64.Aes.Funs
public import Rind.AesModesBytes
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow rind.vale rind.simd rind.modes
set_option linter.dupNamespace false

/-! # The bitsliced AES's keys

`NohwKey` holds FIPS 197's key schedule, words in little-endian byte order, and
each call bitslices it again.
-/

namespace rind.x86_64.low.x86_64.aes_nohw
open rind.x86_64.aes.low.x86_64.aes_nohw

variable {alg : Algorithm} {kw : List (BitVec 32)} {s : Schedule} {k : NohwKey}

/-- The expanded key is FIPS 197's schedule. -/
def KeyIs (alg : Algorithm) (kw : List (BitVec 32)) (k : NohwKey) : Prop :=
  k.rounds.val = nr alg ∧ ∀ i < 4 * (nr alg + 1), k.words.val[i]!.bv = keyWord alg kw i

private theorem rounds_eq (alg : Algorithm) : nr alg = nk alg + 6 := by cases alg <;> rfl

private theorem nk_bounds (alg : Algorithm) : 4 ≤ nk alg ∧ nk alg ≤ 8 := by cases alg <;> decide

/-! ## The bitsliced round keys -/

theorem KeyIs.schedule (h : KeyIs alg kw k) : k.schedule ⦃ s => ScheduleIs alg kw s ⦄ := by
  obtain ⟨hr, hk⟩ := h
  have hn := rounds_eq alg
  have hb := nk_bounds alg
  unfold NohwKey.schedule NohwKey.schedule_loop
  simp only
  step as ⟨n, hn'⟩
  have : loop (fun (iter1, keys1) => NohwKey.schedule_loop.body k.words iter1 keys1)
      ({ start := 0#usize, «end» := n }, Array.repeat 15#usize (Array.repeat 8#usize 0#u32)) ⦃ r =>
      ∀ q ≤ nr alg, ∀ i < 2, planeBlock r.val[q]! i = roundKey alg kw q ⦄ := by
    apply loop.spec_decr_nat (fun x => nr alg + 1 - x.1.start.val)
      (fun x => x.1.start.val ≤ nr alg + 1 ∧ x.1.end.val = nr alg + 1 ∧
        ∀ q < x.1.start.val, ∀ i < 2, planeBlock x.2.val[q]! i = roundKey alg kw q)
    · rintro ⟨it, st⟩ ⟨hs, he, hst⟩
      simp only at hs he hst ⊢
      unfold NohwKey.schedule_loop.body
      by_cases hlt : it.start.val < it.end.val
      · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst', hen⟩
        subst ho
        step as ⟨i, hi⟩
        step as ⟨k0, h0⟩
        step as ⟨i1, hi1⟩
        step as ⟨k1, h1⟩
        step as ⟨i2, hi2⟩
        step as ⟨k2, h2⟩
        step as ⟨i3, hi3⟩
        step as ⟨k3, h3⟩
        step with transpose_block as ⟨a, ha, _⟩
        step as ⟨a', ha'⟩
        have hen' : it'.end.val = it.end.val := by rw [hen]
        refine ⟨by omega, by omega, ?_, by omega⟩
        intro q hq j hj
        rw [ha', Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega)]
        split_ifs with e
        · subst e
          have g : ∀ (x : Usize) (h : x.val < k.words.val.length), x.val < 4 * (nr alg + 1) →
              (k.words.val[x.val]).bv = keyWord alg kw x.val := by
            intro x h hx
            rw [← hk _ hx, getElem!_pos k.words.val x.val h]
          rw [ha j hj, roundKey, ← hi, ← hi1, ← hi2, ← hi3, ← g i (by simp; omega) (by omega), ← g i1 (by simp; omega) (by omega),
            ← g i2 (by simp; omega) (by omega), ← g i3 (by simp; omega) (by omega)]
          interval_cases j <;> simp [wordBlock, h0, h1, h2, h3]
        · exact hst q (by omega) j hj
      · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
        subst ho
        simp only [WP.spec_ok]
        exact fun q hq => hst q (by omega)
    · simp [hn', hr]
  step with this as ⟨r, hr'⟩
  exact ⟨hr, hr'⟩

/-! ## Expansion -/

/-- Byte `b` of the word that eight planes hold at positions `8 * b`. -/
private theorem wbyte_gather (s0 s1 s2 s3 s4 s5 s6 s7 : BitVec 32) {b : Nat} (hb : b < 4) :
    wbyte (s0 &&& 0x01010101#32 ||| (s1 &&& 0x01010101#32) <<< 1 ||| (s2 &&& 0x01010101#32) <<< 2 |||
      (s3 &&& 0x01010101#32) <<< 3 ||| (s4 &&& 0x01010101#32) <<< 4 ||| (s5 &&& 0x01010101#32) <<< 5 |||
      (s6 &&& 0x01010101#32) <<< 6 ||| (s7 &&& 0x01010101#32) <<< 7) b =
    bsByte s0 s1 s2 s3 s4 s5 s6 s7 (8 * b) := by
  interval_cases b <;> simp only [wbyte, bsByte, Nat.reduceMul] <;> bv_decide

/-- A word's shifts hold its byte `b` at position `8 * b`. -/
private theorem scatter (w : BitVec 32) {b : Nat} (hb : b < 4) :
    bsByte w (w >>> 1) (w >>> 2) (w >>> 3) (w >>> 4) (w >>> 5) (w >>> 6) (w >>> 7) (8 * b) = wbyte w b := by
  interval_cases b <;> simp only [wbyte, bsByte, Nat.reduceMul] <;> bv_decide

private theorem sub_word_spec (w : U32) : sub_word w ⦃ r => r.bv = subWord w.bv ⦄ := by
  unfold sub_word
  step as ⟨w1, _, h1⟩
  step as ⟨w2, _, h2⟩
  step as ⟨w3, _, h3⟩
  step as ⟨w4, _, h4⟩
  step as ⟨w5, _, h5⟩
  step as ⟨w6, _, h6⟩
  step as ⟨w7, _, h7⟩
  step with sub_bytes_spec as ⟨a, ha⟩
  simp (disch := simp) only [index_array, UScalar.ofNatCore_val_eq, bind_ok, lift]
  step as ⟨t1, _, k1⟩
  step as ⟨t2, _, k2⟩
  step as ⟨t3, _, k3⟩
  step as ⟨t4, _, k4⟩
  step as ⟨t5, _, k5⟩
  step as ⟨t6, _, k6⟩
  step as ⟨t7, _, k7⟩
  apply eq_of_wbyte_eq
  intro b hb
  have hs := ha (8 * b) (by omega)
  simp only [planeByte, Array.make_val, List.getElem!_cons_succ, List.getElem!_cons_zero, h1, h2, h3, h4, h5, h6,
    h7] at hs
  rw [wbyte_subWord _ hb, ← scatter w.bv hb, ← hs, ← wbyte_gather _ _ _ _ _ _ _ _ hb]
  simp only [UScalar.bv_or, UScalar.bv_and, k1, k2, k3, k4, k5, k6, k7]
  rfl

private theorem rot_sub (w : BitVec 32) : rotWord (subWord w) = subWord (rotWord w) := by
  apply eq_of_wbyte_eq
  intro b hb
  rw [wbyte_rotWord _ hb, wbyte_subWord _ hb, wbyte_subWord _ (by omega), wbyte_rotWord _ hb]

private theorem rcon_eq {r : Nat} (hr : r < 10) : (RCON.val[r]!).bv.setWidth 32 = aesRcon r := by
  interval_cases r <;> (unfold RCON; decide)

/-- Byte `b` of a word read from little-endian bytes. -/
private theorem wbyte_fromLEBytes (l : List (BitVec 8)) {h : 8 * l.length = 32} {b : Nat} (_ : b < 4) :
    wbyte (BitVec.cast h (BitVec.fromLEBytes l)) b = l[b]! := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [wbyte, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, BitVec.getLsbD_cast]
  have := BitVec.fromLEBytes_getElem! l (8 * b + j)
  rw [BitVec.getElem!_eq_testBit_toNat] at this
  rw [← BitVec.testBit_toNat, this, show (8 * b + j) / 8 = b by omega, show (8 * b + j) % 8 = j by omega]
  rfl

/-- `expand`'s counters hold the next word's remainder and quotient by `nk`. -/
private theorem wrap {n i c r : Nat} (hn : n = 4 ∨ n = 6 ∨ n = 8) (hc : c = i % n) (hr : r + 1 = i / n) :
    (c + 1 = n → 0 = (i + 1) % n ∧ r + 1 + 1 = (i + 1) / n) ∧
      (c + 1 ≠ n → c + 1 = (i + 1) % n ∧ r + 1 = (i + 1) / n) := by
  rcases hn with rfl | rfl | rfl <;> omega

/-- `expand` runs the key words, then the recursion. -/
private theorem expand_spec (alg : Algorithm) (key : Slice (Std.Array U8 4#usize)) (hn : key.val.length = nk alg)
    (hk : ∀ i < nk alg, ∀ b < 4, key.val[i]!.val[b]!.bv = wbyte kw[i]! b) :
    NohwKey.expand key ⦃ r => KeyIs alg kw r ⦄ := by
  have hr := rounds_eq alg
  have hb := nk_bounds alg
  have hlen : key.len.val = nk alg := by simpa using hn
  unfold NohwKey.expand
  simp only
  step as ⟨rounds, hrounds⟩
  have load : NohwKey.expand_loop0 { start := 0#usize, «end» := key.len } key (Array.repeat 60#usize 0#u32) 0#u32 ⦃ r l =>
      (∀ i < nk alg, r.val[i]!.bv = keyWord alg kw i) ∧ l.bv = keyWord alg kw (nk alg - 1) ⦄ := by
    unfold NohwKey.expand_loop0
    apply loop.spec_decr_nat (fun x => nk alg - x.1.start.val)
      (fun x => x.1.start.val ≤ nk alg ∧ x.1.end.val = nk alg ∧
        (∀ i < x.1.start.val, x.2.1.val[i]!.bv = keyWord alg kw i) ∧
        (0 < x.1.start.val → x.2.2.bv = keyWord alg kw (x.1.start.val - 1)))
    · rintro ⟨it, st, l⟩ ⟨hs, he, hst, hl⟩
      simp only at hs he hst hl ⊢
      unfold NohwKey.expand_loop0.body
      by_cases hlt : it.start.val < it.end.val
      · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst', hen⟩
        subst ho
        step as ⟨a, ha⟩
        step as ⟨w, hw⟩
        step as ⟨a', ha'⟩
        have hen' : it'.end.val = it.end.val := by rw [hen]
        have hw' : w.bv = keyWord alg kw it.start.val := by
          rw [keyWord_key _ _ (by omega), hw]
          apply eq_of_wbyte_eq
          intro b hb
          rw [wbyte_fromLEBytes _ hb, ← hk _ (by omega) b hb, ha, ← getElem!_pos, getElem!_bvs _ (by simp; omega)]
        refine ⟨by omega, by omega, ?_, fun _ => ?_, by omega⟩
        · intro i hi
          rw [ha', Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega)]
          split_ifs with e
          · subst e; exact hw'
          · exact hst i (by omega)
        · rw [hw', hst', Nat.add_sub_cancel]
      · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
        subst ho
        simp only [WP.spec_ok]
        exact ⟨fun i hi => hst i (by omega), by rw [hl (by omega), show it.start.val = nk alg by omega]⟩
    · simp [hn]
  step with load as ⟨words, last, hwords, hlast⟩
  step as ⟨i, hi⟩
  step as ⟨n, hn'⟩
  have fill : NohwKey.expand_loop1 { start := key.len, «end» := n } key.len words last 0#usize 0#usize ⦃ r =>
      ∀ i < 4 * (nr alg + 1), r.val[i]!.bv = keyWord alg kw i ⦄ := by
    unfold NohwKey.expand_loop1
    apply loop.spec_decr_nat (fun x => 4 * (nr alg + 1) - x.1.start.val)
      (fun x => nk alg ≤ x.1.start.val ∧ x.1.start.val ≤ 4 * (nr alg + 1) ∧ x.1.end.val = 4 * (nr alg + 1) ∧
        (∀ i < x.1.start.val, x.2.1.val[i]!.bv = keyWord alg kw i) ∧ x.2.2.1.bv = keyWord alg kw (x.1.start.val - 1) ∧
        x.2.2.2.1.val = x.1.start.val % nk alg ∧ x.2.2.2.2.val + 1 = x.1.start.val / nk alg)
    · rintro ⟨it, st, word, column, round⟩ ⟨h1, hs, he, hst, xw, hcol, hround⟩
      simp only at h1 hs he hst xw hcol hround ⊢
      unfold NohwKey.expand_loop1.body
      by_cases hlt : it.start.val < it.end.val
      · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst', hen⟩
        subst ho
        have hnk : nk alg = 4 ∨ nk alg = 6 ∨ nk alg = 8 := by cases alg <;> decide
        have hdiv : it.start.val / nk alg ≤ 10 := by
          rcases hnk with h | h | h <;> rw [h] at hr ⊢ <;> omega
        have temp : (if column = 0#usize then do
              let i3 ← sub_word word
              let i4 ← lift (core.num.U32.rotate_right i3 8#u32)
              let i7 ← Array.index_usize RCON round
              let i8 ← lift (core.convert.num.FromU32U8.from i7)
              let word2 ← lift (i4 ^^^ i8)
              ok (it', word2)
            else if key.len > 6#usize then do
              let i3 ← if column = 4#usize then sub_word word else ok word
              ok (it', i3)
            else ok (it', word)) ⦃ p => p.1 = it' ∧ p.2.bv =
              if it.start.val % nk alg = 0 then subWord (rotWord word.bv) ^^^ aesRcon (it.start.val / nk alg - 1)
              else if nk alg > 6 ∧ it.start.val % nk alg = 4 then subWord word.bv else word.bv ⦄ := by
          have val : ∀ x : Usize, column = x ↔ it.start.val % nk alg = x.val := fun x =>
            ⟨fun e => by rw [← hcol, e], fun e => UScalar.eq_of_val_eq (hcol.trans e)⟩
          have c0 := val 0#usize
          have c4 := val 4#usize
          have c6 : key.len > 6#usize ↔ nk alg > 6 := by rw [← hlen]; exact UScalar.lt_equiv _ _
          simp only [c0, c4, c6, UScalar.ofNatCore_val_eq]
          by_cases c : it.start.val % nk alg = 0
          · rw [ite_eq_left c, ite_eq_left c]
            step with sub_word_spec word as ⟨i3, hi3⟩
            step as ⟨i4, hi4⟩
            step as ⟨i7, hi7⟩
            simp only [lift, bind_ok, WP.spec_ok, true_and]
            have x4 : i4.bv = rotWord i3.bv := by rw [hi4]; rfl
            have x7 : (core.convert.num.FromU32U8.from i7).bv = aesRcon (it.start.val / nk alg - 1) := by
              rw [← rcon_eq (by omega), hi7, ← getElem!_pos, ← hround, Nat.add_sub_cancel]; rfl
            change i4.bv ^^^ (core.convert.num.FromU32U8.from i7).bv = _
            rw [x4, x7, hi3, rot_sub]
          rw [ite_eq_right c, ite_eq_right c]
          by_cases c' : nk alg > 6 <;> by_cases c'' : it.start.val % nk alg = 4 <;>
            simp only [c', c'', ite_true, ite_false, true_and, false_and, and_false, bind_ok, WP.spec_ok]
          step with sub_word_spec word as ⟨i3, hi3⟩
          exact hi3
        step with temp as ⟨it2, w, hw2, hw⟩
        step as ⟨i3, hi3⟩
        step as ⟨i4, hi4⟩
        step as ⟨i5, hi5⟩
        step as ⟨_, back, _, hback⟩
        step as ⟨c1, hc1⟩
        have hen' : it'.end.val = it.end.val := by rw [hen]
        subst hw2
        have next : i5.bv = keyWord alg kw it.start.val := by
          have x5 : i5.bv = i4.bv ^^^ w.bv := by rw [UScalar.eq_of_val_eq hi5]; rfl
          have x4 : i4.bv = keyWord alg kw (it.start.val - nk alg) := by
            rw [← hst _ (by omega), hi4, ← getElem!_pos, hi3, hlen]
          rw [keyWord_rec _ _ h1, x5, x4, ← xw]
          exact congrArg _ hw
        have words' : ∀ i < it2.start.val, (back i5).val[i]!.bv = keyWord alg kw i := by
          intro i hi
          rw [hback, Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega)]
          split_ifs with e
          · subst e; exact next
          · exact hst i (by omega)
        have last' : i5.bv = keyWord alg kw (it2.start.val - 1) := by rw [next, hst', Nat.add_sub_cancel]
        have hc : c1 = key.len ↔ c1.val = nk alg := by rw [← hlen]; exact UScalar.eq_equiv _ _
        by_cases e : c1 = key.len
        · rw [ite_eq_left e]
          step as ⟨r1, hr1⟩
          rw [hc] at e
          have adv := (wrap hnk hcol hround).1 (by omega)
          exact ⟨by omega, by omega, by omega, words', last', by rw [hst']; exact adv.1, by rw [hst', hr1]; exact adv.2,
            by omega⟩
        · rw [ite_eq_right e]
          rw [hc] at e
          simp only [WP.spec_ok]
          have adv := (wrap hnk hcol hround).2 (by omega)
          exact ⟨by omega, by omega, by omega, words', last', by rw [hst', hc1]; exact adv.1, by rw [hst']; exact adv.2,
            by omega⟩
      · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
        subst ho
        simp only [WP.spec_ok]
        exact fun i hi => hst i (by omega)
    · have hpos : 0 < nk alg := by omega
      exact ⟨by simp [hn], by simp [hn]; omega, by simp [hn', hi, hrounds, hn, hr], by simpa [hn] using hwords,
        by simpa [hn] using hlast, by simp [hn], by simp [hn, Nat.div_self hpos]⟩
  step with fill as ⟨words', hw'⟩
  exact ⟨by simp [hrounds, hn, hr], hw'⟩

/-- A key of 16, 24, or 32 bytes expands into FIPS 197's schedule. -/
theorem new_spec (alg : Algorithm) (key : Slice U8) (h : key.length = 4 * nk alg) :
    NohwKey.new key ⦃ r => KeyIs alg (seqNat8ToSeqNat32LE (key.val.map (·.bv))) r ⦄ := by
  have hl : key.val.length = 4 * nk alg := h
  unfold NohwKey.new
  simp only [core.slice.Slice.as_chunks, show (4#usize).val ≠ 0 by decide, ite_false, bind_ok, uncurry_apply_pair]
  apply expand_spec
  · simp [hl]
  · intro i hi b hb
    rw [wbyte_seqNat8ToSeqNat32LE _ (by simp [hl]; omega) hb, getElem!_bvs _ (by omega)]
    simp [List.getElem!_eq_getElem?_getD, hl, hi, hb, Nat.mul_comm 4 i, -getElem!_pos]

/-! ## One block -/

private theorem store_load (b : Block) : storeBytes (loadBytes b.val) = b := by
  rw [Std.Array.eq_iff, storeBytes, Std.Array.from_val, loadBytes, leQuad32ToBytes_leBytesToQuad32 _ (by simp),
    List.map_map]
  exact List.map_id _

theorem ScheduleIs.encrypt_block (h : ScheduleIs alg kw s) (block : Block) :
    Schedule.encrypt_block s block ⦃ r => r = storeBytes (aesEncrypt alg kw (loadBytes block.val)) ⦄ := by
  unfold Schedule.encrypt_block
  simp only [lift, bind_ok, Array.to_slice_mut]
  step with h.encrypt_batch (Array.make 1#usize [block]).to_slice (by simp [Array.to_slice]) as ⟨r, hl, hr⟩
  have h1 : r.val.length = 1 := by simpa [Array.to_slice] using hl
  step as ⟨b, hb⟩
  have e : b = r.val[0]! := by
    have hf : ((Std.Array.make 1#usize [block]).from_slice r).val = r.val := by simp [Std.Array.from_slice, h1]
    simp only [hb, hf]
    rw [getElem!_pos r.val 0 (by omega)]
  rw [← store_load b, e, hr 0 (by simp [Array.to_slice])]
  simp [Array.to_slice]

theorem ScheduleIs.decrypt_block (h : ScheduleIs alg kw s) (block : Block) :
    Schedule.decrypt_block s block ⦃ r => r = storeBytes (aesDecrypt alg kw (loadBytes block.val)) ⦄ := by
  unfold Schedule.decrypt_block
  step with from_mut_spec as ⟨b, back, hb, hback⟩
  step with h.decrypt_batch b (by simp [hb]) as ⟨r, hl, hr⟩
  have h1 : r.val.length = 1 := by simpa [hb] using hl
  have e : back r = r.val[0]! := by
    rw [hback]
    cases hv : r.val <;> simp_all
  rw [← store_load (back r), e, hr 0 (by simp [hb])]
  simp [hb]

-- BEGIN x86_64
theorem KeyIs.encrypt (h : KeyIs alg kw k) (block : Block) :
    NohwKey.encrypt_block k block ⦃ r => r = storeBytes (aesEncrypt alg kw (loadBytes block.val)) ⦄ :=
  WP.spec_bind h.schedule fun _ hs => hs.encrypt_block block

theorem KeyIs.decrypt (h : KeyIs alg kw k) (block : Block) :
    NohwKey.decrypt_block k block ⦃ r => r = storeBytes (aesDecrypt alg kw (loadBytes block.val)) ⦄ :=
  WP.spec_bind h.schedule fun _ hs => hs.decrypt_block block
-- END x86_64

end rind.x86_64.low.x86_64.aes_nohw
