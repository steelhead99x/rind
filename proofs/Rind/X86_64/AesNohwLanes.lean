module
public import Rind.X86_64.AesNohwRound
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow rind.vale rind.simd
set_option linter.dupNamespace false

/-! # The bitsliced cipher on side-by-side lanes

Block `q` of a batch is block `q % 2` of lane `q / 2`. One lemma covers every loop
over the lanes, whatever its round does to each.
-/

namespace rind.x86_64.low.x86_64.aes_nohw
open rind.x86_64.aes.low.x86_64.aes_nohw

abbrev Lanes (N : Usize) := Std.Array (Std.Array U32 N) 8#usize
abbrev Block := Std.Array U8 16#usize

/-- Word `j` of lane `l`. -/
def word {N : Usize} (w : Lanes N) (j l : Nat) : U32 := w.val[j]!.val[l]!

/-- Lane `l`. -/
def laneOf {N : Usize} (w : Lanes N) (l : Nat) : Lane :=
  Std.Array.make 8#usize [word w 0 l, word w 1 l, word w 2 l, word w 3 l, word w 4 l, word w 5 l, word w 6 l, word w 7 l]

/-- What the write `w[i][l] = x` leaves. -/
private theorem word_write {N : Usize} {w : Lanes N} {i l : Usize} {x : U32} {a a' : Std.Array U32 N}
    {back : Std.Array U32 N → Lanes N} (hl : l.val < N.val) (hi : i.val < w.val.length) (ha : a = w.val[i.val])
    (ha' : a' = a.set l x) (hb : back = w.set i) (j m : Nat) :
    word (back a') j m = if j = i.val ∧ m = l.val then x else word w j m := by
  subst ha ha' hb
  simp only [word, Std.Array.set_val_eq]
  rw [getElem!_set _ _ _ hi]
  by_cases h : i.val = j
  · subst h
    rw [ite_eq_left rfl, Std.Array.set_val_eq, getElem!_set _ _ _ (by simpa using hl), getElem!_pos w.val i.val hi]
    simp only [true_and, eq_comm]
  · rw [ite_eq_right h, ite_eq_right (fun e => h e.1.symm)]

theorem lane_spec {N : Usize} (w : Lanes N) (l : Usize) (hl : l.val < N.val) :
    lane w l ⦃ r => r = laneOf w l.val ⦄ := by
  unfold lane
  step*
  subst_vars
  simp [laneOf, word, getElem!_pos, hl]

theorem set_lane_spec {N : Usize} (w : Lanes N) (l : Usize) (a : Lane) (hl : l.val < N.val) :
    set_lane w l a ⦃ r => ∀ m, laneOf r m = if m = l.val then a else laneOf w m ⦄ := by
  unfold set_lane
  step*
  have h0 := word_write hl (by simp) a_post a8_post index_mut_back_post
  have h1 := word_write hl (by simp) a9_post a10_post index_mut_back1_post
  have h2 := word_write hl (by simp) a11_post a12_post index_mut_back2_post
  have h3 := word_write hl (by simp) a13_post a14_post index_mut_back3_post
  have h4 := word_write hl (by simp) a15_post a16_post index_mut_back4_post
  have h5 := word_write hl (by simp) a17_post a18_post index_mut_back5_post
  have h6 := word_write hl (by simp) a19_post a20_post index_mut_back6_post
  have h7 := word_write hl (by simp) a21_post a22_post index_mut_back7_post
  intro m
  simp only [laneOf, h7, h6, h5, h4, h3, h2, h1, h0, UScalar.ofNatCore_val_eq]
  by_cases h : m = l.val
  · simp only [h, and_true, ite_true, Nat.reduceEqDiff, ite_false]
    rw [Std.Array.eq_iff]
    apply List.ext_getElem (by simp)
    intro j hj _
    have : j < 8 := by simpa using hj
    interval_cases j <;> simp [*]
  · simp [h]

/-! ## Loops over the lanes -/

/-- A pass of a loop that takes each lane through `f`. -/
def lanesBody {N : Usize} (f : Lane → Result Lane) (iter : core.ops.range.Range Usize) (w : Lanes N) :
    Result (ControlFlow (core.ops.range.Range Usize × Lanes N) (Lanes N)) := do
  let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some l => do
    let a ← lane w l
    let a ← f a
    let w1 ← set_lane w l a
    ok (cont (iter1, w1))

/-- Block `q` of a batch, a lane's two blocks read by `view`. -/
def batchBlock {N : Usize} (view : Lane → Nat → Quad32) (w : Lanes N) (q : Nat) : Quad32 :=
  view (laneOf w (q / 2)) (q % 2)

theorem lanes_spec {N : Usize} {f : Lane → Result Lane} {F : Quad32 → Quad32} {view view' : Lane → Nat → Quad32}
    (hf : ∀ a, f a ⦃ r => ∀ i < 2, view' r i = F (view a i) ⦄) (w : Lanes N) :
    loop (fun (iter, w) => lanesBody f iter w) ({ start := 0#usize, «end» := N }, w) ⦃ r =>
      ∀ q < 2 * N.val, batchBlock view' r q = F (batchBlock view w q) ⦄ := by
  have : loop (fun (iter, w) => lanesBody f iter w) ({ start := 0#usize, «end» := N }, w) ⦃ r =>
      ∀ l < N.val, ∀ i < 2, view' (laneOf r l) i = F (view (laneOf w l) i) ⦄ := by
    apply loop.spec_decr_nat (fun x => N.val - x.1.start.val)
      (fun x => x.1.start.val ≤ N.val ∧ x.1.end = N ∧
        (∀ l < x.1.start.val, ∀ i < 2, view' (laneOf x.2 l) i = F (view (laneOf w l) i)) ∧
        ∀ l, x.1.start.val ≤ l → laneOf x.2 l = laneOf w l)
    · rintro ⟨it, st⟩ ⟨hs, he, hd, ht⟩
      simp only at hs he hd ht ⊢
      subst he
      unfold lanesBody
      by_cases hlt : it.start.val < it.end.val
      · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
        subst ho
        step with lane_spec st it.start hlt as ⟨a, ha⟩
        step with hf a as ⟨a', ha'⟩
        step with set_lane_spec st it.start a' hlt as ⟨w1, hw1⟩
        refine ⟨by omega, hen, ?_, ?_, by omega⟩
        · intro l hl i hi
          rw [hw1]
          split_ifs with h
          · rw [ha' i hi, ha, h, ht _ le_rfl]
          · exact hd l (by omega) i hi
        · intro l hl
          rw [hw1, ite_eq_right (by omega), ht l (by omega)]
      · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
        subst ho
        simp only [WP.spec_ok]
        exact fun l hl => hd l (by omega)
    · simp
  apply WP.spec_mono this
  intro r hr q hq
  exact hr _ (by omega) _ (by omega)

/-! ## Packing blocks into words -/

theorem batchBlock_word {N : Usize} (w : Lanes N) (q : Nat) :
    batchBlock wordBlock w q = mkfour (word w (q % 2) (q / 2)).bv (word w (2 + q % 2) (q / 2)).bv
      (word w (4 + q % 2) (q / 2)).bv (word w (6 + q % 2) (q / 2)).bv := by
  rcases Nat.mod_two_eq_zero_or_one q with h | h <;> simp [batchBlock, wordBlock, laneOf, h]

/-- A block's little-endian words. -/
private theorem words_block (a : Block) {w0 w1 w2 w3 : BitVec 32}
    (h0 : w0 = BitVec.fromLEBytes [(a.val[0]'(by simp)).bv, (a.val[1]'(by simp)).bv, (a.val[2]'(by simp)).bv, (a.val[3]'(by simp)).bv])
    (h1 : w1 = BitVec.fromLEBytes [(a.val[4]'(by simp)).bv, (a.val[5]'(by simp)).bv, (a.val[6]'(by simp)).bv, (a.val[7]'(by simp)).bv])
    (h2 : w2 = BitVec.fromLEBytes [(a.val[8]'(by simp)).bv, (a.val[9]'(by simp)).bv, (a.val[10]'(by simp)).bv, (a.val[11]'(by simp)).bv])
    (h3 : w3 = BitVec.fromLEBytes [(a.val[12]'(by simp)).bv, (a.val[13]'(by simp)).bv, (a.val[14]'(by simp)).bv, (a.val[15]'(by simp)).bv]) :
    mkfour w0 w1 w2 w3 = loadBytes a.val := by
  have le : ∀ b0 b1 b2 b3 : BitVec 8, ∀ k < 4,
      wbyte (BitVec.fromLEBytes [b0, b1, b2, b3]) k = [b0, b1, b2, b3][k]! := by
    intro b0 b1 b2 b3 k hk
    interval_cases k <;> simp [BitVec.fromLEBytes, wbyte] <;> bv_decide
  subst h0 h1 h2 h3
  apply eq_of_byte_eq
  intro k hk
  rw [byte_mkfour _ _ _ _ hk, loadBytes, byte_leBytesToQuad32 _ hk]
  interval_cases k <;> simp [le] 

private theorem word_make {w : U32} {b0 b1 b2 b3 : U8} {h h'} (e : w.bv = BitVec.cast h (BitVec.fromLEBytes
    ((Std.Array.make 4#usize [b0, b1, b2, b3] h').val.map (·.bv)))) :
    w.bv = BitVec.fromLEBytes [b0.bv, b1.bv, b2.bv, b3.bv] := e

theorem load_spec (N : Usize) (blocks : Slice Block) (hn : blocks.val.length ≤ 2 * N.val) :
    load N blocks ⦃ r => ∀ q < blocks.val.length, batchBlock wordBlock r q = loadBytes blocks.val[q]!.val ⦄ := by
  unfold load load_loop
  apply loop.spec_decr_nat (fun x => blocks.val.length - x.1.start.val)
    (fun x => x.1.start.val ≤ blocks.val.length ∧ x.1.end.val = blocks.val.length ∧
      ∀ q < x.1.start.val, batchBlock wordBlock x.2 q = loadBytes blocks.val[q]!.val)
  · rintro ⟨it, st⟩ ⟨hs, he, hd⟩
    simp only at hs he hd ⊢
    unfold load_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      step*
      have hl : i3.val < N.val := by omega
      have h0 := word_write hl (by simp; omega) a1_post a2_post index_mut_back_post
      have h1 := word_write hl (by simp; omega) a3_post a4_post index_mut_back1_post
      have h2 := word_write hl (by simp; omega) a5_post a6_post index_mut_back2_post
      have h3 := word_write hl (by simp; omega) a7_post a8_post index_mut_back3_post
      have hen' : it'.end.val = it.end.val := by rw [hen]
      refine ⟨by omega, by omega, ?_, by omega⟩
      intro q hq
      rw [batchBlock_word]
      simp only [h3, h2, h1, h0]
      by_cases h : q = it.start.val
      · subst h
        simp (disch := omega) only [ite_eq_left, ite_eq_right]
        rw [getElem!_pos blocks.val _ (by omega), ← a_post]
        apply words_block
        · rw [word_make i1_post, b0_post, b1_post, b2_post, b3_post]
        · rw [word_make i4_post, b4_post, b5_post, b6_post, b7_post]
        · rw [word_make i6_post, b8_post, b9_post, b10_post, b11_post]
        · rw [word_make i8_post, b12_post, b13_post, b14_post, b15_post]
      · simp (disch := omega) only [ite_eq_right]
        rw [← batchBlock_word, hd q (by omega)]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      exact fun q hq => hd q (by omega)
  · simp

private theorem le_bytes (x : BitVec 32) :
    x = BitVec.fromLEBytes [x.toLEBytes[0]!, x.toLEBytes[1]!, x.toLEBytes[2]!, x.toLEBytes[3]!] := by
  simp [BitVec.toLEBytes, BitVec.fromLEBytes]
  bv_decide

/-- A word is what its little-endian bytes read as. -/
private theorem word_bytes {x : U32} {a : Std.Array U8 4#usize} {b0 b1 b2 b3 : U8}
    (h : a.val = x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8)) (h0 : b0 = a.val[0]'(by simp))
    (h1 : b1 = a.val[1]'(by simp)) (h2 : b2 = a.val[2]'(by simp)) (h3 : b3 = a.val[3]'(by simp)) :
    x.bv = BitVec.fromLEBytes [b0.bv, b1.bv, b2.bv, b3.bv] := by
  rw [← getElem!_pos, h] at h0 h1 h2 h3
  subst h0 h1 h2 h3
  have get : ∀ i < 4, (x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8))[i]!.bv = x.bv.toLEBytes[i]! := by
    intro i hi
    have hl : i < x.bv.toLEBytes.length := by simpa [BitVec.toLEBytes_length] using hi
    rw [getElem!_pos _ i (by simpa using hl), getElem!_pos _ i hl, List.getElem_map]
  refine (le_bytes x.bv).trans ?_
  rw [← get 0 (by decide), ← get 1 (by decide), ← get 2 (by decide), ← get 3 (by decide)]

theorem store_spec {N : Usize} (blocks : Slice Block) (w : Lanes N) (hn : blocks.val.length ≤ 2 * N.val) :
    store blocks w ⦃ r => r.val.length = blocks.val.length ∧
      ∀ q < blocks.val.length, loadBytes r.val[q]!.val = batchBlock wordBlock w q ⦄ := by
  unfold store store_loop
  apply loop.spec_decr_nat (fun x => blocks.val.length - x.1.start.val)
    (fun x => x.1.start.val ≤ blocks.val.length ∧ x.1.end.val = blocks.val.length ∧
      x.2.val.length = blocks.val.length ∧
      ∀ q < x.1.start.val, loadBytes x.2.val[q]!.val = batchBlock wordBlock w q)
  · rintro ⟨it, st⟩ ⟨hs, he, hl, hd⟩
    simp only at hs he hl hd ⊢
    unfold store_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      step*
      have hen' : it'.end.val = it.end.val := by rw [hen]
      refine ⟨by omega, by omega, by simp [*], ?_, by omega⟩
      intro q hq
      rw [s_post, Slice.set_val_eq, getElem!_set _ _ _ (by omega)]
      split_ifs with h
      · subst h
        rw [batchBlock_word]
        symm
        have r : ∀ j (hj : j < 8), (w.val[j]'(by simpa using hj)).val[i2.val]'(by simp; omega) = word w j (it.start.val / 2) := by
          intro j hj
          rw [word, getElem!_pos w.val j (by simpa using hj), getElem!_pos _ _ (by simp; omega)]
          simp only [i2_post]
        apply words_block
        · rw [← r _ (by omega)]
          simp only [← i1_post, ← a_post, ← i3_post]
          exact word_bytes a1_post b0_post b1_post b2_post b3_post
        · rw [← r _ (by omega)]
          simp only [← i1_post, ← i4_post, ← a2_post, ← i5_post]
          exact word_bytes a3_post b4_post b5_post b6_post b7_post
        · rw [← r _ (by omega)]
          simp only [← i1_post, ← i6_post, ← a4_post, ← i7_post]
          exact word_bytes a5_post b8_post b9_post b10_post b11_post
        · rw [← r _ (by omega)]
          simp only [← i1_post, ← i8_post, ← a6_post, ← i9_post]
          exact word_bytes a7_post b12_post b13_post b14_post b15_post
      · exact hd q (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      exact ⟨hl, fun q hq => hd q (by omega)⟩
  · simp

end rind.x86_64.low.x86_64.aes_nohw
