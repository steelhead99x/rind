module
public import Rind.Armv7.Poly1305State
@[expose] public section

open Aeneas Aeneas.Std Result
namespace rind.armv7.poly1305
open low.arm.poly1305_arm

/-- Consume complete pairs and keep the remainder for the final multiplication. -/
private def absorbStore (s : Poly1305Neon) (input : Slice U8) : Result Poly1305Neon := do
  let (rest,h) ← absorb_blocks s.h s.precomp input
  let empty ← core.slice.Slice.is_empty rest
  if empty then ok { s with h } else do
    let (dst,back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) s.buf { «end» := rest.len }
    let filled ← core.slice.Slice.copy_from_slice core.marker.CopyU8 dst rest
    ok { s with h, buf := back filled, buf_used := rest.len }

private theorem absorbStore_spec (key msg : List U8) (s : Poly1305Neon) (pos : Nat)
    (input : Slice U8) (inputVal : input.val = msg.drop (32*pos)) (more : 0 < input.val.length)
    (keyLane : ∀ i, (lane s.r i).Bounded 26 ∧ (lane s.r i).value = multiplier key)
    (table : powers s.precomp (multiplier key)) (pad : s.key.val = key.drop 16)
    (bound : ∀ i, (lane s.h i).Bounded 28)
    (lanes : represents (multiplier key) (msg.map U8.bv) pos (lane s.h 0).value (lane s.h 1).value) :
    absorbStore s input ⦃ out => StateFor key msg out ⦄ := by
  have ilen : input.val.length = msg.length-32*pos := by simp [inputVal]
  have count : pos+bufferedPairs input.val.length = bufferedPairs msg.length := by
    unfold bufferedPairs; omega
  have rem : 0 < input.val.length-32*bufferedPairs input.val.length ∧
      input.val.length-32*bufferedPairs input.val.length ≤ 32 := by unfold bufferedPairs; omega
  unfold absorbStore
  step with absorb_slice_spec (multiplier key) (msg.map U8.bv) pos s.h s.precomp input
    (by simp [inputVal,List.map_drop]) table bound lanes as ⟨rest,h,hr,hb,hl⟩
  have bl : rest.val.length = input.val.length-32*bufferedPairs input.val.length := by simp [hr]
  have suffix : rest.val = msg.drop (32*bufferedPairs msg.length) := by
    rw [← count,Nat.mul_add,← List.drop_drop,← inputVal,hr]
  step as ⟨empty,hempty⟩
  have non : empty = false := by
    cases empty <;> simp_all [Slice.length]; omega
  rw [non]
  simp only [Bool.false_eq_true, ↓reduceIte]
  step with Array.index_mut_SliceIndexRangeToUsizeSlice s.buf { «end» := rest.len } (by scalar_tac)
    as ⟨dst,back,_,hlen,hback⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ dst rest (by rw [hlen]; simp) as ⟨filled,hf⟩
  refine ⟨keyLane,table,pad,hb,count ▸ hl,?_,?_,?_⟩
  · simp only [Slice.len_val,Slice.length,bl]; omega
  · rw [hf,hback]
    have bufLen : s.buf.val.length = 32 := s.buf.property
    simpa [Slice.len_val,Slice.length,suffix] using
      rind.spec.take_setSlice! s.buf.val rest.val 0 (by omega)
  · intro nil
    simp_all

private theorem absorbStore_empty (s : Poly1305Neon) (input : Slice U8) (empty : input.val = []) :
    absorbStore s input = ok s := by
  unfold absorbStore
  rw [absorb_short _ _ _ (by simp [empty])]
  simp [bind_ok,core.slice.Slice.is_empty,Slice.len,Slice.length,empty]


private theorem block_append_pair (pair tail : List (BitVec 8)) (hp : pair.length = 32)
    (j : Nat) (hj : j < 2) : block (pair++tail) j = block pair j := by
  simp only [block,List.drop_append_of_le_length (show 16*j ≤ pair.length by omega),
    List.take_append_of_le_length (show 16 ≤ (pair.drop (16*j)).length by simp; omega)]

/-- The streaming update preserves the accumulator and the unconsumed
suffix across every split, including empty chunks and full buffers. -/
theorem update_spec (key msg : List U8) (s : Poly1305Neon) (input : Slice U8)
    (hs : StateFor key msg s) :
    s.add_bytes input ⦃ out => StateFor key (msg ++ input.val) out ⦄ := by
  let n := bufferedPairs msg.length
  let allBytes := msg ++ input.val
  have used : s.buf_used.val = msg.length - 32*n := hs.used
  have before : 32*n ≤ msg.length := by dsimp [n,bufferedPairs]; omega
  have limit : s.buf_used.val ≤ 32 := by dsimp [n,bufferedPairs] at used; omega
  have len : s.buf.val.length = 32 := s.buf.property
  have alen : allBytes.length = msg.length + input.val.length := List.length_append
  have pre := represents_append hs.lanes (by simpa using before) (input.val.map U8.bv)
  have start : represents (multiplier key) (allBytes.map U8.bv) n
      (lane s.h 0).value (lane s.h 1).value := by simpa [allBytes] using pre
  unfold Poly1305Neon.add_bytes
  split
  · rename_i nonempty
    have pos : 0 < s.buf_used.val := by scalar_tac
    simp only [lift,bind_ok]
    step as ⟨free,hfree⟩
    set todo := core.cmp.impls.OrdUsize.min free input.len
    have amount : todo.val = min (32-s.buf_used.val) input.val.length := by simp only [todo,core.cmp.impls.OrdUsize.min_val,hfree]; scalar_tac
    step as ⟨head,rest,lh,lr,hh,hr⟩
    step as ⟨used',hu⟩
    have newUsed : used'.val = s.buf_used.val + todo.val := hu
    have room : used'.val ≤ 32 := by omega
    step with Array.index_mut_SliceIndexRangeUsizeSlice.step s.buf
      ⟨s.buf_used,used'⟩ (by scalar_tac) (by scalar_tac) as ⟨dst,back,_,hlen,hback⟩
    step with core.slice.Slice.copy_from_slice.step_spec _ dst head (by rw [hlen,lh]; omega) as ⟨filled,hfilled⟩
    rw [hfilled]
    let a := back head
    have headLen : head.val.length = todo.val := lh
    have bl : a.val.take used'.val = msg.drop (32*n) ++ head.val := by
      dsimp [a]
      rw [hback,newUsed,← headLen,rind.spec.take_setSlice! _ _ _ (by omega), hs.buf]
    have fullSuffix : a.val.take used'.val ++ rest.val = allBytes.drop (32*n) := by
      unfold allBytes
      rw [List.drop_append_of_le_length before,bl,List.append_assoc,hh,hr,List.take_append_drop]
    have kept (empty : rest.val = []) :
        StateFor key allBytes {s with buf := a, buf_used := used'} := by
      have total : allBytes.length = 32*n+used'.val := by
        have lens := congrArg List.length fullSuffix
        have la : a.val.length = 32 := a.property
        simp [empty,la, Nat.min_eq_left room,alen] at lens
        omega
      have pairs : bufferedPairs allBytes.length = n := by
        unfold bufferedPairs; omega
      refine ⟨hs.keyLane,hs.table,hs.pad,hs.bound,pairs ▸ start,?_,?_,?_⟩
      · dsimp only; rw [pairs]; omega
      · dsimp only; simpa [empty,pairs] using fullSuffix
      · intro nil; have neg : allBytes.length = 0 := by rw [nil]; rfl
        omega
    split
    · rename_i full
      have u32 : used'.val = 32 := by scalar_tac
      step as ⟨empty,he⟩
      split
      · have restNil : rest.val = [] := List.length_eq_zero_iff.mp (by simp_all [Slice.length])
        change absorbStore {s with buf := a,buf_used := used'} rest ⦃ _ => _ ⦄
        rw [absorbStore_empty _ _ restNil]; simpa using kept restNil
      · have more : 0 < rest.val.length := by simp_all [Slice.length]; omega
        have avlen : a.val.length = 32 := a.property
        have splitAt : a.val ++ rest.val = allBytes.drop (32*n) := by
          simpa only [u32, List.take_of_length_le (by omega : a.val.length ≤ 32)] using fullSuffix
        have afterPair : rest.val = allBytes.drop (32*(n+1)) := by
          have eq := congrArg (List.drop 32) splitAt
          simpa [avlen,List.drop_append,List.drop_drop,Nat.mul_add] using eq
        step as ⟨y,hy⟩
        step with mul_square s.h y (multiplier key) hs.bound (square_table s key msg hs y hy) as ⟨h,mul⟩
        step with decode_slice s.c a.to_slice (by simp [Std.Array.to_slice,avlen]) as ⟨c,b,c0,c1⟩
        have atPair (j : Nat) (hj : j < 2) :
            block (a.val.map U8.bv) j = block (allBytes.map U8.bv) (2*n+j) := by
          rw [← block_drop,← List.map_drop,← splitAt,List.map_append,
            block_append_pair _ _ (by simp [avlen]) _ hj]
        rw [ite_eq_right (by simp [Std.Array.to_slice])] at c1
        simp [Std.Array.to_slice] at c0 c1
        change (lane c 0).value = block (a.val.map U8.bv) 0 at c0
        change (lane c 1).value = block (a.val.map U8.bv) 1 at c1
        step with add_pair_spec h c (fun i => (mul i).1.weaken (by decide))
          (fun i => (b i).weaken (by decide)) as ⟨h',c',add⟩
        have vals (i : Fin 2) : (lane h' i).value = (lane h i).value + (lane c i).value := by
          rw [add,Limbs.plus_value]
        have lane0 := (mul 0).2.add_right (lane c 0).value
        have lane1 := (mul 1).2.add_right (lane c 1).value
        rw [← vals,c0] at lane0
        rw [← vals,c1] at lane1
        have next := represents_pair start (lane0.trans (by rw [atPair 0 (by decide),Nat.add_zero]))
          (lane1.trans (by rw [atPair 1 (by decide)]))
        change absorbStore {s with h := h', c := c', buf := a,buf_used := 0#usize} rest ⦃ _ => _ ⦄
        apply absorbStore_spec key allBytes {s with h := h', c := c', buf := a,buf_used := 0#usize} (n+1) rest afterPair more hs.keyLane hs.table hs.pad _ next
        change ∀ i, (lane h' i).Bounded 28
        intro i; rw [add]; exact Limbs.plus_bound (mul i).1 ((b i).weaken (by decide))
    · have under : used'.val < 32 := by scalar_tac
      have restNil : rest.val = [] := by rw [hr,List.drop_eq_nil_iff]; omega
      change absorbStore {s with buf := a,buf_used := used'} rest ⦃ _ => _ ⦄
      rw [absorbStore_empty _ _ restNil]; simpa using kept restNil
  · have zero : s.buf_used.val = 0 := by scalar_tac
    have msgNil : msg = [] := List.length_eq_zero_iff.mp (by dsimp [n,bufferedPairs] at used; omega)
    change absorbStore s input ⦃ _ => _ ⦄
    by_cases empty : input.val = []
    · rw [absorbStore_empty _ _ empty]; simpa [empty] using hs
    · have more : 0 < input.val.length := List.length_pos_iff.mpr empty
      apply absorbStore_spec _ _ _ n _ _ more hs.keyLane hs.table hs.pad hs.bound start
      simp [allBytes,n,msgNil,bufferedPairs]

end rind.armv7.poly1305
