module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.BlockSpec
public import Rind.Argon2.Mixing
public import Rind.Loop
@[expose] public section
open Aeneas Aeneas.Std Result rind.Loop

namespace Rind.Argon2
open rind.argon2 rind.argon2.low.generic.argon2

private theorem xor_loop_spec (x y dst : Argon2Block) :
    xor_blocks_loop ⟨0#usize, 128#usize⟩ x y dst ⦃ r => r = low.argon2Xor x y ⦄ := by
  unfold xor_blocks_loop
  apply range_loop' 128 (fun k p => p.1 = x ∧ p.2.1 = y ∧
    ∀ j < k, p.2.2.val[j]! = x.val[j]! ^^^ y.val[j]!)
    _ _ _ _ _ rfl (by simp) (by simp)
  rintro it ⟨a, b, r⟩ he hs ⟨ha, hb, hr⟩
  simp only at ha hb hr ⊢
  subst a b
  unfold xor_blocks_loop.body
  by_cases hlt : it.start.val < it.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec it hlt as ⟨o, it', ho, hi, hend⟩
    subst ho
    simp only [lift, bind_ok]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨next, hn⟩
    refine ⟨by rw [hend, he], hi, by omega, ?_⟩
    intro j hj
    rw [hn, Array.set_val_eq]
    by_cases h : it.start.val = j
    · subst j
      rw [getElem!_set_self _ _ _ (by simp; omega), hu, hv, ← getElem!_pos x.val, ← getElem!_pos y.val]
    · rw [getElem!_set_ne _ _ _ _ h, hr j (by omega)]
  · step with core.iter.range.IteratorRange.next_Usize_none_spec it (by omega) as ⟨o, _, ho, _⟩
    subst ho
    simp only [WP.spec_ok]
    apply Std.Array.ext
    rw [low.argon2Xor, Array.make_val]
    apply List.ext_getElem (by simp)
    intro j hj hj'
    rw [← getElem!_pos r.val j hj, hr j (by simp at hj; omega),
      List.getElem_zipWith, ← getElem!_pos x.val, ← getElem!_pos y.val]

theorem xor_blocks_spec (x y : Argon2Block) : xor_blocks x y ⦃ r => r = low.argon2Xor x y ⦄ :=
  xor_loop_spec x y _

theorem permute_row_spec (b : Argon2Block) (r : Usize) (hr : r.val < 8) :
    permute_row b r ⦃ next => next = rowStep b r.val ⦄ := by
  simp only [permute_row, lift, bind_ok, Array.to_slice_mut]
  step as ⟨start, hs⟩
  step as ⟨stop, he⟩
  step as ⟨src, hsrc, hl⟩
  step as ⟨copied, hc⟩
  have hv : (Array.repeat 16#usize 0#u64).from_slice copied = row b r.val := by
    apply Std.Array.ext
    have hlen : copied.val.length = 16 := by rw [hc]; change src.length = 16; omega
    rw [Array.from_slice_val _ _ hlen, hc, hsrc, Array.val_to_slice, List.slice,
      he, Nat.add_sub_cancel_left, hs, row, Array.make_val]
    apply List.ext_getElem (by simp; omega)
    intro j hj hj'
    rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn, ← getElem!_pos b.val]
  rw [hv, permute16_spec, bind_ok]
  step as ⟨_, _⟩
  step as ⟨dst, back, _, _, hb⟩
  step as ⟨written, hw⟩
  apply Std.Array.ext
  rw [hb, hw, Array.val_to_slice, hs, rowStep, Array.setSlice!_val]

private theorem gather_spec (b : Argon2Block) (c : Usize) (hc : c.val < 8) (v : State) :
    permute_column_loop0 ⟨0#usize, 16#usize⟩ b c v ⦃ r => r = column b c.val ⦄ := by
  unfold permute_column_loop0
  apply range_loop' 16 (fun k x => ∀ j < k, x.val[j]! = (column b c.val).val[j]!)
    _ _ _ _ _ rfl (by simp) (by simp)
  intro it x he hs hx
  unfold permute_column_loop0.body
  by_cases hlt : it.start.val < it.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec it hlt as ⟨o, it', ho, hi, hend⟩
    subst ho
    simp only
    step as ⟨pair, hp⟩
    step as ⟨low, hl⟩
    have hl' : low.val = it.start.val % 2 := by rw [hl, UScalar.val_and]; exact Nat.and_one_is_mod _
    step as ⟨offset, hoff⟩
    step as ⟨r, hr⟩
    step as ⟨base, hb⟩
    step as ⟨idx, hidx⟩
    step as ⟨w, hw⟩
    step as ⟨next, hn⟩
    refine ⟨by rw [hend, he], hi, by omega, ?_⟩
    intro j hj
    rw [hn, Array.set_val_eq]
    by_cases h : it.start.val = j
    · subst j
      have hpos : idx.val = 16 * (it.start.val / 2) + 2 * c.val + it.start.val % 2 := by omega
      rw [getElem!_set_self _ _ _ (by simp; omega), column, Array.make_val,
        getElem!_pos _ _ (by simp; omega), List.getElem_ofFn, hw, ← getElem!_pos b.val, hpos]
    · rw [getElem!_set_ne _ _ _ _ h, hx j (by omega)]
  · step with core.iter.range.IteratorRange.next_Usize_none_spec it (by omega) as ⟨o, _, ho, _⟩
    subst ho
    simp only [WP.spec_ok]
    apply Std.Array.ext
    apply List.ext_getElem (by simp)
    intro j hj hj'
    rw [← getElem!_pos x.val j hj, ← getElem!_pos (column b c.val).val j hj']
    exact hx j (by simp at hj; omega)

private theorem scatter_spec (b : Argon2Block) (c : Usize) (hc : c.val < 8) (v : State) :
    permute_column_loop1 ⟨0#usize, 16#usize⟩ b c v ⦃ r => r = putColumn b c.val v ⦄ := by
  unfold permute_column_loop1
  apply range_loop' 16 (fun k x => ∀ j < 128, x.val[j]! =
    if j % 16 / 2 = c.val ∧ 2 * (j / 16) + j % 2 < k then v.val[2 * (j / 16) + j % 2]! else b.val[j]!)
    _ _ _ _ _ rfl (by simp) (by simp)
  intro it x he hs hx
  unfold permute_column_loop1.body
  by_cases hlt : it.start.val < it.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec it hlt as ⟨o, it', ho, hi, hend⟩
    subst ho
    simp only
    step as ⟨w, hw⟩
    step as ⟨pair, hp⟩
    step as ⟨low, hl⟩
    have hl' : low.val = it.start.val % 2 := by rw [hl, UScalar.val_and]; exact Nat.and_one_is_mod _
    step as ⟨offset, hoff⟩
    step as ⟨r, hr⟩
    step as ⟨base, hb⟩
    step as ⟨idx, hidx⟩
    step as ⟨next, hn⟩
    refine ⟨by rw [hend, he], hi, by omega, ?_⟩
    intro j hj
    rw [hn, Array.set_val_eq]
    by_cases h : idx.val = j
    · rw [← h, getElem!_set_self _ _ _ (by simp; omega), ite_eq_left (by omega),
        hw, ← getElem!_pos v.val, show 2 * (idx.val / 16) + idx.val % 2 = it.start.val by omega]
    · rw [getElem!_set_ne _ _ _ _ h, hx j hj]
      split_ifs <;> first | rfl | omega
  · step with core.iter.range.IteratorRange.next_Usize_none_spec it (by omega) as ⟨o, _, ho, _⟩
    subst ho
    simp only [WP.spec_ok]
    apply Std.Array.ext
    rw [putColumn, Array.make_val]
    apply List.ext_getElem (by rw [List.length_ofFn]; simp)
    intro j hj hj'
    have h128 : j < 128 := by simpa using hj
    rw [← getElem!_pos x.val j hj, hx j h128, List.getElem_ofFn]
    simp only [show 2 * (j / 16) + j % 2 < it.start.val by omega, and_true]

theorem permute_column_spec (b : Argon2Block) (c : Usize) (hc : c.val < 8) :
    permute_column b c ⦃ r => r = columnStep b c.val ⦄ := by
  unfold permute_column
  step with gather_spec b c hc _ as ⟨v, hv⟩
  rw [hv, permute16_spec, bind_ok]
  exact scatter_spec b c hc _

-- Both outer loops run the same iterator over eight lines.
private theorem lines_spec (f : Argon2Block → Usize → Result Argon2Block)
    (stepLine : Argon2Block → Nat → Argon2Block)
    (hf : ∀ b i, i.val < 8 → f b i ⦃ next => next = stepLine b i.val ⦄)
    (b : Argon2Block) :
    loop (fun (it, x) => do
      let (o, it') ← core.iter.range.IteratorRange.next core.iter.range.StepUsize it
      match o with
      | none => ok (.done x)
      | some i =>
        let next ← f x i
        ok (.cont (it', next))) (⟨0#usize, 8#usize⟩, b)
      ⦃ r => r = (List.range 8).foldl stepLine b ⦄ := by
  apply range_loop 8 (fun k x => x = (List.range k).foldl stepLine b)
    _ _ _ _ rfl (by simp) (by simp)
  intro it x he hs hx
  by_cases hlt : it.start.val < it.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec it hlt as ⟨o, it', ho, hi, hend⟩
    subst ho
    simp only
    step with hf x it.start (by omega) as ⟨next, hn⟩
    refine ⟨by rw [hend, he], hi, by omega, ?_⟩
    rw [hi, List.range_succ, List.foldl_append, ← hx, hn]
    rfl
  · step with core.iter.range.IteratorRange.next_Usize_none_spec it (by omega) as ⟨o, _, ho, _⟩
    subst ho
    simp only [WP.spec_ok]
    rwa [show it.start.val = 8 by omega] at hx

theorem permute_block_spec (b : Argon2Block) : permute_block b ⦃ r => r = permuteBlock b ⦄ := by
  unfold permute_block
  apply WP.spec_bind (lines_spec permute_row rowStep permute_row_spec b)
  rintro _ rfl
  exact lines_spec permute_column columnStep permute_column_spec _

/-! The borrowed output selects one of two extracted loops. The write-only
destination can start with any contents, as `compress_set_spec` shows.

```rust
pub(crate) fn argon2_compress(x: &Argon2Block, y: &Argon2Block, out: Argon2Out<'_>) {
    let (q, r) = compress_block(x, y);
    match out {
        Argon2Out::Set(out) => compress_set(&q, &r, out),
        Argon2Out::Xor(out) => compress_xor(&q, &r, out),
    }
}

```
-/
def portableCompress (x y : Argon2Block) (out : Option Argon2Block) : Result Argon2Block := do
  let (q, r) ← compress_block x y
  match out with
  | none => compress_set q r Argon2Block.ZERO
  | some old => compress_xor q r old

-- With write_word modeled by Array.update, the extracted Set loop is
-- definitionally the same loop that constructs the input XOR.
private theorem compress_set_spec (q r dst : Argon2Block) :
    compress_set q r dst ⦃ b => b = low.argon2Xor q r ⦄ :=
  xor_loop_spec q r dst

private theorem compress_xor_spec (x y old : Argon2Block) :
    compress_xor x y old ⦃ b => b = low.argon2Xor old (low.argon2Xor x y) ⦄ := by
  unfold compress_xor compress_xor_loop
  apply range_loop' 128 (fun k p => p.1 = x ∧ p.2.1 = y ∧ ∀ j < 128, p.2.2.val[j]! =
    if j < k then old.val[j]! ^^^ (x.val[j]! ^^^ y.val[j]!) else old.val[j]!)
    _ _ _ _ _ rfl (by simp) (by simp)
  rintro it ⟨a, b, acc⟩ he hs ⟨ha, hb, hacc⟩
  simp only at ha hb hacc ⊢
  subst a b
  unfold compress_xor_loop.body
  by_cases hlt : it.start.val < it.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec it hlt as ⟨o, it', ho, hi, hend⟩
    subst ho
    simp only [lift, bind_ok]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    step as ⟨next, hn⟩
    refine ⟨by rw [hend, he], hi, by omega, ?_⟩
    intro j hj
    rw [hn, Array.set_val_eq]
    by_cases h : it.start.val = j
    · subst j
      rw [getElem!_set_self _ _ _ (by simp; omega), ite_eq_left (by omega),
        hu, hv, hw, ← getElem!_pos x.val, ← getElem!_pos y.val, ← getElem!_pos acc.val,
        hacc _ hj, ite_eq_right (by omega)]
    · rw [getElem!_set_ne _ _ _ _ h, hacc j hj]
      split_ifs <;> first | rfl | omega
  · step with core.iter.range.IteratorRange.next_Usize_none_spec it (by omega) as ⟨o, _, ho, _⟩
    subst ho
    simp only [WP.spec_ok]
    apply Std.Array.ext
    simp only [low.argon2Xor, Array.make_val]
    apply List.ext_getElem (by simp)
    intro j hj hj'
    have hj128 : j < 128 := by simpa using hj
    rw [← getElem!_pos acc.val j hj, hacc j hj128, ite_eq_left (by omega),
      List.getElem_zipWith, List.getElem_zipWith, ← getElem!_pos old.val, ← getElem!_pos x.val,
      ← getElem!_pos y.val]

/-- Both writes of the scalar kernel implement RFC 9106 §3.5. -/
theorem scalar_compress_spec (x y : Argon2Block) (out : Option Argon2Block) :
    portableCompress x y out ⦃ r => r = match out with
      | none => blockG x y
      | some old => low.argon2Xor old (blockG x y) ⦄ := by
  unfold portableCompress compress_block Argon2Block.Insts.CoreCloneClone.clone
  simp only [Std.bind_assoc]
  step with xor_blocks_spec x y as ⟨r, hr⟩
  step with core.array.CloneArray.clone_spec core.clone.CloneU64 r (fun _ _ => rfl) as ⟨q, hq⟩
  subst q
  step with permute_block_spec r as ⟨p, hp⟩
  subst p r
  cases out with
  | none => exact compress_set_spec _ _ _
  | some old => exact compress_xor_spec _ _ old

/-- The scalar kernel, as `Argon2Kernel::new` selects it. -/
def portableKernel : low.Argon2Kernel where
  compress := portableCompress
  G := blockG
  correct x y out := by
    have h := scalar_compress_spec x y out
    cases hm : portableCompress x y out with
    | ret r => rw [hm, WP.spec_ok] at h; exact congrArg ok h
    | vis e k => rw [hm] at h; exact absurd h (by simp [WP.spec_vis])
    | div => rw [hm] at h; exact absurd h (by simp [WP.spec_div])

end Rind.Argon2
