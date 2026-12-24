module
public import Rind.X86_64.AesNohwKey
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow rind.vale rind.simd rind.modes
set_option linter.dupNamespace false

/-! # Blocks, and chunks of a pass's most blocks, for the bitsliced modes -/

namespace rind.x86_64.low.x86_64.aes_nohw
open rind.x86_64.aes.low.x86_64.aes_nohw

theorem byte_load (a : Block) {i : Nat} (hi : i < 16) : byte (loadBytes a.val) i = a.val[i]!.bv := by
  rw [loadBytes, byte_leBytesToQuad32 _ hi, getElem!_bvs _ (by simpa using hi)]

theorem xor_block_spec (a b : Block) : xor_block a b ⦃ r => loadBytes r.val = loadBytes a.val ^^^ loadBytes b.val ⦄ := by
  have : xor_block a b ⦃ r => ∀ i < 16, r.val[i]!.bv = a.val[i]!.bv ^^^ b.val[i]!.bv ⦄ := by
    unfold xor_block xor_block_loop
    apply loop.spec_decr_nat (fun x => 16 - x.1.start.val)
      (fun x => x.1.start.val ≤ 16 ∧ x.1.end.val = 16 ∧
        (∀ i < x.1.start.val, x.2.val[i]!.bv = a.val[i]!.bv ^^^ b.val[i]!.bv) ∧
        ∀ i, x.1.start.val ≤ i → x.2.val[i]! = a.val[i]!)
    · rintro ⟨it, st⟩ ⟨hs, he, hd, ht⟩
      simp only at hs he hd ht ⊢
      unfold xor_block_loop.body
      by_cases hlt : it.start.val < it.end.val
      · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
        subst ho
        step as ⟨x, hx⟩
        step as ⟨y, hy⟩
        simp only [lift, bind_ok]
        step as ⟨a', ha'⟩
        have hen' : it'.end.val = it.end.val := by rw [hen]
        refine ⟨by omega, by omega, ?_, ?_, by omega⟩
        · intro i hi
          rw [ha', Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega)]
          split_ifs with e
          · subst e
            rw [← ht _ le_rfl, getElem!_pos st.val _ (by simp; omega), getElem!_pos b.val _ (by simp; omega), ← hy, ← hx]
            rfl
          · exact hd i (by omega)
        · intro i hi
          rw [ha', Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega), ite_eq_right (by omega), ht i (by omega)]
      · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
        subst ho
        simp only [WP.spec_ok]
        exact fun i hi => hd i (by omega)
    · simp
  apply WP.spec_mono this
  intro r hr
  apply eq_of_byte_eq
  intro i hi
  rw [byte_xor, byte_load _ hi, byte_load _ hi, byte_load _ hi, hr i hi]

/-- Block `n * c + i` of a chunked message is block `i` of chunk `c`. -/
theorem getElem!_chunks {n : Usize} (hn : 0 < n.val) (cs : List (Std.Array Block n)) (t : List Block) {q : Nat} :
    (cs.flatMap (·.val) ++ t)[q]! =
      if q < n.val * cs.length then cs[q / n.val]!.val[q % n.val]! else t[q - n.val * cs.length]! := by
  induction cs generalizing q with
  | nil => simp
  | cons c cs ih =>
    have hc : c.val.length = n.val := c.property
    have hm : n.val * (cs.length + 1) = n.val * cs.length + n.val := Nat.mul_succ _ _
    rw [List.flatMap_cons, List.append_assoc]
    by_cases h : q < n.val
    · rw [ite_eq_left (by rw [List.length_cons, hm]; omega), List.getElem!_eq_getElem?_getD,
        List.getElem?_append_left (by omega), Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
      simp [List.getElem!_eq_getElem?_getD]
    · obtain ⟨p, rfl⟩ : ∃ p, q = p + n.val := ⟨q - n.val, by omega⟩
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), hc, Nat.add_sub_cancel,
        ← List.getElem!_eq_getElem?_getD, ih, Nat.add_div_right _ hn, Nat.add_mod_right, List.length_cons, hm,
        show p + n.val - (n.val * cs.length + n.val) = p - n.val * cs.length by omega]
      simp only [List.getElem!_cons_succ,
        show p + n.val < n.val * cs.length + n.val ↔ p < n.val * cs.length by omega]

theorem length_chunks {n : Usize} (cs : List (Std.Array Block n)) (t : List Block) :
    (cs.flatMap (·.val) ++ t).length = n.val * cs.length + t.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.flatMap_cons, List.append_assoc, List.length_append, ih, List.length_cons, Nat.mul_succ, c.property]
    omega

/-- `as_chunks_mut` splits a message into chunks and a tail of fewer blocks. -/
theorem chunks_spec {n : Usize} (hn : 0 < n.val) (blocks : Slice Block) :
    core.slice.Slice.as_chunks_mut n blocks ⦃ p back =>
      p.1.val.flatMap (·.val) ++ p.2.val = blocks.val ∧ p.2.val.length < n.val ∧
      ∀ c t, n.val * c.val.length + t.val.length = blocks.val.length → (back (c, t)).val = c.val.flatMap (·.val) ++ t.val ⦄ := by
  apply WP.spec_mono (as_chunks_mut_spec n (by omega) blocks)
  rintro ⟨⟨c, t⟩, back⟩ ⟨h1, h2, h3, h4⟩
  simp only at h1 h2 h3 h4
  have hc : c.val.length = blocks.val.length / n.val := h1
  have ht : t.val = blocks.val.drop (blocks.val.length / n.val * n.val) := h3
  have hm := Nat.div_add_mod blocks.val.length n.val
  have hl := Nat.mod_lt blocks.val.length hn
  have hcm := Nat.mul_comm (blocks.val.length / n.val) n.val
  refine ⟨?_, ?_, fun c' t' hl => h4 c' t' (by rw [length_chunks, hl]; exact blocks.property)⟩
  · show c.val.flatMap (·.val) ++ t.val = blocks.val
    apply List.ext_getElem (by rw [length_chunks, hc, ht, List.length_drop]; omega)
    intro q h h'
    rw [← getElem!_pos, ← getElem!_pos, getElem!_chunks hn]
    split_ifs with e
    · have hq : q / n.val < c.val.length := Nat.div_lt_of_lt_mul e
      have hd : q / n.val * n.val + q % n.val = q := by rw [Nat.mul_comm]; exact Nat.div_add_mod q n.val
      rw [getElem!_pos c.val (q / n.val) hq, h2 _ hq]
      simp [List.getElem!_eq_getElem?_getD, Nat.mod_lt _ hn, hd]
    · simp only [ht, List.getElem!_eq_getElem?_getD, List.getElem?_drop]
      rw [hc] at e ⊢
      rw [show blocks.val.length / n.val * n.val + (q - n.val * (blocks.val.length / n.val)) = q by omega]
  · simp only [ht, List.length_drop]
    omega

end rind.x86_64.low.x86_64.aes_nohw
