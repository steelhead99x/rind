module
public import Rind.X86_64.SlhDsaAddress
public import Rind.X86_64.SlhDsaDigits
public import Rind.X86_64.SlhDsaHash
public import Rind.SlhDsaChainOrder
import Rind.Bytes
@[expose] public section

/-! WOTS+ public keys from signatures, `wots_pk_from_sig`, against FIPS 205's
algorithm 8.

rind hashes the chains in groups of lanes, longest first: a counting sort
orders them by the steps each takes (`chainOrder.pos`), and each group drops
its shortest chain as it finishes. -/

open Aeneas Aeneas.Std Result rind.spec.slhdsa rind.spec.slhdsa.chainOrder

namespace rind.x86_64.SlhDsaChains

open mid.slhdsa SlhDsaAddress SlhDsaDigits SlhDsaHash

private theorem lift_eq_spec {α : Type} (x : α) : lift x ⦃ y => y = x ⦄ := by
  simp only [lift, WP.spec_ok]

theorem get_set {α : Type} [Inhabited α] (l : List α) (i j : Nat) (x : α) (hi : i < l.length) :
    (l.set i x)[j]! = if j = i then x else l[j]! := by
  split_ifs with h
  · subst h
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hi, Option.getD_some]
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h),
      ← List.getElem!_eq_getElem?_getD]

private theorem w_usize : (UScalar.cast .Usize mid.slhdsa.W).val = 16 := by
  simp [mid.slhdsa.W, UScalar.cast_val_eq]
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

/-! ## The counting sort -/

/-- The steps each chain takes, `w - 1` less its start. -/
private theorem steps_loop_spec (start : Std.Array U8 67#usize) (L : Nat) (hL : L ≤ 67)
    (hs : ∀ c < L, start.val[c]!.val ≤ 15) (iter : core.ops.range.Range Usize)
    (steps : Std.Array U8 67#usize) (he : iter.end.val = L) (hi : iter.start.val ≤ L)
    (hst : ∀ c < iter.start.val, steps.val[c]!.val = 15 - start.val[c]!.val) :
    mid.slhdsa.wots_pk_from_sig_loop0 iter start steps ⦃ r =>
      ∀ c < L, r.val[c]!.val = 15 - start.val[c]!.val ⦄ := by
  unfold mid.slhdsa.wots_pk_from_sig_loop0
  apply loop.spec_decr_nat (fun x => L - x.1.start.val)
    (fun x => x.1.end.val = L ∧ x.1.start.val ≤ L ∧
      ∀ c < x.1.start.val, x.2.val[c]!.val = 15 - start.val[c]!.val)
  · rintro ⟨it, st⟩ ⟨he', hi', hst'⟩
    simp only at he' hi' hst' ⊢
    unfold mid.slhdsa.wots_pk_from_sig_loop0.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, next, ho, hk, hEnd⟩
      subst o
      have hc : it.start.val < L := by omega
      have hstl : it.start.val < start.val.length := by rw [start.property]; simp; omega
      have hstl' : it.start.val < st.val.length := by rw [st.property]; simp; omega
      step as ⟨i, hi⟩
      have hi16 : i.val = 16 := by simp [hi, mid.slhdsa.W, UScalar.cast_val_eq]
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      have hi2' : i2.val = start.val[it.start.val]!.val := by
        rw [hi2, getElem!_pos start.val it.start.val hstl]
      have hi2le : i2.val ≤ 15 := by rw [hi2']; exact hs _ hc
      step as ⟨i3, hi3⟩
      step as ⟨a, ha⟩
      refine ⟨by rw [hEnd, he'], by omega, ?_, by omega⟩
      intro c hc'
      rw [hk] at hc'
      rw [ha, Std.Array.set_val_eq, get_set _ _ _ _ hstl']
      split_ifs with h
      · rw [h]; omega
      · exact hst' c (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, next, ho, _⟩
      subst o
      simp only [WP.spec_ok]
      intro c hc
      exact hst' c (by omega)
  · exact ⟨he, hi, hst⟩

/-- `counts[s]`: the chains that take `s` steps. -/
private theorem counts_loop_spec (steps : Std.Array U8 67#usize) (L : Nat) (hL : L ≤ 67)
    (t : Nat → Nat) (ht : ∀ c < L, steps.val[c]!.val = t c) (ht15 : ∀ c < L, t c ≤ 15)
    (iter : core.ops.range.Range Usize) (counts : Std.Array Usize 16#usize)
    (he : iter.end.val = L) (hi : iter.start.val ≤ L)
    (hc : ∀ s < 16, counts.val[s]!.val = equal t iter.start.val s) :
    mid.slhdsa.wots_pk_from_sig_loop1 iter steps counts ⦃ r =>
      ∀ s < 16, r.val[s]!.val = equal t L s ⦄ := by
  unfold mid.slhdsa.wots_pk_from_sig_loop1
  apply loop.spec_decr_nat (fun x => L - x.1.start.val)
    (fun x => x.1.end.val = L ∧ x.1.start.val ≤ L ∧
      ∀ s < 16, x.2.val[s]!.val = equal t x.1.start.val s)
  · rintro ⟨it, cs⟩ ⟨he', hi', hc'⟩
    simp only at he' hi' hc' ⊢
    unfold mid.slhdsa.wots_pk_from_sig_loop1.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, next, ho, hk, hEnd⟩
      subst o
      have hc : it.start.val < L := by omega
      have hstl : it.start.val < steps.val.length := by rw [steps.property]; simp; omega
      step as ⟨i, hi⟩
      have hi' : i.val = t it.start.val := by
        rw [hi, ← ht it.start.val hc, getElem!_pos steps.val it.start.val hstl]
      step as ⟨i1, hi1⟩
      have hi1' : i1.val = t it.start.val := by rw [hi1, U8.cast_Usize_val_eq, hi']
      have hcl : i1.val < cs.val.length := by rw [cs.property, hi1']; have := ht15 _ hc; simp; omega
      step as ⟨i2, hi2⟩
      have hi2' : i2.val = equal t it.start.val (t it.start.val) := by
        rw [hi2, ← getElem!_pos cs.val i1.val hcl, hi1']
        exact hc' _ (by have := ht15 _ hc; omega)
      have heq : equal t it.start.val (t it.start.val) ≤ it.start.val := by
        unfold equal
        exact le_trans (Finset.card_filter_le _ _) (by simp)
      step as ⟨i3, hi3⟩
      step as ⟨a, ha⟩
      refine ⟨by rw [hEnd, he'], by omega, ?_, by omega⟩
      intro s hs
      rw [hk, equal_succ, ha, Std.Array.set_val_eq, get_set _ _ _ _ hcl]
      split_ifs with h1 h2 h2
      · rw [hi3, hi2', h2]
      · exact absurd (h1.trans hi1').symm h2
      · exact absurd (h2.symm.trans hi1'.symm) h1
      · rw [hc' s hs, Nat.add_zero]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, next, ho, _⟩
      subst o
      simp only [WP.spec_ok]
      intro s hs
      rw [hc' s hs, show it.start.val = L by omega]
  · exact ⟨he, hi, hc⟩

/-- `counts[s]` becomes where the chains taking `s` steps start: after
every chain taking more. -/
private theorem starts_loop_spec (t : Nat → Nat) (L : Nat) (hL : L ≤ 67)
    (iter : core.ops.range.Range Usize) (counts : Std.Array Usize 16#usize) (total : Usize)
    (he : iter.end.val = 16) (hi : iter.start.val ≤ 16)
    (htot : total.val = atLeast t L (16 - iter.start.val))
    (hc : ∀ s < 16, counts.val[s]!.val =
      if 16 - iter.start.val ≤ s then above t L s else equal t L s) :
    mid.slhdsa.wots_pk_from_sig_loop2 iter counts total ⦃ r =>
      ∀ s < 16, r.val[s]!.val = above t L s ⦄ := by
  have hle : ∀ s, atLeast t L s ≤ L := fun s => by
    unfold atLeast; exact le_trans (Finset.card_filter_le _ _) (by simp)
  unfold mid.slhdsa.wots_pk_from_sig_loop2
  apply loop.spec_decr_nat (fun x => 16 - x.1.start.val)
    (fun x => x.1.end.val = 16 ∧ x.1.start.val ≤ 16 ∧
      x.2.2.val = atLeast t L (16 - x.1.start.val) ∧
      ∀ s < 16, x.2.1.val[s]!.val = if 16 - x.1.start.val ≤ s then above t L s else equal t L s)
  · rintro ⟨it, cs, tot⟩ ⟨he', hi', htot', hc'⟩
    simp only at he' hi' htot' hc' ⊢
    unfold mid.slhdsa.wots_pk_from_sig_loop2.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, next, ho, hk, hEnd⟩
      subst o
      have hj : it.start.val < 16 := by omega
      step as ⟨i1, hi1⟩
      have hi1' : i1.val = 16 := by rw [hi1, w_usize]
      step as ⟨i2, hi2⟩
      step as ⟨st, hst⟩
      have hst' : st.val = 15 - it.start.val := by omega
      have hcl : st.val < cs.val.length := by rw [cs.property, hst']; simp; omega
      step as ⟨count, hcount⟩
      have hcount' : count.val = equal t L (15 - it.start.val) := by
        have := hc' st.val (by omega)
        rw [hst'] at this
        simp only [show ¬ 16 - it.start.val ≤ 15 - it.start.val by omega, ↓reduceIte] at this
        rw [hcount, ← getElem!_pos cs.val st.val hcl, hst']
        exact this
      step as ⟨a, ha⟩
      have hsum : tot.val + count.val = atLeast t L (16 - (it.start.val + 1)) := by
        rw [htot', hcount', show 16 - it.start.val = 15 - it.start.val + 1 by omega,
          show 16 - (it.start.val + 1) = 15 - it.start.val by omega, atLeast_eq t L (15 - it.start.val)]
      have hsl : tot.val + count.val ≤ L := by rw [hsum]; exact hle _
      step as ⟨tot1, htot1⟩
      refine ⟨by rw [hEnd, he'], by omega, by rw [htot1, hk, hsum], ?_, by omega⟩
      intro s hs
      rw [hk, ha, Std.Array.set_val_eq, get_set _ _ _ _ hcl, hst']
      split_ifs with h1 h2 h2
      · rw [htot', h1, above_eq_atLeast]
        congr 1
        omega
      · omega
      · rw [hc' s hs]
        simp only [show 16 - it.start.val ≤ s by omega, ↓reduceIte]
      · rw [hc' s hs]
        simp only [show ¬ 16 - it.start.val ≤ s by omega, ↓reduceIte]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, next, ho, _⟩
      subst o
      simp only [WP.spec_ok]
      intro s hs
      rw [hc' s hs]
      simp only [show 16 - it.start.val ≤ s by omega, ↓reduceIte]
  · exact ⟨he, hi, htot, hc⟩

/-- `order[pos c] = c`: each chain at its place in the order. -/
private theorem order_loop_spec (steps : Std.Array U8 67#usize) (L : Nat) (hL : L ≤ 67)
    (t : Nat → Nat) (ht : ∀ c < L, steps.val[c]!.val = t c) (ht15 : ∀ c < L, t c ≤ 15)
    (iter : core.ops.range.Range Usize) (counts : Std.Array Usize 16#usize)
    (order : Std.Array Usize 67#usize) (he : iter.end.val = L) (hi : iter.start.val ≤ L)
    (hc : ∀ s < 16, counts.val[s]!.val = above t L s + equal t iter.start.val s)
    (ho : ∀ c < iter.start.val, order.val[pos t L c]!.val = c) :
    mid.slhdsa.wots_pk_from_sig_loop3 iter steps counts order ⦃ r =>
      ∀ c < L, r.val[pos t L c]!.val = c ⦄ := by
  unfold mid.slhdsa.wots_pk_from_sig_loop3
  apply loop.spec_decr_nat (fun x => L - x.1.start.val)
    (fun x => x.1.end.val = L ∧ x.1.start.val ≤ L ∧
      (∀ s < 16, x.2.1.val[s]!.val = above t L s + equal t x.1.start.val s) ∧
      ∀ c < x.1.start.val, x.2.2.val[pos t L c]!.val = c)
  · rintro ⟨it, cs, ord⟩ ⟨he', hi', hc', ho'⟩
    simp only at he' hi' hc' ho' ⊢
    unfold mid.slhdsa.wots_pk_from_sig_loop3.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, next, ho, hk, hEnd⟩
      subst o
      have hc : it.start.val < L := by omega
      have hstl : it.start.val < steps.val.length := by rw [steps.property]; simp; omega
      step as ⟨i, hi⟩
      have hi' : i.val = t it.start.val := by
        rw [hi, ← ht it.start.val hc, getElem!_pos steps.val it.start.val hstl]
      step as ⟨st, hst⟩
      have hst' : st.val = t it.start.val := by rw [hst, U8.cast_Usize_val_eq, hi']
      have hcl : st.val < cs.val.length := by rw [cs.property, hst']; have := ht15 _ hc; simp; omega
      step as ⟨i1, hi1⟩
      have hi1' : i1.val = pos t L it.start.val := by
        rw [hi1, ← getElem!_pos cs.val st.val hcl, hst',
          hc' (t it.start.val) (by have := ht15 _ hc; omega)]
        rfl
      have hpos := pos_lt t L it.start.val hc
      have hol : i1.val < ord.val.length := by rw [ord.property, hi1']; simp; omega
      step as ⟨a, ha⟩
      step as ⟨i2, hi2⟩
      step as ⟨a1, ha1⟩
      refine ⟨by rw [hEnd, he'], by omega, ?_, ?_, by omega⟩
      · intro s hs
        rw [hk, equal_succ, ha1, Std.Array.set_val_eq, get_set _ _ _ _ hcl, hst']
        split_ifs with h1 h2 h2
        · rw [hi2, hi1']; simp only [pos]; rw [h2]; omega
        · exact absurd h1.symm h2
        · exact absurd h2.symm h1
        · rw [hc' s hs, Nat.add_zero]
      · intro c hc2
        rw [hk] at hc2
        rw [ha, Std.Array.set_val_eq, get_set _ _ _ _ hol, hi1']
        split_ifs with h
        · rw [pos_injective t L c it.start.val (by omega) hc h]
        · have : c ≠ it.start.val := fun e => h (by rw [e])
          exact ho' c (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, next, ho, _⟩
      subst o
      simp only [WP.spec_ok]
      intro c hc
      exact ho' c (by omega)
  · exact ⟨he, hi, hc, ho⟩

/-! ## Chains laid end to end -/

/-- Chain `c`'s `n` bytes of the chains laid end to end. -/
def chunk {α : Type} (n c : Nat) (l : List α) : List α := (l.drop (c * n)).take n

theorem getElem?_chunk {α : Type} (n c i : Nat) (l : List α) :
    (chunk n c l)[i]? = if i < n then l[c * n + i]? else none := by
  simp only [chunk, List.getElem?_take, List.getElem?_drop]

theorem mul_add_le (a b n : Nat) (h : a < b) : a * n + n ≤ b * n := by
  have := Nat.mul_le_mul_right n (show a + 1 ≤ b by omega)
  rwa [Nat.add_mul, Nat.one_mul] at this

theorem chunk_setSlice {α : Type} (n c c' : Nat) (l x : List α) (hx : x.length = n)
    (hl : c * n + n ≤ l.length) :
    chunk n c' (l.setSlice! (c * n) x) = if c' = c then x else chunk n c' l := by
  apply List.ext_getElem?
  intro i
  rw [getElem?_chunk]
  split_ifs with h1 h2 h2
  · subst h2
    rw [List.setSlice!_getElem?_middle _ _ _ _ ⟨by omega, by omega, by omega⟩,
      Nat.add_sub_cancel_left]
  · have hd : c' * n + i < c * n ∨ c * n + x.length ≤ c' * n + i := by
      rw [hx]
      rcases Nat.lt_or_gt_of_ne h2 with h | h
      · have := mul_add_le c' c n h; omega
      · have := mul_add_le c c' n h; omega
    rw [List.setSlice!_getElem?_same _ _ _ _ hd, getElem?_chunk]
    simp only [h1, ↓reduceIte]
  · subst h2
    exact (List.getElem?_eq_none (by omega)).symm
  · rw [getElem?_chunk]
    simp only [h1, ↓reduceIte]

theorem length_flatMap_range {α : Type} (f : Nat → List α) (sz L : Nat)
    (hf : ∀ j < L, (f j).length = sz) : ((List.range L).flatMap f).length = L * sz := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
      ih (fun j hj => hf j (by omega)), hf L (by omega), Nat.succ_mul]

theorem chunk_flatMap {α : Type} (f : Nat → List α) (sz L c : Nat)
    (hf : ∀ j < L, (f j).length = sz) (hc : c < L) :
    chunk sz c ((List.range L).flatMap f) = f c := by
  induction L with
  | zero => omega
  | succ L ih =>
    have hl := length_flatMap_range f sz L (fun j hj => hf j (by omega))
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    unfold chunk
    by_cases hcL : c < L
    · rw [List.drop_append_of_le_length (hl ▸ Nat.mul_le_mul_right sz (Nat.le_of_lt hcL)),
        List.take_append_of_le_length (by
          rw [List.length_drop, hl, ← Nat.sub_mul]
          exact Nat.le_mul_of_pos_left sz (by omega))]
      exact ih (fun j hj => hf j (by omega)) hcL
    · have : c = L := by omega
      subst c
      rw [List.drop_left' hl, List.take_of_length_le (hf L (by omega)).le]

/-- Lists of `L` chains of `n` bytes agree where each chain does. -/
theorem eq_of_chunks {α : Type} (n L : Nat) (l g : List α) (hl : l.length = L * n)
    (hg : g.length = L * n) (h : ∀ c < L, chunk n c l = chunk n c g) : l = g := by
  apply List.ext_getElem?
  intro p
  by_cases hp : p < L * n
  · have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · simp [h0] at hp
      · exact h0
    have hc : p / n < L := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
    have h1 := congrArg (·[p % n]?) (h (p / n) hc)
    simp only [getElem?_chunk, Nat.mod_lt p hn, ↓reduceIte] at h1
    rwa [Nat.div_add_mod' p n] at h1
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem bv_cat (x y : List U8) : bv (x ++ y) = bv x ++ bv y := List.map_append

/-- A chunk inside a prefix is the whole list's. -/
theorem chunk_take {α : Type} (n c m : Nat) (l : List α) (h : c * n + n ≤ m) :
    chunk n c (l.take m) = chunk n c l := by
  unfold chunk
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

theorem bv_slice_chunk (pk : List U8) (n c a b : Nat) (ha : a = c * n)
    (hb : b = (c + 1) * n) : bv (pk.slice a b) = chunk n c (bv pk) := by
  subst ha hb
  simp only [List.slice, chunk, bv, List.map_take, List.map_drop, Nat.add_mul, Nat.one_mul,
    Nat.add_sub_cancel_left]

/-- Writing chain `ch`'s bytes changes only its chunk. -/
theorem chunk_write (n L ch c : Nat) (pk x : List U8) (hx : x.length = n) (hch : ch < L)
    (hpk : pk.length = L * n) :
    chunk n c (bv (pk.setSlice! (ch * n) x)) = if c = ch then bv x else chunk n c (bv pk) := by
  rw [show bv (pk.setSlice! (ch * n) x) = (bv pk).setSlice! (ch * n) (bv x) by
    simp [bv, List.map_setSlice!]]
  exact chunk_setSlice n ch c (bv pk) (bv x) (by simp [bv, hx])
    (by simp only [bv, List.length_map, hpk]; exact mul_add_le ch L n hch)

theorem nodeBytes_setSlice (n : Nat) (o : Std.Array U8 32#usize) (base d : List U8)
    (hd : d.length = n) (hb : n ≤ base.length) (ho : o.val = base.setSlice! 0 d) :
    nodeBytes n o = bv d := by
  rw [nodeBytes, ho, rind.spec.setSlice!_zero _ _ (by omega), List.map_append,
    List.take_left' (by simp [hd])]
  rfl

theorem bv_slice_zero (n : Nat) (a : Std.Array U8 32#usize) :
    bv (a.val.slice 0 n) = nodeBytes n a := by
  simp [bv, nodeBytes, List.slice, List.map_take]

theorem repeat_get {α : Type} [Inhabited α] (N : Usize) (x : α) (i : Nat) (hi : i < N.val) :
    (Std.Array.repeat N x).val[i]! = x := by
  rw [Std.Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
  simp [hi]

/-! ## The chains of one call -/

/-- What one call's chains share: the parameters, the chain count, each chain's
start and steps, the signature's chains, the public seed, and the address's
fields but chain and hash. -/
structure Chains where
  P : Params
  L : Nat
  start : Nat → Nat
  steps : Nat → Nat
  sig : Nat → List Byte
  pkSeed : List Byte
  layer : Nat
  tree : Nat
  type : Nat
  keypair : Nat
  hash : Nat

/-- Chain `c`'s address at hash address `h`. -/
def Chains.addr (C : Chains) (c h : Nat) : List Byte := adrs C.layer C.tree C.type C.keypair c h

/-- Chain `c` after `k` of its hashes. -/
def Chains.node (C : Chains) (c k : Nat) : List Byte :=
  chain C.P (C.sig c) (C.start c) k C.pkSeed (C.addr c C.hash)

/-- Chain `c` after all its hashes: its public key chunk. -/
def Chains.final (C : Chains) (c : Nat) : List Byte := C.node c (C.steps c)

theorem Chains.node_succ (C : Chains) (c k : Nat) :
    C.node c (k + 1) = F C.P C.pkSeed (C.addr c (k + C.start c)) (C.node c k) := by
  simp only [Chains.node, Chains.addr]
  rw [chain_succ, setHashAddress_adrs, Nat.add_comm (C.start c) k]

/-- `order` lists the chains by position, as the counting sort leaves it. -/
def Sorted (C : Chains) (order : Std.Array Usize 67#usize) : Prop :=
  ∀ p < C.L, order.val[p]!.val < C.L ∧ pos C.steps C.L order.val[p]!.val = p

theorem Sorted.at_pos {C : Chains} {order : Std.Array Usize 67#usize} (h : Sorted C order)
    (c : Nat) (hc : c < C.L) : order.val[pos C.steps C.L c]!.val = c := by
  obtain ⟨h1, h2⟩ := h _ (pos_lt C.steps C.L c hc)
  exact pos_injective C.steps C.L _ c h1 hc h2

/-- `F` on the first `lanes` nodes, each under its own address. -/
theorem f_spec {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (P : Params)
    (hasher : mid.slhdsa.Hasher X PK SK) (pkSeed skSeed : List Byte)
    (hH : Hashes inst P hasher pkSeed skSeed) (n : Usize) (hN : inst.N = ok n) (hn : n.val = P.n)
    (hn32 : P.n ≤ 32) (nodes : Std.Array (Std.Array U8 32#usize) 8#usize) (lanes : Usize)
    (h0 : 0 < lanes.val) (h8 : lanes.val ≤ 8) (addrs : Std.Array Address 8#usize)
    (out : Std.Array (Std.Array U8 32#usize) 8#usize) :
    mid.slhdsa.Hasher.f inst hasher nodes lanes addrs out ⦃ r => ∀ j < lanes.val,
      nodeBytes P.n r.val[j]! = F P pkSeed (bytes addrs.val[j]!) (nodeBytes P.n nodes.val[j]!) ⦄ := by
  unfold mid.slhdsa.Hasher.f
  simp only [hN, bind_ok]
  apply WP.spec_mono (hH.thash nodes n lanes addrs out h0 h8 (by omega) (by simp; omega) (by simp))
  intro r hr j hj
  have hl : (nodes.val[j]!).val.length = 32 := (nodes.val[j]!).property
  rw [hr j hj, Th_n P _ _ _ (by simp only [List.length_map, List.length_take, hl, hn]; omega)]
  simp only [nodeBytes, List.map_take, hn]

/-! ## A group of lanes -/

/-- Loading a group: chain `order[first + j]`'s signature chunk and address
into lane `j`. -/
private theorem fill_loop_spec (C : Chains) (pk : Slice U8) (n : Usize) (hn : n.val = C.P.n)
    (hn32 : C.P.n ≤ 32) (hL : C.L ≤ 67) (hpk : pk.length = C.L * C.P.n)
    (order : Std.Array Usize 67#usize) (hord : Sorted C order) (first : Usize) (size : Nat)
    (hfs : first.val + size ≤ C.L) (hsize : size ≤ 8)
    (hsig : ∀ j < size, chunk C.P.n order.val[first.val + j]!.val (bv pk.val) =
      C.sig order.val[first.val + j]!.val)
    (iter : core.ops.range.Range Usize) (addrs : Std.Array Address 8#usize)
    (even : Std.Array (Std.Array U8 32#usize) 8#usize)
    (he : iter.end.val = size) (hi : iter.start.val ≤ size)
    (ha : ∀ j < 8, ∃ c h, bytes addrs.val[j]! = C.addr c h ∧
      (j < iter.start.val → c = order.val[first.val + j]!.val))
    (hev : ∀ j < iter.start.val,
      nodeBytes C.P.n even.val[j]! = C.sig order.val[first.val + j]!.val) :
    mid.slhdsa.wots_pk_from_sig_loop4_loop0 iter pk n order addrs first even ⦃ r =>
      (∀ j < 8, ∃ c h, bytes r.1.val[j]! = C.addr c h ∧
        (j < size → c = order.val[first.val + j]!.val)) ∧
      ∀ j < size, nodeBytes C.P.n r.2.val[j]! = C.sig order.val[first.val + j]!.val ⦄ := by
  unfold mid.slhdsa.wots_pk_from_sig_loop4_loop0
  apply loop.spec_decr_nat (fun x => size - x.1.start.val)
    (fun x => x.1.end.val = size ∧ x.1.start.val ≤ size ∧
      (∀ j < 8, ∃ c h, bytes x.2.1.val[j]! = C.addr c h ∧
        (j < x.1.start.val → c = order.val[first.val + j]!.val)) ∧
      ∀ j < x.1.start.val, nodeBytes C.P.n x.2.2.val[j]! = C.sig order.val[first.val + j]!.val)
  · rintro ⟨it, ad, ev⟩ ⟨he', hi', ha', hev'⟩
    simp only at he' hi' ha' hev' ⊢
    unfold mid.slhdsa.wots_pk_from_sig_loop4_loop0.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, next, ho, hk, hEnd⟩
      subst o
      have hj : it.start.val < size := by omega
      have hp : first.val + it.start.val < C.L := by omega
      step as ⟨i, hi⟩
      have hil : i.val < order.val.length := by rw [order.property]; simp; omega
      step as ⟨ch, hch⟩
      have hch' : ch.val = order.val[first.val + it.start.val]!.val := by
        rw [← hi, getElem!_pos order.val i.val hil, hch]
      have hchL : ch.val < C.L := by rw [hch']; exact (hord _ hp).1
      have hadl : it.start.val < ad.val.length := by rw [ad.property]; simp; omega
      step with Std.Array.index_mut_usize_spec ad it.start (by simp; omega) as ⟨a, back, ha, hback⟩
      step with lift_eq_spec (UScalar.cast .U32 ch) as ⟨i1, hi1⟩
      have hi1' : i1.val = ch.val := by
        rw [hi1]; exact UScalar.cast_val_mod_pow_of_inBounds_eq .U32 ch (by simp; omega)
      step with set_chain_spec a i1 as ⟨a1, ha1⟩
      have hevl : it.start.val < ev.val.length := by rw [ev.property]; simp; omega
      step with Std.Array.index_mut_usize_spec ev it.start (by simp; omega) as ⟨a2, back1, ha2, hback1⟩
      step with Std.Array.index_mut_SliceIndexRangeToUsizeSlice a2 { «end» := n }
        (by show n.val ≤ 32; omega) as ⟨s, back2, hs, hsl, hback2⟩
      have hm1 : ch.val * n.val ≤ 67 * 32 := Nat.mul_le_mul (by omega) (by omega)
      step with Usize.mul_spec (x := ch) (y := n) (by scalar_tac) as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      have hm2 : i3.val * n.val ≤ 67 * 32 := Nat.mul_le_mul (by omega) (by omega)
      step with Usize.mul_spec (x := i3) (y := n) (by scalar_tac) as ⟨i4, hi4⟩
      have hi2' : i2.val = ch.val * C.P.n := by rw [hi2, hn]
      have hi4' : i4.val = (ch.val + 1) * C.P.n := by rw [hi4, hi3, hn]
      have hle : (ch.val + 1) * C.P.n ≤ C.L * C.P.n := Nat.mul_le_mul_right _ (by omega)
      have hsucc : (ch.val + 1) * C.P.n = ch.val * C.P.n + C.P.n := by ring
      step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := i2, «end» := i4 } pk (by show i2.val ≤ i4.val; omega)
        (by show i4.val ≤ pk.length; omega) as ⟨s1, hs1, hs1l⟩
      step with core.slice.Slice.copy_from_slice.step_spec _ s s1 (by
        rw [hsl, hs1l]; omega) as ⟨s2, hs2⟩
      subst s2
      refine ⟨by rw [hEnd, he'], by omega, ?_, ?_, by omega⟩
      · intro j hj8
        rw [hback, Std.Array.set_val_eq, get_set _ _ _ _ hadl]
        split_ifs with h
        · obtain ⟨c0, h0, hc0, -⟩ := ha' it.start.val (by omega)
          refine ⟨ch.val, h0, ?_, fun _ => by rw [h, hch']⟩
          have hb : bytes a = C.addr c0 h0 := by
            rw [ha, ← getElem!_pos ad.val it.start.val hadl]; exact hc0
          rw [ha1, hb, Chains.addr, setChainAddress_adrs, hi1']
          rfl
        · obtain ⟨c0, h0, hc0, hc0'⟩ := ha' j hj8
          exact ⟨c0, h0, hc0, fun hj => hc0' (by omega)⟩
      · intro j hj
        rw [hback1, Std.Array.set_val_eq, get_set _ _ _ _ hevl]
        split_ifs with h
        · have hs1len : s1.val.length = C.P.n := by
            have : s1.length = C.P.n := by rw [hs1l]; omega
            exact this
          have ha2l : a2.val.length = 32 := a2.property
          rw [nodeBytes_setSlice C.P.n _ a2.val s1.val hs1len (by omega) (hback2 s1), hs1,
            bv_slice_chunk pk.val C.P.n ch.val _ _ hi2' hi4']
          have := hsig it.start.val (by omega)
          rw [← hch'] at this
          rw [h, ← hch']
          exact this
        · exact hev' j (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, next, ho, _⟩
      subst o
      simp only [WP.spec_ok]
      have hs : it.start.val = size := by omega
      rw [hs] at ha' hev'
      exact ⟨ha', hev'⟩
  · exact ⟨he, hi, ha, hev⟩

/-- Dropping the group's finished chains, last first: each that takes `k`
steps is at its public key chunk. -/
private theorem drop_loop_spec (C : Chains) (pk : Slice U8) (n : Usize) (hn : n.val = C.P.n)
    (hn32 : C.P.n ≤ 32) (hL : C.L ≤ 67)
    (stepsA : Std.Array U8 67#usize) (hst : ∀ c < C.L, stepsA.val[c]!.val = C.steps c)
    (order : Std.Array Usize 67#usize) (hord : Sorted C order) (first : Usize) (size act0 : Nat)
    (hfs : first.val + size ≤ C.L) (hact0 : act0 ≤ size) (hsize8 : size ≤ 8) (k : U32)
    («from» : Std.Array (Std.Array U8 32#usize) 8#usize)
    (hfrom : ∀ j < act0,
      nodeBytes C.P.n «from».val[j]! = C.node order.val[first.val + j]!.val k.val)
    (active : Usize) (ha : active.val ≤ act0)
    (hdone : ∀ j, active.val ≤ j → j < act0 → C.steps order.val[first.val + j]!.val = k.val)
    (hpk : pk.length = C.L * C.P.n)
    (hpkc : ∀ c < C.L, chunk C.P.n c (bv pk.val) =
      if pos C.steps C.L c < first.val ∨
        (first.val + active.val ≤ pos C.steps C.L c ∧ pos C.steps C.L c < first.val + size)
      then C.final c else C.sig c) :
    mid.slhdsa.wots_pk_from_sig_loop4_loop1_loop0 pk n stepsA order first active k «from» ⦃ r =>
      r.2.val ≤ act0 ∧
      (∀ j, r.2.val ≤ j → j < act0 → C.steps order.val[first.val + j]!.val = k.val) ∧
      (r.2.val = 0 ∨ C.steps order.val[first.val + r.2.val - 1]!.val ≠ k.val) ∧
      r.1.length = C.L * C.P.n ∧
      ∀ c < C.L, chunk C.P.n c (bv r.1.val) =
        if pos C.steps C.L c < first.val ∨
          (first.val + r.2.val ≤ pos C.steps C.L c ∧ pos C.steps C.L c < first.val + size)
        then C.final c else C.sig c ⦄ := by
  unfold mid.slhdsa.wots_pk_from_sig_loop4_loop1_loop0
  apply loop.spec_decr_nat (fun x => x.2.val)
    (fun x => x.2.val ≤ act0 ∧
      (∀ j, x.2.val ≤ j → j < act0 → C.steps order.val[first.val + j]!.val = k.val) ∧
      x.1.length = C.L * C.P.n ∧
      ∀ c < C.L, chunk C.P.n c (bv x.1.val) =
        if pos C.steps C.L c < first.val ∨
          (first.val + x.2.val ≤ pos C.steps C.L c ∧ pos C.steps C.L c < first.val + size)
        then C.final c else C.sig c)
  · rintro ⟨p, a⟩ ⟨ha', hdone', hpl, hpkc'⟩
    simp only at ha' hdone' hpl hpkc' ⊢
    unfold mid.slhdsa.wots_pk_from_sig_loop4_loop1_loop0.body
    split
    · rename_i hpos
      have hpos' : 0 < a.val := by scalar_tac
      have hp : first.val + a.val - 1 < C.L := by omega
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      have hil : i1.val < order.val.length := by rw [order.property]; simp; omega
      step as ⟨i2, hi2⟩
      have hi2' : i2.val = order.val[first.val + a.val - 1]!.val := by
        rw [show first.val + a.val - 1 = i1.val by omega, getElem!_pos order.val i1.val hil, hi2]
      have hi2L : i2.val < C.L := by rw [hi2']; exact (hord _ hp).1
      have hsl : i2.val < stepsA.val.length := by rw [stepsA.property]; simp; omega
      step as ⟨i3, hi3⟩
      have hi3' : i3.val = C.steps i2.val := by
        rw [hi3, ← hst _ hi2L, getElem!_pos stepsA.val i2.val hsl]
      step with lift_eq_spec (core.convert.num.FromU32U8.from i3) as ⟨i4, hi4⟩
      have hi4' : i4.val = C.steps i2.val := by
        rw [hi4, core.convert.num.FromU32U8.from_val_eq, hi3']
      split
      · rename_i hk
        have hkv : k.val = C.steps i2.val := by rw [hk, hi4']
        step as ⟨act1, hact1⟩
        step as ⟨i5, hi5⟩
        have hi5l : i5.val < order.val.length := by rw [order.property]; simp; omega
        step as ⟨ch, hch⟩
        have hch' : ch = i2 := by
          apply UScalar.eq_of_val_eq
          rw [hch, ← getElem!_pos order.val i5.val hi5l, hi2', hi5, hact1]
          congr 2
          omega
        subst hch'
        have hm1 : ch.val * n.val ≤ 67 * 32 := Nat.mul_le_mul (by omega) (by omega)
        step with Usize.mul_spec (x := ch) (y := n) (by scalar_tac) as ⟨i6, hi6⟩
        step as ⟨i7, hi7⟩
        have hm2 : i7.val * n.val ≤ 67 * 32 := Nat.mul_le_mul (by omega) (by omega)
        step with Usize.mul_spec (x := i7) (y := n) (by scalar_tac) as ⟨i8, hi8⟩
        have hi6' : i6.val = ch.val * C.P.n := by rw [hi6, hn]
        have hi8' : i8.val = (ch.val + 1) * C.P.n := by rw [hi8, hi7, hn]
        have hle : (ch.val + 1) * C.P.n ≤ C.L * C.P.n := Nat.mul_le_mul_right _ (by omega)
        have hsucc : (ch.val + 1) * C.P.n = ch.val * C.P.n + C.P.n := by ring
        step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
          { start := i6, «end» := i8 } p (by show i6.val ≤ i8.val; omega)
          (by show i8.val ≤ p.length; omega) as ⟨s, back, hs, hsl', hback⟩
        step as ⟨fa, hfa⟩
        step as ⟨s1, hs1, hs1l⟩
        step with core.slice.Slice.copy_from_slice.step_spec _ s s1 (by
          rw [hsl', hs1l]; omega) as ⟨s2, hs2⟩
        subst s2
        have hfa' : fa = «from».val[act1.val]! := by
          rw [hfa, getElem!_pos «from».val act1.val (by rw [«from».property]; simp; omega)]
        have hs1v : bv s1.val = C.final ch.val := by
          have hidx : (order.val[first.val + act1.val]!).val = ch.val := by
            rw [hi2']
            congr 2
            omega
          rw [hs1, Array.val_to_slice, bv_slice_zero, hfa', hn, hfrom act1.val (by omega), hidx,
            Chains.final, ← hkv]
        have hs1len : s1.val.length = C.P.n := by
          have : s1.length = C.P.n := by rw [hs1l, hn]
          exact this
        refine ⟨by omega, ?_, ?_, ?_, by omega⟩
        · intro j hj1 hj2
          have hj1' : act1.val ≤ j := hj1
          by_cases hj : j = act1.val
          · rw [hj, show first.val + act1.val = first.val + a.val - 1 by omega, hkv, hi2']
          · exact hdone' j (by omega) hj2
        · rw [hback s1]
          simp [hpl]
        · intro c hc
          have hset : (back s1).val = p.val.setSlice! (ch.val * C.P.n) s1.val := by
            rw [hback s1, Slice.setSlice!_val, hi6']
          rw [hset, chunk_write C.P.n C.L ch.val c p.val s1.val hs1len hi2L hpl]
          have hposch : pos C.steps C.L ch.val = first.val + act1.val := by
            rw [hi2', (hord _ hp).2]
            omega
          by_cases hcc : c = ch.val
          · simp only [hcc, ↓reduceIte, hs1v, hposch]
            split_ifs with h
            · rfl
            · omega
          · simp only [hcc, ↓reduceIte]
            have hne : pos C.steps C.L c ≠ first.val + act1.val := by
              intro e
              apply hcc
              rw [← hord.at_pos c hc, e, ← hposch, hord.at_pos ch.val hi2L]
            rw [hpkc' c hc]
            split_ifs <;> first | rfl | omega
      · rename_i hk
        simp only [WP.spec_ok]
        refine ⟨ha', hdone', Or.inr ?_, hpl, hpkc'⟩
        rw [← hi2', ← hi4']
        exact fun e => hk (UScalar.eq_of_val_eq e.symm)
    · rename_i hpos
      simp only [WP.spec_ok]
      have h0 : a.val = 0 := by scalar_tac
      exact ⟨ha', hdone', Or.inl h0, hpl, hpkc'⟩
  · exact ⟨ha, hdone, hpk, hpkc⟩

/-- Setting the hash address of each chain still hashing to its next step. -/
private theorem set_hash_loop_spec (C : Chains) (hL : C.L ≤ 67) (startA : Std.Array U8 67#usize)
    (hs : ∀ c < C.L, startA.val[c]!.val = C.start c) (hs15 : ∀ c < C.L, C.start c ≤ 15)
    (order : Std.Array Usize 67#usize) (hord : Sorted C order) (first : Usize) (size act : Nat)
    (hfs : first.val + size ≤ C.L) (hact : act ≤ size) (hsize8 : size ≤ 8) (k : U32)
    (hk : k.val ≤ 15) (iter : core.ops.range.Range Usize) (addrs : Std.Array Address 8#usize)
    (he : iter.end.val = act) (hi : iter.start.val ≤ act)
    (ha : ∀ j < 8, ∃ c h, bytes addrs.val[j]! = C.addr c h ∧
      (j < size → c = order.val[first.val + j]!.val))
    (hset : ∀ j < iter.start.val, bytes addrs.val[j]! =
      C.addr order.val[first.val + j]!.val (k.val + C.start order.val[first.val + j]!.val)) :
    mid.slhdsa.wots_pk_from_sig_loop4_loop1_loop1 iter startA order addrs first k ⦃ r =>
      (∀ j < 8, ∃ c h, bytes r.val[j]! = C.addr c h ∧
        (j < size → c = order.val[first.val + j]!.val)) ∧
      ∀ j < act, bytes r.val[j]! =
        C.addr order.val[first.val + j]!.val (k.val + C.start order.val[first.val + j]!.val) ⦄ := by
  unfold mid.slhdsa.wots_pk_from_sig_loop4_loop1_loop1
  apply loop.spec_decr_nat (fun x => act - x.1.start.val)
    (fun x => x.1.end.val = act ∧ x.1.start.val ≤ act ∧
      (∀ j < 8, ∃ c h, bytes x.2.val[j]! = C.addr c h ∧
        (j < size → c = order.val[first.val + j]!.val)) ∧
      ∀ j < x.1.start.val, bytes x.2.val[j]! =
        C.addr order.val[first.val + j]!.val (k.val + C.start order.val[first.val + j]!.val))
  · rintro ⟨it, ad⟩ ⟨he', hi', ha', hset'⟩
    simp only at he' hi' ha' hset' ⊢
    unfold mid.slhdsa.wots_pk_from_sig_loop4_loop1_loop1.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, next, ho, hk', hEnd⟩
      subst o
      have hj : it.start.val < act := by omega
      have hp : first.val + it.start.val < C.L := by omega
      have hadl : it.start.val < ad.val.length := by rw [ad.property]; simp; omega
      step with Std.Array.index_mut_usize_spec ad it.start (by simp; omega) as ⟨a, back, ha, hback⟩
      step as ⟨i, hi⟩
      have hil : i.val < order.val.length := by rw [order.property]; simp; omega
      step as ⟨i1, hi1⟩
      have hi1' : i1.val = order.val[first.val + it.start.val]!.val := by
        rw [← hi, getElem!_pos order.val i.val hil, hi1]
      have hi1L : i1.val < C.L := by rw [hi1']; exact (hord _ hp).1
      have hsl : i1.val < startA.val.length := by rw [startA.property]; simp; omega
      step as ⟨i2, hi2⟩
      have hi2' : i2.val = C.start i1.val := by
        rw [hi2, ← hs _ hi1L, getElem!_pos startA.val i1.val hsl]
      step with lift_eq_spec (core.convert.num.FromU32U8.from i2) as ⟨i3, hi3⟩
      have hi3' : i3.val = C.start i1.val := by
        rw [hi3, core.convert.num.FromU32U8.from_val_eq, hi2']
      have h15 := hs15 _ hi1L
      step as ⟨i4, hi4⟩
      step with set_hash_spec a i4 as ⟨a1, ha1⟩
      refine ⟨by rw [hEnd, he'], by omega, ?_, ?_, by omega⟩
      · intro j hj8
        rw [hback, Std.Array.set_val_eq, get_set _ _ _ _ hadl]
        split_ifs with h
        · obtain ⟨c0, h0, hc0, hc0'⟩ := ha' it.start.val (by omega)
          refine ⟨c0, i4.val, ?_, fun hjs => by rw [h]; exact hc0' (by omega)⟩
          rw [ha1, ha, ← getElem!_pos ad.val it.start.val hadl, hc0, Chains.addr,
            setHashAddress_adrs]
          rfl
        · exact ha' j hj8
      · intro j hj
        rw [hback, Std.Array.set_val_eq, get_set _ _ _ _ hadl]
        split_ifs with h
        · obtain ⟨c0, h0, hc0, hc0'⟩ := ha' it.start.val (by omega)
          have hc0e := hc0' (by omega)
          rw [ha1, ha, ← getElem!_pos ad.val it.start.val hadl, hc0, Chains.addr,
            setHashAddress_adrs, hi4, hi3', hi1', h, ← hc0e]
          rfl
        · exact hset' j (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, next, ho, _⟩
      subst o
      simp only [WP.spec_ok]
      have hs : it.start.val = act := by omega
      rw [hs] at hset'
      exact ⟨ha', hset'⟩
  · exact ⟨he, hi, ha, hset⟩

/-- A group `k` hashes in: the first `active` chains are still hashing, at
their `k`th node, and the rest of the group is at its public key chunk. -/
structure HashInv (C : Chains) (order : Std.Array Usize 67#usize) (first : Usize) (size : Nat)
    (pk : Slice U8) (addrs : Std.Array Address 8#usize)
    (even odd : Std.Array (Std.Array U8 32#usize) 8#usize) (active : Usize) (k : U32) : Prop where
  k_le : k.val ≤ 16
  active_le : active.val ≤ size
  hashing : ∀ j < active.val, k.val ≤ C.steps order.val[first.val + j]!.val
  finished : ∀ j, active.val ≤ j → j < size → C.steps order.val[first.val + j]!.val < k.val
  nodes : ∀ j < active.val, nodeBytes C.P.n (if k.val % 2 = 0 then even else odd).val[j]! =
    C.node order.val[first.val + j]!.val k.val
  chunks : ∀ c < C.L, chunk C.P.n c (bv pk.val) =
    if pos C.steps C.L c < first.val ∨
      (first.val + active.val ≤ pos C.steps C.L c ∧ pos C.steps C.L c < first.val + size)
    then C.final c else C.sig c
  addrs_at : ∀ j < 8, ∃ c h, bytes addrs.val[j]! = C.addr c h ∧
    (j < size → c = order.val[first.val + j]!.val)
  pk_length : pk.length = C.L * C.P.n

/-- The invariant after one round: the drop loop's chains finished, and the
rest one hash further. -/
private theorem HashInv.next (C : Chains) (order : Std.Array Usize 67#usize) (hord : Sorted C order)
    (first : Usize) (size : Nat) (hfs : first.val + size ≤ C.L)
    (p : Slice U8) (ad : Std.Array Address 8#usize) (ev od : Std.Array (Std.Array U8 32#usize) 8#usize)
    (act : Usize) (kk : U32) (hI : HashInv C order first size p ad ev od act kk) (hk15 : kk.val ≤ 15)
    (p1 : Slice U8) (act1 : Usize) (hact1 : act1.val ≤ act.val)
    (hdone : ∀ j, act1.val ≤ j → j < act.val → C.steps order.val[first.val + j]!.val = kk.val)
    (hlast : act1.val = 0 ∨ C.steps order.val[first.val + act1.val - 1]!.val ≠ kk.val)
    (hp1 : p1.length = C.L * C.P.n)
    (hc1 : ∀ c < C.L, chunk C.P.n c (bv p1.val) =
      if pos C.steps C.L c < first.val ∨
        (first.val + act1.val ≤ pos C.steps C.L c ∧ pos C.steps C.L c < first.val + size)
      then C.final c else C.sig c)
    (ad1 : Std.Array Address 8#usize)
    (had1 : ∀ j < 8, ∃ c h, bytes ad1.val[j]! = C.addr c h ∧
      (j < size → c = order.val[first.val + j]!.val))
    (ev1 od1 : Std.Array (Std.Array U8 32#usize) 8#usize)
    (hnodes : ∀ j < act1.val, nodeBytes C.P.n (if (kk.val + 1) % 2 = 0 then ev1 else od1).val[j]! =
      C.node order.val[first.val + j]!.val (kk.val + 1))
    (k1 : U32) (hk1 : k1.val = kk.val + 1) :
    HashInv C order first size p1 ad1 ev1 od1 act1 k1 where
  k_le := by omega
  active_le := le_trans hact1 hI.active_le
  hashing := by
    intro j hj
    rw [hk1]
    have hlast' : C.steps order.val[first.val + act1.val - 1]!.val ≠ kk.val := by
      rcases hlast with h | h
      · omega
      · exact h
    have hp : first.val + act1.val - 1 < C.L := by have := hI.active_le; omega
    have hge := hI.hashing (act1.val - 1) (by omega)
    rw [show first.val + (act1.val - 1) = first.val + act1.val - 1 by omega] at hge
    have hpj : first.val + j < C.L := by have := hI.active_le; omega
    have hanti : C.steps order.val[first.val + act1.val - 1]!.val ≤
        C.steps order.val[first.val + j]!.val := by
      by_cases hjl : j = act1.val - 1
      · rw [hjl, show first.val + (act1.val - 1) = first.val + act1.val - 1 by omega]
      · apply steps_antitone C.steps C.L _ _ (hord _ hp).1
        rw [(hord _ hpj).2, (hord _ hp).2]
        omega
    omega
  finished := by
    intro j hj1 hj2
    rw [hk1]
    by_cases hj : j < act.val
    · rw [hdone j hj1 hj]; omega
    · have := hI.finished j (by omega) hj2; omega
  nodes := by
    intro j hj
    rw [hk1]
    exact hnodes j hj
  chunks := hc1
  addrs_at := had1
  pk_length := hp1

/-- A group's hashing: each chain is at its public key chunk once done. -/
private theorem hash_loop_spec {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK)
    (hasher : mid.slhdsa.Hasher X PK SK) (C : Chains) (skSeed : List Byte)
    (hH : Hashes inst C.P hasher C.pkSeed skSeed) (n : Usize) (hN : inst.N = ok n)
    (hn : n.val = C.P.n) (hn32 : C.P.n ≤ 32) (hL : C.L ≤ 67)
    (startA stepsA : Std.Array U8 67#usize) (hs : ∀ c < C.L, startA.val[c]!.val = C.start c)
    (hst : ∀ c < C.L, stepsA.val[c]!.val = C.steps c)
    (hsum : ∀ c < C.L, C.start c + C.steps c = 15)
    (order : Std.Array Usize 67#usize) (hord : Sorted C order) (first : Usize) (size : Nat)
    (hfs : first.val + size ≤ C.L) (hsize8 : size ≤ 8)
    (pk : Slice U8) (addrs : Std.Array Address 8#usize)
    (even odd : Std.Array (Std.Array U8 32#usize) 8#usize) (active : Usize) (k : U32)
    (hI : HashInv C order first size pk addrs even odd active k) :
    mid.slhdsa.wots_pk_from_sig_loop4_loop1 inst hasher pk n startA stepsA order addrs first even
      odd active k ⦃ r =>
      r.1.length = C.L * C.P.n ∧ (∀ j < 8, ∃ c h, bytes r.2.val[j]! = C.addr c h) ∧
      ∀ c < C.L, chunk C.P.n c (bv r.1.val) =
        if pos C.steps C.L c < first.val + size then C.final c else C.sig c ⦄ := by
  unfold mid.slhdsa.wots_pk_from_sig_loop4_loop1
  apply loop.spec_decr_nat (fun x => 16 - x.2.2.2.2.2.val)
    (fun x => HashInv C order first size x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
  · rintro ⟨p, ad, ev, od, act, kk⟩ hI'
    simp only at hI' ⊢
    unfold mid.slhdsa.wots_pk_from_sig_loop4_loop1.body
    split
    · rename_i hpos
      have hpos' : 0 < act.val := by scalar_tac
      have hp0 : first.val + 0 < C.L := by have := hI'.active_le; omega
      have hk15 : kk.val ≤ 15 := by
        have h1 := hI'.hashing 0 hpos'
        have := hsum _ (hord _ hp0).1
        omega
      have hs15 : ∀ c < C.L, C.start c ≤ 15 := fun c hc => by have := hsum c hc; omega
      step as ⟨i, hi⟩
      have hdrop := fun (cur : Std.Array (Std.Array U8 32#usize) 8#usize)
          (hcur : ∀ j < act.val, nodeBytes C.P.n cur.val[j]! =
            C.node order.val[first.val + j]!.val kk.val) =>
        drop_loop_spec C p n hn hn32 hL stepsA hst order hord first size act.val
          hfs hI'.active_le hsize8 kk cur hcur act (le_refl _) (fun j h1 h2 => by omega)
          hI'.pk_length hI'.chunks
      split
      · -- `k` even: hash from `even` into `odd`
        rename_i hi0
        have hpar : kk.val % 2 = 0 := by
          have := congrArg UScalar.val hi0; rw [hi] at this; simpa using this
        have hcur : ∀ j < act.val, nodeBytes C.P.n ev.val[j]! =
            C.node order.val[first.val + j]!.val kk.val := by
          intro j hj; have := hI'.nodes j hj; simp only [hpar, ↓reduceIte] at this; exact this
        step with hdrop ev hcur as ⟨p1, act1, hact1, hdone1, hlast1, hp1, hc1⟩
        split
        · rename_i hpos1
          have hpos1' : 0 < act1.val := by scalar_tac
          step with set_hash_loop_spec C hL startA hs hs15 order hord first size act1.val hfs
            (by have := hI'.active_le; omega) hsize8 kk hk15 { start := 0#usize, «end» := act1 } ad
            rfl (by simp) hI'.addrs_at (by simp) as ⟨ad1, had1, hset1⟩
          step as ⟨i1, hi1⟩
          have hi10 : i1 = 0#u32 := UScalar.eq_of_val_eq (by rw [hi1, hpar]; rfl)
          simp only [hi10, ↓reduceIte]
          step with f_spec inst C.P hasher C.pkSeed skSeed hH n hN hn hn32 ev act1 hpos1'
            (by have := hI'.active_le; omega) ad1 od as ⟨od2, hod2⟩
          step as ⟨k1, hk1⟩
          refine ⟨HashInv.next C order hord first size hfs p ad ev od act kk hI' hk15 p1 act1
            hact1 hdone1 hlast1 hp1 hc1 ad1 had1 ev od2 ?_ k1 hk1, by omega⟩
          intro j hj
          simp only [show ¬ (kk.val + 1) % 2 = 0 by omega, ↓reduceIte]
          rw [hod2 j hj, hset1 j hj, hcur j (by omega), Chains.node_succ]
        · rename_i hpos1
          have h0 : act1.val = 0 := by scalar_tac
          step as ⟨k1, hk1⟩
          refine ⟨HashInv.next C order hord first size hfs p ad ev od act kk hI' hk15 p1 act1
            hact1 hdone1 hlast1 hp1 hc1 ad (fun j hj => ?_) ev od (fun j hj => by omega) k1 hk1,
            by omega⟩
          obtain ⟨c0, h0, hc0, hc0'⟩ := hI'.addrs_at j hj
          exact ⟨c0, h0, hc0, hc0'⟩
      · -- `k` odd: hash from `odd` into `even`
        rename_i hi0
        have hpar : kk.val % 2 = 1 := by
          have : ¬ i.val = 0 := fun e => hi0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
          omega
        have hcur : ∀ j < act.val, nodeBytes C.P.n od.val[j]! =
            C.node order.val[first.val + j]!.val kk.val := by
          intro j hj; have := hI'.nodes j hj
          simp only [show ¬ kk.val % 2 = 0 by omega, ↓reduceIte] at this; exact this
        step with hdrop od hcur as ⟨p1, act1, hact1, hdone1, hlast1, hp1, hc1⟩
        split
        · rename_i hpos1
          have hpos1' : 0 < act1.val := by scalar_tac
          step with set_hash_loop_spec C hL startA hs hs15 order hord first size act1.val hfs
            (by have := hI'.active_le; omega) hsize8 kk hk15 { start := 0#usize, «end» := act1 } ad
            rfl (by simp) hI'.addrs_at (by simp) as ⟨ad1, had1, hset1⟩
          step as ⟨i1, hi1⟩
          have hi10 : ¬ i1 = 0#u32 := fun e => by
            have := congrArg UScalar.val e; rw [hi1] at this; simp at this; omega
          simp only [hi10, ↓reduceIte]
          step with f_spec inst C.P hasher C.pkSeed skSeed hH n hN hn hn32 od act1 hpos1'
            (by have := hI'.active_le; omega) ad1 ev as ⟨ev2, hev2⟩
          step as ⟨k1, hk1⟩
          refine ⟨HashInv.next C order hord first size hfs p ad ev od act kk hI' hk15 p1 act1
            hact1 hdone1 hlast1 hp1 hc1 ad1 had1 ev2 od ?_ k1 hk1, by omega⟩
          intro j hj
          simp only [show (kk.val + 1) % 2 = 0 by omega, ↓reduceIte]
          rw [hev2 j hj, hset1 j hj, hcur j (by omega), Chains.node_succ]
        · rename_i hpos1
          have h0 : act1.val = 0 := by scalar_tac
          step as ⟨k1, hk1⟩
          refine ⟨HashInv.next C order hord first size hfs p ad ev od act kk hI' hk15 p1 act1
            hact1 hdone1 hlast1 hp1 hc1 ad (fun j hj => ?_) ev od (fun j hj => by omega) k1 hk1,
            by omega⟩
          obtain ⟨c0, h0, hc0, hc0'⟩ := hI'.addrs_at j hj
          exact ⟨c0, h0, hc0, hc0'⟩
    · rename_i hpos
      simp only [WP.spec_ok]
      have h0 : act.val = 0 := by scalar_tac
      refine ⟨hI'.pk_length, fun j hj => ?_, fun c hc => ?_⟩
      · obtain ⟨c0, h0, hc0, -⟩ := hI'.addrs_at j hj
        exact ⟨c0, h0, hc0⟩
      · rw [hI'.chunks c hc, h0]
        split_ifs <;> first | rfl | omega
  · exact hI

private theorem size_spec (i first i1 lanes : Usize) (hi1 : i1.val = i.val - first.val)
    (hf : first.val < i.val) :
    (if i1 < lanes then i - first else ok lanes) ⦃ size =>
      size.val = min (i.val - first.val) lanes.val ⦄ := by
  split
  · rename_i h
    have : i1.val < lanes.val := by simpa using h
    step as ⟨z, hz⟩
    omega
  · rename_i h
    have : ¬ i1.val < lanes.val := by simpa using h
    simp only [WP.spec_ok]
    omega

/-- The groups of lanes from `first` on: every chain ends at its public key
chunk. -/
private theorem group_loop_spec {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK)
    (hasher : mid.slhdsa.Hasher X PK SK) (C : Chains) (skSeed : List Byte)
    (hH : Hashes inst C.P hasher C.pkSeed skSeed) (n : Usize) (hN : inst.N = ok n)
    (hn : n.val = C.P.n) (hn32 : C.P.n ≤ 32) (hL : C.L ≤ 67)
    (startA stepsA : Std.Array U8 67#usize) (hs : ∀ c < C.L, startA.val[c]!.val = C.start c)
    (hst : ∀ c < C.L, stepsA.val[c]!.val = C.steps c)
    (hsum : ∀ c < C.L, C.start c + C.steps c = 15)
    (order : Std.Array Usize 67#usize) (hord : Sorted C order)
    (lanes : Usize) (hl0 : 0 < lanes.val) (hl8 : lanes.val ≤ 8) (len : Usize) (hlen : len.val = C.L)
    (pk : Slice U8) (addrs : Std.Array Address 8#usize) (first : Usize) (hf : first.val ≤ C.L)
    (hpk : pk.length = C.L * C.P.n) (ha : ∀ j < 8, ∃ c h, bytes addrs.val[j]! = C.addr c h)
    (hc : ∀ c < C.L, chunk C.P.n c (bv pk.val) =
      if pos C.steps C.L c < first.val then C.final c else C.sig c) :
    mid.slhdsa.wots_pk_from_sig_loop4 inst len hasher pk n lanes startA stepsA order addrs first
      ⦃ r => r.length = C.L * C.P.n ∧ ∀ c < C.L, chunk C.P.n c (bv r.val) = C.final c ⦄ := by
  unfold mid.slhdsa.wots_pk_from_sig_loop4
  apply loop.spec_decr_nat (fun x => C.L - x.2.2.val)
    (fun x => x.2.2.val ≤ C.L ∧ x.1.length = C.L * C.P.n ∧
      (∀ j < 8, ∃ c h, bytes x.2.1.val[j]! = C.addr c h) ∧
      ∀ c < C.L, chunk C.P.n c (bv x.1.val) =
        if pos C.steps C.L c < x.2.2.val then C.final c else C.sig c)
  · rintro ⟨p, ad, fs⟩ ⟨hf', hpl, ha', hc'⟩
    simp only at hf' hpl ha' hc' ⊢
    unfold mid.slhdsa.wots_pk_from_sig_loop4.body
    split
    · rename_i hlt
      have hlt' : fs.val < C.L := by have : fs.val < len.val := by simpa using hlt
                                     omega
      step as ⟨i1, hi1⟩
      step with size_spec len fs i1 lanes hi1 (by omega) as ⟨size, hsize⟩
      have hsz : size.val ≤ 8 := by rw [hsize]; omega
      have hfsz : fs.val + size.val ≤ C.L := by rw [hsize]; omega
      have hsz0 : 0 < size.val := by rw [hsize]; omega
      step with fill_loop_spec C p n hn hn32 hL hpl order hord fs size.val hfsz hsz
        (fun j hj => by
          have hp : fs.val + j < C.L := by omega
          rw [hc' _ (hord _ hp).1, (hord _ hp).2]
          simp only [show ¬ fs.val + j < fs.val by omega, ↓reduceIte])
        { start := 0#usize, «end» := size } ad
        (Std.Array.repeat 8#usize (Std.Array.repeat 32#usize 0#u8)) rfl (by simp)
        (fun j hj => by
          obtain ⟨c0, h0, hc0⟩ := ha' j hj
          exact ⟨c0, h0, hc0, fun h => by simp at h⟩)
        (fun j hj => by simp at hj) as ⟨ad1, ev1, had1, hev1⟩
      step with hash_loop_spec inst hasher C skSeed hH n hN hn hn32 hL startA stepsA hs hst hsum
        order hord fs size.val hfsz hsz p ad1 ev1
        (Std.Array.repeat 8#usize (Std.Array.repeat 32#usize 0#u8)) size 0#u32
        { k_le := by simp
          active_le := le_refl _
          hashing := fun j hj => by simp
          finished := fun j h1 h2 => by omega
          nodes := fun j hj => by
            simp only [show (0#u32).val % 2 = 0 by rfl, ↓reduceIte]
            rw [hev1 j hj]
            rfl
          chunks := fun c hc => by
            rw [hc' c hc]
            split_ifs <;> first | rfl | omega
          addrs_at := had1
          pk_length := hpl } as ⟨p2, ad2, hp2l, had2, hc2⟩
      step as ⟨fs1, hfs1⟩
      refine ⟨by omega, hp2l, had2, ?_, by omega⟩
      intro c hc
      rw [hfs1]
      exact hc2 c hc
    · rename_i hge
      simp only [WP.spec_ok]
      have hge' : C.L ≤ fs.val := by have : ¬ fs.val < len.val := by simpa using hge
                                     omega
      refine ⟨hpl, fun c hc => ?_⟩
      rw [hc' c hc]
      simp only [show pos C.steps C.L c < fs.val by have := pos_lt C.steps C.L c hc; omega,
        ↓reduceIte]
  · exact ⟨hf, hpk, ha, hc⟩

/-! ## WOTS+ public keys from signatures -/

/-- Algorithm 8's chains, laid end to end before `T` compresses them. -/
def pkChains (P : Params) (sig M pkSeed ADRS : List Byte) : List Byte :=
  (List.range P.len).flatMap fun i =>
    chain P ((sig.drop (i * P.n)).take P.n) (wotsMsg P M)[i]! (Params.w - 1 - (wotsMsg P M)[i]!)
      pkSeed (setChainAddress ADRS i)

theorem wotsPkFromSig_eq (P : Params) (sig M pkSeed ADRS : List Byte) :
    wotsPkFromSig P sig M pkSeed ADRS =
      T P pkSeed (setKeyPairAddress (setTypeAndClear ADRS rind.spec.slhdsa.WOTS_PK)
        (getKeyPairAddress ADRS))
        (pkChains P sig M pkSeed ADRS) := rfl

/-- A chain sets its hash address before each hash. -/
theorem chain_adrs (P : Params) (X : List Byte) (i s : Nat) (pkSeed : List Byte)
    (l t ty kp c h h' : Nat) :
    chain P X i s pkSeed (adrs l t ty kp c h) = chain P X i s pkSeed (adrs l t ty kp c h') := by
  simp only [chain, setHashAddress_adrs]

/-- Algorithm 8's chains set their chain and hash addresses. -/
theorem pkChains_adrs (P : Params) (sig M pkSeed : List Byte) (l t ty kp c i c' i' : Nat) :
    pkChains P sig M pkSeed (adrs l t ty kp c i) = pkChains P sig M pkSeed (adrs l t ty kp c' i') := by
  simp only [pkChains, setChainAddress_adrs, chain, setHashAddress_adrs]

theorem wotsMsg_take (P : Params) (M : List Byte) (hn : P.n ≤ M.length) (hlen : P.len2 = 3) :
    wotsMsg P (M.take P.n) = wotsMsg P M := by
  rw [wotsMsg_nibbles P M hn hlen, wotsMsg_nibbles P (M.take P.n) (by simp; omega) hlen,
    List.take_take, Nat.min_self]

/-- The lanes SLH-DSA hashes at once: eight, or four where SHAKE lacks
eight-way Keccak. -/
theorem lanes_spec {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (b : Bool)
    (hS : inst.SHAKE = ok b) (h8 : ∃ b8, low.generic.keccak4x.sha3_keccak8x_available = ok b8) :
    mid.slhdsa.lanes inst ⦃ v => 0 < v.val ∧ v.val ≤ 8 ⦄ := by
  obtain ⟨b8, h8⟩ := h8
  unfold mid.slhdsa.lanes
  simp only [hS, h8, bind_ok]
  split <;> (try split) <;> simp

/-- `wots_pk_from_sig` writes algorithm 8's chains for a signature `sig` on
the first `n` bytes of `message`. -/
theorem wots_pk_from_sig_spec {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (P : Params)
    (hasher : mid.slhdsa.Hasher X PK SK) (pkSeed skSeed : List Byte)
    (hH : Hashes inst P hasher pkSeed skSeed) (n len : Usize) (hN : inst.N = ok n)
    (hn : n.val = P.n) (hwidths : P.n = 16 ∨ P.n = 24 ∨ P.n = 32) (hLEN : inst.LEN = ok len)
    (hlen : len.val = P.len) (hlanes : mid.slhdsa.lanes inst ⦃ v => 0 < v.val ∧ v.val ≤ 8 ⦄)
    (pk sig : Slice U8) (hsig : sig.length = P.len * P.n) (hpk : pk.length = P.len * P.n)
    (message : Std.Array U8 32#usize) (addr : Address) (l t ty kp c h : Nat)
    (ha : bytes addr = adrs l t ty kp c h) :
    mid.slhdsa.wots_pk_from_sig inst hasher pk sig message addr ⦃ r =>
      r.length = P.len * P.n ∧
      bv r.val = pkChains P (bv sig.val) (nodeBytes P.n message) pkSeed (adrs l t ty kp c h) ⦄ := by
  have hlen1 : P.len1 = 2 * P.n := by simp [Params.len1, Params.lgw]; omega
  have hlen2 := checksum_width P hwidths
  have hL : P.len = 2 * P.n + 3 := by simp [Params.len, hlen1, hlen2]
  have hn32 : P.n ≤ 32 := by omega
  have hL67 : P.len ≤ 67 := by omega
  unfold mid.slhdsa.wots_pk_from_sig
  simp only [hN, hLEN, bind_ok]
  step with hlanes as ⟨lanes, hl0, hl8⟩
  step with lift_eq_spec (Std.Array.to_slice message) as ⟨s, hs⟩
  subst s
  have hml : message.val.length = 32 := message.property
  step with chain_lengths_spec inst P n hN hn hwidths message.to_slice (by simp; omega) as
    ⟨startA, hstartA⟩
  -- The digits: the message's base-16 digits and checksum.
  have hmsg : wotsMsg P (message.to_slice.val.map (·.bv)) =
      wotsMsg P (nodeBytes P.n message) := by
    rw [Array.val_to_slice, nodeBytes, wotsMsg_take P _ (by simp; omega) hlen2]
  rw [hmsg] at hstartA
  have hstart : ∀ c' < P.len, startA.val[c']!.val = (wotsMsg P (nodeBytes P.n message))[c']! := by
    intro c' hc'
    have hcl : c' < startA.val.length := by rw [startA.property]; simp; omega
    have hcl2 : c' < ((startA.val.take (2 * P.n + 3)).map (·.val)).length := by simp; omega
    rw [getElem!_pos startA.val c' hcl, ← hstartA, getElem!_pos _ c' hcl2, List.getElem_map,
      List.getElem_take]
  have hle15 : ∀ c' < P.len, (wotsMsg P (nodeBytes P.n message))[c']! ≤ 15 := fun c' _ => by
    have := wotsMsg_digit_le P (nodeBytes P.n message) c'
    simpa [Params.w, Params.lgw] using this
  step with steps_loop_spec startA P.len hL67 (fun c' hc' => by rw [hstart c' hc']; exact hle15 c' hc')
    { start := 0#usize, «end» := len } (Std.Array.repeat 67#usize 0#u8) hlen (by simp)
    (by simp) as ⟨stepsA, hstepsA⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ pk sig (by omega) as ⟨pk1, hpk1⟩
  subst pk1
  let C : Chains :=
    { P := P, L := P.len, start := fun c' => (wotsMsg P (nodeBytes P.n message))[c']!,
      steps := fun c' => 15 - (wotsMsg P (nodeBytes P.n message))[c']!,
      sig := fun c' => chunk P.n c' (bv sig.val), pkSeed := pkSeed, layer := l, tree := t,
      type := ty, keypair := kp, hash := h }
  have hst : ∀ c' < C.L, stepsA.val[c']!.val = C.steps c' := fun c' hc' => by
    rw [hstepsA c' hc', hstart c' hc']
  have hs : ∀ c' < C.L, startA.val[c']!.val = C.start c' := hstart
  have h15 : ∀ c' < C.L, C.steps c' ≤ 15 := fun c' _ => by
    show 15 - _ ≤ 15
    omega
  have hsum : ∀ c' < C.L, C.start c' + C.steps c' = 15 := fun c' hc' => by
    show (wotsMsg P (nodeBytes P.n message))[c']! + (15 - (wotsMsg P (nodeBytes P.n message))[c']!) = 15
    have := hle15 c' hc'
    omega
  step with counts_loop_spec stepsA C.L hL67 C.steps hst h15 { start := 0#usize, «end» := len }
    (Std.Array.repeat 16#usize 0#usize) hlen (by simp)
    (fun s' hs' => by rw [repeat_get _ _ _ (by simpa using hs')]; simp [equal]) as
    ⟨counts1, hcounts1⟩
  step with lift_eq_spec (UScalar.cast .Usize mid.slhdsa.W) as ⟨i1, hi1⟩
  step with starts_loop_spec C.steps C.L hL67 { start := 0#usize, «end» := i1 } counts1 0#usize
    (by rw [hi1, w_usize]) (by simp)
    (by rw [show (0#usize).val = 0 from rfl,
      atLeast_of_lt C.steps C.L 16 (fun c' hc' => by have := h15 c' hc'; omega)])
    (fun s' hs' => by
      rw [hcounts1 s' hs']
      simp only [show ¬ 16 - ({ start := 0#usize, «end» := i1 } :
        core.ops.range.Range Usize).start.val ≤ s' by simp; omega, ↓reduceIte]
      rfl) as
    ⟨counts2, hcounts2⟩
  step with order_loop_spec stepsA C.L hL67 C.steps hst h15 { start := 0#usize, «end» := len }
    counts2 (Std.Array.repeat 67#usize 0#usize) hlen (by simp)
    (fun s' hs' => by
      have h0 : equal C.steps
          (({ start := 0#usize, «end» := len } : core.ops.range.Range Usize).start.val) s' = 0 := by
        simp [equal]
      rw [hcounts2 s' hs', h0, Nat.add_zero]) (fun c' hc' => by simp at hc') as
    ⟨order1, horder1⟩
  have hord : Sorted C order1 := by
    intro p hp
    obtain ⟨c', hc', hpc⟩ := pos_surjective C.steps C.L p hp
    rw [← hpc, horder1 c' hc']
    exact ⟨hc', rfl⟩
  apply WP.spec_mono (group_loop_spec inst hasher C skSeed hH n hN hn hn32 hL67 startA stepsA hs hst
    hsum order1 hord lanes hl0 hl8 len hlen sig (Std.Array.repeat 8#usize addr) 0#usize (by simp)
    (by rw [hsig]) (fun j hj => ⟨c, h, by rw [repeat_get _ _ _ (by simpa using hj), ha]; rfl⟩)
    (fun c' hc' => by simp; rfl))
  intro r ⟨hrl, hrc⟩
  refine ⟨hrl, ?_⟩
  have hX : ∀ c' < P.len, (chunk P.n c' (bv sig.val)).length = P.n := fun c' hc' => by
    have := mul_add_le c' P.len P.n hc'
    simp only [chunk, List.length_take, List.length_drop, bv, List.length_map]
    change min P.n (sig.length - c' * P.n) = P.n
    omega
  have hf : ∀ j < P.len, (chain P ((((bv sig.val)).drop (j * P.n)).take P.n)
      (wotsMsg P (nodeBytes P.n message))[j]! (Params.w - 1 - (wotsMsg P (nodeBytes P.n message))[j]!)
      pkSeed (setChainAddress (adrs l t ty kp c h) j)).length = P.n := fun j hj =>
    length_chain P hn32 _ (hX j hj) _ _ _ _
  apply eq_of_chunks P.n P.len _ _ (by simp only [bv, List.length_map]; exact hrl)
    (length_flatMap_range _ P.n P.len hf)
  intro c' hc'
  rw [hrc c' hc', chunk_flatMap _ P.n P.len c' hf hc', setChainAddress_adrs]
  simp only [Chains.final, Chains.node, Chains.addr, C, Params.w, Params.lgw]
  rfl

end rind.x86_64.SlhDsaChains
