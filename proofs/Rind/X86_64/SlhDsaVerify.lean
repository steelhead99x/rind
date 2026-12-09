module
public import Rind.X86_64.SlhDsaAddress
public import Rind.X86_64.SlhDsaDigits
public import Rind.X86_64.SlhDsaHash
public import Rind.SlhDsaTree
import Rind.Bytes
@[expose] public section

/-! SLH-DSA's verification below its API: the climb up a tree from a leaf
and its authentication path, FORS's indices, and FORS's public key from a
signature, against FIPS 205.

The hashes are an assumption here, `Hashes`: that the `Hasher` computes
FIPS 205's `F`, `H`, `T_l`, and `PRF`, one lane or several at once, under
its `PK.seed` and `SK.seed`. -/

open Aeneas Aeneas.Std Result rind.spec.slhdsa

namespace rind.x86_64.SlhDsaVerify

open mid.slhdsa SlhDsaAddress SlhDsaHash

/-! ## Climbing a tree -/

private theorem div_add_of_dvd (a b m : Nat) (h : 2 ^ m ∣ a) : (a + b) / 2 ^ m = a / 2 ^ m + b / 2 ^ m :=
  Nat.add_div_of_dvd_right h

/-- Two `n`-byte halves copied into a zeroed 64-byte buffer. -/
private theorem two_copies (n : Nat) (hn : 2 * n ≤ 64) (x y : List U8) (hx : x.length = n)
    (hy : y.length = n) :
    (((List.replicate 64 0#u8).setSlice! 0 x).setSlice! n y).take (2 * n) = x ++ y := by
  have h1 : (List.replicate 64 0#u8).setSlice! 0 x =
      x ++ List.replicate n 0#u8 ++ List.replicate (64 - 2 * n) 0#u8 := by
    rw [rind.spec.setSlice!_zero _ _ (by simp; omega), List.drop_replicate, hx, List.append_assoc,
      List.replicate_append_replicate]
    congr 2
    omega
  have h2 := rind.spec.setSlice!_append x (List.replicate n 0#u8)
    (List.replicate (64 - 2 * n) 0#u8) y (by simp [hy])
  rw [hx] at h2
  rw [h1, h2, List.take_left' (by simp [hx, hy]; omega)]

private theorem bv_cat (x y : List U8) : bv (x ++ y) = bv x ++ bv y := List.map_append

private theorem bv_slice_zero (n : Nat) (a : Std.Array U8 32#usize) :
    bv (a.val.slice 0 n) = nodeBytes n a := by
  simp [bv, nodeBytes, List.slice, List.map_take]

/-- One step up from node `idx / 2^k`: what the climb's `k`th step hashes. -/
private theorem compute_root_loop_spec {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK)
    (P : Params) (hasher : mid.slhdsa.Hasher X PK SK) (pkSeed skSeed : List Byte)
    (hH : Hashes inst P hasher pkSeed skSeed) (n : Usize) (hn : n.val = P.n) (hn0 : 0 < P.n)
    (hn32 : P.n ≤ 32) (leaf0 : List Byte) (leaf_idx idx_offset : U32) (auth_path : Slice U8)
    (h : Usize) (hh : h.val ≤ 32) (l t ty kp c i : Nat)
    (hoff : 2 ^ h.val ∣ idx_offset.val) (hsum : idx_offset.val + leaf_idx.val < 2 ^ 32)
    (hauth : h.val * P.n ≤ auth_path.length)
    (iter : core.ops.range.Range Usize) (li off : U32) (addr : Address)
    (node : Std.Array U8 32#usize) (he : iter.end = h) (hk : iter.start.val ≤ h.val)
    (hli : li.val = leaf_idx.val / 2 ^ iter.start.val)
    (hoffk : off.val = idx_offset.val / 2 ^ iter.start.val)
    (hfold : ∃ c', (List.range iter.start.val).foldl
      (climbStep P pkSeed (auth_path.val.map (·.bv)) (idx_offset.val + leaf_idx.val))
        (leaf0, setTreeIndex (adrs l t ty kp c i) (idx_offset.val + leaf_idx.val)) =
        (nodeBytes P.n node, adrs l t ty kp c' ((idx_offset.val + leaf_idx.val) / 2 ^ iter.start.val)))
    (haddr : ∃ c' i', bytes addr = adrs l t ty kp c' i') :
    mid.slhdsa.compute_root_loop inst iter hasher li off auth_path addr n node ⦃ r =>
      nodeBytes P.n r.1 = climb P leaf0 (idx_offset.val + leaf_idx.val) h.val
        (auth_path.val.map (·.bv)) pkSeed (adrs l t ty kp c i) ∧
      ∃ c' i', bytes r.2 = adrs l t ty kp c' i' ⦄ := by
  set idx := idx_offset.val + leaf_idx.val with hidx
  set AUTH := auth_path.val.map (·.bv) with hAUTH
  unfold mid.slhdsa.compute_root_loop
  apply loop.spec_decr_nat (fun x => h.val - x.1.start.val)
    (fun x => x.1.end = h ∧ x.1.start.val ≤ h.val ∧ x.2.1.val = leaf_idx.val / 2 ^ x.1.start.val ∧
      x.2.2.1.val = idx_offset.val / 2 ^ x.1.start.val ∧
      (∃ c', (List.range x.1.start.val).foldl (climbStep P pkSeed AUTH idx)
        (leaf0, setTreeIndex (adrs l t ty kp c i) idx) =
          (nodeBytes P.n x.2.2.2.2, adrs l t ty kp c' (idx / 2 ^ x.1.start.val))) ∧
      ∃ c' i', bytes x.2.2.2.1 = adrs l t ty kp c' i')
  · rintro ⟨it, li, off, ad, nd⟩ ⟨he', hk', hli', hoff', ⟨c', hf⟩, c'', i'', had⟩
    simp only at he' hk' hli' hoff' hf had ⊢
    unfold mid.slhdsa.compute_root_loop.body
    have hEnd : it.end.val = h.val := congrArg (·.val) he'
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, next, ho, hs, hEnd'⟩
      subst o
      have hn32' : n.val ≤ 32 := by omega
      have hkh : it.start.val < h.val := by omega
      have hnk : (it.start.val + 1) * P.n ≤ auth_path.length :=
        le_trans (Nat.mul_le_mul_right _ hkh) hauth
      -- `idx_offset`'s bits below `h` are zero, so the node's index is the
      -- offset's plus the leaf's, and its parity the leaf's.
      have hdvd : ∀ j ≤ h.val, 2 ^ j ∣ idx_offset.val :=
        fun j hj => Nat.dvd_trans (Nat.pow_dvd_pow 2 hj) hoff
      have hsplit : ∀ j ≤ h.val, idx / 2 ^ j = idx_offset.val / 2 ^ j + leaf_idx.val / 2 ^ j :=
        fun j hj => div_add_of_dvd _ _ _ (hdvd j hj)
      have hoffeven : (idx_offset.val / 2 ^ it.start.val) % 2 = 0 := by
        obtain ⟨q, hq⟩ := hdvd (it.start.val + 1) (by omega)
        rw [hq, pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
        omega
      have hpar : (idx / 2 ^ it.start.val) % 2 = li.val % 2 := by
        rw [hsplit _ hk', hli']
        omega
      step as ⟨i0, hi0⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨sib, hsib, hsibl⟩
      have hsibv : bv sib.val = (AUTH.drop (it.start.val * P.n)).take P.n := by
        rw [hsib, hi0, hi2, hi1, hn, List.slice]
        simp only [bv, hAUTH, List.map_take, List.map_drop]
        congr 1
        rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
      have hsibl' : sib.length = P.n := by
        rw [hsibl, hi2, hi1, hi0, hn, Nat.add_mul, Nat.one_mul]
        omega
      step as ⟨i3, hi3⟩
      -- `pair`: the node and its sibling, in their order in the tree.
      apply WP.spec_bind (Pₘ := fun (pair1 : Std.Array U8 64#usize) =>
        bv (pair1.val.take (2 * P.n)) = if li.val % 2 = 0 then nodeBytes P.n nd ++ bv sib.val
          else bv sib.val ++ nodeBytes P.n nd)
      · have hpar' : (i3 = 0#u32) ↔ li.val % 2 = 0 := by
          have : i3.val = li.val % 2 := by
            rw [hi3, UScalar.val_and]
            simp
          constructor
          · intro h0
            rw [← this, h0]
            rfl
          · intro h0
            apply UScalar.eq_of_val_eq
            rw [this, h0]
            rfl
        have hsl' : sib.val.length = n.val := by rw [hn]; exact hsibl'
        have hndl : nd.val.length = 32 := nd.property
        split
        · rename_i h0
          step as ⟨s0, back0, hs0, hsl0, hback0⟩
          step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := n }
            nd.to_slice (by simp; omega) as ⟨s1, hs1, hsl1⟩
          step with core.slice.Slice.copy_from_slice.step_spec _ s0 s1 (by rw [hsl0, hsl1])
            as ⟨s2, hs2⟩
          subst s2
          step as ⟨i4, hi4⟩
          step as ⟨s3, back1, hs3, hsl3, hback1⟩
          step with core.slice.Slice.copy_from_slice.step_spec _ s3 sib
            (by rw [hsl3, hi4, hsibl', hn]; omega) as ⟨s4, hs4⟩
          subst s4
          simp only [hpar'.mp h0, ↓reduceIte]
          rw [hback1, hback0, hs1, Array.val_to_slice, Array.repeat_val,
            show (64#usize).val = 64 from rfl, ← hn,
            two_copies n.val (by omega) (nd.val.slice 0 n.val) sib.val
              (by simp [List.slice, hndl]; omega) hsl', bv_cat, bv_slice_zero]
        · rename_i h0
          step as ⟨s0, back0, hs0, hsl0, hback0⟩
          step with core.slice.Slice.copy_from_slice.step_spec _ s0 sib
            (by rw [hsl0, hsibl', hn]) as ⟨s1, hs1⟩
          subst s1
          step as ⟨i4, hi4⟩
          step as ⟨s2, back1, hs2, hsl2, hback1⟩
          step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := n }
            nd.to_slice (by simp; omega) as ⟨s3, hs3, hsl3⟩
          step with core.slice.Slice.copy_from_slice.step_spec _ s2 s3
            (by rw [hsl2, hsl3, hi4]; omega) as ⟨s4, hs4⟩
          subst s4
          simp only [show ¬ li.val % 2 = 0 from fun h => h0 (hpar'.mpr h), ↓reduceIte]
          rw [hback1, hback0, hs3, Array.val_to_slice, Array.repeat_val,
            show (64#usize).val = 64 from rfl, ← hn,
            two_copies n.val (by omega) sib.val (nd.val.slice 0 n.val) hsl'
              (by simp [List.slice, hndl]; omega), bv_cat, bv_slice_zero]
      intro pair1 hpair
      step as ⟨li1, hli1⟩
      step as ⟨off1, hoff1⟩
      have hli1' : li1.val = leaf_idx.val / 2 ^ (it.start.val + 1) := by
        rw [hli1, hli', Nat.shiftRight_eq_div_pow, pow_one, Nat.div_div_eq_div_mul, pow_succ]
      have hoff1' : off1.val = idx_offset.val / 2 ^ (it.start.val + 1) := by
        rw [hoff1, hoff', Nat.shiftRight_eq_div_pow, pow_one, Nat.div_div_eq_div_mul, pow_succ]
      have hsum1 : li1.val + off1.val = idx / 2 ^ (it.start.val + 1) := by
        rw [hli1', hoff1', hsplit _ (by omega), Nat.add_comm]
      have hsum1' : li1.val + off1.val < 2 ^ 32 := by
        rw [hsum1]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hsum
      step as ⟨i4, hi4⟩
      have hi4' : i4.val = it.start.val := by
        rw [hi4, UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by simp; omega)
      step as ⟨i5, hi5⟩
      step with set_tree_height_spec ad i5 as ⟨ad1, had1⟩
      step as ⟨i6, hi6⟩
      step with set_tree_index_spec ad1 i6 as ⟨ad2, had2⟩
      step as ⟨i7, hi7⟩
      step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := i7 }
        pair1.to_slice (by simp [hi7]; omega) as ⟨s, hs', hsl⟩
      have hsv : bv s.val = if (idx / 2 ^ it.start.val) % 2 = 0 then nodeBytes P.n nd ++
          (AUTH.drop (it.start.val * P.n)).take P.n
        else (AUTH.drop (it.start.val * P.n)).take P.n ++ nodeBytes P.n nd := by
        rw [hs', Array.val_to_slice, hi7, List.slice, List.drop_zero, Nat.sub_zero, hn, hpar, hpair,
          hsibv]
      have hsl' : s.length = 2 * P.n := by rw [hsl, hi7, hn]
      step with hH.thash1 s ad2 (by omega) (by omega) as ⟨node1, hnode1⟩
      have hk1 : next.start.val = it.start.val + 1 := hs
      have hi6' : i6.val = idx / 2 ^ (it.start.val + 1) := by rw [hi6, hsum1]
      have hi5' : i5.val = it.start.val + 1 := by rw [hi5, hi4']
      have had2' : bytes ad2 = adrs l t ty kp (it.start.val + 1) (idx / 2 ^ (it.start.val + 1)) := by
        rw [had2, had1, had, setTreeHeight_adrs, setTreeIndex_adrs, hi5', hi6']
      refine ⟨by rw [hEnd', he'], by omega, by rw [hk1, hli1'], by rw [hk1, hoff1'],
        ⟨it.start.val + 1, ?_⟩, ⟨_, _, had2'⟩, by omega⟩
      rw [hk1, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hf,
        climbStep_adrs P pkSeed AUTH _ l t ty kp c' idx it.start.val (by omega)]
      have hTh := Th_two P hn0 pkSeed (bytes ad2) (bv s.val) (by simp [bv, hsl'])
      simp only [bv] at hTh hnode1 hsv
      rw [hnode1, hTh, had2', hsv]
      split_ifs <;> rfl
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, next, ho, _⟩
      subst o
      have hEq : it.start.val = h.val := by omega
      simp only [WP.spec_ok]
      refine ⟨?_, c'', i'', had⟩
      rw [climb_eq, ← hEq, hf]
  · exact ⟨he, hk, hli, hoffk, hfold, haddr⟩

/-- `compute_root`: the climb from `leaf` by its authentication path, as
FIPS 205's `climb`, at any address of the tree's layer, tree, type, and key
pair; it leaves the address there. -/
theorem compute_root_spec {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK)
    (P : Params) (hasher : mid.slhdsa.Hasher X PK SK) (pkSeed skSeed : List Byte)
    (hH : Hashes inst P hasher pkSeed skSeed) (n : Usize) (hN : inst.N = ok n) (hn : n.val = P.n)
    (hn0 : 0 < P.n) (hn32 : P.n ≤ 32) (leaf : Std.Array U8 32#usize) (leaf_idx idx_offset : U32)
    (auth_path : Slice U8) (h : Usize) (hh : h.val ≤ 32) (l t ty kp c i : Nat)
    (hoff : 2 ^ h.val ∣ idx_offset.val) (hsum : idx_offset.val + leaf_idx.val < 2 ^ 32)
    (hauth : h.val * P.n ≤ auth_path.length) (addr : Address)
    (haddr : ∃ c' i', bytes addr = adrs l t ty kp c' i') :
    mid.slhdsa.compute_root inst hasher leaf leaf_idx idx_offset auth_path h addr ⦃ r =>
      nodeBytes P.n r.1 = climb P (nodeBytes P.n leaf) (idx_offset.val + leaf_idx.val) h.val
        (bv auth_path.val) pkSeed (adrs l t ty kp c i) ∧
      ∃ c' i', bytes r.2 = adrs l t ty kp c' i' ⦄ := by
  unfold mid.slhdsa.compute_root
  simp only [hN, bind_ok]
  exact compute_root_loop_spec inst P hasher pkSeed skSeed hH n hn hn0 hn32 (nodeBytes P.n leaf)
    leaf_idx idx_offset auth_path h hh l t ty kp c i hoff hsum hauth _ _ _ addr leaf rfl
    (by simp) (by simp) (by simp) ⟨c, by simp [setTreeIndex_adrs]⟩ haddr

/-! ## FORS's indices -/

private theorem lift_eq_spec {α : Type} (x : α) : lift x ⦃ y => y = x ⦄ := by
  simp only [lift, WP.spec_ok]

/-- `fors_indices`' inner loop: the bits of tree `i`'s index from the
`iter.start`th. -/
private theorem fors_indices_inner_spec (md : Slice U8) (i : Usize) (a : Nat) (ha : a ≤ 14)
    (iter : core.ops.range.Range Usize) (indices : Std.Array U32 35#usize) (offset : Usize)
    (hi : i.val < 35) (he : iter.end.val = a) (hs : iter.start.val ≤ a)
    (hoff : offset.val = i.val * a + iter.start.val) (hmd : (i.val + 1) * a ≤ 8 * md.length)
    (hidx : indices.val[i.val]!.val = bitsAt (bv md.val) (i.val * a) iter.start.val) :
    mid.slhdsa.fors_indices_loop0_loop0 iter md indices offset i ⦃ r =>
      r.1.val[i.val]!.val = bitsAt (bv md.val) (i.val * a) a ∧
      (∀ j, j ≠ i.val → r.1.val[j]! = indices.val[j]!) ∧ r.2.val = (i.val + 1) * a ⦄ := by
  unfold mid.slhdsa.fors_indices_loop0_loop0
  apply loop.spec_decr_nat (fun x => a - x.1.start.val)
    (fun x => x.1.end.val = a ∧ x.1.start.val ≤ a ∧ x.2.2.val = i.val * a + x.1.start.val ∧
      x.2.1.val[i.val]!.val = bitsAt (bv md.val) (i.val * a) x.1.start.val ∧
      ∀ j, j ≠ i.val → x.2.1.val[j]! = indices.val[j]!)
  · rintro ⟨it, ind, off⟩ ⟨he', hs', hoff', hidx', hrest⟩
    simp only at he' hs' hoff' hidx' hrest ⊢
    unfold mid.slhdsa.fors_indices_loop0_loop0.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, next, ho, hst, hEnd⟩
      subst o
      simp only
      have hoffmd : off.val / 8 < md.length := by
        have : off.val < (i.val + 1) * a := by rw [hoff', Nat.add_mul]; omega
        omega
      step with Usize.ShiftRight_IScalar_spec off 3#i32 (by decide)
        (by rcases System.Platform.numBits_eq with h | h <;> simp [h])
        as ⟨i1, hi1, _⟩
      have hi1' : i1.val = off.val / 8 := by rw [hi1, Nat.shiftRight_eq_div_pow]
      step with Slice.index_usize_spec md i1 (by rw [hi1']; exact hoffmd) as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step as ⟨bit, hbit⟩
      -- Bit `off` of `md`, most significant first.
      have hbit' : bit.val = bitAt (bv md.val) off.val := by
        have hmd : off.val / 8 < md.val.length := hoffmd
        have hi3' : i3.val = off.val % 8 := by
          rw [hi3, UScalar.val_and]
          exact Nat.and_two_pow_sub_one_eq_mod off.val 3
        have hi4' : i4.val = 7 - off.val % 8 := by rw [hi4, hi3']
        have hget : (bv md.val)[off.val / 8]!.toNat = i2.val := by
          rw [hi2]
          simp only [hi1']
          simp [bv, hmd]
        rw [hbit, UScalar.val_and, show (1#u8 : U8).val = 1 from rfl, Nat.and_one_is_mod, hi5, hi4', Nat.shiftRight_eq_div_pow, bitAt,
          hget]
      step as ⟨i6, hi6⟩
      step as ⟨i7, hi7⟩
      step with lift_eq_spec (core.convert.num.FromU32U8.from bit) as ⟨i8, hi8⟩
      step with lift_eq_spec (i7 ||| i8) as ⟨i9, hi9⟩
      step as ⟨ind', hind'⟩
      step as ⟨off1, hoff1⟩
      have hb := bitsAt_lt (bv md.val) (i.val * a) it.start.val
      have hb14 : bitsAt (bv md.val) (i.val * a) it.start.val < 2 ^ 14 :=
        lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hbit2 := bitAt_lt (bv md.val) off.val
      have hil : i.val < ind.val.length := by rw [ind.property]; simpa using hi
      have hi6' : i6.val = bitsAt (bv md.val) (i.val * a) it.start.val := by
        rw [hi6, ← hidx', getElem!_pos ind.val i.val hil]
      have hi7' : i7.val = 2 * i6.val := by
        rw [hi7, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)]
        ring
      have hi9' : i9.val =
          2 * bitsAt (bv md.val) (i.val * a) it.start.val + bitAt (bv md.val) off.val := by
        rw [hi9, UScalar.val_or, hi8, core.convert.num.FromU32U8.from_val_eq, hi7', hi6', ← hbit',
          show 2 * bitsAt (bv md.val) (i.val * a) it.start.val =
            bitsAt (bv md.val) (i.val * a) it.start.val <<< 1 by rw [Nat.shiftLeft_eq]; ring,
          ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]
      refine ⟨by rw [hEnd, he'], by omega, by rw [hoff1, hoff', hst]; ring, ?_, ?_, by omega⟩
      · rw [hst, hind', Std.Array.set_val_eq, List.getElem!_eq_getElem?_getD,
          List.getElem?_set_self hil, Option.getD_some, hi9', bitsAt_succ, hoff']
      · intro j hj
        rw [hind', ← hrest j hj, Std.Array.set_val_eq, List.getElem!_eq_getElem?_getD,
          List.getElem?_set_ne (Ne.symm hj), ← List.getElem!_eq_getElem?_getD]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, next, ho, _⟩
      subst o
      have hEq : it.start.val = a := by omega
      simp only [WP.spec_ok]
      refine ⟨by rw [hidx', hEq], hrest, by rw [hoff', hEq, Nat.add_mul, Nat.one_mul]⟩
  · exact ⟨he, hs, hoff, hidx, fun _ _ => rfl⟩

/-- FORS's indices: `base_2b(md, a, k)`. -/
theorem fors_indices_spec {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (P : Params)
    (k a : Usize) (hK : inst.K = ok k) (hA : inst.A = ok a) (hk : k.val = P.k) (ha : a.val = P.a)
    (hk35 : P.k ≤ 35) (ha14 : P.a ≤ 14) (ha0 : 0 < P.a) (md : Slice U8)
    (hmd : P.k * P.a ≤ 8 * md.length) :
    mid.slhdsa.fors_indices inst md ⦃ r =>
      ∀ i < P.k, r.val[i]!.val = (base2b (bv md.val) P.a P.k)[i]! ⦄ := by
  unfold mid.slhdsa.fors_indices mid.slhdsa.fors_indices_loop0
  simp only [hK, bind_ok]
  apply loop.spec_decr_nat (fun x => P.k - x.1.start.val)
    (fun x => x.1.end = k ∧ x.1.start.val ≤ P.k ∧ x.2.2.val = x.1.start.val * P.a ∧
      (∀ j < x.1.start.val, x.2.1.val[j]!.val = bitsAt (bv md.val) (j * P.a) P.a) ∧
      ∀ j, x.1.start.val ≤ j → x.2.1.val[j]!.val = 0)
  · rintro ⟨it, ind, off⟩ ⟨he', hs', hoff', hdone, hzero⟩
    simp only at he' hs' hoff' hdone hzero ⊢
    unfold mid.slhdsa.fors_indices_loop0.body
    have hEnd : it.end.val = P.k := by rw [he', hk]
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, next, ho, hst, hEnd'⟩
      subst o
      simp only [hA, bind_ok]
      step with fors_indices_inner_spec md it.start P.a ha14 { start := 0#usize, «end» := a } ind off
        (by omega) (by simp [ha]) (by simp) (by rw [hoff']; simp) (by
          have : (it.start.val + 1) * P.a ≤ P.k * P.a := Nat.mul_le_mul_right _ (by omega)
          omega)
        (by rw [hzero it.start.val le_rfl]; simp [bitsAt]) as ⟨ind1, off1, hcur, hrest, hoff1⟩
      refine ⟨by rw [hEnd', he'], by omega, by rw [hoff1, hst], ?_, ?_, by omega⟩
      · intro j hj
        rw [hst] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · rw [hrest j (by omega)]
          exact hdone j hj
        · exact hcur
      · intro j hj
        rw [hst] at hj
        rw [hrest j (by omega)]
        exact hzero j (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, next, ho, _⟩
      subst o
      simp only [WP.spec_ok]
      intro i hi
      rw [hdone i (by omega), base2b_eq_bitsAt _ _ _ ha0, List.getElem!_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range hi]
      rfl
  · refine ⟨rfl, by simp, by simp, fun j hj => by simp at hj, fun j _ => ?_⟩
    rw [Std.Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl

/-! ## FORS's public key from a signature -/

/-- The root of FORS tree `i`, as `fors_pkFromSig` climbs to it. -/
def forsRoot (P : Params) (sigFors md pkSeed ADRS : List Byte) (i : Nat) : List Byte :=
  let indices := base2b md P.a P.k
  let sk := (sigFors.drop (i * (P.a + 1) * P.n)).take P.n
  let idx := i * 2 ^ P.a + indices[i]!
  let node := F P pkSeed (setTreeIndex (setTreeHeight ADRS 0) idx) sk
  let auth := (sigFors.drop ((i * (P.a + 1) + 1) * P.n)).take (P.a * P.n)
  climb P node idx P.a auth pkSeed ADRS

theorem forsPkFromSig_eq (P : Params) (sigFors md pkSeed ADRS : List Byte) :
    forsPkFromSig P sigFors md pkSeed ADRS =
      T P pkSeed (setKeyPairAddress (setTypeAndClear ADRS rind.spec.slhdsa.FORS_ROOTS) (getKeyPairAddress ADRS))
        ((List.range P.k).flatMap (forsRoot P sigFors md pkSeed ADRS)) := rfl

/-- The FORS parameters the loops rely on: every set's, in table 2. -/
structure ForsBounds (P : Params) : Prop where
  n : P.n = 16 ∨ P.n = 24 ∨ P.n = 32
  a0 : 0 < P.a
  a14 : P.a ≤ 14
  k2 : 2 ≤ P.k
  k35 : P.k ≤ 35
  leaves : P.k * 2 ^ P.a < 2 ^ 32

private theorem fors_pk_from_sig_loop_spec {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK)
    (P : Params) (hP : ForsBounds P) (hasher : mid.slhdsa.Hasher X PK SK) (pkSeed skSeed : List Byte)
    (hH : Hashes inst P hasher pkSeed skSeed) (n : Usize) (hN : inst.N = ok n) (hn : n.val = P.n)
    (aU : Usize) (ha : aU.val = P.a) (sig : Slice U8) (md : List Byte) (tree_len : Usize)
    (htl : tree_len.val = (P.a + 1) * P.n) (hsig : P.k * ((P.a + 1) * P.n) ≤ sig.length)
    (indices : Std.Array U32 35#usize)
    (hind : ∀ i < P.k, indices.val[i]!.val = (base2b md P.a P.k)[i]!) (l t kp c0 i0 : Nat)
    (iter : core.ops.range.Range Usize) (tree_addr : Address) (roots : Std.Array U8 1120#usize)
    (he : iter.end.val = P.k) (hs : iter.start.val ≤ P.k)
    (haddr : ∃ c' i', bytes tree_addr = adrs l t rind.spec.slhdsa.FORS_TREE kp c' i')
    (hroots : bv (roots.val.take (iter.start.val * P.n)) = (List.range iter.start.val).flatMap
      (forsRoot P (bv sig.val) md pkSeed (adrs l t rind.spec.slhdsa.FORS_TREE kp c0 i0))) :
    mid.slhdsa.fors_pk_from_sig_loop inst aU iter hasher sig n tree_len tree_addr indices roots ⦃ r =>
      bv (r.val.take (P.k * P.n)) = (List.range P.k).flatMap
        (forsRoot P (bv sig.val) md pkSeed (adrs l t rind.spec.slhdsa.FORS_TREE kp c0 i0)) ⦄ := by
  have hn32 : P.n ≤ 32 := by rcases hP.n with h | h | h <;> omega
  have hn0 : 0 < P.n := by rcases hP.n with h | h | h <;> omega
  have hk35 := hP.k35
  have ha14 := hP.a14
  set ADRS := adrs l t rind.spec.slhdsa.FORS_TREE kp c0 i0 with hADRS
  set R := forsRoot P (bv sig.val) md pkSeed ADRS with hR
  unfold mid.slhdsa.fors_pk_from_sig_loop
  apply loop.spec_decr_nat (fun x => P.k - x.1.start.val)
    (fun x => x.1.end.val = P.k ∧ x.1.start.val ≤ P.k ∧
      (∃ c' i', bytes x.2.1 = adrs l t rind.spec.slhdsa.FORS_TREE kp c' i') ∧
      bv (x.2.2.val.take (x.1.start.val * P.n)) = (List.range x.1.start.val).flatMap R)
  · rintro ⟨it, ta, rts⟩ ⟨he', hs', ⟨c', i', hta⟩, hrts⟩
    simp only at he' hs' hta hrts ⊢
    unfold mid.slhdsa.fors_pk_from_sig_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, next, ho, hst, hEnd⟩
      subst o
      simp only
      have hj : it.start.val < P.k := by omega
      have hjk : (it.start.val + 1) * ((P.a + 1) * P.n) ≤ sig.length :=
        le_trans (Nat.mul_le_mul_right _ hj) hsig
      have hjn : (it.start.val + 1) * P.n ≤ 1120 :=
        le_trans (Nat.mul_le_mul_right _ hj) (by nlinarith)
      have hidx : (base2b md P.a P.k)[it.start.val]! < 2 ^ P.a := base2b_getElem!_lt _ _ _ _
      have hleaves : (it.start.val + 1) * 2 ^ P.a ≤ P.k * 2 ^ P.a := Nat.mul_le_mul_right _ hj
      have hleaves' := hP.leaves
      have hsigmax : sig.length ≤ Usize.max := by scalar_tac
      have hm1 : it.start.val * tree_len.val ≤ Usize.max := by
        rw [htl]
        have := Nat.mul_le_mul_right ((P.a + 1) * P.n) (Nat.le_add_right it.start.val 1)
        omega
      step with Usize.mul_spec hm1 as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step with Usize.mul_spec (x := i3) (y := tree_len) (by rw [hi3, htl]; omega) as ⟨i4, hi4⟩
      have hi2' : i2.val = it.start.val * ((P.a + 1) * P.n) := by rw [hi2, htl]
      have hi4' : i4.val = (it.start.val + 1) * ((P.a + 1) * P.n) := by rw [hi4, hi3, htl]
      have hi24 : i2.val ≤ i4.val := by
        rw [hi2', hi4']; exact Nat.mul_le_mul_right _ (Nat.le_add_right _ 1)
      have hi4s : i4.val ≤ sig.length := by rw [hi4']; exact hjk
      step as ⟨s, hsv, hsl⟩
      have hsl' : s.length = (P.a + 1) * P.n := by
        rw [hsl, hi4', hi2', Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
      have hns : n.val ≤ s.length := by rw [hsl', hn]; exact Nat.le_mul_of_pos_left _ (by omega)
      step as ⟨sk, auth, hskl, hauthl, hsk, hauth⟩
      have hj35 : it.start.val < 35 := by omega
      step as ⟨index, hindex⟩
      step as ⟨i5, hi5⟩
      have ha32 : aU.val < 32 := by omega
      step as ⟨off, hoff, _⟩
      step with set_tree_height_spec ta 0#u32 as ⟨ta1, hta1⟩
      have hindex' : index.val = (base2b md P.a P.k)[it.start.val]! := by
        rw [hindex, ← getElem!_pos]
        exact hind _ hj
      have hst32 : it.start.val < 2 ^ 32 := by
        have : it.start.val * 1 ≤ it.start.val * 2 ^ P.a := Nat.mul_le_mul_left _ Nat.one_le_two_pow
        omega
      have hoff32 : it.start.val * 2 ^ P.a < 2 ^ 32 := by
        have : it.start.val * 2 ^ P.a < P.k * 2 ^ P.a :=
          Nat.mul_lt_mul_of_pos_right hj (Nat.two_pow_pos _)
        omega
      have hoff' : off.val = it.start.val * 2 ^ P.a := by
        have hi5' : i5.val = it.start.val := by
          rw [hi5, UScalar.cast_val_eq]
          exact Nat.mod_eq_of_lt (by simpa using hst32)
        rw [hoff, hi5', ha, Nat.shiftLeft_eq]
        exact Nat.mod_eq_of_lt (by simpa [U32.size, U32.numBits] using hoff32)
      have hio : index.val + off.val < 2 ^ 32 := by
        rw [hindex', hoff']
        have : (it.start.val + 1) * 2 ^ P.a = it.start.val * 2 ^ P.a + 2 ^ P.a := by ring
        omega
      step as ⟨i6, hi6⟩
      step with set_tree_index_spec ta1 i6 as ⟨ta2, hta2⟩
      have hi6' : i6.val = it.start.val * 2 ^ P.a + (base2b md P.a P.k)[it.start.val]! := by
        rw [hi6, hindex', hoff', Nat.add_comm]
      have hta2' : bytes ta2 = adrs l t rind.spec.slhdsa.FORS_TREE kp 0 i6.val := by
        rw [hta2, hta1, hta, setTreeHeight_adrs, setTreeIndex_adrs]
      have hskl' : sk.length = P.n := by rw [hskl, hn]
      step with hH.thash1 sk ta2 (by omega) (by omega) as ⟨leaf, hleaf⟩
      step with compute_root_spec inst P hasher pkSeed skSeed hH n hN hn hn0 hn32 leaf index off auth
        aU (by omega) l t rind.spec.slhdsa.FORS_TREE kp c0 i0
        (by rw [hoff', ha]; exact Dvd.intro_left _ rfl) (by omega)
        (by rw [hauthl, hsl, hi4, hi2, hi3, htl, hn, ha]; ring_nf; omega) ta2 ⟨0, i6.val, hta2'⟩
        as ⟨root, ta3, hroot, c3, j3, hta3⟩
      step as ⟨i7, hi7⟩
      step as ⟨i8, hi8⟩
      step as ⟨s1, back, hs1, hs1l, hback⟩
      step as ⟨s2, hs2⟩
      step with core.slice.Slice.split_at.spec s2 n (by rw [hs2]; simp; omega)
        as ⟨s3, s3', hs3l, _, hs3, _⟩
      step with core.slice.Slice.copy_from_slice.step_spec _ s1 s3
        (by rw [hs1l, hs3l, hi8, hi7, hi3, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left])
        as ⟨s4, hs4⟩
      refine ⟨by rw [hEnd, he'], by omega, ⟨c3, j3, hta3⟩, ?_, by omega⟩
      -- The new root lands after the others.
      have hs3l' : s3.length = P.n := by rw [hs3l, hn]
      have hrts1 : (back s4).val.take ((it.start.val + 1) * P.n) =
          rts.val.take (it.start.val * P.n) ++ s3.val := by
        rw [hback, hs4, hi7, hn]
        have hs3v : s3.val.length = P.n := hs3l'
        have := rind.spec.take_setSlice! rts.val s3.val (it.start.val * P.n)
          (by
            rw [hs3v, show rts.val.length = 1120 from rts.property]
            have : (it.start.val + 1) * P.n = it.start.val * P.n + P.n := by ring
            omega)
        rw [hs3v, show it.start.val * P.n + P.n = (it.start.val + 1) * P.n by ring] at this
        exact this
      rw [hst, hrts1, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      simp only [bv, List.map_append] at hrts ⊢
      rw [hrts]
      congr 1
      -- This tree's root, FIPS 205's.
      have hsv' : s.val =
          (sig.val.drop (it.start.val * ((P.a + 1) * P.n))).take ((P.a + 1) * P.n) := by
        rw [hsv, List.slice, hi2', hi4']
        congr 1
        rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
      have hsk' : bv sk.val = ((bv sig.val).drop (it.start.val * (P.a + 1) * P.n)).take P.n := by
        rw [hsk, hsv', hn, List.take_take, Nat.min_eq_left (Nat.le_mul_of_pos_left _ (by omega)),
          Nat.mul_assoc]
        simp only [bv, List.map_take, List.map_drop]
      have hauth' : bv auth.val =
          ((bv sig.val).drop ((it.start.val * (P.a + 1) + 1) * P.n)).take (P.a * P.n) := by
        rw [hauth, hsv', hn, List.drop_take, List.drop_drop,
          show (P.a + 1) * P.n - P.n = P.a * P.n by rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel],
          show it.start.val * ((P.a + 1) * P.n) + P.n = (it.start.val * (P.a + 1) + 1) * P.n by ring]
        simp only [bv, List.map_take, List.map_drop]
      have hleaf' : nodeBytes P.n leaf =
          F P pkSeed (setTreeIndex (setTreeHeight ADRS 0)
            (it.start.val * 2 ^ P.a + (base2b md P.a P.k)[it.start.val]!))
            (((bv sig.val).drop (it.start.val * (P.a + 1) * P.n)).take P.n) := by
        rw [hleaf, Th_n P _ _ _ (by simp [hskl']), hta2', hi6', hADRS, setTreeHeight_adrs,
          setTreeIndex_adrs]
        congr 1
      rw [hs3, hs2, Array.val_to_slice, hn]
      change bv (root.val.take P.n) = _
      rw [show bv (root.val.take P.n) = nodeBytes P.n root by simp [bv, nodeBytes, List.map_take],
        hroot, hleaf', hoff', hindex', show bv auth.val = auth.val.map (·.bv) from rfl]
      simp only [bv] at hauth'
      rw [hauth', hR, forsRoot, ha]
      rfl
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, next, ho, _⟩
      subst o
      have hEq : it.start.val = P.k := by omega
      simp only [WP.spec_ok]
      rw [← hEq]
      exact hrts
  · exact ⟨he, hs, haddr, hroots⟩

/-- FORS's public key from its signature `sig`, of the message `md`, under
the key pair `fors_addr` names: FIPS 205's `fors_pkFromSig`. -/
theorem fors_pk_from_sig_spec {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK)
    (P : Params) (hP : ForsBounds P) (hasher : mid.slhdsa.Hasher X PK SK) (pkSeed skSeed : List Byte)
    (hH : Hashes inst P hasher pkSeed skSeed) (n a k : Usize) (hN : inst.N = ok n)
    (hn : n.val = P.n) (hA : inst.A = ok a) (ha : a.val = P.a) (hK : inst.K = ok k)
    (hk : k.val = P.k) (sig md : Slice U8) (hsig : P.k * ((P.a + 1) * P.n) ≤ sig.length)
    (hmd : P.k * P.a ≤ 8 * md.length) (fors_addr : Address) (l t ty kp c i : Nat)
    (hkp : kp < 2 ^ 32) (hfa : bytes fors_addr = adrs l t ty kp c i) :
    mid.slhdsa.fors_pk_from_sig inst hasher sig md fors_addr ⦃ r =>
      nodeBytes P.n r = forsPkFromSig P (bv sig.val) (bv md.val) pkSeed
        (adrs l t rind.spec.slhdsa.FORS_TREE kp c i) ⦄ := by
  have hn32 : P.n ≤ 32 := by rcases hP.n with h | h | h <;> omega
  unfold mid.slhdsa.fors_pk_from_sig
  simp only [hN, hA, bind_ok]
  have ha14 := hP.a14
  step as ⟨i1, hi1⟩
  have hm : i1.val * n.val ≤ Usize.max := by
    have : (P.a + 1) * P.n ≤ 15 * 32 := Nat.mul_le_mul (by have := hP.a14; omega) hn32
    rw [hi1, ha, hn]
    scalar_tac
  step with Usize.mul_spec hm as ⟨i2, hi2⟩
  step with SlhDsaAddress.new_spec as ⟨ta, hta⟩
  step with copy_keypair_spec ta fors_addr as ⟨ta1, hta1⟩
  step with SlhDsaAddress.new_spec as ⟨ra, hra⟩
  step with copy_keypair_spec ra fors_addr as ⟨ra1, hra1⟩
  step with fors_indices_spec inst P k a hK hA hk ha hP.k35 hP.a14 hP.a0 md hmd as ⟨ind, hind⟩
  simp only [hK, bind_ok]
  have hta1' : bytes ta1 = adrs l t rind.spec.slhdsa.FORS_TREE kp 0 0 := by
    rw [hta1, hta, hfa, adrs0_eq, setTypeAndClear_adrs, copyKeypair_adrs]
    simp [mid.slhdsa.FORS_TREE, rind.spec.slhdsa.FORS_TREE]
  have hra1' : bytes ra1 = adrs l t rind.spec.slhdsa.FORS_ROOTS kp 0 0 := by
    rw [hra1, hra, hfa, adrs0_eq, setTypeAndClear_adrs, copyKeypair_adrs]
    simp [mid.slhdsa.FORS_ROOTS, rind.spec.slhdsa.FORS_ROOTS]
  step with fors_pk_from_sig_loop_spec inst P hP hasher pkSeed skSeed hH n hN hn a ha sig
    (bv md.val) i2 (by rw [hi2, hi1, ha, hn]) hsig ind hind l t kp c i
    { start := 0#usize, «end» := k } ta1 (Std.Array.repeat 1120#usize 0#u8) (by simp [hk])
    (by simp) ⟨0, 0, hta1'⟩
    (by rw [show ({ start := 0#usize, «end» := k } : core.ops.range.Range Usize).start.val = 0 from rfl,
      Nat.zero_mul, List.take_zero]; rfl) as ⟨roots, hroots⟩
  step as ⟨s, hs⟩
  have hkn : P.k * P.n ≤ 1120 := by
    rcases hP.n with h | h | h <;> rw [h] <;> nlinarith [hP.k35]
  step with Usize.mul_spec (x := k) (y := n) (by rw [hk, hn]; scalar_tac) as ⟨i4, hi4⟩
  step with core.slice.Slice.split_at.spec s i4 (by rw [hs, hi4, hk, hn]; simpa using hkn)
    as ⟨s1, s1', hs1l, _, hs1, _⟩
  have hs1l' : s1.length = P.k * P.n := by rw [hs1l, hi4, hk, hn]
  have hn0 : 0 < P.n := by rcases hP.n with h | h | h <;> omega
  have hnk : P.n < P.k * P.n := by have := hP.k2; nlinarith
  apply WP.spec_mono (hH.thash1 s1 ra1 (by rw [hs1l']; omega) (by omega))
  intro r hr
  rw [hr, forsPkFromSig_eq, Th_long P _ _ _
    (by rw [List.length_map]; change P.n < s1.length; rw [hs1l']; exact hnk), hra1',
    setTypeAndClear_adrs, getKeyPairAddress_adrs, setKeyPairAddress_adrs, Nat.mod_eq_of_lt hkp]
  congr 1
  rw [hs1, hs, Array.val_to_slice, hi4, hk, hn]
  simpa [bv] using hroots

end rind.x86_64.SlhDsaVerify
