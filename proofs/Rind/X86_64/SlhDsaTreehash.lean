module
public import Rind.X86_64.SlhDsaChains
import Rind.Bytes
@[expose] public section

/-! Merkle's TreeHash, `mid::slhdsa::treehash`, which builds XMSS's and
FORS's trees and their authentication paths, against a tree whose nodes each
`H` their children under FIPS 205's addresses.

`subtree` builds the levels that hold at least a group of lanes, recursing
over the two halves, and `treehash`'s loop halves the nodes above them.
Each writes the authentication path's nodes it finds, so the path is correct
at a height once the call that builds its node returns. -/

open Aeneas Aeneas.Std Result rind.spec.slhdsa

namespace rind.x86_64.SlhDsaTreehash

open mid.slhdsa SlhDsaAddress SlhDsaDigits SlhDsaHash SlhDsaChains

private theorem lift_eq_spec {α : Type} (x : α) : lift x ⦃ y => y = x ⦄ := by
  simp only [lift, WP.spec_ok]

/-- The sibling of leaf `leaf`'s ancestor at height `h`: its authentication
path's node there. -/
def sib (leaf h : Nat) : Nat := (leaf / 2 ^ h) ^^^ 1

/-! ## One node of the authentication path -/

theorem auth_node_spec {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (P : Params) (n : Usize)
    (hN : inst.N = ok n) (hn : n.val = P.n) (hn32 : P.n ≤ 32) (auth_path : Slice U8)
    (nodes : Std.Array (Std.Array U8 32#usize) 8#usize) (leaf_idx height first : U32) (width : Usize)
    (hw : width.val ≤ 8) (hh : height.val < 32)
    (hroom : first.val ≤ sib leaf_idx.val height.val → sib leaf_idx.val height.val < first.val + width.val →
      (height.val + 1) * P.n ≤ auth_path.length) :
    mid.slhdsa.auth_node inst auth_path nodes leaf_idx height first width ⦃ r =>
      r.length = auth_path.length ∧ ∀ h, chunk P.n h (bv r.val) =
        if h = height.val ∧ first.val ≤ sib leaf_idx.val height.val ∧
          sib leaf_idx.val height.val < first.val + width.val
        then nodeBytes P.n nodes.val[sib leaf_idx.val height.val - first.val]!
        else chunk P.n h (bv auth_path.val) ⦄ := by
  unfold mid.slhdsa.auth_node
  simp only [hN, bind_ok]
  step as ⟨i, hi⟩
  step with lift_eq_spec (i ^^^ 1#u32) as ⟨sibling, hsib⟩
  have hsv : sibling.val = sib leaf_idx.val height.val := by
    rw [hsib, UScalar.val_xor, hi, Nat.shiftRight_eq_div_pow]
    rfl
  split
  · rename_i h1
    have h1' : first.val ≤ sibling.val := h1
    step as ⟨i1, hi1⟩
    step with lift_eq_spec (UScalar.cast .U32 width) as ⟨i2, hi2⟩
    have hi2' : i2.val = width.val := by
      rw [hi2]; exact UScalar.cast_val_mod_pow_of_inBounds_eq .U32 width (by simp; omega)
    split
    · rename_i h2
      have h2' : i1.val < i2.val := h2
      have hin : sib leaf_idx.val height.val < first.val + width.val := by omega
      have hroom' := hroom (by omega) hin
      step with lift_eq_spec (UScalar.cast .Usize height) as ⟨hz, hhz⟩
      have hhz' : hz.val = height.val := by
        rw [hhz]; exact UScalar.cast_val_mod_pow_of_inBounds_eq .Usize height (by scalar_tac)
      have hm1 : hz.val * n.val ≤ 32 * 32 := Nat.mul_le_mul (by omega) (by omega)
      step with Usize.mul_spec (x := hz) (y := n) (by scalar_tac) as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      have hm2 : i4.val * n.val ≤ 33 * 32 := Nat.mul_le_mul (by omega) (by omega)
      step with Usize.mul_spec (x := i4) (y := n) (by scalar_tac) as ⟨i5, hi5⟩
      have hi3' : i3.val = height.val * P.n := by rw [hi3, hhz', hn]
      have hi5' : i5.val = (height.val + 1) * P.n := by rw [hi5, hi4, hhz', hn]
      have hsucc : (height.val + 1) * P.n = height.val * P.n + P.n := by ring
      step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
        { start := i3, «end» := i5 } auth_path (by show i3.val ≤ i5.val; omega)
        (by show i5.val ≤ auth_path.length; omega) as ⟨s, back, hs, hsl, hback⟩
      step with lift_eq_spec (UScalar.cast .Usize i1) as ⟨i6, hi6⟩
      have hi6' : i6.val = sib leaf_idx.val height.val - first.val := by
        rw [hi6, UScalar.cast_val_mod_pow_of_inBounds_eq .Usize i1 (by scalar_tac), hi1, hsv]
      step as ⟨a, ha⟩
      step as ⟨s1, hs1, hs1l⟩
      step with core.slice.Slice.copy_from_slice.step_spec _ s s1 (by
        rw [hsl, hs1l]; show i5.val - i3.val = n.val; omega) as ⟨s2, hs2⟩
      subst s2
      have hs1len : s1.val.length = P.n := by
        have : s1.length = P.n := by rw [hs1l, hn]
        exact this
      have hal : i6.val < nodes.val.length := by rw [nodes.property]; simp; omega
      have hs1v : bv s1.val = nodeBytes P.n nodes.val[sib leaf_idx.val height.val - first.val]! := by
        rw [hs1, ha, Array.val_to_slice, bv_slice_zero, hn, ← hi6', getElem!_pos nodes.val i6.val hal]
      refine ⟨?_, ?_⟩
      · rw [hback]; simp [Slice.length]
      · intro h
        rw [hback, Slice.setSlice!_val, hi3',
          show bv (auth_path.val.setSlice! (height.val * P.n) s1.val) =
            (bv auth_path.val).setSlice! (height.val * P.n) (bv s1.val) by
              simp [bv, List.map_setSlice!],
          chunk_setSlice P.n height.val h _ _ (by simp [bv, hs1len])
            (by simp only [bv, List.length_map]; have : auth_path.length = auth_path.val.length := rfl; omega),
          hs1v]
        by_cases hh' : h = height.val
        · simp [hh', hin]
          omega
        · simp [hh']
    · rename_i h2
      simp only [WP.spec_ok]
      refine ⟨trivial, fun h => ?_⟩
      have : ¬ sib leaf_idx.val height.val < first.val + width.val := by
        have : ¬ i1.val < i2.val := h2
        omega
      simp [this]
  · rename_i h1
    simp only [WP.spec_ok]
    refine ⟨trivial, fun h => ?_⟩
    have : ¬ first.val ≤ sib leaf_idx.val height.val := by
      have : ¬ first.val ≤ sibling.val := h1
      omega
    simp [this]

/-! ## A level's parents -/

/-- Two `n`-byte halves copied into a buffer: its first `2n` bytes. -/
private theorem two_copies (n : Nat) (a x y : List U8) (ha : 2 * n ≤ a.length) (hx : x.length = n)
    (hy : y.length = n) : ((a.setSlice! 0 x).setSlice! n y).take (2 * n) = x ++ y := by
  have h1 := rind.spec.take_setSlice! (a.setSlice! 0 x) y n (by simp; omega)
  have h2 := rind.spec.take_setSlice! a x 0 (by omega)
  rw [Nat.zero_add, hx] at h2
  rw [hy, h2, List.take_zero, List.nil_append] at h1
  rw [show 2 * n = n + n by omega, h1]

/-- The `lanes` nodes of `left`, then those of `right`, as one level. -/
def kid (n lanes : Nat) (left right : Std.Array (Std.Array U8 32#usize) 8#usize) (m : Nat) :
    List Byte :=
  if m < lanes then nodeBytes n left.val[m]! else nodeBytes n right.val[m - lanes]!

/-- Every lane's address is the tree's, but for its height and index. -/
def AddrsAt (l t ty kp : Nat) (addrs : Std.Array Address 8#usize) : Prop :=
  ∀ j < 8, ∃ c i, bytes addrs.val[j]! = adrs l t ty kp c i

private theorem combine_loop_spec (P : Params) (n : Usize) (hn : n.val = P.n) (hn32 : P.n ≤ 32)
    (left right : Std.Array (Std.Array U8 32#usize) 8#usize) (lanes parents : Usize)
    (hl : lanes.val % 2 = 0) (hl8 : lanes.val ≤ 8) (hp : parents.val ≤ lanes.val)
    (half : Usize) (hhalf : half.val = lanes.val / 2) (height index : U32)
    (hidx : index.val + parents.val < 2 ^ 32) (l t ty kp : Nat)
    (iter : core.ops.range.Range Usize) (addrs : Std.Array Address 8#usize)
    (pairs : Std.Array (Std.Array U8 64#usize) 8#usize)
    (he : iter.end.val = parents.val) (hi : iter.start.val ≤ parents.val)
    (ha : AddrsAt l t ty kp addrs)
    (hat : ∀ j < iter.start.val, bytes addrs.val[j]! = adrs l t ty kp height.val (index.val + j))
    (hpr : ∀ j < iter.start.val, bv ((pairs.val[j]!).val.take (2 * P.n)) =
      kid P.n lanes.val left right (2 * j) ++ kid P.n lanes.val left right (2 * j + 1)) :
    mid.slhdsa.combine_loop iter left right height index addrs n half pairs ⦃ r =>
      AddrsAt l t ty kp r.1 ∧
      (∀ j < parents.val, bytes r.1.val[j]! = adrs l t ty kp height.val (index.val + j)) ∧
      ∀ j < parents.val, bv ((r.2.val[j]!).val.take (2 * P.n)) =
        kid P.n lanes.val left right (2 * j) ++ kid P.n lanes.val left right (2 * j + 1) ⦄ := by
  unfold mid.slhdsa.combine_loop
  apply loop.spec_decr_nat (fun x => parents.val - x.1.start.val)
    (fun x => x.1.end.val = parents.val ∧ x.1.start.val ≤ parents.val ∧ AddrsAt l t ty kp x.2.1 ∧
      (∀ j < x.1.start.val, bytes x.2.1.val[j]! = adrs l t ty kp height.val (index.val + j)) ∧
      ∀ j < x.1.start.val, bv ((x.2.2.val[j]!).val.take (2 * P.n)) =
        kid P.n lanes.val left right (2 * j) ++ kid P.n lanes.val left right (2 * j + 1))
  · rintro ⟨it, ad, pr⟩ ⟨he', hi', ha', hat', hpr'⟩
    simp only at he' hi' ha' hat' hpr' ⊢
    unfold mid.slhdsa.combine_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, next, ho, hk, hEnd⟩
      subst o
      have hj : it.start.val < parents.val := by omega
      -- Both children of parent `j`, from one side.
      apply WP.spec_bind (Pₘ := fun (x : Std.Array (Std.Array U8 32#usize) 8#usize × Usize) =>
        x.2.val + 1 < 8 ∧
        nodeBytes P.n x.1.val[x.2.val]! = kid P.n lanes.val left right (2 * it.start.val) ∧
        nodeBytes P.n x.1.val[x.2.val + 1]! = kid P.n lanes.val left right (2 * it.start.val + 1))
      · split
        · rename_i hh
          have hh' : it.start.val < half.val := hh
          step as ⟨i, hi⟩
          refine ⟨by omega, ?_, ?_⟩
          · rw [hi]; simp only [kid, show 2 * it.start.val < lanes.val by omega, ↓reduceIte]
          · rw [hi]; simp only [kid, show 2 * it.start.val + 1 < lanes.val by omega, ↓reduceIte]
        · rename_i hh
          have hh' : ¬ it.start.val < half.val := hh
          step as ⟨i, hi⟩
          step as ⟨i1, hi1⟩
          refine ⟨by omega, ?_, ?_⟩
          · rw [hi1, hi]
            simp only [kid, show ¬ 2 * it.start.val < lanes.val by omega, ↓reduceIte]
            congr 3
            omega
          · rw [hi1, hi]
            simp only [kid, show ¬ 2 * it.start.val + 1 < lanes.val by omega, ↓reduceIte]
            congr 3
            omega
      rintro ⟨side, k⟩ ⟨hk1, hkid0, hkid1⟩
      dsimp only at hk1 hkid0 hkid1
      have hjl : it.start.val < pr.val.length := by rw [pr.property]; simp; omega
      step with Std.Array.index_mut_usize_spec pr it.start (by simp; omega) as ⟨a, back, ha, hback⟩
      step with Array.index_mut_SliceIndexRangeToUsizeSlice a { «end» := n }
        (by show n.val ≤ 64; omega) as ⟨s, back1, hs, hsl, hback1⟩
      step as ⟨a1, ha1⟩
      step as ⟨s1, hs1, hs1l⟩
      step with core.slice.Slice.copy_from_slice.step_spec _ s s1 (by rw [hsl, hs1l]) as ⟨s2, hs2⟩
      subst s2
      step with Std.Array.index_mut_usize_spec (back (back1 s1)) it.start (by simp; omega)
        as ⟨a3, back2, ha3, hback2⟩
      step with Usize.mul_spec (x := 2#usize) (y := n) (by scalar_tac) as ⟨i, hi⟩
      step with Array.index_mut_SliceIndexRangeUsizeSlice.step a3 { start := n, «end» := i }
        (by show n.val ≤ i.val; scalar_tac) (by show i.val ≤ 64; scalar_tac)
        as ⟨s3, back3, hs3, hs3l, hback3⟩
      step as ⟨i1, hi1⟩
      step as ⟨a4, ha4⟩
      step as ⟨s4, hs4, hs4l⟩
      step with core.slice.Slice.copy_from_slice.step_spec _ s3 s4 (by
        rw [hs3l, hs4l]; scalar_tac) as ⟨s5, hs5⟩
      subst s5
      have hadl : it.start.val < ad.val.length := by rw [ad.property]; simp; omega
      step with Std.Array.index_mut_usize_spec ad it.start (by simp; omega) as ⟨a5, back4, ha5, hback4⟩
      step with set_tree_height_spec a5 height as ⟨a6, ha6⟩
      step with Std.Array.index_mut_usize_spec (back4 a6) it.start (by simp; omega)
        as ⟨a7, back5, ha7, hback5⟩
      step with lift_eq_spec (UScalar.cast .U32 it.start) as ⟨i2, hi2⟩
      have hi2' : i2.val = it.start.val := by
        rw [hi2]; exact UScalar.cast_val_mod_pow_of_inBounds_eq .U32 it.start (by simp; omega)
      step as ⟨i3, hi3⟩
      step with set_tree_index_spec a7 i3 as ⟨a8, ha8⟩
      subst hback hback2 hback4 hback5
      have hj8 : it.start.val < 8 := by omega
      have ha7' : a7 = a6 := by rw [ha7]; simp
      have ha8' : bytes a8 = adrs l t ty kp height.val (index.val + it.start.val) := by
        obtain ⟨c0, i0, hc0⟩ := ha' it.start.val hj8
        rw [ha8, ha7', ha6, ha5, ← getElem!_pos ad.val it.start.val hadl, hc0, setTreeHeight_adrs,
          setTreeIndex_adrs, hi3, hi2']
      have ha3' : a3.val = a.val.setSlice! 0 s1.val := by rw [ha3, ← hback1 s1]; simp
      have hs1len : s1.val.length = P.n := by
        have : s1.length = P.n := by rw [hs1l, hn]
        exact this
      have hs4len : s4.val.length = P.n := by
        have : s4.length = P.n := by rw [hs4l, hn]
        exact this
      have hpair : bv ((back3 s4).val.take (2 * P.n)) =
          kid P.n lanes.val left right (2 * it.start.val) ++
            kid P.n lanes.val left right (2 * it.start.val + 1) := by
        have hal : 2 * P.n ≤ a.val.length := by rw [a.property]; simp; omega
        have ha1' : a1 = side.val[k.val]! := by
          rw [getElem!_pos side.val k.val (by rw [side.property]; simp; omega)]; exact ha1
        have ha4' : a4 = side.val[k.val + 1]! := by
          rw [← hi1, getElem!_pos side.val i1.val (by rw [side.property]; simp; omega)]; exact ha4
        rw [hback3 s4, ha3', hn, two_copies P.n a.val s1.val s4.val hal hs1len hs4len, ← hkid0,
          ← hkid1, bv_cat]
        congr 1
        · rw [hs1, ha1', Array.val_to_slice, bv_slice_zero, hn]
        · rw [hs4, ha4', Array.val_to_slice, bv_slice_zero, hn]
      refine ⟨by rw [hEnd, he'], by omega, ?_, ?_, ?_, by omega⟩
      · intro j hj
        rw [Std.Array.set_val_eq, get_set _ _ _ _ (by simp; omega)]
        split_ifs with h
        · exact ⟨_, _, ha8'⟩
        · rw [Std.Array.set_val_eq, get_set _ _ _ _ (by simp; omega)]
          simp only [h, ↓reduceIte]
          exact ha' j hj
      · intro j hj
        rw [Std.Array.set_val_eq, get_set _ _ _ _ (by simp; omega)]
        split_ifs with h
        · rw [h]; exact ha8'
        · rw [Std.Array.set_val_eq, get_set _ _ _ _ (by simp; omega)]
          simp only [h, ↓reduceIte]
          exact hat' j (by omega)
      · intro j hj
        rw [Std.Array.set_val_eq, get_set _ _ _ _ (by simp; omega)]
        split_ifs with h
        · rw [h]; exact hpair
        · rw [Std.Array.set_val_eq, get_set _ _ _ _ (by simp; omega)]
          simp only [h, ↓reduceIte]
          exact hpr' j (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, next, ho, _⟩
      subst o
      simp only [WP.spec_ok]
      have hs : it.start.val = parents.val := by omega
      rw [hs] at hat' hpr'
      exact ⟨ha', hat', hpr'⟩
  · exact ⟨he, hi, ha, hat, hpr⟩

/-- `H` of each of the first `parents` pairs of the level `left` then
`right` makes. -/
theorem combine_spec {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (P : Params)
    (hasher : mid.slhdsa.Hasher X PK SK) (pkSeed skSeed : List Byte)
    (hH : Hashes inst P hasher pkSeed skSeed) (n : Usize) (hN : inst.N = ok n) (hn : n.val = P.n)
    (hn0 : 0 < P.n) (hn32 : P.n ≤ 32) (left right : Std.Array (Std.Array U8 32#usize) 8#usize)
    (lanes parents : Usize) (hl : lanes.val % 2 = 0) (hl8 : lanes.val ≤ 8) (hp0 : 0 < parents.val)
    (hp : parents.val ≤ lanes.val) (height index : U32) (hidx : index.val + parents.val < 2 ^ 32)
    (l t ty kp : Nat) (addrs : Std.Array Address 8#usize) (ha : AddrsAt l t ty kp addrs) :
    mid.slhdsa.combine inst hasher left right lanes parents height index addrs ⦃ r =>
      AddrsAt l t ty kp r.2 ∧ ∀ j < parents.val, nodeBytes P.n r.1.val[j]! =
        H P pkSeed (adrs l t ty kp height.val (index.val + j))
          (kid P.n lanes.val left right (2 * j) ++ kid P.n lanes.val left right (2 * j + 1)) ⦄ := by
  unfold mid.slhdsa.combine
  simp only [hN, bind_ok]
  step as ⟨half, hhalf⟩
  step with combine_loop_spec P n hn hn32 left right lanes parents hl hl8 hp half hhalf height index
    hidx l t ty kp { start := 0#usize, «end» := parents } addrs _ rfl (by simp) ha
    (fun j hj => by simp at hj) (fun j hj => by simp at hj) as ⟨ad1, pr1, har, hat, hpr⟩
  step with Usize.mul_spec (x := 2#usize) (y := n) (by scalar_tac) as ⟨i, hi⟩
  have hi' : i.val = 2 * P.n := by rw [hi, ← hn]
  step with hH.thash pr1 i parents ad1 _ hp0 (by omega) (by omega) (by simp; omega) (by simp)
    as ⟨out, hout⟩
  refine ⟨har, fun j hj => ?_⟩
  have hpl : (pr1.val[j]!).val.length = 64 := (pr1.val[j]!).property
  have hlen : ((pr1.val[j]!).val.take i.val).length = 2 * P.n := by
    simp only [List.length_take, hpl, hi']; omega
  rw [hout j hj, hat j hj, Th_two P hn0 _ _ _ (by simpa using hlen), hi']
  exact congrArg _ (hpr j hj)

/-! ## TreeHash -/

/-- A Merkle tree of height `th` with `n`-byte nodes `node z i`, at height `z`
and index `i` from the left, each `H` of its children under the tree's address
at its height and index `off / 2^z + i`: FORS's trees number their nodes from
`off`, the first leaf's index. -/
structure Tree where
  P : Params
  pkSeed : List Byte
  l : Nat
  t : Nat
  ty : Nat
  kp : Nat
  off : Nat
  th : Nat
  node : Nat → Nat → List Byte

/-- Each node below the root's height hashes its children. -/
def Tree.Grows (T : Tree) : Prop :=
  ∀ z < T.th, ∀ i, T.node (z + 1) i =
    H T.P T.pkSeed (adrs T.l T.t T.ty T.kp (z + 1) (T.off / 2 ^ (z + 1) + i))
      (T.node z (2 * i) ++ T.node z (2 * i + 1))

/-- Height `h`'s node of leaf `leaf`'s authentication path is in place. -/
def Tree.Auth (T : Tree) (leaf : Nat) (ap : List U8) (h : Nat) : Prop :=
  chunk T.P.n h (bv ap) = T.node h (sib leaf h)

/-- `Leaves.leaves` makes the tree's leaves a group of `L` at a time, from
leaf `g`, a multiple of `L`, in a state `Lok st g` that it advances. -/
def LeavesSpec {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (hasher : mid.slhdsa.Hasher X PK SK)
    (T : Tree) (L : Nat) (Lok : mid.slhdsa.Leaves → Nat → Prop) : Prop :=
  ∀ st g (nodes : Std.Array (Std.Array U8 32#usize) 8#usize) (gi : U32), Lok st g → g % L = 0 →
    g + L ≤ 2 ^ T.th → gi.val = T.off + g →
    mid.slhdsa.Leaves.leaves inst st hasher nodes gi ⦃ r =>
      Lok r.1 (g + L) ∧ ∀ j < L, nodeBytes T.P.n r.2.val[j]! = T.node 0 (g + j) ⦄

/-- A node's leaves lie within one of a level's halves. -/
private theorem aligned (s h p f L : Nat) (hh : h ≤ p)
    (hlo : f * 2 ^ (p + 1) ≤ s * 2 ^ h) (hhi : (s + 1) * 2 ^ h ≤ (f + L) * 2 ^ (p + 1)) :
    (s + 1) * 2 ^ h ≤ (2 * f + L) * 2 ^ p ∨ (2 * f + L) * 2 ^ p ≤ s * 2 ^ h := by
  obtain ⟨e, rfl⟩ : ∃ e, p = h + e := ⟨p - h, by omega⟩
  have hp : (2 : Nat) ^ (h + e) = 2 ^ e * 2 ^ h := by rw [Nat.pow_add, Nat.mul_comm]
  have h2 : (0 : Nat) < 2 ^ h := by positivity
  rw [hp, ← Nat.mul_assoc]
  by_cases hc : s + 1 ≤ (2 * f + L) * 2 ^ e
  · exact Or.inl (Nat.mul_le_mul_right _ hc)
  · exact Or.inr (Nat.mul_le_mul_right _ (by omega))

theorem subtree_spec {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (T : Tree) (hT : T.Grows)
    (hasher : mid.slhdsa.Hasher X PK SK) (skSeed : List Byte)
    (hH : Hashes inst T.P hasher T.pkSeed skSeed) (n : Usize) (hN : inst.N = ok n) (hn : n.val = T.P.n)
    (hn0 : 0 < T.P.n) (hn32 : T.P.n ≤ 32) (lanes : Usize) (hL : lanes.val = 4 ∨ lanes.val = 8)
    (Lok : mid.slhdsa.Leaves → Nat → Prop) (hlv : LeavesSpec inst hasher T lanes.val Lok)
    (leaf_idx idx_offset : U32) (hoff : idx_offset.val = T.off) (hbound : T.off + 2 ^ T.th < 2 ^ 32)
    (hth : T.th < 32) (height : Nat) :
    ∀ (hz first : U32) (st : mid.slhdsa.Leaves) (ap : Slice U8) (addrs : Std.Array Address 8#usize),
      hz.val = height → first.val % lanes.val = 0 → (first.val + lanes.val) * 2 ^ height ≤ 2 ^ T.th →
      Lok st (first.val * 2 ^ height) → T.th * T.P.n ≤ ap.length →
      AddrsAt T.l T.t T.ty T.kp addrs →
      mid.slhdsa.subtree inst hasher st ap leaf_idx idx_offset hz first lanes addrs ⦃ r =>
        (∀ j < lanes.val, nodeBytes T.P.n r.1.val[j]! = T.node height (first.val + j)) ∧
        Lok r.2.1 ((first.val + lanes.val) * 2 ^ height) ∧
        r.2.2.1.length = ap.length ∧
        (∀ h, T.Auth leaf_idx.val ap.val h → T.Auth leaf_idx.val r.2.2.1.val h) ∧
        (∀ h ≤ height, first.val * 2 ^ height ≤ sib leaf_idx.val h * 2 ^ h →
          (sib leaf_idx.val h + 1) * 2 ^ h ≤ (first.val + lanes.val) * 2 ^ height →
          T.Auth leaf_idx.val r.2.2.1.val h) ∧
        AddrsAt T.l T.t T.ty T.kp r.2.2.2 ⦄ := by
  -- A node at `height` lies at least two levels below the root.
  have hL4 : 4 ≤ lanes.val := by omega
  have hroom (h f : Nat) (hf : (f + lanes.val) * 2 ^ h ≤ 2 ^ T.th) : h + 2 ≤ T.th := by
    have : 2 ^ (h + 2) ≤ 2 ^ T.th := by
      calc 2 ^ (h + 2) = 4 * 2 ^ h := by rw [Nat.pow_add]; ring
        _ ≤ (f + lanes.val) * 2 ^ h := Nat.mul_le_mul_right _ (by omega)
        _ ≤ 2 ^ T.th := hf
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this
  -- auth_node writes only correct nodes.
  have hauth (nodes : Std.Array (Std.Array U8 32#usize) 8#usize) (hz first : U32) (ap : Slice U8)
      (hnodes : ∀ j < lanes.val, nodeBytes T.P.n nodes.val[j]! = T.node hz.val (first.val + j))
      (hf : (first.val + lanes.val) * 2 ^ hz.val ≤ 2 ^ T.th) (hap : T.th * T.P.n ≤ ap.length) :
      mid.slhdsa.auth_node inst ap nodes leaf_idx hz first lanes ⦃ r =>
        r.length = ap.length ∧
        (∀ h, T.Auth leaf_idx.val ap.val h → T.Auth leaf_idx.val r.val h) ∧
        (first.val ≤ sib leaf_idx.val hz.val → sib leaf_idx.val hz.val < first.val + lanes.val →
          T.Auth leaf_idx.val r.val hz.val) ⦄ := by
    have h2 := hroom hz.val first.val hf
    apply WP.spec_mono (auth_node_spec inst T.P n hN hn hn32 ap nodes leaf_idx hz first lanes
      (by omega) (by omega) (fun _ _ => le_trans (Nat.mul_le_mul_right _ (by omega)) hap))
    intro r ⟨hrl, hr⟩
    refine ⟨hrl, fun h hh => ?_, fun h1 h2 => ?_⟩
    · unfold Tree.Auth at hh ⊢
      rw [hr h]
      split_ifs with hc
      · obtain ⟨rfl, hc1, hc2⟩ := hc
        rw [hnodes _ (by omega), Nat.add_sub_cancel' hc1]
      · exact hh
    · unfold Tree.Auth
      simp only [hr hz.val, h1, h2, and_self, ↓reduceIte]
      rw [hnodes _ (by omega), Nat.add_sub_cancel' h1]
  induction height with
  | zero =>
    intro hz first st ap addrs hhz hfirst hf hok hap ha
    unfold mid.slhdsa.subtree
    have hz0 : hz = 0#u32 := by scalar_tac
    simp only [hz0, ↓reduceIte, pow_zero, Nat.mul_one] at hf hok ⊢
    step as ⟨i, hi⟩
    step with hlv st first.val _ i hok hfirst (by omega) (by omega) as ⟨res, hok1, hnodes⟩
    obtain ⟨st1, nodes⟩ := res
    simp only at hok1 hnodes ⊢
    step with hauth nodes 0#u32 first ap (by simpa using hnodes) (by simpa using hf) hap
      as ⟨ap1, hap1l, hap1m, hap1c⟩
    refine ⟨by simpa using hnodes, hok1, hap1l, hap1m, fun h hh h1 h2 => ?_, ha⟩
    have : h = 0 := by omega
    subst this
    simp only [pow_zero, Nat.mul_one] at h1 h2
    exact hap1c h1 (by omega)
  | succ p ih =>
    intro hz first st ap addrs hhz hfirst hf hok hap ha
    have hp2 := hroom (p + 1) first.val hf
    unfold mid.slhdsa.subtree
    have hz0 : hz ≠ 0#u32 := by intro h; rw [h] at hhz; simp at hhz
    simp only [hz0, ↓reduceIte]
    have hpow : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [Nat.pow_succ]; ring
    have hfl : (2 * first.val + 2 * lanes.val) * 2 ^ p ≤ 2 ^ T.th := by
      calc (2 * first.val + 2 * lanes.val) * 2 ^ p = (first.val + lanes.val) * 2 ^ (p + 1) := by
            rw [hpow]; ring
        _ ≤ 2 ^ T.th := hf
    have h2th : 2 ^ T.th < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) hth
    have h2f : 2 * first.val + 2 * lanes.val ≤ 2 ^ T.th :=
      le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hfl
    step as ⟨i, hi⟩
    step with U32.mul_spec (x := 2#u32) (y := first) (by scalar_tac) as ⟨i1, hi1⟩
    have hdiv (x : Nat) (hx : x % lanes.val = 0) : (2 * x) % lanes.val = 0 ∧
        (2 * x + lanes.val) % lanes.val = 0 := by
      rcases hL with h | h <;> rw [h] at hx ⊢ <;> omega
    step with ih i i1 st ap addrs (by omega) (by rw [hi1]; exact (hdiv _ hfirst).1)
      (le_trans (Nat.mul_le_mul_right _ (by omega)) hfl)
      (by rw [hi1, show 2 * first.val * 2 ^ p = first.val * 2 ^ (p + 1) by rw [hpow]; ring]; exact hok)
      hap ha as ⟨res, hleft, hok1, hap1l, hap1m, hap1c, ha1⟩
    obtain ⟨left, st1, ap1, ad1⟩ := res
    simp only at hleft hok1 hap1l hap1m hap1c ha1 ⊢
    step with lift_eq_spec (UScalar.cast .U32 lanes) as ⟨i2, hi2⟩
    have hi2' : i2.val = lanes.val := by
      rw [hi2]; exact UScalar.cast_val_mod_pow_of_inBounds_eq .U32 lanes (by simp; omega)
    step as ⟨i3, hi3⟩
    step with ih i i3 st1 ap1 ad1 (by omega) (by rw [hi3, hi2', hi1]; exact (hdiv _ hfirst).2)
      (by rw [hi3, hi2', hi1]; exact le_trans (Nat.mul_le_mul_right _ (by omega)) hfl)
      (by rw [hi3, hi2']; exact hok1) (by omega) ha1
      as ⟨res, hright, hok2, hap2l, hap2m, hap2c, ha2⟩
    obtain ⟨right, st2, ap2, ad2⟩ := res
    simp only at hright hok2 hap2l hap2m hap2c ha2 ⊢
    have hp2' : (2 : Nat) ^ (p + 1) ≤ 2 ^ T.th := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hoff2 : T.off / 2 ^ (p + 1) ≤ T.off := Nat.div_le_self _ _
    have hfL : first.val + lanes.val ≤ 2 ^ T.th :=
      le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hf
    step as ⟨i4, hi4⟩
    have hi4' : i4.val = T.off / 2 ^ (p + 1) := by
      rw [hi4, Nat.shiftRight_eq_div_pow, hoff, hhz]
    step with U32.add_spec (x := i4) (y := first) (by scalar_tac) as ⟨i5, hi5⟩
    step with combine_spec inst T.P hasher T.pkSeed skSeed hH n hN hn hn0 hn32 left right lanes lanes
      (by omega) (by omega) (by omega) le_rfl hz i5 (by omega) T.l T.t T.ty T.kp ad2 ha2
      as ⟨res, ha3, hnodes⟩
    obtain ⟨nodes1, ad3⟩ := res
    simp only at ha3 hnodes ⊢
    have hkid : ∀ m < 2 * lanes.val, kid T.P.n lanes.val left right m = T.node p (2 * first.val + m) := by
      intro m hm
      unfold kid
      split_ifs with h
      · rw [hleft m h, hi1]
      · rw [hright (m - lanes.val) (by omega), hi3, hi2', hi1]
        congr 1
        omega
    have hnodes1 : ∀ j < lanes.val, nodeBytes T.P.n nodes1.val[j]! = T.node hz.val (first.val + j) := by
      intro j hj
      rw [hnodes j hj, hkid _ (by omega), hkid _ (by omega), hhz, hT p (by omega) (first.val + j), hi5,
        hi4']
      rw [show T.off / 2 ^ (p + 1) + first.val + j = T.off / 2 ^ (p + 1) + (first.val + j) by omega,
        show 2 * first.val + 2 * j = 2 * (first.val + j) by omega,
        show 2 * first.val + (2 * j + 1) = 2 * (first.val + j) + 1 by omega]
    step with hauth nodes1 hz first ap2 hnodes1 (by rw [hhz]; exact hf) (by omega)
      as ⟨ap3, hap3l, hap3m, hap3c⟩
    refine ⟨fun j hj => by rw [hnodes1 j hj, hhz], ?_, by omega,
      fun h hh => hap3m h (hap2m h (hap1m h hh)), fun h hh hlo hhi => ?_, ha3⟩
    · rw [hi3, hi2', hi1] at hok2
      rwa [show (2 * first.val + lanes.val + lanes.val) * 2 ^ p = (first.val + lanes.val) * 2 ^ (p + 1) by
        rw [hpow]; ring] at hok2
    · have h2pos : 0 < 2 ^ h := by positivity
      by_cases hhp : h = p + 1
      · subst hhp
        rw [← hhz] at hlo hhi ⊢
        have hpos : 0 < 2 ^ hz.val := by positivity
        exact hap3c (Nat.le_of_mul_le_mul_right hlo hpos)
          (by have := Nat.le_of_mul_le_mul_right hhi hpos; omega)
      · have hlo' : first.val * 2 ^ (p + 1) = 2 * first.val * 2 ^ p := by rw [hpow]; ring
        rcases aligned (sib leaf_idx.val h) h p first.val lanes.val (by omega) hlo hhi with hc | hc
        · exact hap3m h (hap2m h (hap1c h (by omega) (by rw [hi1, ← hlo']; exact hlo)
            (by rw [hi1]; exact hc)))
        · exact hap3m h (hap2c h (by omega) (by rw [hi3, hi2', hi1]; exact hc)
            (by
              rw [hi3, hi2', hi1, show (2 * first.val + lanes.val + lanes.val) * 2 ^ p =
                (first.val + lanes.val) * 2 ^ (p + 1) by rw [hpow]; ring]
              exact hhi))

/-- Below the root, a leaf's sibling at height `h` is one of the level's
`2^(th - h)` nodes. -/
private theorem sib_lt (leaf h th : Nat) (hl : leaf < 2 ^ th) (hh : h < th) :
    sib leaf h < 2 ^ (th - h) := by
  unfold sib
  have h1 : leaf / 2 ^ h < 2 ^ (th - h) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add, Nat.sub_add_cancel hh.le]
    exact hl
  exact Nat.xor_lt_two_pow h1 (Nat.one_lt_two_pow (by omega))

/-- A root has no sibling: neither a leaf of the tree nor one past twice its
width has one at the root's height. -/
private theorem sib_root (leaf th : Nat) (hleaf : leaf < 2 ^ th ∨ 2 ^ (th + 1) ≤ leaf) :
    1 ≤ sib leaf th := by
  unfold sib
  rw [xor_one]
  rcases hleaf with h | h
  · rw [Nat.div_eq_of_lt h]; simp
  · have : 2 ≤ leaf / 2 ^ th := by
      rw [Nat.le_div_iff_mul_le (by positivity), ← Nat.pow_succ']
      exact h
    split_ifs <;> omega

private theorem treehash_loop_spec {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (T : Tree)
    (hT : T.Grows) (hasher : mid.slhdsa.Hasher X PK SK) (skSeed : List Byte)
    (hH : Hashes inst T.P hasher T.pkSeed skSeed) (n : Usize) (hN : inst.N = ok n) (hn : n.val = T.P.n)
    (hn0 : 0 < T.P.n) (hn32 : T.P.n ≤ 32) (lanes : Usize) (hL : lanes.val = 4 ∨ lanes.val = 8)
    (leaf_idx idx_offset : U32) (hoff : idx_offset.val = T.off) (hbound : T.off + 2 ^ T.th < 2 ^ 32)
    (hth : T.th < 32) (hleaf : leaf_idx.val < 2 ^ T.th ∨ 2 ^ (T.th + 1) ≤ leaf_idx.val)
    (iter : core.ops.range.Range U32) (ap : Slice U8) (addrs : Std.Array Address 8#usize)
    (nodes : Std.Array (Std.Array U8 32#usize) 8#usize) (width : Usize)
    (he : iter.end.val = T.th + 1) (hs0 : 1 ≤ iter.start.val) (hs : iter.start.val ≤ T.th + 1)
    (hw : width.val * 2 ^ (iter.start.val - 1) = 2 ^ T.th) (hwl : width.val ≤ lanes.val)
    (hnodes : ∀ m < width.val, nodeBytes T.P.n nodes.val[m]! = T.node (iter.start.val - 1) m)
    (hap : T.th * T.P.n ≤ ap.length)
    (hauth : leaf_idx.val < 2 ^ T.th → ∀ h < iter.start.val, h < T.th → T.Auth leaf_idx.val ap.val h)
    (ha : AddrsAt T.l T.t T.ty T.kp addrs) :
    mid.slhdsa.treehash_loop inst iter hasher ap leaf_idx idx_offset addrs lanes nodes width ⦃ r =>
      nodeBytes T.P.n r.2.2.val[0]! = T.node T.th 0 ∧ r.1.length = ap.length ∧
      (leaf_idx.val < 2 ^ T.th → ∀ h < T.th, T.Auth leaf_idx.val r.1.val h) ∧
      AddrsAt T.l T.t T.ty T.kp r.2.1 ⦄ := by
  unfold mid.slhdsa.treehash_loop
  apply loop.spec_decr_nat (fun x => T.th + 1 - x.1.start.val)
    (fun x => x.1.end.val = T.th + 1 ∧ 1 ≤ x.1.start.val ∧ x.1.start.val ≤ T.th + 1 ∧
      x.2.2.2.2.val * 2 ^ (x.1.start.val - 1) = 2 ^ T.th ∧ x.2.2.2.2.val ≤ lanes.val ∧
      (∀ m < x.2.2.2.2.val, nodeBytes T.P.n x.2.2.2.1.val[m]! = T.node (x.1.start.val - 1) m) ∧
      x.2.1.length = ap.length ∧
      (leaf_idx.val < 2 ^ T.th → ∀ h < x.1.start.val, h < T.th → T.Auth leaf_idx.val x.2.1.val h) ∧
      AddrsAt T.l T.t T.ty T.kp x.2.2.1)
  · rintro ⟨it, ap1, ad1, nd1, w1⟩ ⟨he', hs0', hs', hw', hwl', hnd', hapl', hauth', ha'⟩
    simp only at he' hs0' hs' hw' hwl' hnd' hapl' hauth' ha' ⊢
    unfold mid.slhdsa.treehash_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_U32_some_spec as ⟨o, next, ho, hk, hEnd⟩
      subst o
      have hz1 : 1 ≤ it.start.val := hs0'
      have hzth : it.start.val ≤ T.th := by omega
      have hw1 : w1.val = 2 ^ (T.th + 1 - it.start.val) := by
        have hpos : 0 < 2 ^ (it.start.val - 1) := by positivity
        apply Nat.eq_of_mul_eq_mul_right hpos
        rw [hw', ← Nat.pow_add]
        congr 1
        omega
      have hw2 : 2 ≤ w1.val := by
        rw [hw1]
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (T.th + 1 - it.start.val) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2th : 2 ^ T.th < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) hth
      step as ⟨width1, hwidth1⟩
      have hwv : width1.val = 2 ^ (T.th - it.start.val) := by
        rw [hwidth1, hw1, show T.th + 1 - it.start.val = (T.th - it.start.val) + 1 by omega,
          Nat.pow_succ]
        simp
      have hwpos : 0 < width1.val := by rw [hwv]; positivity
      have hwle : width1.val ≤ 2 ^ T.th := by
        rw [hwv]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      step as ⟨i, hi⟩
      have hi' : i.val = T.off / 2 ^ it.start.val := by rw [hi, Nat.shiftRight_eq_div_pow, hoff]
      have hoffle : T.off / 2 ^ it.start.val ≤ T.off := Nat.div_le_self _ _
      step with combine_spec inst T.P hasher T.pkSeed skSeed hH n hN hn hn0 hn32 nd1 nd1 lanes width1
        (by omega) (by omega) hwpos (by omega) it.start i (by omega) T.l T.t T.ty T.kp ad1 ha'
        as ⟨nd2, ad2, ha2, hnodes2⟩
      have hnd2 : ∀ m < width1.val, nodeBytes T.P.n nd2.val[m]! = T.node it.start.val m := by
        intro m hm
        have hk (x : Nat) (hx : x < 2 * width1.val) :
            kid T.P.n lanes.val nd1 nd1 x = T.node (it.start.val - 1) x := by
          unfold kid
          simp only [show x < lanes.val by omega, ↓reduceIte]
          exact hnd' x (by omega)
        rw [hnodes2 m hm, hk _ (by omega), hk _ (by omega), hi',
          show it.start.val = it.start.val - 1 + 1 by omega, hT _ (by omega)]
        simp only [Nat.sub_add_cancel hz1]
      have hroom' : 0 ≤ sib leaf_idx.val it.start.val → sib leaf_idx.val it.start.val < 0 + width1.val →
          (it.start.val + 1) * T.P.n ≤ ap1.length := by
        intro _ hlt'
        have : it.start.val < T.th := by
          by_contra hc
          have heq : it.start.val = T.th := by omega
          have := sib_root leaf_idx.val T.th hleaf
          rw [hwv, heq, Nat.sub_self, pow_zero] at hlt'
          omega
        calc (it.start.val + 1) * T.P.n ≤ T.th * T.P.n := Nat.mul_le_mul_right _ (by omega)
          _ ≤ ap1.length := by omega
      step with auth_node_spec inst T.P n hN hn hn32 ap1 nd2 leaf_idx it.start 0#u32 width1
        (by omega) (by omega) hroom' as ⟨ap2, hap2l, hap2⟩
      refine ⟨by rw [hEnd, he'], by omega, by omega, ?_, by omega, ?_, by omega, ?_, ha2, by omega⟩
      · rw [hk, hwv, Nat.add_sub_cancel, ← Nat.pow_add]
        congr 1
        omega
      · rw [hk, Nat.add_sub_cancel]
        exact hnd2
      · intro hl h hh hth'
        unfold Tree.Auth
        rw [hap2 h]
        split_ifs with hc
        · obtain ⟨rfl, -, hc2⟩ := hc
          rw [hnd2 _ (by simpa using hc2)]
          simp
        · by_cases hhz : h = it.start.val
          · have := sib_lt leaf_idx.val it.start.val T.th hl (by omega)
            rw [← hwv] at this
            exact absurd ⟨hhz, by simp, by simpa using this⟩ hc
          · exact hauth' hl h (by rw [hk] at hh; omega) hth'
    · step with core.iter.range.IteratorRange.next_U32_none_spec as ⟨o, next, ho, _⟩
      subst o
      simp only [WP.spec_ok]
      have hst : it.start.val = T.th + 1 := by omega
      rw [hst, Nat.add_sub_cancel] at hw' hnd'
      rw [hst] at hauth'
      have hw1 : w1.val = 1 := by
        have : 0 < 2 ^ T.th := by positivity
        exact Nat.eq_of_mul_eq_mul_right this (by rw [hw', Nat.one_mul])
      refine ⟨hnd' 0 (by omega), by omega, fun hl h hh => hauth' hl h (by omega) hh, ha'⟩
  · exact ⟨he, hs0, hs, hw, hwl, hnodes, rfl, hauth, ha⟩

/-- Merkle's TreeHash: the root of the tree `T` whose leaves `Leaves.leaves`
makes, and leaf `leaf_idx`'s authentication path where the tree has it. -/
theorem treehash_spec {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (T : Tree) (hT : T.Grows)
    (hasher : mid.slhdsa.Hasher X PK SK) (skSeed : List Byte)
    (hH : Hashes inst T.P hasher T.pkSeed skSeed) (n : Usize) (hN : inst.N = ok n) (hn : n.val = T.P.n)
    (hn0 : 0 < T.P.n) (hn32 : T.P.n ≤ 32) (lanes : Usize) (hlanes : mid.slhdsa.lanes inst = ok lanes)
    (hL : lanes.val = 4 ∨ lanes.val = 8) (Lok : mid.slhdsa.Leaves → Nat → Prop)
    (hlv : LeavesSpec inst hasher T lanes.val Lok) (st : mid.slhdsa.Leaves) (ap : Slice U8)
    (leaf_idx idx_offset tree_height : U32) (addrs : Std.Array Address 8#usize)
    (hoff : idx_offset.val = T.off) (hthv : tree_height.val = T.th)
    (hbound : T.off + 2 ^ T.th < 2 ^ 32) (hlb : lanes.val ≤ 2 ^ T.th)
    (hleaf : leaf_idx.val < 2 ^ T.th ∨ 2 ^ (T.th + 1) ≤ leaf_idx.val) (hok : Lok st 0)
    (hap : T.th * T.P.n ≤ ap.length) (ha : AddrsAt T.l T.t T.ty T.kp addrs) :
    mid.slhdsa.treehash inst hasher st ap leaf_idx idx_offset tree_height addrs ⦃ r =>
      nodeBytes T.P.n r.1 = T.node T.th 0 ∧ Lok r.2.1 (2 ^ T.th) ∧ r.2.2.1.length = ap.length ∧
      (leaf_idx.val < 2 ^ T.th → ∀ h < T.th, T.Auth leaf_idx.val r.2.2.1.val h) ∧
      AddrsAt T.l T.t T.ty T.kp r.2.2.2 ⦄ := by
  have hth : T.th < 32 :=
    (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (by omega)
  unfold mid.slhdsa.treehash
  simp only [hlanes, bind_ok]
  apply WP.spec_bind (Pₘ := fun lb : U32 => 2 ^ lb.val = lanes.val)
  · split
    · rename_i h
      have : lanes.val = 8 := by rw [h]; rfl
      simp only [WP.spec_ok]
      rw [this]; rfl
    · rename_i h
      have : lanes.val = 4 := by
        rcases hL with h' | h'
        · exact h'
        · exact absurd (UScalar.eq_of_val_eq (by rw [h']; rfl)) h
      simp only [WP.spec_ok]
      rw [this]; rfl
  intro lb hlb2
  have hlbth : lb.val ≤ T.th := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (by omega)
  step as ⟨top, htop⟩
  have htop' : lanes.val * 2 ^ top.val = 2 ^ T.th := by
    rw [← hlb2, ← Nat.pow_add, htop, hthv]
    congr 1
    omega
  step with subtree_spec inst T hT hasher skSeed hH n hN hn hn0 hn32 lanes hL Lok hlv leaf_idx
    idx_offset hoff hbound hth top.val top 0#u32 st ap addrs rfl (by simp) (by simpa using htop'.le)
    (by simpa using hok) hap ha as ⟨nodes, st1, ap1, ad1, hnodes, hok1, hap1l, _hap1m, hap1c, ha1⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step with treehash_loop_spec inst T hT hasher skSeed hH n hN hn hn0 hn32 lanes hL leaf_idx
    idx_offset hoff hbound hth hleaf { start := i, «end» := i1 } ap1 ad1 nodes lanes
    (by simp [hi1, hthv]) (by simp [hi]) (by simp [hi, htop]; omega)
    (by simp only [hi, Nat.add_sub_cancel]; exact htop') le_rfl
    (by simp only [hi, Nat.add_sub_cancel]; intro m hm; simpa using hnodes m hm) (by omega)
    (by
      intro hl h hh hhth
      simp only [hi] at hh
      apply hap1c h (by omega) (by simp)
      simp only [Nat.zero_add, htop']
      have := sib_lt leaf_idx.val h T.th hl hhth
      calc (sib leaf_idx.val h + 1) * 2 ^ h ≤ 2 ^ (T.th - h) * 2 ^ h := Nat.mul_le_mul_right _ this
        _ = 2 ^ T.th := by rw [← Nat.pow_add]; congr 1; omega)
    ha1 as ⟨ap2, ad2, nodes2, hroot, hap2l, hap2, ha2⟩
  step as ⟨root, hroot'⟩
  refine ⟨?_, by simpa [htop'] using hok1, by omega, hap2, ha2⟩
  rw [hroot', ← getElem!_pos nodes2.val 0 (by rw [nodes2.property]; simp)]
  exact hroot

end rind.x86_64.SlhDsaTreehash
