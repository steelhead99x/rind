module
public import Rind.Aarch64.Nist.Funs
public import Rind.Aarch64.S2nRsa
public import Rind.Aarch64.Aapcs64Proof
public import Rind.Aarch64.Abi
public import Rind.Aarch64.PointSelectSail
public import Rind.RsaLemmas
public import Rind.RowSelect
@[expose] public section
open Aeneas Aeneas.Std Result
open rind.select rind.spec
set_option linter.dupNamespace false

/-!
# aarch64's point select, proven

P-384's comb lookup, `bignum_aff_point_select_p384`, is translated: it
derives a mask that is all ones exactly for an index from 1 to 16, copies
row `index - 1` (row 0 for any other index) with s2n-bignum's
`bignum_copy_row_from_table`, whose contract `Rind.Aarch64.S2nRsa` states,
and masks the copy. P-521's, `bignum_aff_point_select_p521`, calls a naked
NEON routine, whose proof is `Rind.Aarch64.PointSelectAsm`, lifted to Arm's
Sail model in `Rind.Aarch64.PointSelectSail`, and whose call
`Rind.Aarch64.Aapcs64` describes. Both return row `index` of a
16-row table, counting from 1, or zeros.
-/

namespace rind.aarch64

/-! ## P-384 -/

section
open rind.aarch64.nist

/-- `bignum_copy_row_from_table_unchecked_spec` through the wrapper, whose
assertions its hypotheses pass. -/
@[step]
theorem bignum_copy_row_from_table_spec (z table : Slice U64) (height width index : U64)
    (hz : z.length = width.val) (ht : table.length = height.val * width.val)
    (hidx : index.val < height.val) :
    low.aarch64.bignum_copy_row_from_table.bignum_copy_row_from_table z table height width index ⦃ r =>
      r.length = z.length ∧
        wordsNat r.val = wordsNat ((table.val.drop ((8 * (index.val * width.val)) / 8)).take width.val) ⦄ := by
  unfold low.aarch64.bignum_copy_row_from_table.bignum_copy_row_from_table
  step*
  have hb : (Slice.len table).val < 2 ^ 64 := by
    have := (Slice.len table).hBounds
    rcases System.Platform.numBits_eq with h | h <;> simp only [UScalarTy.numBits, h] at this <;> omega
  have hi3 : i3.val = table.length := by
    rw [i3_post, UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt hb, Slice.len_val]
  rw [Slice.len_val] at hb
  have ho : o = some i3 := by
    rcases o with _ | o <;> simp only at o_post
    · have := U64.max_eq
      omega
    · obtain ⟨-, ho, -⟩ := o_post
      congr 1
      apply UScalar.eq_of_val_eq
      omega
  subst ho
  simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq, liftFun2, bind_ok, massert]
  simp only [core.cmp.impls.PartialEqU64.eq, decide_true, ↓reduceIte, bind_ok]
  exact bignum_copy_row_from_table_unchecked_spec z table height width index hz ht hidx

/-- The wrapper's branchless mask, all ones exactly for an index from 1 to
16, and the row it copies, `index - 1` there and 0 elsewhere. -/
private def MaskOK (b : BitVec 8) : Prop :=
  let i := b.setWidth 64
  let m := (0 - ((i ||| -i) >>> 63)) &&& (0 - (1 ^^^ ((16 - i) >>> 63)))
  m = (if 1 ≤ b.toNat ∧ b.toNat ≤ 16 then BitVec.allOnes 64 else 0) ∧
    ((b - 1).setWidth 64 &&& m).toNat = if 1 ≤ b.toNat ∧ b.toNat ≤ 16 then b.toNat - 1 else 0

-- Every index a `u8` holds.
set_option maxHeartbeats 4000000 in
private theorem masks (b : BitVec 8) : MaskOK b := by
  have all : ∀ j : Fin 256, MaskOK (BitVec.ofFin j) := by
    unfold MaskOK
    decide +kernel
  exact all b.toFin

/-- `bignum_aff_point_select_p384` returns row `index` of P-384's table of
12-word affine points, or zeros. -/
@[step]
theorem bignum_aff_point_select_p384_spec (z : Std.Array U64 12#usize)
    (table : Slice U64) (index : U8) (size : table.length = 192) :
    low.aarch64.bignum_point_select.bignum_aff_point_select_p384 z table index ⦃ r =>
      r.val = tableRow 12 table.val index.val ⦄ := by
  have len : table.val.length = 192 := size
  obtain ⟨hm, hs⟩ := masks index.bv
  unfold low.aarch64.bignum_point_select.bignum_aff_point_select_p384
    low.aarch64.bignum_point_select.bignum_aff_point_select_p384_loop
  simp only [lift, bind_ok, core.num.U64.wrapping_neg, low.ct.opaque, U64.Insts.RindLowCtOpaque.opaque,
    low.ct.opaque_u64, Array.to_slice_mut]
  step as ⟨i2, _, hi2⟩
  step as ⟨i4, _, hi4⟩
  generalize hmask : core.num.U64.wrapping_sub 0#u64 i2 &&&
    core.num.U64.wrapping_sub 0#u64 (1#u64 ^^^ i4) = mask
  have hmv : mask.bv = if 1 ≤ index.val ∧ index.val ≤ 16 then BitVec.allOnes 64 else 0 := by
    rw [← hmask]
    simp only [UScalar.bv_and, UScalar.bv_xor, UScalar.bv_or, core.num.U64.wrapping_sub_bv_eq, hi2, hi4,
      core.convert.num.FromU64U8.from]
    exact hm
  have hsafe : (core.convert.num.FromU64U8.from (core.num.U8.wrapping_sub index 1#u8) &&& mask).val =
      if 1 ≤ index.val ∧ index.val ≤ 16 then index.val - 1 else 0 := by
    change _ = if 1 ≤ index.bv.toNat ∧ index.bv.toNat ≤ 16 then index.bv.toNat - 1 else 0
    rw [← hs, UScalar.val, UScalar.bv_and, hmv]
    change (_ &&& if 1 ≤ index.bv.toNat ∧ index.bv.toNat ≤ 16 then BitVec.allOnes 64 else 0).toNat = _
    rw [← hm]
    rfl
  step with bignum_copy_row_from_table_spec (Array.to_slice z) table 16#u64 12#u64 _ (by simp)
    (by simp [Slice.length, len]) (by rw [hsafe]; split <;> simp; omega) as ⟨s1, hl1, hw1⟩
  have hl : s1.val.length = 12 := by simpa [Slice.length] using hl1
  have hrow := rind.spec.rsa.wordsNat_inj _ _ (by
    simp only [hl, List.length_take, List.length_drop, len, hsafe]
    split <;> scalar_tac) hw1
  simp only [MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter, bind_ok]
  apply WP.spec_bind (Aeneas.Std.core.slice.iter.IterMut.loop_updateBody.spec (fun x => ok (x &&& mask))
    (fun _ x y => y = x &&& mask) (low.aarch64.bignum_point_select.bignum_aff_point_select_p384_loop.body mask)
    ⟨Array.to_slice (Array.from_slice z s1), 0⟩ rfl (fun j _ => by simp))
  intro res ⟨hlen, hres⟩
  have hz : (Array.from_slice z s1).val = s1.val := Array.from_slice_val z s1 (by simpa using hl)
  have hr : res.slice.val.length = 12 := by simpa [Slice.length, hz, hl] using hlen
  rw [WP.spec_ok, Array.from_slice_val (Array.from_slice z s1) res.slice (by rw [hr]; rfl)]
  apply List.ext_getElem
  · rw [hr, tableRow]; split
    · rw [List.length_take, List.length_drop, len]; omega
    · simp
  intro w h1 h2
  have hts : (Array.to_slice (Array.from_slice z s1)).val = s1.val := by simp [hz]
  have e := hres w (by simp only [Slice.length, hts, hl]; omega)
  simp only [hts, getElem!_pos res.slice.val w h1, hrow] at e
  rw [e]
  suffices h : (_ &&& mask).bv = (tableRow 12 table.val index.val)[w].bv from
    UScalar.eq_of_val_eq (congrArg BitVec.toNat h)
  rw [UScalar.bv_and, hmv]
  simp only [tableRow, len, hsafe]
  by_cases valid : 1 ≤ index.val ∧ index.val ≤ 16
  · simp only [valid, and_self, ↓reduceIte,
      show 8 * ((index.val - 1) * 12) / 8 = 12 * (index.val - 1) by omega]
    rw [getElem!_pos _ w (by simp only [List.length_take, List.length_drop, len]; omega)]
    exact BitVec.and_allOnes
  · simp only [valid, ↓reduceIte, List.getElem_replicate]
    exact BitVec.and_zero

end

/-! ## P-521 -/

/-- Bytes `k` to `k + 8` of an `n`-byte read are the 8-byte read there. -/
theorem read_part (m : VG.Mem) (a : VG.Addr) (n k : Nat) (h : k + 8 ≤ n) :
    (m.read a n).extractLsb' (8 * k) 64 = m.read (a + BitVec.ofNat 64 k) 8 := by
  symm
  apply VG.Mem.read_eq_of_bytes
  intro i hi
  rw [rind.aarch64.asm.add_ofNat, ← VG.Mem.extractLsb'_read m a (n := n) (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and,
    show 8 * i + j < 64 by omega, Nat.mul_add, Nat.add_assoc]

open abi in
/-- `bignum_aff_point_select_p521` returns row `index` of P-521's table of
18-word affine points, or zeros. -/
@[step]
theorem bignum_aff_point_select_p521_spec (z : Std.Array U64 18#usize)
    (table : Slice U64) (index : U8) (size : table.length = 288) :
    low.aarch64.bignum_point_select.bignum_aff_point_select_p521 z table index ⦃ r =>
      r.val = tableRow 18 table.val index.val ⦄ := by
  have len : table.val.length = 288 := size
  refine aapcs64_call.pointselect (.pointSelect z table index (by omega) size) _ ?_
  rintro s ⟨⟨regs, -, -⟩, rd, wr⟩
  simp only [List.forall_mem_cons, Arg.At] at regs
  obtain ⟨-, ⟨src, -⟩, idx, -⟩ := regs
  simp only [refs, refMuts, List.filterMap_cons, List.filterMap_nil, slice_length, bytes_length, size_u64, size_array,
    len] at rd wr
  obtain ⟨t, u, run, post⟩ := pointSelect.sail.1 () s ⟨rd, wr⟩
  refine ⟨t, u, run, .of post.frame (show ∀ r ∈ pointSelect.gs, r ∈ aapcs64.volatile by decide)
    (show ∀ r ∈ pointSelect.vs, r ∈ aapcs64.volatileV by decide) (by decide) fun x hx => ?_, fun r out => ?_⟩
  · exact post.mem x (hx _ (by simp [Operands.owned, refMuts, pointSelect.out]))
  change bytes r = memoryBytes _ _ _ ++ [] at out
  rw [List.append_nil] at out
  have out := read_words out.symm
  have hidx : pointSelect.index s = index.val := by
    unfold pointSelect.index
    rw [show s.vg.gpr .x2 = _ from idx, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := index.bv.isLt; omega)]
    rfl
  have hr : r.val.length = 18 := r.property
  -- Word `w` of the output, from the vector `post.out` gives for its half.
  have word (w : Nat) (hw : w < 18) : r.val[w]!.bv =
      if pointSelect.Picked s 16 then s.vg.mem.read (s.vg.gpr .x1 +
        BitVec.ofNat 64 (8 * (18 * (pointSelect.index s - 1) + w))) 8 else 0 := by
    have e := read_part u.vg.mem (s.vg.gpr .x0 + BitVec.ofNat 64 (16 * (w / 2))) 16 (8 * (w % 2))
      (by omega)
    rw [post.out (w / 2) (by omega), rind.aarch64.asm.add_ofNat,
      show 16 * (w / 2) + 8 * (w % 2) = 8 * w by omega, out w (by omega)] at e
    rw [getElem!_pos r.val w (by omega), ← e]
    unfold pointSelect.held
    split
    · rw [read_part _ _ _ _ (by omega), rind.aarch64.asm.add_ofNat,
        show 144 * (pointSelect.index s - 1) + 16 * (w / 2) + 8 * (w % 2) =
          8 * (18 * (pointSelect.index s - 1) + w) by omega]
    · simp
  apply List.ext_getElem
  · rw [hr, tableRow]; split
    · rw [List.length_take, List.length_drop, len]; omega
    · simp
  intro w h1 h2
  have e := word w (by omega)
  rw [getElem!_pos r.val w h1] at e
  suffices h : r.val[w].bv = (tableRow 18 table.val index.val)[w].bv from
    UScalar.eq_of_val_eq (congrArg BitVec.toNat h)
  rw [e]
  unfold pointSelect.Picked
  simp only [tableRow, len, hidx]
  by_cases valid : 1 ≤ index.val ∧ index.val ≤ 16
  · simp only [valid, and_self, ↓reduceIte, List.getElem_take, List.getElem_drop]
    exact read_words src (18 * (index.val - 1) + w) (by omega)
  · simp only [valid, ↓reduceIte, List.getElem_replicate]
    rfl

/-- `bignum_aff_point_select_p384` on a 16-row table, in the form P-384's
key generation takes it. -/
theorem bignum_aff_point_select_p384_rows16 :
    ∀ (z : Std.Array U64 12#usize) (table : Slice U64) (index : U8), table.length = 192 →
      nist.low.aarch64.bignum_point_select.bignum_aff_point_select_p384 z table index ⦃ r =>
        r.val = if 1 ≤ index.val ∧ index.val ≤ 16 then (table.val.drop (12 * (index.val - 1))).take 12
          else List.replicate 12 0#u64 ⦄ := by
  intro z table index h
  have h' : table.val.length = 192 := h
  have := bignum_aff_point_select_p384_spec z table index h
  simp only [tableRow, h'] at this
  exact this

/-- `bignum_aff_point_select_p521` on a 16-row table, in the form P-521's
key generation takes it. -/
theorem bignum_aff_point_select_p521_rows16 :
    ∀ (z : Std.Array U64 18#usize) (table : Slice U64) (index : U8), table.length = 288 →
      low.aarch64.bignum_point_select.bignum_aff_point_select_p521 z table index ⦃ r =>
        r.val = if 1 ≤ index.val ∧ index.val ≤ 16 then (table.val.drop (18 * (index.val - 1))).take 18
          else List.replicate 18 0#u64 ⦄ := by
  intro z table index h
  have h' : table.val.length = 288 := h
  have := bignum_aff_point_select_p521_spec z table index h
  simp only [tableRow, h'] at this
  exact this

end rind.aarch64
