module
public import Rind.X86_64.CopyRowSpec
public import Rind.X86_64.Nist.Funs
public import Rind.X86_64.S2nRsa
public import Rind.RsaLemmas
public import Rind.RowSelect
@[expose] public section
open Aeneas Aeneas.Std Result
open rind.select rind.spec
set_option linter.dupNamespace false

/-!
# x86_64's point select, proven

Aeneas translates `select`, the wrapper of the three point selects. It
derives a mask that is all ones exactly for an index from 1 to the table's
height, which `ct::opaque` hides from LLVM, copies row `index - 1` (row 0 for
any other index), and masks the copy. P-256's and P-384's 8- and 12-word rows are copied by s2n-bignum's
`bignum_copy_row_from_table`, whose contract `Rind.X86_64.S2nRsa` states,
and P-521's 18-word rows by the AVX2 row copy, proven in
`Rind.X86_64.CopyRowSpec`, where `HaveAvx2::check` finds AVX2, and by
s2n-bignum's elsewhere. Each returns row `index` of its table, counting from
1, or zeros. The CPU check must return.
-/

namespace rind.x86_64

/-- The CPU check `select` makes for 18-word rows returns. -/
def RunsSelect : Prop := ∃ t, low.x86_64.cpu.HaveAvx2.check = ok t

section
open rind.x86_64.nist

/-- `bignum_copy_row_from_table_unchecked_spec` through the NIST
translation's copy of the wrapper, whose assertions its hypotheses pass. -/
private theorem copy_row_from_table_spec (z table : Slice U64) (height width idx : U64)
    (hz : z.length = width.val) (ht : table.length = height.val * width.val)
    (hw : 8 * width.val < 2 ^ 64) (hidx : idx.val < height.val) :
    low.x86_64.bignum_copy_row_from_table.bignum_copy_row_from_table z table height width idx ⦃ r =>
      r.length = z.length ∧
        wordsNat r.val = wordsNat ((table.val.drop (idx.val * width.val)).take width.val) ⦄ := by
  unfold low.x86_64.bignum_copy_row_from_table.bignum_copy_row_from_table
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
  exact bignum_copy_row_from_table_unchecked_spec z table height width idx hz ht hw hidx

/-- The wrapper's branchless mask, all ones exactly for an index from 1 to
the height `h`, and the row it copies, `index - 1` there and 0 elsewhere. -/
private def MaskOK (h : BitVec 64) (b : BitVec 8) : Prop :=
  let i := b.setWidth 64
  let m := (0 - ((i ||| -i) >>> 63)) &&& (0 - (1 ^^^ ((h - i) >>> 63)))
  m = (if 1 ≤ b.toNat ∧ b.toNat ≤ h.toNat then BitVec.allOnes 64 else 0) ∧
    ((b - 1).setWidth 64 &&& m).toNat = if 1 ≤ b.toNat ∧ b.toNat ≤ h.toNat then b.toNat - 1 else 0

-- Every index a `u8` holds, at both table heights.
set_option maxHeartbeats 4000000 in
private theorem masks (h : U64) (hh : h = 16#u64 ∨ h = 64#u64) (b : BitVec 8) : MaskOK h.bv b := by
  have all : ∀ j : Fin 256, MaskOK 16#64 (BitVec.ofFin j) ∧ MaskOK 64#64 (BitVec.ofFin j) := by
    unfold MaskOK
    decide +kernel
  rcases hh with rfl | rfl
  · exact (all b.toFin).1
  · exact (all b.toFin).2

/-- Row `index` of `table` in a fresh array, by the s2n-bignum copy. -/
private theorem s2n_row (N : Std.Usize) (z : Std.Array U64 N) (table : Slice U64) (height idx : U64)
    (size : table.length = height.val * N.val) (hw : 8 * N.val < 2 ^ 64) (hidx : idx.val < height.val) :
    (do
      let s1 ← low.x86_64.bignum_copy_row_from_table.bignum_copy_row_from_table (Array.to_slice z)
        table height (UScalar.cast .U64 N) idx
      ok (Array.from_slice z s1)) ⦃ r => r.val = (table.val.drop (idx.val * N.val)).take N.val ⦄ := by
  have hn : (UScalar.cast .U64 N : U64).val = N.val := by
    have h := N.hBounds
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
    apply Nat.mod_eq_of_lt
    rcases System.Platform.numBits_eq with hbits | hbits <;>
      simp only [UScalarTy.numBits, hbits] at h ⊢ <;> omega
  apply WP.spec_bind (copy_row_from_table_spec _ table height _ idx (by simp [hn]) (by rw [hn, size])
    (by rw [hn]; exact hw) hidx)
  rintro r ⟨hr, hv⟩
  have hr' : r.val.length = N.val := by simpa using hr
  rw [WP.spec_ok, Array.from_slice_val z r hr']
  have enough := Nat.mul_le_mul_right N.val hidx
  rw [Nat.succ_mul] at enough
  change table.val.length = _ at size
  refine rind.spec.rsa.wordsNat_inj _ _ ?_ (by rwa [hn] at hv)
  rw [hr', List.length_take, List.length_drop, size]; omega

/-- Row `index` of `table` in a fresh array, by the AVX2 copy. -/
private theorem avx2_row (N : Std.Usize) (z : Std.Array U64 N) (table : Slice U64) (height idx : U64)
    (token : low.x86_64.cpu.HaveAvx2) (avx : low.x86_64.cpu.HaveAvx2.check = ok (some token))
    (size : table.length = height.val * N.val) (hw : 8 * N.val < 2 ^ 63)
    (small : 8 * table.length < 2 ^ 63) (hidx : idx.val < height.val) :
    (do
      let s1 ← low.x86_64.bignum_copy_row_from_table_avx2.copy_row (Array.to_slice z) table height idx token
      ok (Array.from_slice z s1)) ⦃ r => r.val = (table.val.drop (idx.val * N.val)).take N.val ⦄ := by
  have len : (Array.to_slice z).length = N.val := by simp
  apply WP.spec_bind (copy_row_spec _ table height idx token avx (by rw [len, size]) (by rw [len]; exact hw)
    small)
  rintro r ⟨hr, hv⟩
  rw [WP.spec_ok, Array.from_slice_val z r (by simpa using hr), hv, ite_eq_left hidx, len]

/-- The loop that masks the copied row. -/
private theorem mask_spec (N : Std.Usize) (z : Std.Array U64 N) (mask : U64) :
    (do
      let (iter, into_iter_back) ← MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter z
      let back ← low.x86_64.bignum_point_select.select_loop iter (fun im => im) mask
      ok (into_iter_back back)) ⦃ r => r.val = z.val.map (· &&& mask) ⦄ := by
  unfold low.x86_64.bignum_point_select.select_loop
  simp only [MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter, bind_ok]
  apply WP.spec_bind (core.slice.iter.IterMut.loop_updateBody.spec (fun x => ok (x &&& mask))
    (fun _ x y => y = x &&& mask) (low.x86_64.bignum_point_select.select_loop.body mask)
    ⟨Array.to_slice z, 0⟩ rfl (fun j _ => by simp))
  intro res ⟨hlen, hres⟩
  have hts : (Array.to_slice z).val = z.val := by simp
  have hzl : z.val.length = N.val := z.property
  have hr : res.slice.val.length = N.val := by
    change res.slice.val.length = (Array.to_slice z).val.length at hlen
    rw [hlen, hts, hzl]
  rw [WP.spec_ok, Array.from_slice_val z res.slice hr]
  apply List.ext_getElem
  · simp [hr, hzl]
  intro w h1 h2
  have e := hres w (by change w < (Array.to_slice z).val.length; rw [hts, hzl]; omega)
  change res.slice.val[w]! = (Array.to_slice z).val[w]! &&& mask at e
  rw [hts, getElem!_pos res.slice.val w h1, getElem!_pos z.val w (by omega)] at e
  rw [e, List.getElem_map]

private theorem select_spec (cpu : RunsSelect) (N : Std.Usize) (z : Std.Array U64 N)
    (table : Slice U64) (height : U64) (index : U8) (hh : height = 16#u64 ∨ height = 64#u64)
    (pos : 0 < N.val) (size : table.length = height.val * N.val) (small : 8 * table.length < 2 ^ 63) :
    low.x86_64.bignum_point_select.select z table height index ⦃ r =>
      r.val = tableRow N.val table.val index.val ⦄ := by
  have nz : 0 < height.val := by rcases hh with rfl | rfl <;> decide
  have bound := Nat.mul_le_mul_right N.val nz
  rw [Nat.one_mul] at bound
  have hw : 8 * N.val < 2 ^ 63 := by rw [size] at small; omega
  obtain ⟨hm, hs⟩ := masks height hh index.bv
  unfold low.x86_64.bignum_point_select.select
  simp only [lift, bind_ok, core.num.U64.wrapping_neg, low.ct.opaque, U64.Insts.RindLowCtOpaque.opaque,
    low.ct.opaque_u64, Array.to_slice_mut]
  step as ⟨i2, _, hi2⟩
  step as ⟨i4, _, hi4⟩
  generalize hmask : core.num.U64.wrapping_sub 0#u64 i2 &&&
    core.num.U64.wrapping_sub 0#u64 (1#u64 ^^^ i4) = mask
  have hmv : mask.bv = if 1 ≤ index.val ∧ index.val ≤ height.val then BitVec.allOnes 64 else 0 := by
    rw [← hmask]
    simp only [UScalar.bv_and, UScalar.bv_xor, UScalar.bv_or, core.num.U64.wrapping_sub_bv_eq, hi2, hi4,
      core.convert.num.FromU64U8.from]
    exact hm
  generalize hsafe : core.convert.num.FromU64U8.from (core.num.U8.wrapping_sub index 1#u8) &&& mask = safe
  have hsv : safe.val = if 1 ≤ index.val ∧ index.val ≤ height.val then index.val - 1 else 0 := by
    rw [← hsafe]
    change _ = if 1 ≤ index.bv.toNat ∧ index.bv.toNat ≤ height.bv.toNat then index.bv.toNat - 1 else 0
    rw [← hs, UScalar.val, UScalar.bv_and, hmv]
    change (_ &&& if 1 ≤ index.bv.toNat ∧ index.bv.toNat ≤ height.bv.toNat then BitVec.allOnes 64 else 0).toNat = _
    rw [← hm]
    rfl
  have hidx : safe.val < height.val := by rw [hsv]; split <;> omega
  -- The masked row is the table's row `index`, or zeros.
  have finish : ∀ z1 : Std.Array U64 N, z1.val = (table.val.drop (safe.val * N.val)).take N.val →
      z1.val.map (· &&& mask) = tableRow N.val table.val index.val := by
    intro z1 hz1
    change table.val.length = _ at size
    rw [hz1, tableRow, size, Nat.mul_div_cancel _ pos]
    by_cases valid : 1 ≤ index.val ∧ index.val ≤ height.val
    · have hx : ∀ x : U64, (x &&& mask) = x := fun x => UScalar.eq_of_val_eq (congrArg BitVec.toNat
        (by rw [UScalar.bv_and, hmv, ite_eq_left valid]; exact BitVec.and_allOnes))
      simp only [hx, List.map_id', ite_eq_left valid, hsv, Nat.mul_comm (index.val - 1) N.val]
    · have hx : ∀ x : U64, (x &&& mask) = 0#u64 := fun x => UScalar.eq_of_val_eq (congrArg BitVec.toNat
        (by rw [UScalar.bv_and, hmv, ite_eq_right valid]; exact BitVec.and_zero))
      simp only [hx, List.map_const', ite_eq_right valid, hsv, Nat.zero_mul, List.drop_zero, List.length_take,
        size, Nat.min_eq_left bound]
  have rest : ∀ z1 : Std.Array U64 N, z1.val = (table.val.drop (safe.val * N.val)).take N.val →
      (do
        let (iter, into_iter_back) ← MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter z1
        let back ← low.x86_64.bignum_point_select.select_loop iter (fun im => im) mask
        ok (into_iter_back back)) ⦃ r => r.val = tableRow N.val table.val index.val ⦄ :=
    fun z1 hz1 => WP.spec_mono (mask_spec N z1 mask) fun r hr => hr.trans (finish z1 hz1)
  obtain ⟨t, check⟩ := cpu
  split
  · exact WP.spec_bind (s2n_row N z table height safe size (by omega) hidx) rest
  · rw [check, bind_ok]
    cases t with
    | none => exact WP.spec_bind (s2n_row N z table height safe size (by omega) hidx) rest
    | some token => exact WP.spec_bind (avx2_row N z table height safe token check size hw small hidx) rest

/-- `bignum_aff_point_select_p256` returns row `index` of P-256's table of
8-word affine points, or zeros. -/
@[step]
theorem bignum_aff_point_select_p256_spec (cpu : RunsSelect) (z : Std.Array U64 8#usize)
    (table : Slice U64) (index : U8) (hrows : table.length = 512) :
    low.x86_64.bignum_point_select.bignum_aff_point_select_p256 z table index ⦃ r =>
      r.val = tableRow 8 table.val index.val ⦄ := by
  exact select_spec cpu 8#usize z table 64#u64 index (by decide) (by decide) hrows
    (by rw [hrows]; decide)

/-- `bignum_aff_point_select_p384` returns row `index` of P-384's table of
12-word affine points, or zeros. -/
@[step]
theorem bignum_aff_point_select_p384_spec (cpu : RunsSelect) (z : Std.Array U64 12#usize)
    (table : Slice U64) (index : U8) (hrows : table.length = 192) :
    low.x86_64.bignum_point_select.bignum_aff_point_select_p384 z table index ⦃ r =>
      r.val = tableRow 12 table.val index.val ⦄ := by
  exact select_spec cpu 12#usize z table 16#u64 index (by decide) (by decide) hrows
    (by rw [hrows]; decide)

/-- `bignum_aff_point_select_p521` returns row `index` of P-521's table of
18-word affine points, or zeros. -/
@[step]
theorem bignum_aff_point_select_p521_spec (cpu : RunsSelect) (z : Std.Array U64 18#usize)
    (table : Slice U64) (index : U8) (hrows : table.length = 288) :
    low.x86_64.bignum_point_select.bignum_aff_point_select_p521 z table index ⦃ r =>
      r.val = tableRow 18 table.val index.val ⦄ := by
  exact select_spec cpu 18#usize z table 16#u64 index (by decide) (by decide) hrows
    (by rw [hrows]; decide)

/-- `bignum_aff_point_select_p384` on P-384's 16-row table. -/
theorem bignum_aff_point_select_p384_rows16 (cpu : RunsSelect) :
    ∀ (z : Std.Array U64 12#usize) (table : Slice U64) (index : U8), table.length = 192 →
      low.x86_64.bignum_point_select.bignum_aff_point_select_p384 z table index ⦃ r =>
        r.val = if 1 ≤ index.val ∧ index.val ≤ 16 then (table.val.drop (12 * (index.val - 1))).take 12
          else List.replicate 12 0#u64 ⦄ := by
  intro z table index h
  have := bignum_aff_point_select_p384_spec cpu z table index h
  simpa [tableRow, h] using this

/-- `bignum_aff_point_select_p521` on P-521's 16-row table. -/
theorem bignum_aff_point_select_p521_rows16 (cpu : RunsSelect) :
    ∀ (z : Std.Array U64 18#usize) (table : Slice U64) (index : U8), table.length = 288 →
      low.x86_64.bignum_point_select.bignum_aff_point_select_p521 z table index ⦃ r =>
        r.val = if 1 ≤ index.val ∧ index.val ≤ 16 then (table.val.drop (18 * (index.val - 1))).take 18
          else List.replicate 18 0#u64 ⦄ := by
  intro z table index h
  have := bignum_aff_point_select_p521_spec cpu z table index h
  simpa [tableRow, h] using this

end

end rind.x86_64
