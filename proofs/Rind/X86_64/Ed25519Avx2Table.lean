module
public import Rind.X86_64.Ed25519Msm
public import Rind.Ed25519Limbs
@[expose] public section
open Aeneas Aeneas.Std rind.spec rind.edwards

/-!
# The AVX2 multiplication's tables of `B`'s and `[2^128]B`'s odd multiples

`base_odd_multiples_spec` and `base128_odd_multiples_spec` prove that entry
`j` of `low::x86_64::edwards25519_msm_avx2`'s `BASE_ODD_MULTIPLES` and
`BASE128_ODD_MULTIPLES`, as Aeneas translates them, holds cached coordinates
of `(2j + 1)B` and `(2j + 1)[2^128]B`, in limbs each within its width.

`Rind.X86_64.Ed25519Msm` already proves the portable multiplication's tables
of the same multiples, in affine coordinates. So the kernel checks each AVX2
entry against the portable entry `j`, `(x, y)`, with no inverse: its limbs, a
nonzero third lane `C`, and lanes `(A, B, C, D)` with `B - A = Cx`,
`B + A = Cy`, and `D = Cdxy`, which make them `C/2` times `(y - x, y + x, 2,
2dxy)`.
-/

namespace rind.x86_64

namespace Avx2Table

open Msm (chunk entryOk tableOk tableOk_spec oddTableOk)

/-- An AVX2 table: per entry, five vectors of eight 32-bit lanes. -/
abbrev Table := Std.Array (Std.Array (Std.Array U32 8#usize) 5#usize) 64#usize

/-- The 32-bit lanes of entry `j`'s vectors. -/
def lanesOf (T : Table) (j : Nat) : Nat → Nat → Nat := fun v ln =>
  (((T.val[j]!).val[v]!).val[ln]!).val

/-- The value of field element `k` of entry `j`. -/
def value (T : Table) (j k : Nat) : Nat := limbsValue (limbsOf (lanesOf T j) k)

/-- Entry `j`'s limbs are within their widths, and its lanes `(A, B, C, D)`
are cached coordinates of the affine point `(x, y)`. -/
def avxEntryOk (T : Table) (j : Nat) (x y : Nat) : Bool :=
  ((List.range 4).all fun k => (List.range 10).all fun i =>
    decide (limbsOf (lanesOf T j) k i < 2 ^ limbWidth i)) &&
  value T j 2 % p25519 != 0 &&
  (value T j 1 + p25519 - value T j 0 % p25519) % p25519 == value T j 2 * x % p25519 &&
  (value T j 1 + value T j 0) % p25519 == value T j 2 * y % p25519 &&
  value T j 3 % p25519 == value T j 2 * d25519 * x * y % p25519

/-- Every entry of the AVX2 table `T` holds the affine point of the portable
table `G`'s entry. -/
def avxTableOk (T : Table) (G : Std.Array U64 1024#usize) : Bool :=
  (List.range 64).all fun j =>
    avxEntryOk T j (wordsNat ((chunk G.val j).take 4)) (wordsNat (((chunk G.val j).drop 4).take 4))

theorem base_ok :
    avxTableOk low.x86_64.edwards25519_msm_avx2.BASE_ODD_MULTIPLES
      low.generic.edwards25519_msm.BASE_ODD_MULTIPLES = true := by
  decide +kernel

theorem base128_ok :
    avxTableOk low.x86_64.edwards25519_msm_avx2.BASE128_ODD_MULTIPLES
      low.generic.edwards25519_msm.BASE128_ODD_MULTIPLES = true := by
  decide +kernel

/-! ## The portable tables' affine points -/

/-- The portable table `G` of `[k]B`'s odd multiples holds each one's affine
coordinates, as `Msm.odd_table` proves in extended ones. -/
theorem odd_coords (k : Nat) (G : Std.Array U64 1024#usize)
    (h : oddTableOk (edB.1.toNat, edB.2.toNat) k ((List.range 64).map (chunk G.val)) = true) :
    ∀ j < 64, wordsNat ((chunk G.val j).take 4) = (((k * (2 * j + 1)) • basePoint).1.1).val ∧
      wordsNat (((chunk G.val j).drop 4).take 4) = (((k * (2 * j + 1)) • basePoint).1.2).val := by
  intro j hj
  have hX : coords basePoint = (edB.1.toNat, edB.2.toNat) := coords_toPoint edB edOnCurve_B
  unfold oddTableOk at h
  rw [← hX] at h
  split at h
  · rename_i Q hQ
    simp only [Bool.and_eq_true] at h
    obtain ⟨hD, ht⟩ := h
    have hk := edMulCheck_spec basePoint 256 k Q hQ
    rw [← hk] at hD ht
    have hD' := edAddOk_spec hD
    have he := tableOk_spec (k • basePoint) hD' _ 0 (by simpa using ht) j (by simp; omega)
    rw [List.getElem_map, List.getElem_range] at he
    simp only [entryOk, coords, Bool.and_eq_true, beq_iff_eq, zero_add] at he
    rw [smul_smul, mul_comm (2 * j + 1)] at he
    exact ⟨he.1.1.1, he.1.1.2⟩
  · simp at h

/-! ## From the check to cached coordinates -/

theorem cast_mod (n : Nat) : ((n % p25519 : Nat) : Fp) = (n : Fp) := ZMod.natCast_mod n p25519

theorem cast_sub_mod (a b : Nat) : ((b + p25519 - a % p25519 : Nat) : Fp) = (b : Fp) - a := by
  rw [Nat.cast_sub (by have := Nat.mod_lt a (show p25519 > 0 by unfold p25519; norm_num); omega),
    Nat.cast_add, cast_mod, ZMod.natCast_self, add_zero]

theorem cached_of_ok (T : Table) (j : Nat) (P : Point dF)
    (h : avxEntryOk T j P.1.1.val P.1.2.val = true) :
    (∀ k < 4, ∀ i < 10, limbsOf (lanesOf T j) k i < 2 ^ limbWidth i) ∧
      IsCached P (value T j 0) (value T j 1) (value T j 2) (value T j 3) := by
  simp only [avxEntryOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hb, hc⟩, hx⟩, hy⟩, hd⟩ := h
  refine ⟨hb, ?_⟩
  set a := value T j 0
  set b := value T j 1
  set c := value T j 2
  set e := value T j 3
  have hc0 : (c : Fp) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  have hx' : (b : Fp) - a = c * P.1.1 := by
    have := congrArg (fun n : Nat => (n : Fp)) hx
    simpa only [cast_mod, cast_sub_mod, Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id', id] using this
  have hy' : (b : Fp) + a = c * P.1.2 := by
    have := congrArg (fun n : Nat => (n : Fp)) hy
    simpa only [cast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id', id] using this
  have hd' : (e : Fp) = c * dF * P.1.1 * P.1.2 := by
    have := congrArg (fun n : Nat => (n : Fp)) hd
    simpa only [cast_mod, Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id', id] using this
  have h2 : (2 : Fp) ≠ 0 := fp_two_ne_zero
  refine ⟨(c : Fp) / 2, div_ne_zero hc0 h2, ?_, ?_, ?_, ?_⟩
  · field_simp
    linear_combination hy' - hx'
  · field_simp
    linear_combination hy' + hx'
  · field_simp
  · rw [hd']
    field_simp

theorem spec_of_ok (k : Nat) (T : Table) (G : Std.Array U64 1024#usize)
    (hG : oddTableOk (edB.1.toNat, edB.2.toNat) k ((List.range 64).map (chunk G.val)) = true)
    (hT : avxTableOk T G = true) (j : Nat) (hj : j < 64) :
    (∀ k < 4, ∀ i < 10, limbsOf (lanesOf T j) k i < 2 ^ limbWidth i) ∧
      IsCached ((k * (2 * j + 1)) • basePoint) (value T j 0) (value T j 1) (value T j 2)
        (value T j 3) := by
  apply cached_of_ok
  obtain ⟨hx, hy⟩ := odd_coords k G hG j hj
  simp only [avxTableOk, List.all_eq_true, List.mem_range] at hT
  rw [← hx, ← hy]
  exact hT j hj

end Avx2Table

open Avx2Table in
/-- Entry `j` of the AVX2 table of `B`'s odd multiples holds cached
coordinates of `(2j + 1)B`, in limbs within their widths. -/
theorem base_odd_multiples_spec (j : Nat) (hj : j < 64) :
    (∀ k < 4, ∀ i < 10,
      limbsOf (lanesOf low.x86_64.edwards25519_msm_avx2.BASE_ODD_MULTIPLES j) k i < 2 ^ limbWidth i) ∧
      IsCached ((2 * j + 1) • basePoint)
        (value low.x86_64.edwards25519_msm_avx2.BASE_ODD_MULTIPLES j 0)
        (value low.x86_64.edwards25519_msm_avx2.BASE_ODD_MULTIPLES j 1)
        (value low.x86_64.edwards25519_msm_avx2.BASE_ODD_MULTIPLES j 2)
        (value low.x86_64.edwards25519_msm_avx2.BASE_ODD_MULTIPLES j 3) := by
  simpa only [one_mul] using spec_of_ok 1 _ _ Msm.base_table_ok base_ok j hj

open Avx2Table in
/-- Entry `j` of the AVX2 table of `[2^128]B`'s odd multiples holds cached
coordinates of `(2j + 1)[2^128]B`, in limbs within their widths. -/
theorem base128_odd_multiples_spec (j : Nat) (hj : j < 64) :
    (∀ k < 4, ∀ i < 10,
      limbsOf (lanesOf low.x86_64.edwards25519_msm_avx2.BASE128_ODD_MULTIPLES j) k i <
        2 ^ limbWidth i) ∧
      IsCached ((2 ^ 128 * (2 * j + 1)) • basePoint)
        (value low.x86_64.edwards25519_msm_avx2.BASE128_ODD_MULTIPLES j 0)
        (value low.x86_64.edwards25519_msm_avx2.BASE128_ODD_MULTIPLES j 1)
        (value low.x86_64.edwards25519_msm_avx2.BASE128_ODD_MULTIPLES j 2)
        (value low.x86_64.edwards25519_msm_avx2.BASE128_ODD_MULTIPLES j 3) :=
  spec_of_ok (2 ^ 128) _ _ Msm.base128_table_ok base128_ok j hj

end rind.x86_64
