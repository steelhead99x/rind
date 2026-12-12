module
public import Rind.MlDsaNtt
@[expose] public section

/-!
# s2n-bignum's ML-DSA specs

The functions s2n-bignum's ML-DSA postconditions name, from
`common/mlkem_mldsa.ml` at ff331f43, which `thirdparty/s2n-bignum` holds,
transliterated: HOL Light's `num->int` is `ℕ → ℤ`, `isum (0..255)` is
`∑ j ∈ range 256`, `&a pow n` is `(a : ℤ) ^ n`, `x rem &8380417` is
`x % 8380417`, both the remainder in `[0, 8380417)`, `nsum` over
`{i | i < LENGTH l}` is the sum over `List.range l.length`, and
`inverse_mod 8380417 4294967296` is `montInv`, which `montInv_mul` checks.

Each postcondition holds modulo `q`, so the bridges state each in `Zq`
against FIPS 204's `NTT` and `NTT⁻¹` (Algorithms 41 and 42), through
`Rind.MlDsaNtt`'s closed forms. `poly f` reads s2n-bignum's coefficient
function as a polynomial of `R_q`. aarch64's NTTs keep FIPS 204's coefficient
order. x86_64's AVX2 NTTs keep their own, which `x86/proofs/mldsa_nttunpack.ml`'s
`nttunpack_unorder`, an involution, maps to FIPS 204's: position `p` holds FIPS
204's coefficient `nttunpackUnorder p` (`forwardNtt_eq`, `inverseNtt_eq`). The
inverse NTTs and the pointwise products scale by `2 ^ 32` and `2 ^ -32`,
Montgomery's factor.
-/

open VG.Spec.MlDsa Finset rind.spec.mldsa Fin.CommRing

namespace rind.spec.s2n.mldsa

/-! ## Transliteration -/

/-- `bitmap`: bit `i` of the result is bit `l[i]` of `n`, and above
`l.length` its bits are `n`'s own. -/
def bitmap (l : List ℕ) (n : ℕ) : ℕ :=
  ((List.range l.length).map fun i => 2 ^ i * (n.testBit l[i]!).toNat).sum +
    2 ^ l.length * (n / 2 ^ l.length)

/-- `bitreverse8`. -/
def bitreverse8 : ℕ → ℕ := bitmap [7, 6, 5, 4, 3, 2, 1, 0]

/-- `arm_mldsa_forward_ntt`. -/
def armForwardNtt (f : ℕ → ℤ) (k : ℕ) : ℤ :=
  (∑ j ∈ range 256, f j * 1753 ^ ((2 * bitreverse8 k + 1) * j)) % 8380417

/-- `arm_mldsa_inverse_ntt`. -/
def armInverseNtt (f : ℕ → ℤ) (k : ℕ) : ℤ :=
  (2 ^ 24 * ∑ j ∈ range 256, f (bitreverse8 j) * 731434 ^ ((2 * j + 1) * k)) % 8380417

/-- `mldsa_avx2_ntt_order`. -/
def avx2NttOrder : ℕ → ℕ := bitmap [7, 6, 2, 1, 0, 5, 4, 3]

/-- `mldsa_avx2_ntt_order'`. -/
def avx2NttOrder' : ℕ → ℕ := bitmap [4, 3, 2, 7, 6, 5, 1, 0]

/-- `mldsa_forward_ntt`, the AVX2 NTT's. -/
def forwardNtt (f : ℕ → ℤ) (k : ℕ) : ℤ :=
  (∑ j ∈ range 256, f j * 1753 ^ ((2 * avx2NttOrder k + 1) * j)) % 8380417

/-- `mldsa_inverse_ntt`, the AVX2 inverse NTT's. -/
def inverseNtt (f : ℕ → ℤ) (k : ℕ) : ℤ :=
  (2 ^ 24 * ∑ j ∈ range 256, f (avx2NttOrder' j) * 731434 ^ ((2 * j + 1) * k)) % 8380417

/-- `nttunpack_unorder`, from `x86/proofs/mldsa_nttunpack.ml`: within each block
of 64, lane and offset swap. -/
def nttunpackUnorder (i : ℕ) : ℕ := 64 * (i / 64) + 8 * (i % 64 % 8) + i % 64 / 8

/-- `unpack_nttunpack`, from `x86/proofs/mldsa_nttunpack.ml`: entry `i` is
`l`'s at `nttunpack_unorder i`, past `l`'s end Lean's default, where HOL
Light's `EL` is unspecified. -/
def unpackNttunpack {α : Type} [Inhabited α] (l : List α) : List α :=
  (List.range 256).map fun i => l[nttunpackUnorder i]!

theorem unpackNttunpack_length {α : Type} [Inhabited α] (l : List α) : (unpackNttunpack l).length = 256 := by
  simp [unpackNttunpack]

theorem unpackNttunpack_getElem! {α : Type} [Inhabited α] (l : List α) {i : ℕ} (hi : i < 256) :
    (unpackNttunpack l)[i]! = l[nttunpackUnorder i]! := by
  simp [unpackNttunpack, getElem!_pos, hi]

/-- `inverse_mod 8380417 4294967296`. -/
def montInv : ℤ := 8265825

/-- `montInv` is `inverse_mod 8380417 4294967296`: the inverse of `2 ^ 32`
modulo `q`, in `[0, q)`. -/
theorem montInv_mul : montInv * 2 ^ 32 % 8380417 = 1 ∧ 0 ≤ montInv ∧ montInv < 8380417 := by
  decide

/-- `mldsa_pointwise`. -/
def pointwise (f g : ℕ → ℤ) (i : ℕ) : ℤ := (f i * g i * montInv) % 8380417

/-- HOL Light's `mldsa_pointwise_acc_l4`, whose `rem` is the remainder in `[0, q)`,
as Lean's `%` on integers is.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/common/mlkem_mldsa.ml#L892 -/
def holAccL4 (f g : ℕ → ℤ) (i : ℕ) : ℤ :=
  ((f i * g i + f (i + 256) * g (i + 256) + f (i + 512) * g (i + 512) +
    f (i + 768) * g (i + 768)) * montInv) % 8380417

/-- HOL Light's `mldsa_pointwise_acc_l5`.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/common/mlkem_mldsa.ml#L900 -/
def holAccL5 (f g : ℕ → ℤ) (i : ℕ) : ℤ :=
  ((f i * g i + f (i + 256) * g (i + 256) + f (i + 512) * g (i + 512) +
    f (i + 768) * g (i + 768) + f (i + 1024) * g (i + 1024)) * montInv) % 8380417

/-- HOL Light's `mldsa_pointwise_acc_l7`.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/common/mlkem_mldsa.ml#L909 -/
def holAccL7 (f g : ℕ → ℤ) (i : ℕ) : ℤ :=
  ((f i * g i + f (i + 256) * g (i + 256) + f (i + 512) * g (i + 512) +
    f (i + 768) * g (i + 768) + f (i + 1024) * g (i + 1024) +
    f (i + 1280) * g (i + 1280) + f (i + 1536) * g (i + 1536)) * montInv) % 8380417

/-! ## In `Zq` -/

/-- s2n-bignum's coefficient function as a polynomial of `R_q`. -/
def poly (f : ℕ → ℤ) : Poly := Vector.ofFn fun i => ofInt (f i)

theorem poly_get (f : ℕ → ℤ) (i : ℕ) (hi : i < 256) : (poly f)[i]! = ofInt (f i) := by
  rw [getElem!_pos (poly f) i hi]
  simp [poly]

/-- FIPS 204's `x mod q`, as `Fin.CommRing` casts. -/
theorem ofInt_eq_cast (x : ℤ) : ofInt x = (x : Zq) := by
  unfold ofInt
  apply Fin.ext
  rw [Fin.intCast_def]
  split_ifs with h
  · have := Int.natAbs_of_nonneg h
    simp only [Fin.val_ofNat, show q = 8380417 from rfl]
    omega
  · have := Int.ofNat_natAbs_of_nonpos (by omega : x ≤ 0)
    rw [Fin.val_neg']
    simp only [Fin.val_ofNat, show q = 8380417 from rfl]
    omega

theorem ofInt_eq_iff (a b : ℤ) : ofInt a = ofInt b ↔ a ≡ b [ZMOD 8380417] := by
  rw [ofInt_eq_cast, ofInt_eq_cast]
  exact CharP.intCast_eq_intCast Zq q

theorem ofInt_emod (a : ℤ) : ofInt (a % 8380417) = ofInt a :=
  (ofInt_eq_iff _ _).2 (Int.mod_modEq a 8380417)

theorem bitreverse8_eq : ∀ k < 256, bitreverse8 k = bitRev 8 k := by decide +kernel

/-- `arm_mldsa_forward_ntt` is FIPS 204's `NTT`, in its order. -/
theorem armForwardNtt_eq (f : ℕ → ℤ) (k : ℕ) (hk : k < 256) :
    ofInt (armForwardNtt f k) = (ntt (poly f))[k]! := by
  rw [ntt_get _ k hk, armForwardNtt, ofInt_emod, ofInt_eq_cast, bitreverse8_eq k hk]
  simp only [Int.cast_mul, Int.cast_sum, Int.cast_pow, Int.cast_ofNat]
  refine sum_congr rfl fun j hj => ?_
  rw [poly_get f j (mem_range.1 hj), ofInt_eq_cast]
  rfl

theorem two_pow_24 : (2 : Zq) ^ 24 = 2 ^ 32 * 8347681 := by decide

/-- `arm_mldsa_inverse_ntt` is FIPS 204's `NTT⁻¹`, times Montgomery's factor. -/
theorem armInverseNtt_eq (f : ℕ → ℤ) (k : ℕ) (hk : k < 256) :
    ofInt (armInverseNtt f k) = 2 ^ 32 * (nttInv (poly f))[k]! := by
  rw [nttInv_get _ k hk, armInverseNtt, ofInt_emod, ofInt_eq_cast]
  simp only [Int.cast_mul, Int.cast_sum, Int.cast_pow, Int.cast_ofNat]
  rw [two_pow_24, mul_assoc]
  refine congrArg (_ * ·) (congrArg (_ * ·) ?_)
  refine sum_nbij' (bitRev 8) (bitRev 8) (fun j hj => mem_range.2 (bitRev_lt j (mem_range.1 hj)))
    (fun j hj => mem_range.2 (bitRev_lt j (mem_range.1 hj)))
    (fun j hj => bitRev_bitRev j (mem_range.1 hj)) (fun j hj => bitRev_bitRev j (mem_range.1 hj))
    (fun j hj => ?_)
  have hj' := mem_range.1 hj
  rw [bitreverse8_eq j hj', poly_get f _ (bitRev_lt j hj'), ofInt_eq_cast, bitRev_bitRev j hj']

/-- `mldsa_pointwise` is the coefficients' product, times `2 ^ -32`. -/
theorem pointwise_eq (f g : ℕ → ℤ) (i : ℕ) :
    ofInt (pointwise f g i) = ofInt (f i) * ofInt (g i) * ofInt montInv := by
  rw [pointwise, ofInt_emod, ofInt_eq_cast, ofInt_eq_cast, ofInt_eq_cast, ofInt_eq_cast]
  simp only [Int.cast_mul]

/-- `nttunpackUnorder` permutes `[0, 256)`, as its own inverse. -/
theorem nttunpackUnorder_lt : ∀ i < 256, nttunpackUnorder i < 256 := by decide +kernel

theorem nttunpackUnorder_invol : ∀ i < 256, nttunpackUnorder (nttunpackUnorder i) = i := by
  decide +kernel

theorem avx2NttOrder_eq : ∀ k < 256, avx2NttOrder k = bitreverse8 (nttunpackUnorder k) := by
  decide +kernel

theorem avx2NttOrder'_eq : ∀ j < 256, avx2NttOrder' j = nttunpackUnorder (bitreverse8 j) := by
  decide +kernel

/-- The AVX2 NTT's position `k` is aarch64's, FIPS 204's, position `nttunpackUnorder k`. -/
theorem forwardNtt_eq (f : ℕ → ℤ) (k : ℕ) (hk : k < 256) :
    forwardNtt f k = armForwardNtt f (nttunpackUnorder k) := by
  rw [forwardNtt, armForwardNtt, avx2NttOrder_eq k hk]

/-- The AVX2 inverse NTT reads FIPS 204's coefficient `m` at position `nttunpackUnorder m`. -/
theorem inverseNtt_eq (f : ℕ → ℤ) (k : ℕ) :
    inverseNtt f k = armInverseNtt (fun m => f (nttunpackUnorder m)) k := by
  have h : ∑ j ∈ range 256, f (avx2NttOrder' j) * 731434 ^ ((2 * j + 1) * k) =
      ∑ j ∈ range 256, f (nttunpackUnorder (bitreverse8 j)) * 731434 ^ ((2 * j + 1) * k) :=
    sum_congr rfl fun j hj => by rw [avx2NttOrder'_eq j (mem_range.1 hj)]
  rw [inverseNtt, armInverseNtt, h]

/-- `montInv` in `Zq` undoes Montgomery's factor. -/
theorem montInv_two_pow_32 : ofInt montInv * 2 ^ 32 = 1 := by decide

end rind.spec.s2n.mldsa
