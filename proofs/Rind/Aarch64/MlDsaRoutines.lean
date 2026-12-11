module
public import Rind.Aarch64.Funs
public import Rind.Aarch64.MlKemCoding
public import Rind.Aarch64.MlDsaTables
public import Rind.MlDsaRounding
public import Rind.MlKemPacking
public import Rind.S2nMlDsa
public import Rind.Spec
@[expose] public section

/-!
# NEON ML-DSA routines

The decomposition, hint use, and multiply-accumulate come first, then the
NTTs, the pointwise product, the reductions, `z`'s unpacking, and the
rejection samplers (`## The NTTs and the rest`).

The rounding assembly takes canonical inputs. Each output has an exclusive mutable
reference, so it cannot overlap the code or either input. The two immutable
inputs to hint use may overlap. The wrapper passes a copy of the input
polynomial beside the destination. Aeneas gives both the same initial value.
`admin/prove bytes` checks each rounding block against its HOL Light object.
-/

open Aeneas Aeneas.Std Result VG.Spec.MlDsa rind.spec.mldsa

namespace rind.aarch64.MlDsaRoutines

/-- The array passed by reference to the assembly. -/
abbrev Coeffs := Std.Array I32 256#usize

/-- HOL Light's unsigned reading of the coefficient at index `i`. -/
def unsigned (x : Coeffs) (i : Fin 256) : Nat := (x.val[i.val]!).bv.toNat

/-- Every coefficient has its representative in `[0, q)`. -/
def Canonical (x : Coeffs) : Prop := ∀ i, unsigned x i < q

/-- The polynomial as read by FIPS 204, for a canonical input. -/
def coeff (x : Coeffs) (hx : Canonical x) (i : Fin 256) : Zq := ⟨unsigned x i, hx i⟩

/-- HOL Light reads the high array unsigned and the low array signed. -/
def parts (out : Coeffs × Coeffs) (i : Fin 256) : Nat × Int :=
  (unsigned out.1 i, (out.2.val[i.val]!).val)

/-- `MLDSA_DECOMPOSE_32_SUBROUTINE_CORRECT`.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/mldsa_decompose_32.ml#L525 -/
axiom decompose32_axiom (dst a : Coeffs) (ha : Canonical a) :
  low.aarch64.mldsa_decompose_32.mldsa_decompose_32 dst a
    ⦃ out => ∀ i, parts out i = holDecompose 523776 (unsigned a i) ⦄

/-- `MLDSA_DECOMPOSE_88_SUBROUTINE_CORRECT`.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/mldsa_decompose_88.ml#L525 -/
axiom decompose88_axiom (dst a : Coeffs) (ha : Canonical a) :
  low.aarch64.mldsa_decompose_88.mldsa_decompose_88 dst a
    ⦃ out => ∀ i, parts out i = holDecompose 190464 (unsigned a i) ⦄

/-- `MLDSA_USE_HINT_32_SUBROUTINE_CORRECT`.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/mldsa_poly_use_hint_32.ml#L850 -/
axiom useHint32_axiom (dst a h : Coeffs) (ha : Canonical a) (hh : ∀ i, unsigned h i ≤ 1) :
  low.aarch64.mldsa_poly_use_hint_32.mldsa_poly_use_hint_32 dst a h
    ⦃ out => ∀ i, (out.val[i.val]!).bv =
      BitVec.ofNat 32 (holUseHint32 (unsigned h i) (unsigned a i)) ⦄

/-- `MLDSA_USE_HINT_88_SUBROUTINE_CORRECT`.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/mldsa_poly_use_hint_88.ml#L899 -/
axiom useHint88_axiom (dst a h : Coeffs) (ha : Canonical a) (hh : ∀ i, unsigned h i ≤ 1) :
  low.aarch64.mldsa_poly_use_hint_88.mldsa_poly_use_hint_88 dst a h
    ⦃ out => ∀ i, (out.val[i.val]!).bv =
      BitVec.ofNat 32 (holUseHint88 (unsigned h i) (unsigned a i)) ⦄

/-- Both mutable outputs of the ML-DSA-65/87 wrapper are Algorithm 36's parts. -/
theorem decompose32_spec (dst a : Coeffs) (ha : Canonical a) :
    low.aarch64.mldsa.mldsa_decompose_32 dst a ⦃ out => ∀ i,
      (((parts out i).1 : Int), (parts out i).2) = decompose 261888 (coeff a ha i) ⦄ := by
  unfold low.aarch64.mldsa.mldsa_decompose_32
  apply WP.spec_bind (decompose32_axiom dst a ha)
  rintro ⟨o1, o0⟩ hout
  refine (WP.spec_ok (o1, o0)).mpr fun i => ?_
  rw [hout i]
  exact decompose_eq (coeff a ha i) 261888

/-- Both mutable outputs of the ML-DSA-44 wrapper are Algorithm 36's parts. -/
theorem decompose88_spec (dst a : Coeffs) (ha : Canonical a) :
    low.aarch64.mldsa.mldsa_decompose_88 dst a ⦃ out => ∀ i,
      (((parts out i).1 : Int), (parts out i).2) = decompose 95232 (coeff a ha i) ⦄ := by
  unfold low.aarch64.mldsa.mldsa_decompose_88
  apply WP.spec_bind (decompose88_axiom dst a ha)
  rintro ⟨o1, o0⟩ hout
  refine (WP.spec_ok (o1, o0)).mpr fun i => ?_
  rw [hout i]
  exact decompose_eq (coeff a ha i) 95232

/-- The in-place ML-DSA-65/87 wrapper applies Algorithm 40 to each coefficient. -/
theorem useHint32_spec (a h : Coeffs) (ha : Canonical a) (b : Fin 256 → Bool)
    (hh : ∀ i, unsigned h i = (b i).toNat) :
    low.aarch64.mldsa.mldsa_poly_use_hint_32 a h ⦃ out => ∀ i : Fin 256,
      (out.val[i.val]!).bv = BitVec.ofInt 32 (useHint 261888 (b i) (coeff a ha i)) ⦄ := by
  unfold low.aarch64.mldsa.mldsa_poly_use_hint_32
  apply WP.spec_bind (useHint32_axiom a a h ha (fun i => by rw [hh]; cases b i <;> decide))
  intro out hout
  simp only [WP.spec_ok]
  intro i
  rw [hout i, hh i, ← useHint32_eq]
  rfl

/-- The in-place ML-DSA-44 wrapper applies Algorithm 40 to each coefficient. -/
theorem useHint88_spec (a h : Coeffs) (ha : Canonical a) (b : Fin 256 → Bool)
    (hh : ∀ i, unsigned h i = (b i).toNat) :
    low.aarch64.mldsa.mldsa_poly_use_hint_88 a h ⦃ out => ∀ i : Fin 256,
      (out.val[i.val]!).bv = BitVec.ofInt 32 (useHint 95232 (b i) (coeff a ha i)) ⦄ := by
  unfold low.aarch64.mldsa.mldsa_poly_use_hint_88
  apply WP.spec_bind (useHint88_axiom a a h ha (fun i => by rw [hh]; cases b i <;> decide))
  intro out hout
  simp only [WP.spec_ok]
  intro i
  rw [hout i, hh i, ← useHint88_eq]
  rfl

/-! ## Multiply-accumulate

Each wrapper borrows `L` polynomials for each input, which `MldsaPoly`'s
32-byte alignment lays out back to back without padding, so the assembly reads
the coefficients of row `k` as its words `256 * k` to `256 * k + 255`. The
`&mut` output cannot overlap either input or the code. The two inputs may
overlap each other, as two shared borrows may: s2n-bignum's theorems exclude
that, so the axioms restate rind's own, which drop that hypothesis and are
about the blocks as rind's build emits them. -/

open low.generic.mldsa_poly

/-- `L` polynomials, as the multiply-accumulate wrappers borrow them. -/
abbrev Rows (L : Usize) := Std.Array MldsaPoly L

/-- The `n`th 32-bit word of the rows, as HOL Light's `x n` and `y n` read it. -/
def word {L : Usize} (p : Rows L) (n : ℕ) : ℤ := ((p.val[n / 256]!).val[n % 256]!).val

/-- Every word of the rows lies in `[-bound, bound]`. -/
def Bounded {L : Usize} (p : Rows L) (bound : ℤ) : Prop := ∀ n < 256 * L.val, |word p n| ≤ bound

/-- `inverse_mod 8380417 4294967296`, the inverse of Montgomery's factor `2 ^ 32` mod `q`. -/
def montInv : ℤ := 8265825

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

/-- `MLDSA_POINTWISE_ACC_L4_CORRECT`, rind's own proof of the wrapper's `asm!`
block, as rind's build emits it, which ends where the block does, in
`proofs/hol-light/aarch64/mldsa_pointwise_acc_l4.ml` at rind's commit. -/
axiom pointwiseAccL4_axiom (c : Coeffs) (a b : Rows 4#usize)
    (ha : Bounded a 8380416) (hb : Bounded b 75423752) :
    low.aarch64.mldsa_pointwise_acc_l4.mldsa_pointwise_acc_l4 c a b ⦃ out => ∀ i < 256,
      (out.val[i]!).val ≡ holAccL4 (word a) (word b) i [ZMOD 8380417] ∧
        |(out.val[i]!).val| ≤ 8380416 ⦄

/-- `MLDSA_POINTWISE_ACC_L5_CORRECT`, rind's own proof of the wrapper's `asm!`
block, as rind's build emits it, which ends where the block does, in
`proofs/hol-light/aarch64/mldsa_pointwise_acc_l5.ml` at rind's commit. -/
axiom pointwiseAccL5_axiom (c : Coeffs) (a b : Rows 5#usize)
    (ha : Bounded a 8380416) (hb : Bounded b 75423752) :
    low.aarch64.mldsa_pointwise_acc_l5.mldsa_pointwise_acc_l5 c a b ⦃ out => ∀ i < 256,
      (out.val[i]!).val ≡ holAccL5 (word a) (word b) i [ZMOD 8380417] ∧
        |(out.val[i]!).val| ≤ 8380416 ⦄

/-- `MLDSA_POINTWISE_ACC_L7_CORRECT`, rind's own proof of the wrapper's `asm!`
block, as rind's build emits it, which ends where the block does, in
`proofs/hol-light/aarch64/mldsa_pointwise_acc_l7.ml` at rind's commit. -/
axiom pointwiseAccL7_axiom (c : Coeffs) (a b : Rows 7#usize)
    (ha : Bounded a 8380416) (hb : Bounded b 75423752) :
    low.aarch64.mldsa_pointwise_acc_l7.mldsa_pointwise_acc_l7 c a b ⦃ out => ∀ i < 256,
      (out.val[i]!).val ≡ holAccL7 (word a) (word b) i [ZMOD 8380417] ∧
        |(out.val[i]!).val| ≤ 8380416 ⦄

/-- `rows` of a slice of `L` polynomials returns them. -/
theorem rows_spec (L : Usize) (s : Slice MldsaPoly) (h : s.length = L.val) :
    rows L s ⦃ r => r.val = s.val ⦄ := by
  have hs : s.len = L := UScalar.eq_of_val_eq (by rw [Slice.len_val, h])
  unfold rows core.array.TryFromSharedArraySlice.try_from
  simp [hs, core.result.Result.expect, Std.Array.from_val]

/-- The rows of a slice hold its coefficients' bounds. -/
theorem bounded_of {L : Usize} (p : Rows L) (s : Slice MldsaPoly) (hp : p.val = s.val)
    (hL : s.length = L.val) (bound : ℤ)
    (h : ∀ k < s.length, ∀ j < 256, |((s.val[k]!).val[j]!).val| ≤ bound) :
    Bounded p bound := by
  intro n hn
  unfold word
  rw [hp]
  exact h (n / 256) (by omega) (n % 256) (by omega)

/-- Word `i + 256 * k` of the rows is row `k`'s coefficient `i`. -/
theorem word_row {L : Usize} (p : Rows L) (k i : ℕ) (hi : i < 256) :
    word p (i + 256 * k) = ((p.val[k]!).val[i]!).val := by
  unfold word
  rw [show (i + 256 * k) / 256 = k by omega, show (i + 256 * k) % 256 = i by omega]

/-- Multiplying by Montgomery's factor cancels `montInv`. -/
theorem acc_modEq (out S : ℤ) (h : out ≡ S * montInv % 8380417 [ZMOD 8380417]) :
    out * 2 ^ 32 ≡ S [ZMOD 8380417] := by
  have h1 : out ≡ S * montInv [ZMOD 8380417] := h.trans (Int.mod_modEq _ _)
  have h2 : montInv * 2 ^ 32 ≡ 1 [ZMOD 8380417] := by decide
  calc out * 2 ^ 32 ≡ S * montInv * 2 ^ 32 [ZMOD 8380417] := h1.mul_right _
    _ = S * (montInv * 2 ^ 32) := by ring
    _ ≡ S * 1 [ZMOD 8380417] := h2.mul_left _
    _ = S := by ring

theorem holAccL4_eq (f g : ℕ → ℤ) (i : ℕ) : holAccL4 f g i =
    (∑ k ∈ Finset.range 4, f (i + 256 * k) * g (i + 256 * k)) * montInv % 8380417 := by
  simp [holAccL4, Finset.sum_range_succ]

theorem holAccL5_eq (f g : ℕ → ℤ) (i : ℕ) : holAccL5 f g i =
    (∑ k ∈ Finset.range 5, f (i + 256 * k) * g (i + 256 * k)) * montInv % 8380417 := by
  simp [holAccL5, Finset.sum_range_succ]

theorem holAccL7_eq (f g : ℕ → ℤ) (i : ℕ) : holAccL7 f g i =
    (∑ k ∈ Finset.range 7, f (i + 256 * k) * g (i + 256 * k)) * montInv % 8380417 := by
  simp [holAccL7, Finset.sum_range_succ]

/-- The rows' words at coefficient `i` are the slices' coefficients. -/
theorem sum_words {L : Usize} (ra rb : Rows L) (a b : Slice MldsaPoly) (hra : ra.val = a.val)
    (hrb : rb.val = b.val) (i : ℕ) (hi : i < 256) (n : ℕ) :
    ∑ k ∈ Finset.range n, word ra (i + 256 * k) * word rb (i + 256 * k) =
      ∑ k ∈ Finset.range n, ((a.val[k]!).val[i]!).val * ((b.val[k]!).val[i]!).val := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [word_row ra k i hi, word_row rb k i hi, hra, hrb]

/-- For the 4, 5, or 7 rows of ML-DSA-44, ML-DSA-65, or ML-DSA-87, the
dispatch writes each coefficient of the rows' pointwise products, summed,
times `2 ^ -32` mod `q`, in `[-q + 1, q - 1]`. -/
theorem pointwiseAcc_spec (c : Coeffs) (a b : Slice MldsaPoly) (hab : a.length = b.length)
    (hL : a.length = 4 ∨ a.length = 5 ∨ a.length = 7)
    (ha : ∀ k < a.length, ∀ j < 256, |((a.val[k]!).val[j]!).val| ≤ 8380416)
    (hb : ∀ k < b.length, ∀ j < 256, |((b.val[k]!).val[j]!).val| ≤ 75423752) :
    low.aarch64.mldsa.mldsa_pointwise_acc c a b ⦃ out => ∀ i < 256,
      (out.val[i]!).val * 2 ^ 32 ≡ ∑ k ∈ Finset.range a.length,
        ((a.val[k]!).val[i]!).val * ((b.val[k]!).val[i]!).val [ZMOD 8380417] ∧
      |(out.val[i]!).val| ≤ 8380416 ⦄ := by
  unfold low.aarch64.mldsa.mldsa_pointwise_acc
  have hlen : Slice.len a = Slice.len b := UScalar.eq_of_val_eq (by simp [hab])
  simp only [massert, hlen, ite_true, bind_ok, Slice.len_val]
  rcases hL with h | h | h <;> rw [← hab, h] <;>
    step with rows_spec as ⟨ra, hra⟩ <;> step with rows_spec as ⟨rb, hrb⟩
  · apply WP.spec_bind (pointwiseAccL4_axiom c ra rb (bounded_of ra a hra (by simp [h]) _ ha)
      (bounded_of rb b hrb (by simp [← hab, h]) _ hb))
    intro out hout
    simp only [WP.spec_ok]
    intro i hi
    obtain ⟨hcong, hbound⟩ := hout i hi
    refine ⟨acc_modEq _ _ ?_, hbound⟩
    rwa [holAccL4_eq, sum_words ra rb a b hra hrb i hi] at hcong
  · apply WP.spec_bind (pointwiseAccL5_axiom c ra rb (bounded_of ra a hra (by simp [h]) _ ha)
      (bounded_of rb b hrb (by simp [← hab, h]) _ hb))
    intro out hout
    simp only [WP.spec_ok]
    intro i hi
    obtain ⟨hcong, hbound⟩ := hout i hi
    refine ⟨acc_modEq _ _ ?_, hbound⟩
    rwa [holAccL5_eq, sum_words ra rb a b hra hrb i hi] at hcong
  · apply WP.spec_bind (pointwiseAccL7_axiom c ra rb (bounded_of ra a hra (by simp [h]) _ ha)
      (bounded_of rb b hrb (by simp [← hab, h]) _ hb))
    intro out hout
    simp only [WP.spec_ok]
    intro i hi
    obtain ⟨hcong, hbound⟩ := hout i hi
    refine ⟨acc_modEq _ _ ?_, hbound⟩
    rwa [holAccL7_eq, sum_words ra rb a b hra hrb i hi] at hcong

/-! ## The NTTs and the rest

Each axiom restates s2n-bignum's theorem, at ff331f43, about the opaque Rust
wrapper around its routine. The `&mut` output cannot overlap an input, the
routine's code, or a table, the routine's stack lies below the caller's frame,
and the ABI keeps the stack pointer 16-byte aligned; total correctness
(`ensures`) gives the `ok`. A theorem whose postcondition assumes the tables or
the input bounds it names is restated with them as hypotheses. The tables the
wrappers pass are checked, not trusted: `MlDsaTables` holds s2n-bignum's,
which `admin/prove` writes from its HOL Light sources, and the kernel checks
rind's against them (`ntt_zetas_012345_eq` and its siblings), but for ML-KEM's
4096-byte rejection table, which the eta samplers share and `admin/prove`
checks by its text, as `MlKemRoutines` explains. -/

open MlDsaTables rind.spec.s2n rind.spec.s2n.mldsa

/-- The integers an array of coefficients holds, as s2n-bignum's specs index them. -/
def ints (a : Coeffs) : ℕ → ℤ := fun i => (a.val[i]!).val

/-- The polynomial of `R_q` an array of coefficients holds. -/
def toPoly (a : Coeffs) : Poly := poly (ints a)

theorem toPoly_get (a : Coeffs) (i : ℕ) (hi : i < 256) :
    (toPoly a)[i]! = ofInt (a.val[i]!).val :=
  poly_get _ i hi

/-- `MLDSA_NTT_SUBROUTINE_CORRECT`, whose conclusion assumes the tables and its
input's coefficients at most `q - 1` in magnitude.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/mldsa_ntt.ml#L802 -/
axiom ntt_axiom (a : Coeffs) (z012345 : Std.Array I32 144#usize) (z67 : Std.Array I32 384#usize)
    (h012345 : z012345.val.map (·.val) = nttZetasLayer012345)
    (h67 : z67.val.map (·.val) = nttZetasLayer67) (hb : ∀ i < 256, |(a.val[i]!).val| ≤ 8380416) :
    low.aarch64.mldsa_ntt.mldsa_ntt a z012345 z67 ⦃ r => ∀ i < 256,
      (r.val[i]!).val ≡ armForwardNtt (ints a) i [ZMOD 8380417] ∧ |(r.val[i]!).val| ≤ 75423752 ⦄

/-- `MLDSA_INTT_SUBROUTINE_CORRECT`, whose conclusion assumes the tables and its
input's coefficients at most `q - 1` in magnitude.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/mldsa_intt.ml#L906 -/
axiom intt_axiom (a : Coeffs) (z78 : Std.Array I32 384#usize) (z123456 : Std.Array I32 160#usize)
    (h78 : z78.val.map (·.val) = zetasLayer78)
    (h123456 : z123456.val.map (·.val) = zetasLayer123456)
    (hb : ∀ i < 256, |(a.val[i]!).val| ≤ 8380416) :
    low.aarch64.mldsa_intt.mldsa_intt a z78 z123456 ⦃ r => ∀ i < 256,
      (r.val[i]!).val ≡ armInverseNtt (ints a) i [ZMOD 8380417] ∧ |(r.val[i]!).val| ≤ 8380416 ⦄

/-- `MLDSA_POINTWISE_SUBROUTINE_CORRECT`.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/mldsa_pointwise.ml#L209 -/
axiom pointwise_axiom (c a b : Coeffs) (ha : ∀ i < 256, |(a.val[i]!).val| ≤ 75423752)
    (hb : ∀ i < 256, |(b.val[i]!).val| ≤ 75423752) :
    low.aarch64.mldsa_pointwise.mldsa_pointwise c a b ⦃ r => ∀ i < 256,
      (r.val[i]!).val ≡ pointwise (ints a) (ints b) i [ZMOD 8380417] ∧
        |(r.val[i]!).val| ≤ 8380416 ⦄

/-- `MLDSA_CADDQ_SUBROUTINE_CORRECT`, whose `rem` is the remainder in `[0, q)`,
as Lean's `%` on integers is.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/mldsa_caddq.ml#L197 -/
axiom caddq_axiom (a : Coeffs) (hb : ∀ i < 256, |(a.val[i]!).val| < 8380417) :
    low.aarch64.mldsa_caddq.mldsa_caddq a ⦃ r => ∀ i < 256,
      (r.val[i]!).val = (a.val[i]!).val % 8380417 ⦄

/-- `MLDSA_CHKNORM_SUBROUTINE_CORRECT`, for a bound below `2 ^ 31`, which the
wrapper passes zero-extended, as the theorem's `word_zx bound` reads it: 1 if
a coefficient's magnitude reaches the bound, else 0.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/mldsa_chknorm.ml#L186 -/
axiom chknorm_axiom (a : Coeffs) (bound : U64) (hbound : bound.val < 2 ^ 31)
    (hb : ∀ i < 256, |(a.val[i]!).val| < 2 ^ 31) :
    low.aarch64.mldsa_chknorm.mldsa_chknorm a bound ⦃ r =>
      r.val = if ∃ i < 256, (bound.val : ℤ) ≤ |(a.val[i]!).val| then 1 else 0 ⦄

/-- `MLDSA_POLYZ_UNPACK_17_SUBROUTINE_CORRECT`, whose 18-bit words are the
input's, least significant first, with its `ZUNPACK17_IVAL` applied: each
coefficient is `2 ^ 17` minus its word.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/mldsa_polyz_unpack_17.ml#L395 -/
axiom polyzUnpack17_axiom (r : Coeffs) (b : Std.Array U8 576#usize) (t : Std.Array U8 64#usize)
    (ht : t.val.map (·.val) = polyzUnpack17Indices) :
    low.aarch64.mldsa_polyz_unpack_17.mldsa_polyz_unpack_17 r b t ⦃ r' => ∀ i < 256,
      (r'.val[i]!).val = 2 ^ 17 - ((rind.spec.leNat b.val / 2 ^ (18 * i) % 2 ^ 18 : ℕ) : ℤ) ⦄

/-- `MLDSA_POLYZ_UNPACK_19_SUBROUTINE_CORRECT`, likewise for 20-bit words.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/mldsa_polyz_unpack_19.ml#L366 -/
axiom polyzUnpack19_axiom (r : Coeffs) (b : Std.Array U8 640#usize) (t : Std.Array U8 64#usize)
    (ht : t.val.map (·.val) = polyzUnpack19Indices) :
    low.aarch64.mldsa_polyz_unpack_19.mldsa_polyz_unpack_19 r b t ⦃ r' => ∀ i < 256,
      (r'.val[i]!).val = 2 ^ 19 - ((rind.spec.leNat b.val / 2 ^ (20 * i) % 2 ^ 20 : ℕ) : ℤ) ⦄

/-- The coefficients `REJ_SAMPLE` keeps from `bytes`: the first 256 of its
24-bit words, least significant first, each reduced modulo `2 ^ 23`, that are
below `q`. -/
def rejOut (bytes : List U8) : List ℕ :=
  (((wordsOfNum 24 (bytes.length / 3) (rind.spec.leNat bytes)).map (· % 2 ^ 23)).filter
    (· < 8380417)).take 256

/-- `MLDSA_REJ_UNIFORM_SUBROUTINE_CORRECT`, for an input a whole number of
24-byte blocks, as it requires: it returns how many coefficients it kept and
writes them, leaving the rest of `r` unspecified.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/mldsa_rej_uniform_VARIABLE_TIME.ml#L1545 -/
axiom rejUniform_unchecked_axiom (r : Coeffs) (buf : Slice U8) (t : Std.Array U8 256#usize)
    (ht : t.val.map (·.val) = rejUniformTable) (hlen : buf.length % 24 = 0) :
    low.aarch64.mldsa_rej_uniform_vartime.mldsa_rej_uniform_vartime_unchecked r buf t ⦃ res =>
      res.1.val = (rejOut buf.val).length ∧
        ∀ i < (rejOut buf.val).length, (res.2.val[i]!).val = (((rejOut buf.val)[i]! : ℕ) : ℤ) ⦄

/-- `rejUniform_unchecked_axiom` through the wrapper, whose assertions its hypotheses pass. -/
theorem rejUniform_axiom (r : Coeffs) (buf : Slice U8) (t : Std.Array U8 256#usize)
    (ht : t.val.map (·.val) = rejUniformTable) (hlen : buf.length % 24 = 0) :
    low.aarch64.mldsa_rej_uniform_vartime.mldsa_rej_uniform_vartime r buf t ⦃ res =>
      res.1.val = (rejOut buf.val).length ∧
        ∀ i < (rejOut buf.val).length, (res.2.val[i]!).val = (((rejOut buf.val)[i]! : ℕ) : ℤ) ⦄ := by
  unfold low.aarch64.mldsa_rej_uniform_vartime.mldsa_rej_uniform_vartime
  step*
  exact rejUniform_unchecked_axiom r buf t ht hlen

/-- The nibbles of `bytes`, least significant first. -/
def nibbles (bytes : List U8) : List ℕ := wordsOfNum 4 (2 * bytes.length) (rind.spec.leNat bytes)

/-- `REJ_SAMPLE_ETA2`'s first 256: the nibbles below 15, each `x` as `2 - x mod 5`. -/
def rejEta2Out (bytes : List U8) : List ℤ :=
  (((nibbles bytes).filter (· < 15)).map fun x => 2 - ((x % 5 : ℕ) : ℤ)).take 256

/-- `REJ_SAMPLE_ETA4`'s first 256: the nibbles below 9, each `x` as `4 - x`. -/
def rejEta4Out (bytes : List U8) : List ℤ :=
  (((nibbles bytes).filter (· < 9)).map fun x => 4 - (x : ℤ)).take 256

/-- `MLDSA_REJ_UNIFORM_ETA2_SUBROUTINE_CORRECT`, about the wrapper and the
table it passes, ML-KEM's, which `admin/prove` checks is the theorem's
`mldsa_rej_uniform_eta_table`, for its 136-byte input, a multiple of 8 as the
theorem requires: it returns how many coefficients it kept and writes them,
each `x` as `word_sx` reads its 4-bit `2 - x mod 5`.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/mldsa_rej_uniform_eta2_VARIABLE_TIME.ml#L2992 -/
axiom rejEta2_axiom (r : Coeffs) (buf : Std.Array U8 136#usize) :
    (do
      let t ← low.aarch64.mlkem.MLKEM_REJ_UNIFORM_TABLE
      low.aarch64.mldsa_rej_uniform_eta2_vartime.mldsa_rej_uniform_eta2_vartime r buf t) ⦃ res =>
      res.1.val = (rejEta2Out buf.val).length ∧
        ∀ i < (rejEta2Out buf.val).length, (res.2.val[i]!).val = (rejEta2Out buf.val)[i]! ⦄

/-- `MLDSA_REJ_UNIFORM_ETA4_SUBROUTINE_CORRECT`, likewise for its 272-byte
input, each `x` as `4 - x`.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/mldsa_rej_uniform_eta4_VARIABLE_TIME.ml#L2597 -/
axiom rejEta4_axiom (r : Coeffs) (buf : Std.Array U8 272#usize) :
    (do
      let t ← low.aarch64.mlkem.MLKEM_REJ_UNIFORM_TABLE
      low.aarch64.mldsa_rej_uniform_eta4_vartime.mldsa_rej_uniform_eta4_vartime r buf t) ⦃ res =>
      res.1.val = (rejEta4Out buf.val).length ∧
        ∀ i < (rejEta4Out buf.val).length, (res.2.val[i]!).val = (rejEta4Out buf.val)[i]! ⦄

/-! ### rind's tables are s2n-bignum's -/

theorem ntt_zetas_012345_eq :
    (low.aarch64.mldsa.NTT_ZETAS_LAYER123456 : Std.Array I32 144#usize).val.map (·.val) =
      nttZetasLayer012345 := by
  decide +kernel

theorem ntt_zetas_67_eq :
    (low.aarch64.mldsa.NTT_ZETAS_LAYER78 : Std.Array I32 384#usize).val.map (·.val) =
      nttZetasLayer67 := by
  decide +kernel

theorem intt_zetas_78_eq :
    (low.aarch64.mldsa.INTT_ZETAS_LAYER78 : Std.Array I32 384#usize).val.map (·.val) =
      zetasLayer78 := by
  decide +kernel

theorem intt_zetas_123456_eq :
    (low.aarch64.mldsa.INTT_ZETAS_LAYER123456 : Std.Array I32 160#usize).val.map (·.val) =
      zetasLayer123456 := by
  decide +kernel

theorem polyz_unpack_17_indices_eq :
    low.aarch64.mldsa.POLYZ_UNPACK_17_INDICES.val.map (·.val) = polyzUnpack17Indices := by
  decide +kernel

theorem polyz_unpack_19_indices_eq :
    low.aarch64.mldsa.POLYZ_UNPACK_19_INDICES.val.map (·.val) = polyzUnpack19Indices := by
  decide +kernel

theorem rej_uniform_table_eq :
    low.aarch64.mldsa.MLDSA_REJ_UNIFORM_TABLE.val.map (·.val) = rejUniformTable := by
  decide +kernel

/-! ### The routines in FIPS 204's terms -/

theorem ofInt_of_modEq {x y : ℤ} (h : x ≡ y [ZMOD 8380417]) : ofInt x = ofInt y :=
  (ofInt_eq_iff x y).2 h

/-! ### Coefficient order

FIPS 204's NTT-domain coefficient `i` sits at position `layout i` of the
routines' arrays: at `i` on aarch64, whose NTTs keep FIPS 204's order. The
proofs `admin/prove` copies between targets read an NTT-domain array through
`nttPoly`, `layout_lt`, and `layout_layout` alone, so they hold for x86_64's
order too. -/

/-- Where the routines keep NTT-domain coefficient `i`: at `i` on aarch64. -/
@[irreducible] def layout (i : ℕ) : ℕ := i

theorem layout_lt (i : ℕ) (hi : i < 256) : layout i < 256 := by
  unfold layout
  exact hi

theorem layout_layout (i : ℕ) (_hi : i < 256) : layout (layout i) = i := by
  unfold layout
  rfl

/-- The NTT-domain polynomial an array of coefficients holds, in FIPS 204's order. -/
def nttPoly (a : Coeffs) : Poly := poly fun i => ints a (layout i)

theorem nttPoly_get (a : Coeffs) (i : ℕ) (hi : i < 256) :
    (nttPoly a)[i]! = ofInt (a.val[layout i]!).val :=
  poly_get _ i hi

private theorem nttPoly_eq (a : Coeffs) : nttPoly a = toPoly a := by
  unfold nttPoly toPoly layout
  rfl

/-- The forward NTT is FIPS 204's `NTT`, for coefficients at most `q - 1` in
magnitude, and leaves them at most `75423752`. -/
theorem mldsa_ntt_spec (a : Coeffs) (hb : ∀ i < 256, |(a.val[i]!).val| ≤ 8380416) :
    low.aarch64.mldsa.mldsa_ntt a ⦃ r => nttPoly r = ntt (toPoly a) ∧
      ∀ i < 256, |(r.val[i]!).val| ≤ 75423752 ⦄ := by
  unfold low.aarch64.mldsa.mldsa_ntt
  apply WP.spec_bind (ntt_axiom a _ _ ntt_zetas_012345_eq ntt_zetas_67_eq hb)
  intro r hr
  simp only [WP.spec_ok]
  refine ⟨?_, fun i hi => (hr i hi).2⟩
  rw [nttPoly_eq]
  ext i hi
  rw [← getElem!_pos (toPoly r) i hi, ← getElem!_pos (ntt (toPoly a)) i hi, toPoly_get r i hi,
    ofInt_of_modEq (hr i hi).1, armForwardNtt_eq _ i hi]
  rfl

/-- The inverse NTT is FIPS 204's `NTT⁻¹` times `2 ^ 32`, for coefficients at
most `q - 1` in magnitude, and leaves them at most that. -/
theorem mldsa_intt_spec (a : Coeffs) (hb : ∀ i < 256, |(a.val[i]!).val| ≤ 8380416) :
    low.aarch64.mldsa.mldsa_intt a ⦃ r =>
      (∀ i < 256, (toPoly r)[i]! = (2 : Zq) ^ 32 * (nttInv (nttPoly a))[i]!) ∧
      ∀ i < 256, |(r.val[i]!).val| ≤ 8380416 ⦄ := by
  unfold low.aarch64.mldsa.mldsa_intt
  apply WP.spec_bind (intt_axiom a _ _ intt_zetas_78_eq intt_zetas_123456_eq hb)
  intro r hr
  simp only [WP.spec_ok]
  refine ⟨fun i hi => ?_, fun i hi => (hr i hi).2⟩
  rw [nttPoly_eq, toPoly_get r i hi, ofInt_of_modEq (hr i hi).1, armInverseNtt_eq _ i hi]
  rfl

/-- The pointwise product is the coefficients' product times `2 ^ -32`, for
coefficients at most `75423752` in magnitude, and leaves them at most `q - 1`. -/
theorem mldsa_pointwise_spec (c a b : Coeffs) (ha : ∀ i < 256, |(a.val[i]!).val| ≤ 75423752)
    (hb : ∀ i < 256, |(b.val[i]!).val| ≤ 75423752) :
    low.aarch64.mldsa.mldsa_pointwise c a b ⦃ r => (∀ i < 256,
      (nttPoly r)[i]! * (2 : Zq) ^ 32 = (nttPoly a)[i]! * (nttPoly b)[i]!) ∧
      ∀ i < 256, |(r.val[i]!).val| ≤ 8380416 ⦄ := by
  unfold low.aarch64.mldsa.mldsa_pointwise
  apply WP.spec_bind (pointwise_axiom c a b ha hb)
  intro r hr
  simp only [WP.spec_ok]
  refine ⟨fun i hi => ?_, fun i hi => (hr i hi).2⟩
  rw [nttPoly_eq, nttPoly_eq, nttPoly_eq, toPoly_get r i hi, ofInt_of_modEq (hr i hi).1, pointwise_eq,
    mul_assoc, montInv_two_pow_32, mul_one, toPoly_get a i hi, toPoly_get b i hi]
  rfl

/-- `nttunpack` puts natural-order coefficients in the NTT's order: the
identity on aarch64. -/
theorem mldsa_nttunpack_spec (a : Coeffs) :
    low.generic.mldsa_poly.mldsa_nttunpack a ⦃ r => ∀ j < 256, r.val[layout j]! = a.val[j]! ⦄ := by
  simp only [low.generic.mldsa_poly.mldsa_nttunpack, WP.spec_ok]
  intro j _
  unfold layout
  rfl

/-- `caddq`'s wrapper: each coefficient's representative in `[0, q)`. -/
theorem mldsa_caddq_spec (a : Coeffs) (hb : ∀ i < 256, |(a.val[i]!).val| < 8380417) :
    low.aarch64.mldsa.mldsa_caddq a ⦃ r => ∀ i < 256, (r.val[i]!).val = (a.val[i]!).val % 8380417 ⦄ := by
  unfold low.aarch64.mldsa.mldsa_caddq
  exact WP.spec_bind (caddq_axiom a hb) fun r hr => (WP.spec_ok r).mpr hr

/-- `mldsa_chknorm`: 1 if a coefficient's magnitude reaches the bound, else 0. -/
theorem chknorm_spec (a : Coeffs) (bound : U64) (hbound : bound.val < 2 ^ 31)
    (hb : ∀ i < 256, |(a.val[i]!).val| < 2 ^ 31) :
    low.aarch64.mldsa.mldsa_chknorm a bound ⦃ r =>
      r.val = if ∃ i < 256, (bound.val : ℤ) ≤ |(a.val[i]!).val| then 1 else 0 ⦄ := by
  unfold low.aarch64.mldsa.mldsa_chknorm
  exact chknorm_axiom a bound hbound hb

/-- The 17-bit `z` unpacking: each coefficient is `2 ^ 17` less its 18-bit
field, least significant first. -/
theorem mldsa_polyz_unpack_17_spec (r : Coeffs) (b : Std.Array U8 576#usize) :
    low.aarch64.mldsa.mldsa_polyz_unpack_17 r b ⦃ r' => ∀ i < 256,
      (r'.val[i]!).val = 2 ^ 17 - ((rind.spec.leNat b.val / 2 ^ (18 * i) % 2 ^ 18 : ℕ) : ℤ) ⦄ := by
  unfold low.aarch64.mldsa.mldsa_polyz_unpack_17
  exact WP.spec_bind (polyzUnpack17_axiom r b _ polyz_unpack_17_indices_eq) fun r hr => (WP.spec_ok r).mpr hr

/-- The 19-bit `z` unpacking, likewise for 20-bit fields. -/
theorem mldsa_polyz_unpack_19_spec (r : Coeffs) (b : Std.Array U8 640#usize) :
    low.aarch64.mldsa.mldsa_polyz_unpack_19 r b ⦃ r' => ∀ i < 256,
      (r'.val[i]!).val = 2 ^ 19 - ((rind.spec.leNat b.val / 2 ^ (20 * i) % 2 ^ 20 : ℕ) : ℤ) ⦄ := by
  unfold low.aarch64.mldsa.mldsa_polyz_unpack_19
  exact WP.spec_bind (polyzUnpack19_axiom r b _ polyz_unpack_19_indices_eq) fun r hr => (WP.spec_ok r).mpr hr

/-! ### The reduction, the portable port's on aarch64 -/

/-- A value of `i32`'s range, reduced as `i32` arithmetic wraps. -/
private theorem bmod32 (v : ℤ) (h1 : -2147483648 ≤ v) (h2 : v < 2147483648) : v.bmod (2 ^ 32) = v :=
  Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)

/-- Reading a list after a write. -/
private theorem set_getElem! {α : Type} [Inhabited α] (l : List α) {i : Nat} (j : Nat) (x : α)
    (hi : i < l.length) : (l.set i x)[j]! = if i = j then x else l[j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  split <;> simp_all

/-- The generic `mldsa_reduce` keeps each coefficient modulo `q` and brings it
within `2 ^ 22 + 16382` in magnitude, for coefficients at most `2 ^ 24` in
magnitude: it subtracts `t q` for `t = ⌊(x + 2 ^ 22) / 2 ^ 23⌋`, at most 2 in
magnitude. -/
private theorem reduce_spec (a : Coeffs) (ha : ∀ i < 256, |(a.val[i]!).val| ≤ 2 ^ 24) :
    low.generic.mldsa_poly.mldsa_reduce a ⦃ r => ∀ i < 256,
      (r.val[i]!).val ≡ (a.val[i]!).val [ZMOD 8380417] ∧ |(r.val[i]!).val| ≤ 4210686 ⦄ := by
  unfold low.generic.mldsa_poly.mldsa_reduce low.generic.mldsa_poly.mldsa_reduce_loop
  have hal : a.val.length = 256 := a.property
  simp only [lift, bind_ok, Std.bind_pure]
  apply MlKemCoding.range_loop' (σ := Coeffs) 256
    (fun t (g : Coeffs) =>
      (∀ i < t, (g.val[i]!).val ≡ (a.val[i]!).val [ZMOD 8380417] ∧ |(g.val[i]!).val| ≤ 4210686) ∧
      ∀ i, t ≤ i → g.val[i]! = a.val[i]!) _ _ _
    { start := 0#usize, «end» := (Array.to_slice a).len } a (by simp) (by simp)
    ⟨fun i hi => by simp at hi, fun _ _ => rfl⟩
  rintro it g he' hs' ⟨hinv, hrest⟩
  unfold low.generic.mldsa_poly.mldsa_reduce_loop.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hgl : g.val.length = 256 := g.property
    step*
    have hj : it.start.val < 256 := by omega
    have hx : i.val = (a.val[it.start.val]!).val := by
      rw [i_post, ← getElem!_pos g.val _ (by omega), hrest _ le_rfl]
    have hxb := abs_le.mp (ha _ hj)
    generalize hxa : (a.val[it.start.val]!).val = x at hx hxb
    have hi1 : i1.val = 2 ^ 22 := by
      rw [i1_post]
      simp only [I32.size, I32.numBits, IScalarTy.numBits, Int.shiftLeft_eq]
      decide
    have hi2 : i2.val = x + 2 ^ 22 := by
      rw [i2_post, core.num.I32.wrapping_add_val_eq, hx, hi1]
      exact bmod32 _ (by omega) (by omega)
    have ht : t.val = (x + 2 ^ 22) / 2 ^ 23 := by
      rw [t_post, hi2, Int.shiftRight_eq_div_pow]
      rfl
    have htb : -2 ≤ t.val ∧ t.val ≤ 2 := by rw [ht]; omega
    have hQ : low.generic.mldsa_poly.Q.val = 8380417 := by unfold low.generic.mldsa_poly.Q; rfl
    have hi3 : i3.val = t.val * 8380417 := by
      rw [i3_post, core.num.I32.wrapping_mul_val_eq, hQ]
      exact bmod32 _ (by omega) (by omega)
    have hi4 : i4.val = x - t.val * 8380417 := by
      rw [i4_post, core.num.I32.wrapping_sub_val_eq, hx, hi3]
      exact bmod32 _ (by omega) (by omega)
    refine ⟨by rw [he1]; exact he', hst, hj, fun k hk => ?_, fun k hk => ?_⟩
    · rw [a1_post, Std.Array.set_val_eq, set_getElem! _ _ _ (by omega)]
      by_cases hke : it.start.val = k
      · subst hke
        rw [ite_eq_left rfl, hi4, hxa]
        exact ⟨Int.modEq_iff_dvd.mpr ⟨t.val, by ring⟩, abs_le.mpr ⟨by rw [ht]; omega, by rw [ht]; omega⟩⟩
      · rw [ite_eq_right hke]
        exact hinv k (by omega)
    · rw [a1_post, Std.Array.set_val_eq, set_getElem! _ _ _ (by omega), ite_eq_right (by omega)]
      exact hrest k (by omega)
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    intro i hi
    exact hinv i (by omega)

/-- `mldsa_reduce` keeps each coefficient modulo `q` and brings it within
`6283009` in magnitude, for coefficients at most `2 ^ 24` in magnitude. -/
theorem mldsa_reduce_spec (a : Coeffs) (ha : ∀ i < 256, |(a.val[i]!).val| ≤ 2 ^ 24) :
    low.generic.mldsa_poly.mldsa_reduce a ⦃ r => ∀ i < 256,
      (r.val[i]!).val ≡ (a.val[i]!).val [ZMOD 8380417] ∧ |(r.val[i]!).val| ≤ 6283009 ⦄ :=
  WP.spec_mono (reduce_spec a ha) fun r hr i hi => ⟨(hr i hi).1, le_trans (hr i hi).2 (by norm_num)⟩

/-! ### Rejection sampling's dispatch

Each wrapper runs s2n-bignum's routine on a fresh polynomial and an input it
takes, and the portable port otherwise: these state that much, so that the
proofs `admin/prove` copies between targets handle both. -/

/-- `<&[T; N]>::try_from(&[T])` of a slice of `N` elements. -/
private theorem try_from_ok {T : Type} (N : Usize) (s : Slice T) (h : s.length = N.val) :
    core.array.TryFromSharedArraySlice.try_from N s = ok (.Ok (Std.Array.from s.val h)) := by
  unfold core.array.TryFromSharedArraySlice.try_from
  have hs : s.len = N := UScalar.eq_of_val_eq (by rw [Slice.len_val, h])
  simp [hs]

private theorem try_from_err {T : Type} (N : Usize) (s : Slice T) (h : s.length ≠ N.val) :
    core.array.TryFromSharedArraySlice.try_from N s = ok (.Err ()) := by
  have hs : ¬ s.len = N := by intro he; apply h; rw [← he]; scalar_tac
  unfold core.array.TryFromSharedArraySlice.try_from
  rw [dite_eq_right hs]

private theorem setSlice_slice_self {α : Type} (l : List α) (n : ℕ) :
    l.setSlice! 0 (l.slice 0 n) = l := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  by_cases hk : k < n
  · rw [List.getElem_setSlice!_middle _ _ _ _ ⟨by omega, by simp [List.slice]; omega, by omega⟩]
    simp [List.slice]
  · rw [List.getElem_setSlice!_suffix _ _ _ _ (by simp [List.slice]; omega)]

/-- `mldsa_rej_uniform_vartime` meets `Q` if the portable port does and
s2n-bignum's result, from a fresh polynomial and whole 24-byte blocks, does. -/
theorem rej_uniform_dispatch (r : Coeffs) (offset : Usize) (buf : Slice U8) (Q : Usize × Coeffs → Prop)
    (hfast : offset.val = 0 → buf.length % 24 = 0 → ∀ (c : Usize) (r1 : Coeffs),
      c.val = (rejOut buf.val).length →
      (∀ i < (rejOut buf.val).length, (r1.val[i]!).val = (((rejOut buf.val)[i]! : ℕ) : ℤ)) → Q (c, r1))
    (hslow : low.generic.mldsa_poly.mldsa_rej_uniform_vartime r offset buf ⦃ Q ⦄) :
    low.aarch64.mldsa.mldsa_rej_uniform_vartime r offset buf ⦃ Q ⦄ := by
  unfold low.aarch64.mldsa.mldsa_rej_uniform_vartime
  split_ifs with h0
  · step as ⟨m, hm⟩
    split_ifs with hm24
    · have h24 : buf.length % 24 = 0 := by
        rw [hm] at hm24
        simpa [Slice.len] using hm24
      step with rejUniform_axiom r buf _ rej_uniform_table_eq h24 as ⟨c, r1, hc, hr1⟩
      step as ⟨c', hc'⟩
      have hcv : c'.val = c.val := by
        rw [hc', UScalar.cast_val_eq, Nat.mod_eq_of_lt]
        have : c.val ≤ 256 := by rw [hc]; unfold rejOut; simp
        scalar_tac
      exact hfast (by rw [h0]; rfl) h24 c' r1 (by rw [hcv, hc]) hr1
    · exact hslow
  · exact hslow

/-- s2n-bignum's eta routine, through the wrapper's declassification of what
it wrote. -/
private theorem asm_eta (Out : List U8 → List ℤ) (hOut : ∀ b, (Out b).length ≤ 256) (buf : List U8) (i : U64)
    (r2 : Coeffs) (hi : i.val = (Out buf).length) (hr : ∀ k < (Out buf).length, (r2.val[k]!).val = (Out buf)[k]!)
    (Q : Usize × Coeffs → Prop)
    (hfast : ∀ (c : Usize) (r1 : Coeffs), c.val = (Out buf).length →
      (∀ k < (Out buf).length, (r1.val[k]!).val = (Out buf)[k]!) → Q (c, r1)) :
    (do
      let n ← lift (UScalar.cast .Usize i)
      let (s, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice I32)) r2 { «end» := n }
      let s1 ← low.ct.secret_slice s
      ok (n, index_mut_back s1)) ⦃ Q ⦄ := by
  have hO := hOut buf
  simp only [lift, bind_ok]
  have hn : (UScalar.cast .Usize i).val = i.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
    have : i.val ≤ 256 := by omega
    scalar_tac
  step with Array.index_mut_SliceIndexRangeToUsizeSlice r2 { «end» := UScalar.cast .Usize i }
    (by show (UScalar.cast .Usize i).val ≤ 256; omega) as ⟨s, back, hs, hsl, hback⟩
  simp only [low.ct.secret_slice, bind_ok, WP.spec_ok]
  have hr2 : (back s).val = r2.val := by
    rw [hback, hs]
    exact setSlice_slice_self _ _
  exact hfast _ _ (by rw [hn, hi]) fun k hk => by rw [hr2, hr k hk]

private theorem spec_bind_assoc {α β γ : Type} (x : Result α) (f : α → Result β) (k : β → Result γ)
    (P : β → Prop) (Q : γ → Prop) (h1 : (do let a ← x; f a) ⦃ P ⦄) (h2 : ∀ b, P b → k b ⦃ Q ⦄) :
    (do let a ← x; let b ← f a; k b) ⦃ Q ⦄ := by
  have h := WP.spec_bind h1 h2
  simp only [Std.bind_assoc] at h ⊢
  exact h

/-- `mldsa_rej_uniform_eta2_vartime` meets `Q` if the portable port does and
s2n-bignum's result, from a fresh polynomial and 136 bytes, does. -/
theorem rej_eta2_dispatch (r : Coeffs) (offset : Usize) (buf : Slice U8) (Q : Usize × Coeffs → Prop)
    (hfast : offset.val = 0 → buf.length = 136 → ∀ (c : Usize) (r1 : Coeffs),
      c.val = (rejEta2Out buf.val).length →
      (∀ k < (rejEta2Out buf.val).length, (r1.val[k]!).val = (rejEta2Out buf.val)[k]!) → Q (c, r1))
    (hslow : low.generic.mldsa_poly.mldsa_rej_uniform_eta2_vartime r offset buf ⦃ Q ⦄) :
    low.aarch64.mldsa.mldsa_rej_uniform_eta2_vartime r offset buf ⦃ Q ⦄ := by
  unfold low.aarch64.mldsa.mldsa_rej_uniform_eta2_vartime
  by_cases hl : buf.length = 136
  · rw [try_from_ok 136#usize buf hl]
    simp only [bind_ok]
    split
    · rename_i h0
      apply spec_bind_assoc _ _ _ _ _ (rejEta2_axiom r (Std.Array.from buf.val hl))
      rintro ⟨i, r2⟩ ⟨hi, hr⟩
      simp only [Std.Array.from_val] at hi hr
      exact asm_eta rejEta2Out (fun b => by simp [rejEta2Out]) buf.val i r2 hi hr Q
        (hfast h0 hl)
    · exact hslow
  · rw [try_from_err 136#usize buf hl, bind_ok]
    split <;> exact hslow

/-- `mldsa_rej_uniform_eta4_vartime`, likewise from 272 bytes. -/
theorem rej_eta4_dispatch (r : Coeffs) (offset : Usize) (buf : Slice U8) (Q : Usize × Coeffs → Prop)
    (hfast : offset.val = 0 → buf.length = 272 → ∀ (c : Usize) (r1 : Coeffs),
      c.val = (rejEta4Out buf.val).length →
      (∀ k < (rejEta4Out buf.val).length, (r1.val[k]!).val = (rejEta4Out buf.val)[k]!) → Q (c, r1))
    (hslow : low.generic.mldsa_poly.mldsa_rej_uniform_eta4_vartime r offset buf ⦃ Q ⦄) :
    low.aarch64.mldsa.mldsa_rej_uniform_eta4_vartime r offset buf ⦃ Q ⦄ := by
  unfold low.aarch64.mldsa.mldsa_rej_uniform_eta4_vartime
  by_cases hl : buf.length = 272
  · rw [try_from_ok 272#usize buf hl]
    simp only [bind_ok]
    split
    · rename_i h0
      apply spec_bind_assoc _ _ _ _ _ (rejEta4_axiom r (Std.Array.from buf.val hl))
      rintro ⟨i, r2⟩ ⟨hi, hr⟩
      simp only [Std.Array.from_val] at hi hr
      exact asm_eta rejEta4Out (fun b => by simp [rejEta4Out]) buf.val i r2 hi hr Q
        (hfast h0 hl)
    · exact hslow
  · rw [try_from_err 272#usize buf hl, bind_ok]
    split <;> exact hslow

end rind.aarch64.MlDsaRoutines
