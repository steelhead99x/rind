module
public import Rind.X86_64.Funs
import Rind.X86_64.Generated.S2nBignum
public import Rind.X86_64.Rejection
public import Rind.X86_64.MlKemCoding
public import Rind.X86_64.MlDsaTables
public import Rind.MlDsaRounding
public import Rind.MlKemPacking
public import Rind.S2nMlDsa
public import Rind.Spec
@[expose] public section

/-!
# AVX2 ML-DSA routines

The generated axioms restate the HOL Light theorems about the AVX2 routines
x86_64's ML-DSA runs, about the opaque Rust function around it, which the
translated wrapper in `low::x86_64::mldsa` calls once `HaveAvx2::check` finds
AVX2 (`HasAvx2`): s2n-bignum's, at the revision rind transliterates
(ff331f43), and rind's own for the pointwise product and the
multiply-accumulates, whose two inputs may overlap (`## Multiply-accumulate`).
A `&mut` result cannot overlap an input, the routine's code, or its table, the
routine's stack lies below the caller's frame, and total correctness
(`ensures`) gives the `ok`. The routines' aligned loads and stores need each
array 32-byte aligned, which the wrappers' types promise: each polynomial is an
`MldsaPoly`, which `#[repr(C, align(32))]` aligns, and each table a `Coeffs`,
which `#[repr(C, align(32))]` aligns. A theorem whose postcondition assumes the
tables or the input bounds it names is restated with them as hypotheses.
`admin/prove bytes` checks the object code and regenerates those contracts.
`MlDsaTables` holds
s2n-bignum's, which `admin/prove` writes from its HOL Light sources, and the
kernel checks rind's against them (`q_data_eq`, `pointwise_qdata_eq`), the
rejection table through the loops of the `const fn` that builds it
(`rej_uniform_table_spec`).

The AVX2 NTTs keep their own coefficient order: FIPS 204's NTT-domain
coefficient `i` sits at position `layout i`, s2n-bignum's `nttunpack_unorder`,
which `nttunpack` writes from FIPS 204's order. The proofs `admin/prove` copies
to aarch64 read an NTT-domain array through `nttPoly`, `layout_lt`, and
`layout_layout` alone.

The portable routines, which only a CPU without AVX2 runs, are opaque but for
the rejection samplers, whose portable loops finish what a routine leaves: each
spec takes AVX2 as a hypothesis.
-/

open Aeneas Aeneas.Std Result VG.Spec.MlDsa rind.spec.mldsa

namespace rind.x86_64.MlDsaRoutines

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

/-- The CPU has AVX2, so each wrapper in `low::x86_64::mldsa` runs
s2n-bignum's routine. -/
def HasAvx2 : Prop := ∃ t, low.x86_64.cpu.HaveAvx2.check = ok (some t)

/-- With AVX2, the dispatch takes the AVX2 arm. -/
theorem run_avx2 {α : Type} (hv : HasAvx2) (f : Option low.x86_64.cpu.HaveAvx2 → Result α)
    (g : Result α) (hg : ∀ t, f (some t) = g) :
    (do let o ← low.x86_64.cpu.HaveAvx2.check; f o) = g := by
  obtain ⟨t, ht⟩ := hv
  rw [ht, bind_ok, hg]

/-! ## Rounding -/

/-- `MLDSA_DECOMPOSE_32_SUBROUTINE_CORRECT`.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/mldsa_decompose_32.ml#L1298 -/
theorem decompose32_axiom (a1 a : Coeffs) (ha : Canonical a) :
  low.x86_64.mldsa_decompose_32.mldsa_decompose_32 a1 a
    ⦃ out => ∀ i, parts out i = holDecompose 523776 (unsigned a i) ⦄ :=
  WP.spec_mono (mldsa_decompose_32_generated a1 a (fun i hi => ha ⟨i, hi⟩)) fun _ h i =>
    Prod.ext (h.1 i.val i.isLt) (h.2.1 i.val i.isLt)

/-- `MLDSA_DECOMPOSE_88_SUBROUTINE_CORRECT`.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/mldsa_decompose_88.ml#L1295 -/
theorem decompose88_axiom (a1 a : Coeffs) (ha : Canonical a) :
  low.x86_64.mldsa_decompose_88.mldsa_decompose_88 a1 a
    ⦃ out => ∀ i, parts out i = holDecompose 190464 (unsigned a i) ⦄ :=
  WP.spec_mono (mldsa_decompose_88_generated a1 a (fun i hi => ha ⟨i, hi⟩)) fun _ h i =>
    Prod.ext (h.1 i.val i.isLt) (h.2.1 i.val i.isLt)

/-- `MLDSA_POLY_USE_HINT_32_SUBROUTINE_CORRECT`.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/mldsa_poly_use_hint_32.ml#L1254 -/
theorem useHint32_axiom (a h : Coeffs) (ha : Canonical a) (hh : ∀ i, unsigned h i ≤ 1) :
  low.x86_64.mldsa_poly_use_hint_32.mldsa_poly_use_hint_32 a h
    ⦃ out => ∀ i, (out.val[i.val]!).bv =
      BitVec.ofNat 32 (holUseHint32 (unsigned h i) (unsigned a i)) ⦄ :=
  WP.spec_mono (mldsa_poly_use_hint_32_generated a h (fun i hi => ha ⟨i, hi⟩)
    (fun i hi => hh ⟨i, hi⟩)) fun _ hout i => hout.1 i.val i.isLt

/-- `MLDSA_POLY_USE_HINT_88_SUBROUTINE_CORRECT`.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/mldsa_poly_use_hint_88.ml#L1536 -/
theorem useHint88_axiom (a h : Coeffs) (ha : Canonical a) (hh : ∀ i, unsigned h i ≤ 1) :
  low.x86_64.mldsa_poly_use_hint_88.mldsa_poly_use_hint_88 a h
    ⦃ out => ∀ i, (out.val[i.val]!).bv =
      BitVec.ofNat 32 (holUseHint88 (unsigned h i) (unsigned a i)) ⦄ :=
  WP.spec_mono (mldsa_poly_use_hint_88_generated a h (fun i hi => ha ⟨i, hi⟩)
    (fun i hi => hh ⟨i, hi⟩)) fun _ hout i => hout.1 i.val i.isLt

/-- Both mutable outputs of the ML-DSA-65/87 wrapper are Algorithm 36's parts. -/
theorem decompose32_spec (havx : HasAvx2) (dst a : Coeffs) (ha : Canonical a) :
    low.x86_64.mldsa.mldsa_decompose_32 dst a ⦃ out => ∀ i,
      (((parts out i).1 : Int), (parts out i).2) = decompose 261888 (coeff a ha i) ⦄ := by
  unfold low.x86_64.mldsa.mldsa_decompose_32
  rw [run_avx2 havx _ _ fun _ => rfl]
  apply WP.spec_mono (decompose32_axiom dst a ha)
  intro out hout i
  rw [hout i]
  exact decompose_eq (coeff a ha i) 261888

/-- Both mutable outputs of the ML-DSA-44 wrapper are Algorithm 36's parts. -/
theorem decompose88_spec (havx : HasAvx2) (dst a : Coeffs) (ha : Canonical a) :
    low.x86_64.mldsa.mldsa_decompose_88 dst a ⦃ out => ∀ i,
      (((parts out i).1 : Int), (parts out i).2) = decompose 95232 (coeff a ha i) ⦄ := by
  unfold low.x86_64.mldsa.mldsa_decompose_88
  rw [run_avx2 havx _ _ fun _ => rfl]
  apply WP.spec_mono (decompose88_axiom dst a ha)
  intro out hout i
  rw [hout i]
  exact decompose_eq (coeff a ha i) 95232

/-- The in-place ML-DSA-65/87 wrapper applies Algorithm 40 to each coefficient. -/
theorem useHint32_spec (havx : HasAvx2) (a h : Coeffs) (ha : Canonical a) (b : Fin 256 → Bool)
    (hh : ∀ i, unsigned h i = (b i).toNat) :
    low.x86_64.mldsa.mldsa_poly_use_hint_32 a h ⦃ out => ∀ i : Fin 256,
      (out.val[i.val]!).bv = BitVec.ofInt 32 (useHint 261888 (b i) (coeff a ha i)) ⦄ := by
  unfold low.x86_64.mldsa.mldsa_poly_use_hint_32
  rw [run_avx2 havx _ _ fun _ => rfl]
  apply WP.spec_mono (useHint32_axiom a h ha (fun i => by rw [hh]; cases b i <;> decide))
  intro out hout i
  rw [hout i, hh i, ← useHint32_eq]
  rfl

/-- The in-place ML-DSA-44 wrapper applies Algorithm 40 to each coefficient. -/
theorem useHint88_spec (havx : HasAvx2) (a h : Coeffs) (ha : Canonical a) (b : Fin 256 → Bool)
    (hh : ∀ i, unsigned h i = (b i).toNat) :
    low.x86_64.mldsa.mldsa_poly_use_hint_88 a h ⦃ out => ∀ i : Fin 256,
      (out.val[i.val]!).bv = BitVec.ofInt 32 (useHint 95232 (b i) (coeff a ha i)) ⦄ := by
  unfold low.x86_64.mldsa.mldsa_poly_use_hint_88
  rw [run_avx2 havx _ _ fun _ => rfl]
  apply WP.spec_mono (useHint88_axiom a h ha (fun i => by rw [hh]; cases b i <;> decide))
  intro out hout i
  rw [hout i, hh i, ← useHint88_eq]
  rfl

/-! ## Multiply-accumulate

Each wrapper borrows `L` polynomials for each input, which `MldsaPoly`'s
32-byte alignment lays out back to back without padding, so the assembly reads
the coefficients of row `k` as its words `256 * k` to `256 * k + 255`. The
`&mut` output cannot overlap either input or the code. The two inputs may
overlap each other, as two shared borrows may: s2n-bignum's theorems exclude
that, so the axioms restate rind's own, which drop that hypothesis and are
about the blocks as rind's build emits them. Their table is the start of
`QDATA`, whose bytes `proofs/hol-light/x86_64/mldsa_pointwise_acc_qdata.ml`
checks. -/

open low.generic.mldsa_poly

/-- `L` polynomials, as the multiply-accumulate wrappers borrow them. -/
abbrev Rows (L : Usize) := Std.Array MldsaPoly L

/-- The `n`th 32-bit word of the rows, as HOL Light's `x n` and `y n` read it. -/
def word {L : Usize} (p : Rows L) (n : ℕ) : ℤ := ((p.val[n / 256]!).val[n % 256]!).val

/-- Every word of the rows lies in `[-bound, bound]`. -/
def Bounded {L : Usize} (p : Rows L) (bound : ℤ) : Prop := ∀ n < 256 * L.val, |word p n| ≤ bound

open rind.spec.s2n.mldsa (holAccL4 holAccL5 holAccL7 montInv)

/-- `MLDSA_POINTWISE_ACC_L4_CORRECT`, rind's own proof of the wrapper's `asm!`
block, as rind's build emits it, which ends where the block does, in
`proofs/hol-light/x86_64/mldsa_pointwise_acc_l4.ml` at rind's commit. -/
theorem pointwiseAccL4_axiom (c : Coeffs) (a b : Rows 4#usize)
    (ha : Bounded a 8380416) (hb : Bounded b 75423752) :
    low.x86_64.mldsa_pointwise_acc_l4.mldsa_pointwise_acc_l4 c a b low.x86_64.mldsa.qdata.QDATA
      ⦃ out => ∀ i < 256,
      (out.val[i]!).val ≡ holAccL4 (word a) (word b) i [ZMOD 8380417] ∧
        |(out.val[i]!).val| ≤ 8380416 ⦄ :=
  mldsa_pointwise_acc_l4_generated c a b low.x86_64.mldsa.qdata.QDATA
    (by decide +kernel) ha hb

/-- `MLDSA_POINTWISE_ACC_L5_CORRECT`, rind's own proof of the wrapper's `asm!`
block, as rind's build emits it, which ends where the block does, in
`proofs/hol-light/x86_64/mldsa_pointwise_acc_l5.ml` at rind's commit. -/
theorem pointwiseAccL5_axiom (c : Coeffs) (a b : Rows 5#usize)
    (ha : Bounded a 8380416) (hb : Bounded b 75423752) :
    low.x86_64.mldsa_pointwise_acc_l5.mldsa_pointwise_acc_l5 c a b low.x86_64.mldsa.qdata.QDATA
      ⦃ out => ∀ i < 256,
      (out.val[i]!).val ≡ holAccL5 (word a) (word b) i [ZMOD 8380417] ∧
        |(out.val[i]!).val| ≤ 8380416 ⦄ :=
  mldsa_pointwise_acc_l5_generated c a b low.x86_64.mldsa.qdata.QDATA
    (by decide +kernel) ha hb

/-- `MLDSA_POINTWISE_ACC_L7_CORRECT`, rind's own proof of the wrapper's `asm!`
block, as rind's build emits it, which ends where the block does, in
`proofs/hol-light/x86_64/mldsa_pointwise_acc_l7.ml` at rind's commit. -/
theorem pointwiseAccL7_axiom (c : Coeffs) (a b : Rows 7#usize)
    (ha : Bounded a 8380416) (hb : Bounded b 75423752) :
    low.x86_64.mldsa_pointwise_acc_l7.mldsa_pointwise_acc_l7 c a b low.x86_64.mldsa.qdata.QDATA
      ⦃ out => ∀ i < 256,
      (out.val[i]!).val ≡ holAccL7 (word a) (word b) i [ZMOD 8380417] ∧
        |(out.val[i]!).val| ≤ 8380416 ⦄ :=
  mldsa_pointwise_acc_l7_generated c a b low.x86_64.mldsa.qdata.QDATA
    (by decide +kernel) ha hb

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
theorem pointwiseAcc_spec (havx : HasAvx2) (c : Coeffs) (a b : Slice MldsaPoly)
    (hab : a.length = b.length) (hL : a.length = 4 ∨ a.length = 5 ∨ a.length = 7)
    (ha : ∀ k < a.length, ∀ j < 256, |((a.val[k]!).val[j]!).val| ≤ 8380416)
    (hb : ∀ k < b.length, ∀ j < 256, |((b.val[k]!).val[j]!).val| ≤ 75423752) :
    low.x86_64.mldsa.mldsa_pointwise_acc c a b ⦃ out => ∀ i < 256,
      (out.val[i]!).val * 2 ^ 32 ≡ ∑ k ∈ Finset.range a.length,
        ((a.val[k]!).val[i]!).val * ((b.val[k]!).val[i]!).val [ZMOD 8380417] ∧
      |(out.val[i]!).val| ≤ 8380416 ⦄ := by
  unfold low.x86_64.mldsa.mldsa_pointwise_acc
  have hlen : Slice.len a = Slice.len b := UScalar.eq_of_val_eq (by simp [hab])
  obtain ⟨t, ht⟩ := havx
  simp only [massert, hlen, ite_true, bind_ok, ht, Slice.len_val]
  rcases hL with h | h | h <;> rw [← hab, h] <;>
    step with rows_spec as ⟨ra, hra⟩ <;> step with rows_spec as ⟨rb, hrb⟩
  · apply WP.spec_mono (pointwiseAccL4_axiom c ra rb (bounded_of ra a hra (by simp [h]) _ ha)
      (bounded_of rb b hrb (by simp [← hab, h]) _ hb))
    intro out hout i hi
    obtain ⟨hcong, hbound⟩ := hout i hi
    refine ⟨acc_modEq _ _ ?_, hbound⟩
    rwa [holAccL4_eq, sum_words ra rb a b hra hrb i hi] at hcong
  · apply WP.spec_mono (pointwiseAccL5_axiom c ra rb (bounded_of ra a hra (by simp [h]) _ ha)
      (bounded_of rb b hrb (by simp [← hab, h]) _ hb))
    intro out hout i hi
    obtain ⟨hcong, hbound⟩ := hout i hi
    refine ⟨acc_modEq _ _ ?_, hbound⟩
    rwa [holAccL5_eq, sum_words ra rb a b hra hrb i hi] at hcong
  · apply WP.spec_mono (pointwiseAccL7_axiom c ra rb (bounded_of ra a hra (by simp [h]) _ ha)
      (bounded_of rb b hrb (by simp [← hab, h]) _ hb))
    intro out hout i hi
    obtain ⟨hcong, hbound⟩ := hout i hi
    refine ⟨acc_modEq _ _ ?_, hbound⟩
    rwa [holAccL7_eq, sum_words ra rb a b hra hrb i hi] at hcong

/-! ## The NTTs and the rest -/

open MlDsaTables rind.spec.s2n rind.spec.s2n.mldsa

/-- The integers an array of coefficients holds, as s2n-bignum's specs index them. -/
def ints (a : Coeffs) : ℕ → ℤ := fun i => (a.val[i]!).val

/-- The polynomial of `R_q` an array of coefficients holds. -/
def toPoly (a : Coeffs) : Poly := mldsa.poly (ints a)

theorem toPoly_get (a : Coeffs) (i : ℕ) (hi : i < 256) :
    (toPoly a)[i]! = ofInt (a.val[i]!).val :=
  mldsa.poly_get _ i hi

private theorem table_words {n : Usize} (q : Std.Array I32 n) {table : List ℤ}
    (h : q.val.map (·.val) = table) : q.val.map (·.bv) = table.map (BitVec.ofInt 32) := by
  rw [← h, List.map_map]
  exact List.map_congr_left fun _ _ => BitVec.ofInt_toInt.symm

/-- `MLDSA_NTT_SUBROUTINE_CORRECT`, whose conclusion assumes the table and its
input's coefficients at most `q - 1` in magnitude.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/mldsa_ntt.ml#L4700 -/
theorem ntt_axiom (a : Coeffs) (qdata : Std.Array I32 624#usize)
    (hq : qdata.val.map (·.val) = completeQdata) (hb : ∀ i < 256, |(a.val[i]!).val| ≤ 8380416) :
    low.x86_64.mldsa_ntt.mldsa_ntt a qdata ⦃ r => ∀ i < 256,
      (r.val[i]!).val ≡ mldsa.forwardNtt (ints a) i [ZMOD 8380417] ∧ |(r.val[i]!).val| ≤ 42035261 ⦄ :=
  mldsa_ntt_generated a qdata (table_words qdata hq) hb

/-- `MLDSA_INTT_SUBROUTINE_CORRECT`, whose conclusion assumes the table and its
input's coefficients at most `q - 1` in magnitude.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/mldsa_intt.ml#L4540 -/
theorem intt_axiom (a : Coeffs) (qdata : Std.Array I32 624#usize)
    (hq : qdata.val.map (·.val) = completeQdata) (hb : ∀ i < 256, |(a.val[i]!).val| ≤ 8380416) :
    low.x86_64.mldsa_intt.mldsa_intt a qdata ⦃ r => ∀ i < 256,
      (r.val[i]!).val ≡ mldsa.inverseNtt (ints a) i [ZMOD 8380417] ∧ |(r.val[i]!).val| ≤ 8380416 ⦄ :=
  mldsa_intt_generated a qdata (table_words qdata hq) hb

/-- `MLDSA_POINTWISE_CORRECT`, whose conclusion assumes the table, rind's own
proof of the wrapper's `asm!` block, as rind's build emits it, which ends where
the block does, in `proofs/hol-light/x86_64/mldsa_pointwise.ml` at rind's
commit. s2n-bignum's excludes overlapping inputs, which two shared borrows may
be; rind's drops that hypothesis. -/
theorem pointwise_axiom (c a b : Coeffs) (consts : Std.Array I32 16#usize)
    (hq : consts.val.map (·.val) = pointwiseConsts)
    (ha : ∀ i < 256, |(a.val[i]!).val| ≤ 75423752) (hb : ∀ i < 256, |(b.val[i]!).val| ≤ 75423752) :
    low.x86_64.mldsa_pointwise.mldsa_pointwise c a b consts ⦃ r => ∀ i < 256,
      (r.val[i]!).val ≡ pointwise (ints a) (ints b) i [ZMOD 8380417] ∧
        |(r.val[i]!).val| ≤ 8380416 ⦄ :=
  mldsa_pointwise_generated c a b consts (table_words consts hq) ha hb

/-- `MLDSA_NTTUNPACK_SUBROUTINE_CORRECT`: each coefficient `i` is the input's
`nttunpack_unorder i`, from `mldsa_nttunpack_generated`, which
`admin/hol-axioms` generates from its statement, for the input's own words. -/
theorem nttunpack_axiom (a : Coeffs) :
    low.x86_64.mldsa_nttunpack.mldsa_nttunpack a ⦃ r => ∀ i < 256,
      r.val[i]! = a.val[nttunpackUnorder i]! ⦄ :=
  WP.spec_mono (mldsa_nttunpack_generated a) fun r h i hi => by
    have hu : nttunpackUnorder i < 256 := by unfold nttunpackUnorder; omega
    have hw := h (a.val.map (·.bv)) (by simp [List.map_map, Function.comp_def]) (by simp)
    have hd := rind.spec.s2n.numOfWords_eq_digit hw i
    rw [rind.spec.s2n.getElem!_map_of_lt _ _ (by simp; omega),
      rind.spec.s2n.getElem!_map_of_lt _ _ (by rw [unpackNttunpack_length]; omega),
      unpackNttunpack_getElem! _ hi, rind.spec.s2n.getElem!_map_of_lt _ _ (by simp; omega),
      Nat.mod_eq_of_lt (r.val[i]!).bv.isLt, Nat.mod_eq_of_lt (a.val[nttunpackUnorder i]!).bv.isLt] at hd
    have hb := BitVec.eq_of_toNat_eq hd
    revert hb
    generalize r.val[i]! = x
    generalize a.val[nttunpackUnorder i]! = y
    cases x; cases y; simp_all

/-- `MLDSA_REDUCE_SUBROUTINE_CORRECT`, whose conclusion assumes its input's
coefficients at most `0x7fbfffff`.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/mldsa_reduce.ml#L554 -/
theorem reduce_axiom (a : Coeffs) (hb : ∀ i < 256, (a.val[i]!).val ≤ 0x7fbfffff) :
    low.x86_64.mldsa_reduce.mldsa_reduce a ⦃ r => ∀ i < 256,
      (r.val[i]!).val ≡ (a.val[i]!).val [ZMOD 8380417] ∧
        -6283009 ≤ (r.val[i]!).val ∧ (r.val[i]!).val ≤ 6283008 ⦄ :=
  mldsa_reduce_generated a hb

/-- `MLDSA_CADDQ_SUBROUTINE_CORRECT`, whose `rem` is the remainder in `[0, q)`,
as Lean's `%` on integers is.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/mldsa_caddq.ml#L409 -/
theorem caddq_axiom (a : Coeffs) (hb : ∀ i < 256, |(a.val[i]!).val| < 8380417) :
    low.x86_64.mldsa_caddq.mldsa_caddq a ⦃ r => ∀ i < 256,
      (r.val[i]!).val = (a.val[i]!).val % 8380417 ⦄ :=
  WP.spec_mono (mldsa_caddq_generated a hb) fun _ h => h.1

/-- `MLDSA_CHKNORM_SUBROUTINE_CORRECT`, for a bound below `2 ^ 31`, which the
wrapper passes zero-extended, as the theorem's `word_zx bound` reads it: 1 if
a coefficient's magnitude reaches the bound, else 0.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/mldsa_chknorm.ml#L372 -/
theorem chknorm_axiom (a : Coeffs) (bound : U64) (hbound : bound.val < 2 ^ 31)
    (hb : ∀ i < 256, |(a.val[i]!).val| < 2 ^ 31) :
    low.x86_64.mldsa_chknorm.mldsa_chknorm a bound ⦃ r =>
      r.val = if ∃ i < 256, (bound.val : ℤ) ≤ |(a.val[i]!).val| then 1 else 0 ⦄ :=
  by
    have hz : (bound.bv.setWidth 32).toInt = (bound.val : ℤ) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, UScalar.bv_toNat,
        Nat.mod_eq_of_lt (by omega)]
      split <;> omega
    apply WP.spec_mono (mldsa_chknorm_generated a bound (by omega) (by rw [hz]; omega) hb)
    intro r hr
    rw [hz] at hr
    have he : (¬∀ i < 256, |(a.val[i]!).bv.toInt| < (bound.val : ℤ)) ↔
        ∃ i < 256, (bound.val : ℤ) ≤ |(a.val[i]!).val| := by
      simp only [not_forall, exists_prop, not_lt]
      rfl
    simpa only [he] using hr

/-- `MLDSA_POLYZ_UNPACK_17_SUBROUTINE_CORRECT`, whose 18-bit words are the
input's, least significant first, with its `ZUNPACK17_IVAL` applied: each
coefficient is `2 ^ 17` minus its word. From `mldsa_polyz_unpack_17_generated`,
which `admin/hol-axioms` generates from its statement, for the words the bytes
encode. -/
theorem polyzUnpack17_axiom (r : Coeffs) (b : Std.Array U8 576#usize) :
    low.x86_64.mldsa_polyz_unpack_17.mldsa_polyz_unpack_17 r b ⦃ r' => ∀ i < 256,
      (r'.val[i]!).val = 2 ^ 17 - ((rind.spec.leNat b.val / 2 ^ (18 * i) % 2 ^ 18 : ℕ) : ℤ) ⦄ :=
  WP.spec_mono (mldsa_polyz_unpack_17_generated r b) fun r' h i hi => by
    have hw := (h ((rind.spec.s2n.wordsOfNum 18 256 (rind.spec.leNat b.val)).map (BitVec.ofNat 18))
      (by simp [rind.spec.s2n.wordsOfNum])
      (by rw [rind.spec.s2n.map_toNat_ofNat_wordsOfNum]
          exact rind.spec.s2n.leNat_eq_numOfWords _ 18 256 (by norm_num) (by simp))).1
    have hd := rind.spec.s2n.numOfWords_eq_digit hw i
    rw [rind.spec.s2n.getElem!_map_of_lt _ _ (by simp; omega),
      rind.spec.s2n.getElem!_map_of_lt _ _ (by simp [rind.spec.s2n.wordsOfNum]; omega),
      rind.spec.s2n.getElem!_map_of_lt _ _ (by simp [rind.spec.s2n.wordsOfNum]; omega),
      rind.spec.s2n.getElem!_map_of_lt _ _ (by simp [rind.spec.s2n.wordsOfNum]; omega),
      rind.spec.s2n.wordsOfNum_getElem! _ _ _ hi] at hd
    have hb := (r'.val[i]!).bv.isLt
    have hx : rind.spec.leNat b.val / 2 ^ (18 * i) % 2 ^ 18 < 2 ^ 18 := Nat.mod_lt _ (by norm_num)
    simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hd
    show (r'.val[i]!).bv.toInt = _
    rw [BitVec.toInt_eq_toNat_cond]
    split_ifs <;> omega

/-- `MLDSA_POLYZ_UNPACK_19_SUBROUTINE_CORRECT`, likewise for 20-bit words, from
`mldsa_polyz_unpack_19_generated`. -/
theorem polyzUnpack19_axiom (r : Coeffs) (b : Std.Array U8 640#usize) :
    low.x86_64.mldsa_polyz_unpack_19.mldsa_polyz_unpack_19 r b ⦃ r' => ∀ i < 256,
      (r'.val[i]!).val = 2 ^ 19 - ((rind.spec.leNat b.val / 2 ^ (20 * i) % 2 ^ 20 : ℕ) : ℤ) ⦄ :=
  WP.spec_mono (mldsa_polyz_unpack_19_generated r b) fun r' h i hi => by
    have hw := (h ((rind.spec.s2n.wordsOfNum 20 256 (rind.spec.leNat b.val)).map (BitVec.ofNat 20))
      (by simp [rind.spec.s2n.wordsOfNum])
      (by rw [rind.spec.s2n.map_toNat_ofNat_wordsOfNum]
          exact rind.spec.s2n.leNat_eq_numOfWords _ 20 256 (by norm_num) (by simp))).1
    have hd := rind.spec.s2n.numOfWords_eq_digit hw i
    rw [rind.spec.s2n.getElem!_map_of_lt _ _ (by simp; omega),
      rind.spec.s2n.getElem!_map_of_lt _ _ (by simp [rind.spec.s2n.wordsOfNum]; omega),
      rind.spec.s2n.getElem!_map_of_lt _ _ (by simp [rind.spec.s2n.wordsOfNum]; omega),
      rind.spec.s2n.getElem!_map_of_lt _ _ (by simp [rind.spec.s2n.wordsOfNum]; omega),
      rind.spec.s2n.wordsOfNum_getElem! _ _ _ hi] at hd
    have hb := (r'.val[i]!).bv.isLt
    have hx : rind.spec.leNat b.val / 2 ^ (20 * i) % 2 ^ 20 < 2 ^ 20 := Nat.mod_lt _ (by norm_num)
    simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hd
    show (r'.val[i]!).bv.toInt = _
    rw [BitVec.toInt_eq_toNat_cond]
    split_ifs <;> omega

/-- `MLDSA_REJ_UNIFORM_SUBROUTINE_CORRECT`, whose conclusion assumes the table,
for its 840-byte input: it returns how many coefficients it kept and writes
them, leaving the rest of `r` unspecified.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/mldsa_rej_uniform_VARIABLE_TIME.ml#L4122 -/
theorem rejUniform_axiom (r : Coeffs) (buf : Std.Array U8 840#usize) (t : Std.Array U8 2048#usize)
    (ht : t.val.map (·.val) = rejUniformTable) :
    low.x86_64.mldsa_rej_uniform_vartime.mldsa_rej_uniform_vartime r buf t ⦃ res =>
      res.1.val = (rejOut buf.val).length ∧
        ∀ i < (rejOut buf.val).length, (res.2.val[i]!).val = (((rejOut buf.val)[i]! : ℕ) : ℤ) ⦄ :=
  mldsa_rej_uniform_vartime_generated r buf t ht

/-- `MLDSA_REJ_UNIFORM_ETA2_SUBROUTINE_CORRECT`, whose conclusion assumes the
table, for its 136-byte input: it returns how many coefficients it kept and
writes them, each `x` as `word_sx` reads its 4-bit `2 - x mod 5`.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/mldsa_rej_uniform_eta2_VARIABLE_TIME.ml#L8344 -/
theorem rejEta2_axiom (r : Coeffs) (buf : Std.Array U8 136#usize) (t : Std.Array U8 2048#usize)
    (ht : t.val.map (·.val) = rejUniformTable) :
    low.x86_64.mldsa_rej_uniform_eta2_vartime.mldsa_rej_uniform_eta2_vartime r buf t ⦃ res =>
      res.1.val = (rejEta2Out buf.val).length ∧
        ∀ i < (rejEta2Out buf.val).length, (res.2.val[i]!).val = (rejEta2Out buf.val)[i]! ⦄ :=
  mldsa_rej_uniform_eta2_vartime_generated r buf t ht

/-- `MLDSA_REJ_UNIFORM_ETA4_SUBROUTINE_CORRECT`, likewise for its 272-byte
input, each `x` as `4 - x`.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/mldsa_rej_uniform_eta4_VARIABLE_TIME.ml#L7328 -/
theorem rejEta4_axiom (r : Coeffs) (buf : Std.Array U8 272#usize) (t : Std.Array U8 2048#usize)
    (ht : t.val.map (·.val) = rejUniformTable) :
    low.x86_64.mldsa_rej_uniform_eta4_vartime.mldsa_rej_uniform_eta4_vartime r buf t ⦃ res =>
      res.1.val = (rejEta4Out buf.val).length ∧
        ∀ i < (rejEta4Out buf.val).length, (res.2.val[i]!).val = (rejEta4Out buf.val)[i]! ⦄ :=
  mldsa_rej_uniform_eta4_vartime_generated r buf t ht

/-! ### rind's tables are s2n-bignum's -/

theorem q_data_eq :
    (low.x86_64.mldsa.qdata.QDATA : Std.Array I32 624#usize).val.map (·.val) = completeQdata := by
  decide +kernel

theorem pointwise_qdata_eq :
    (low.x86_64.mldsa.POINTWISE_QDATA : Std.Array I32 16#usize).val.map (·.val) = pointwiseConsts := by
  decide +kernel

/-- `rej_uniform_table`'s inner loop for mask `m`, on the table's numbers: bit
`i`'s index goes to the row's next free entry. -/
private def rowStep (m : ℕ) (st : List ℕ × ℕ) (i : ℕ) : List ℕ × ℕ :=
  if m.testBit i then (st.1.set (8 * m + st.2) i, st.2 + 1) else st

/-- Mask `m`'s row, written over `t`. -/
private def rowFill (m : ℕ) (t : List ℕ) : List ℕ := ((List.range 8).foldl (rowStep m) (t, 0)).1

/-- The table `rej_uniform_table` builds, on its numbers. -/
private def tableFill : List ℕ :=
  (List.range 256).foldl (fun t m => rowFill m t) (List.replicate 2048 0)

private theorem tableFill_eq : tableFill = rejUniformTable := by decide +kernel

/-- A row's first `k` bits fill at most `k` entries and keep the table's length. -/
private theorem rowStep_le (m : ℕ) (L : List ℕ) : ∀ k, ((List.range k).foldl (rowStep m) (L, 0)).2 ≤ k ∧
    ((List.range k).foldl (rowStep m) (L, 0)).1.length = L.length
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨h1, h2⟩ := rowStep_le m L k
    generalize List.foldl (rowStep m) (L, 0) (List.range k) = st at h1 h2 ⊢
    obtain ⟨L', n⟩ := st
    simp only at h1 h2
    by_cases hb : m.testBit k
    · simp only [rowStep, hb, ite_true, List.length_set]
      exact ⟨by omega, h2⟩
    · simp only [rowStep, hb, Bool.false_eq_true, ite_false]
      exact ⟨by omega, h2⟩

/-- The inner loop, from bit `i`, finishes mask `m`'s row. -/
private theorem inner_spec (m : Usize) (hm : m.val < 256) (L : List ℕ)
    (t : Std.Array U8 2048#usize) (n : Usize) (i : I32) (hi0 : 0 ≤ i.val) (hi8 : i.val ≤ 8)
    (ht : t.val.map (·.val) = ((List.range i.val.toNat).foldl (rowStep m.val) (L, 0)).1)
    (hn : n.val = ((List.range i.val.toNat).foldl (rowStep m.val) (L, 0)).2) :
    low.x86_64.mldsa.rej_uniform_table_loop0_loop0 t m n i ⦃ r => r.val.map (·.val) = rowFill m.val L ⦄ := by
  unfold low.x86_64.mldsa.rej_uniform_table_loop0_loop0
  apply loop.spec_decr_nat (fun x : Std.Array U8 2048#usize × Usize × I32 => 8 - x.2.2.val.toNat)
    (fun x => 0 ≤ x.2.2.val ∧ x.2.2.val ≤ 8 ∧
      x.1.val.map (·.val) = ((List.range x.2.2.val.toNat).foldl (rowStep m.val) (L, 0)).1 ∧
      x.2.1.val = ((List.range x.2.2.val.toNat).foldl (rowStep m.val) (L, 0)).2)
  · rintro ⟨t, n, i⟩ ⟨hi0, hi8, ht, hn⟩
    simp only at hi0 hi8 ht hn
    unfold low.x86_64.mldsa.rej_uniform_table_loop0_loop0.body
    simp only
    split_ifs with hlt
    · have hlt' : i.val < 8 := by scalar_tac
      obtain ⟨hle, hlen⟩ := rowStep_le m.val L i.val.toNat
      step with UScalar.ShiftRight_IScalar_spec m i hi0 (by
        rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h] <;> omega) as ⟨i1, hi1, _⟩
      simp only [lift, bind_ok]
      have hfold : List.foldl (rowStep m.val) (L, 0) (List.range (i.val + 1).toNat) =
          rowStep m.val (List.foldl (rowStep m.val) (L, 0) (List.range i.val.toNat)) i.val.toNat := by
        rw [show (i.val + 1).toNat = i.val.toNat + 1 by omega, List.range_succ, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
      generalize hst : List.foldl (rowStep m.val) (L, 0) (List.range i.val.toNat) = st at ht hn hle hlen hfold
      obtain ⟨L', n'⟩ := st
      simp only at ht hn hle hlen
      have hbit : (i1 &&& 1#usize).val = if m.val.testBit i.val.toNat then 1 else 0 := by
        rw [UScalar.val_and, hi1, Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow,
          show (1#usize).val = 1 from rfl, Nat.and_one_is_mod]
        have := Nat.mod_two_eq_zero_or_one (m.val >>> i.val.toNat)
        split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> omega
      by_cases hb : m.val.testBit i.val.toNat
      · rw [ite_eq_left (UScalar.eq_of_val_eq (by rw [hbit, ite_eq_left hb]; rfl))]
        have hn8 : n.val < 8 := by omega
        step as ⟨i3, hi3⟩
        step as ⟨i4, hi4⟩
        step with Array.update_spec t i4 _ (by simp; omega) as ⟨a, ha⟩
        step as ⟨n2, hn2⟩
        step as ⟨i5, hi5⟩
        have hcast : (IScalar.hcast UScalarTy.U8 i).val = i.val.toNat := by
          rw [IScalar.hcast_val_eq]
          simp only [UScalarTy.numBits]
          omega
        refine ⟨by omega, by omega, ?_, ?_, by omega⟩
        · rw [hi5, hfold, ha, Std.Array.set_val_eq, List.map_set, ht, hcast, hi4, hi3, hn]
          simp [rowStep, hb, Nat.mul_comm]
        · rw [hi5, hfold, hn2, hn]
          simp [rowStep, hb]
      · rw [ite_eq_right (fun h => by
          have := congrArg UScalar.val h; rw [hbit, ite_eq_right hb] at this; simp at this)]
        step as ⟨i3, hi3⟩
        refine ⟨by omega, by omega, ?_, ?_, by omega⟩
        · rw [hi3, hfold, ht]; simp [rowStep, hb]
        · rw [hi3, hfold, hn]; simp [rowStep, hb]
    · simp only [WP.spec_ok]
      have : i.val = 8 := by scalar_tac
      rw [this] at ht
      exact ht
  · exact ⟨hi0, hi8, ht, hn⟩

/-- The outer loop, from mask `m`, finishes the table. -/
private theorem outer_spec (t : Std.Array U8 2048#usize) (m : Usize) (hm : m.val ≤ 256)
    (ht : t.val.map (·.val) = (List.range m.val).foldl (fun t m => rowFill m t) (List.replicate 2048 0)) :
    low.x86_64.mldsa.rej_uniform_table_loop0 t m ⦃ r => r.val.map (·.val) = tableFill ⦄ := by
  unfold low.x86_64.mldsa.rej_uniform_table_loop0
  apply loop.spec_decr_nat (fun x : Std.Array U8 2048#usize × Usize => 256 - x.2.val)
    (fun x => x.2.val ≤ 256 ∧
      x.1.val.map (·.val) = (List.range x.2.val).foldl (fun t m => rowFill m t) (List.replicate 2048 0))
  · rintro ⟨t, m⟩ ⟨hm, ht⟩
    simp only at hm ht
    unfold low.x86_64.mldsa.rej_uniform_table_loop0.body
    simp only
    split_ifs with hlt
    · have hlt' : m.val < 256 := by scalar_tac
      step with inner_spec m hlt' (t.val.map (·.val)) t 0#usize 0#i32 (by simp) (by simp) (by simp)
        (by simp) as ⟨t1, ht1⟩
      step as ⟨m1, hm1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hm1, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ht1, ht]
    · have : m.val = 256 := by scalar_tac
      rw [this] at ht
      simp only [WP.spec_ok]
      exact ht
  · exact ⟨hm, ht⟩

/-- The `const fn` that builds `MLDSA_REJ_UNIFORM_TABLE` builds s2n-bignum's
`mldsa_rej_uniform_table`. -/
theorem rej_uniform_table_spec :
    low.x86_64.mldsa.MLDSA_REJ_UNIFORM_TABLE ⦃ t => t.val.map (·.val) = rejUniformTable ⦄ := by
  unfold low.x86_64.mldsa.MLDSA_REJ_UNIFORM_TABLE low.x86_64.mldsa.rej_uniform_table
  apply WP.spec_mono (outer_spec _ 0#usize (by simp) (by rw [Std.Array.repeat_val, List.map_replicate]; rfl))
  intro r hr
  rw [hr, tableFill_eq]

/-! ### The routines in FIPS 204's terms -/

theorem ofInt_of_modEq {x y : ℤ} (h : x ≡ y [ZMOD 8380417]) : ofInt x = ofInt y :=
  (ofInt_eq_iff x y).2 h

/-! ### Coefficient order

FIPS 204's NTT-domain coefficient `i` sits at position `layout i` of the
routines' arrays: at `nttunpack_unorder i` on x86_64, an involution. The
proofs `admin/prove` copies between targets read an NTT-domain array through
`nttPoly`, `layout_lt`, and `layout_layout` alone, so they hold for aarch64's
order too. -/

/-- Where the routines keep NTT-domain coefficient `i`: at `nttunpack_unorder i` on x86_64. -/
@[irreducible] def layout (i : ℕ) : ℕ := nttunpackUnorder i

theorem layout_lt (i : ℕ) (hi : i < 256) : layout i < 256 := by
  unfold layout
  exact nttunpackUnorder_lt i hi

theorem layout_layout (i : ℕ) (hi : i < 256) : layout (layout i) = i := by
  unfold layout
  exact nttunpackUnorder_invol i hi

/-- The NTT-domain polynomial an array of coefficients holds, in FIPS 204's order. -/
def nttPoly (a : Coeffs) : Poly := mldsa.poly fun i => ints a (layout i)

theorem nttPoly_get (a : Coeffs) (i : ℕ) (hi : i < 256) :
    (nttPoly a)[i]! = ofInt (a.val[layout i]!).val :=
  mldsa.poly_get _ i hi

/-- The forward NTT is FIPS 204's `NTT`, for coefficients at most `q - 1` in
magnitude, and leaves them at most `75423752`. -/
theorem mldsa_ntt_spec (havx : HasAvx2) (a : Coeffs) (hb : ∀ i < 256, |(a.val[i]!).val| ≤ 8380416) :
    low.x86_64.mldsa.mldsa_ntt a ⦃ r => nttPoly r = ntt (toPoly a) ∧
      ∀ i < 256, |(r.val[i]!).val| ≤ 75423752 ⦄ := by
  unfold low.x86_64.mldsa.mldsa_ntt
  rw [run_avx2 havx _ _ fun _ => rfl]
  apply WP.spec_mono (ntt_axiom a _ q_data_eq hb)
  intro r hr
  refine ⟨?_, fun i hi => le_trans (hr i hi).2 (by norm_num)⟩
  ext i hi
  have hl := layout_lt i hi
  have hinv : nttunpackUnorder (layout i) = i := by
    have := layout_layout i hi
    unfold layout at this ⊢
    exact this
  rw [← getElem!_pos (nttPoly r) i hi, ← getElem!_pos (ntt (toPoly a)) i hi, nttPoly_get r i hi,
    ofInt_of_modEq (hr _ hl).1, mldsa.forwardNtt_eq _ _ hl, hinv, armForwardNtt_eq _ i hi]
  rfl

/-- The inverse NTT is FIPS 204's `NTT⁻¹` times `2 ^ 32`, for coefficients at
most `q - 1` in magnitude, and leaves them at most that. -/
theorem mldsa_intt_spec (havx : HasAvx2) (a : Coeffs) (hb : ∀ i < 256, |(a.val[i]!).val| ≤ 8380416) :
    low.x86_64.mldsa.mldsa_intt a ⦃ r =>
      (∀ i < 256, (toPoly r)[i]! = (2 : Zq) ^ 32 * (nttInv (nttPoly a))[i]!) ∧
      ∀ i < 256, |(r.val[i]!).val| ≤ 8380416 ⦄ := by
  unfold low.x86_64.mldsa.mldsa_intt
  rw [run_avx2 havx _ _ fun _ => rfl]
  apply WP.spec_mono (intt_axiom a _ q_data_eq hb)
  intro r hr
  refine ⟨fun i hi => ?_, fun i hi => (hr i hi).2⟩
  rw [toPoly_get r i hi, ofInt_of_modEq (hr i hi).1, mldsa.inverseNtt_eq, armInverseNtt_eq _ i hi]
  unfold nttPoly layout
  rfl

/-- The pointwise product is the coefficients' product times `2 ^ -32`, for
coefficients at most `75423752` in magnitude, and leaves them at most `q - 1`. -/
theorem mldsa_pointwise_spec (havx : HasAvx2) (c a b : Coeffs)
    (ha : ∀ i < 256, |(a.val[i]!).val| ≤ 75423752) (hb : ∀ i < 256, |(b.val[i]!).val| ≤ 75423752) :
    low.x86_64.mldsa.mldsa_pointwise c a b ⦃ r => (∀ i < 256,
      (nttPoly r)[i]! * (2 : Zq) ^ 32 = (nttPoly a)[i]! * (nttPoly b)[i]!) ∧
      ∀ i < 256, |(r.val[i]!).val| ≤ 8380416 ⦄ := by
  unfold low.x86_64.mldsa.mldsa_pointwise
  rw [run_avx2 havx _ _ fun _ => rfl]
  apply WP.spec_mono (pointwise_axiom c a b _ pointwise_qdata_eq ha hb)
  intro r hr
  refine ⟨fun i hi => ?_, fun i hi => (hr i hi).2⟩
  have hl := layout_lt i hi
  rw [nttPoly_get r i hi, ofInt_of_modEq (hr _ hl).1, pointwise_eq, mul_assoc, montInv_two_pow_32,
    mul_one, nttPoly_get a i hi, nttPoly_get b i hi]
  rfl

/-- `nttunpack` puts natural-order coefficients in the NTT's order. -/
theorem mldsa_nttunpack_spec (havx : HasAvx2) (a : Coeffs) :
    low.x86_64.mldsa.mldsa_nttunpack a ⦃ r => ∀ j < 256, r.val[layout j]! = a.val[j]! ⦄ := by
  unfold low.x86_64.mldsa.mldsa_nttunpack
  rw [run_avx2 havx _ _ fun _ => rfl]
  apply WP.spec_mono (nttunpack_axiom a)
  intro r hr j hj
  have hinv : nttunpackUnorder (layout j) = j := by
    have := layout_layout j hj
    unfold layout at this ⊢
    exact this
  rw [hr _ (layout_lt j hj), hinv]

/-- `caddq`'s wrapper: each coefficient's representative in `[0, q)`. -/
theorem mldsa_caddq_spec (havx : HasAvx2) (a : Coeffs) (hb : ∀ i < 256, |(a.val[i]!).val| < 8380417) :
    low.x86_64.mldsa.mldsa_caddq a ⦃ r => ∀ i < 256, (r.val[i]!).val = (a.val[i]!).val % 8380417 ⦄ := by
  unfold low.x86_64.mldsa.mldsa_caddq
  rw [run_avx2 havx _ _ fun _ => rfl]
  exact caddq_axiom a hb

/-- `mldsa_chknorm`: 1 if a coefficient's magnitude reaches the bound, else 0. -/
theorem chknorm_spec (havx : HasAvx2) (a : Coeffs) (bound : U64) (hbound : bound.val < 2 ^ 31)
    (hb : ∀ i < 256, |(a.val[i]!).val| < 2 ^ 31) :
    low.x86_64.mldsa.mldsa_chknorm a bound ⦃ r =>
      r.val = if ∃ i < 256, (bound.val : ℤ) ≤ |(a.val[i]!).val| then 1 else 0 ⦄ := by
  unfold low.x86_64.mldsa.mldsa_chknorm
  rw [run_avx2 havx _ _ fun _ => rfl]
  exact chknorm_axiom a bound hbound hb

/-- The 17-bit `z` unpacking: each coefficient is `2 ^ 17` less its 18-bit
field, least significant first. -/
theorem mldsa_polyz_unpack_17_spec (havx : HasAvx2) (r : Coeffs) (b : Std.Array U8 576#usize) :
    low.x86_64.mldsa.mldsa_polyz_unpack_17 r b ⦃ r' => ∀ i < 256,
      (r'.val[i]!).val = 2 ^ 17 - ((rind.spec.leNat b.val / 2 ^ (18 * i) % 2 ^ 18 : ℕ) : ℤ) ⦄ := by
  unfold low.x86_64.mldsa.mldsa_polyz_unpack_17
  rw [run_avx2 havx _ _ fun _ => rfl]
  exact polyzUnpack17_axiom r b

/-- The 19-bit `z` unpacking, likewise for 20-bit fields. -/
theorem mldsa_polyz_unpack_19_spec (havx : HasAvx2) (r : Coeffs) (b : Std.Array U8 640#usize) :
    low.x86_64.mldsa.mldsa_polyz_unpack_19 r b ⦃ r' => ∀ i < 256,
      (r'.val[i]!).val = 2 ^ 19 - ((rind.spec.leNat b.val / 2 ^ (20 * i) % 2 ^ 20 : ℕ) : ℤ) ⦄ := by
  unfold low.x86_64.mldsa.mldsa_polyz_unpack_19
  rw [run_avx2 havx _ _ fun _ => rfl]
  exact polyzUnpack19_axiom r b

/-- `mldsa_reduce` keeps each coefficient modulo `q` and brings it within
`6283009` in magnitude, for coefficients at most `2 ^ 24` in magnitude. -/
theorem mldsa_reduce_spec (havx : HasAvx2) (a : Coeffs) (ha : ∀ i < 256, |(a.val[i]!).val| ≤ 2 ^ 24) :
    low.x86_64.mldsa.mldsa_reduce a ⦃ r => ∀ i < 256,
      (r.val[i]!).val ≡ (a.val[i]!).val [ZMOD 8380417] ∧ |(r.val[i]!).val| ≤ 6283009 ⦄ := by
  unfold low.x86_64.mldsa.mldsa_reduce
  rw [run_avx2 havx _ _ fun _ => rfl]
  apply WP.spec_mono (reduce_axiom a fun i hi => le_trans (abs_le.mp (ha i hi)).2 (by norm_num))
  intro r hr i hi
  obtain ⟨h1, h2, h3⟩ := hr i hi
  exact ⟨h1, abs_le.mpr ⟨h2, by omega⟩⟩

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
theorem rej_uniform_dispatch (havx : HasAvx2) (r : Coeffs) (offset : Usize) (buf : Slice U8)
    (Q : Usize × Coeffs → Prop)
    (hfast : offset.val = 0 → buf.length % 24 = 0 → ∀ (c : Usize) (r1 : Coeffs),
      c.val = (rejOut buf.val).length →
      (∀ i < (rejOut buf.val).length, (r1.val[i]!).val = (((rejOut buf.val)[i]! : ℕ) : ℤ)) → Q (c, r1))
    (hslow : low.generic.mldsa_poly.mldsa_rej_uniform_vartime r offset buf ⦃ Q ⦄) :
    low.x86_64.mldsa.mldsa_rej_uniform_vartime r offset buf ⦃ Q ⦄ := by
  unfold low.x86_64.mldsa.mldsa_rej_uniform_vartime
  obtain ⟨t, ht⟩ := havx
  rw [ht, bind_ok]
  by_cases hl : buf.length = 840
  · rw [try_from_ok 840#usize buf hl, bind_ok]
    dsimp only
    split
    next h0 =>
      step with rej_uniform_table_spec as ⟨tb, htb⟩
      step with rejUniform_axiom r (Std.Array.from buf.val hl) tb htb as ⟨c, r1, hc, hr1⟩
      simp only [Std.Array.from_val] at hc hr1
      step as ⟨c', hc'⟩
      have hcv : c'.val = c.val := by
        rw [hc', UScalar.cast_val_eq, Nat.mod_eq_of_lt]
        have : c.val ≤ 256 := by rw [hc]; unfold rejOut; simp
        scalar_tac
      exact hfast h0 (by rw [hl]) c' r1 (by rw [hcv, hc]) hr1
    next => exact hslow
  · rw [try_from_err 840#usize buf hl, bind_ok]
    dsimp only
    split <;> exact hslow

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

/-- `mldsa_rej_uniform_eta2_vartime` meets `Q` if the portable port does and
s2n-bignum's result, from a fresh polynomial and 136 bytes, does. -/
theorem rej_eta2_dispatch (havx : HasAvx2) (r : Coeffs) (offset : Usize) (buf : Slice U8)
    (Q : Usize × Coeffs → Prop)
    (hfast : offset.val = 0 → buf.length = 136 → ∀ (c : Usize) (r1 : Coeffs),
      c.val = (rejEta2Out buf.val).length →
      (∀ k < (rejEta2Out buf.val).length, (r1.val[k]!).val = (rejEta2Out buf.val)[k]!) → Q (c, r1))
    (hslow : low.generic.mldsa_poly.mldsa_rej_uniform_eta2_vartime r offset buf ⦃ Q ⦄) :
    low.x86_64.mldsa.mldsa_rej_uniform_eta2_vartime r offset buf ⦃ Q ⦄ := by
  unfold low.x86_64.mldsa.mldsa_rej_uniform_eta2_vartime
  obtain ⟨t, ht⟩ := havx
  rw [ht, bind_ok]
  by_cases hl : buf.length = 136
  · rw [try_from_ok 136#usize buf hl, bind_ok]
    dsimp only
    split
    next h0 =>
      step with rej_uniform_table_spec as ⟨tb, htb⟩
      apply WP.spec_bind (rejEta2_axiom r (Std.Array.from buf.val hl) tb htb)
      rintro ⟨i, r2⟩ ⟨hi, hr⟩
      simp only [Std.Array.from_val] at hi hr
      exact asm_eta rejEta2Out (fun b => by simp [rejEta2Out]) buf.val i r2 hi hr Q
        (hfast h0 hl)
    next => exact hslow
  · rw [try_from_err 136#usize buf hl, bind_ok]
    dsimp only
    split <;> exact hslow

/-- `mldsa_rej_uniform_eta4_vartime`, likewise from 272 bytes. -/
theorem rej_eta4_dispatch (havx : HasAvx2) (r : Coeffs) (offset : Usize) (buf : Slice U8)
    (Q : Usize × Coeffs → Prop)
    (hfast : offset.val = 0 → buf.length = 272 → ∀ (c : Usize) (r1 : Coeffs),
      c.val = (rejEta4Out buf.val).length →
      (∀ k < (rejEta4Out buf.val).length, (r1.val[k]!).val = (rejEta4Out buf.val)[k]!) → Q (c, r1))
    (hslow : low.generic.mldsa_poly.mldsa_rej_uniform_eta4_vartime r offset buf ⦃ Q ⦄) :
    low.x86_64.mldsa.mldsa_rej_uniform_eta4_vartime r offset buf ⦃ Q ⦄ := by
  unfold low.x86_64.mldsa.mldsa_rej_uniform_eta4_vartime
  obtain ⟨t, ht⟩ := havx
  rw [ht, bind_ok]
  by_cases hl : buf.length = 272
  · rw [try_from_ok 272#usize buf hl, bind_ok]
    dsimp only
    split
    next h0 =>
      step with rej_uniform_table_spec as ⟨tb, htb⟩
      apply WP.spec_bind (rejEta4_axiom r (Std.Array.from buf.val hl) tb htb)
      rintro ⟨i, r2⟩ ⟨hi, hr⟩
      simp only [Std.Array.from_val] at hi hr
      exact asm_eta rejEta4Out (fun b => by simp [rejEta4Out]) buf.val i r2 hi hr Q
        (hfast h0 hl)
    next => exact hslow
  · rw [try_from_err 272#usize buf hl, bind_ok]
    dsimp only
    split <;> exact hslow

end rind.x86_64.MlDsaRoutines
