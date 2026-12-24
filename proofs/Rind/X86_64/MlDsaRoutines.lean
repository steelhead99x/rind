module
public import Rind.X86_64.MlDsa.Funs
public import Rind.X86_64.KeccakDispatch
import Rind.X86_64.Generated.S2nMlDsa
public import Rind.X86_64.MlDsaPointBridge
public import Rind.X86_64.Rejection
public import Rind.X86_64.MlDsaNatural
public import Rind.Loop
public import Rind.X86_64.MlDsaTables
public import Rind.MlDsaRounding
public import Rind.MlKemPacking
public import Rind.S2nMlDsa
public import Rind.Spec
@[expose] public section

/-!
# ML-DSA dispatch on x86_64

The generated contracts describe the opaque Rust calls the translated wrappers
in `low::x86_64::mldsa` make once `HaveAvx2::check` finds AVX2 (`HasAvx2`).
The pointwise product and multiply-accumulates come from rind's Lean proofs
of the emitted blocks through `sysv_x86_64_call.mldsa`, including overlapping inputs. The other contracts
come from s2n-bignum's HOL Light theorems at aa59eba4.
A `&mut` result cannot overlap an input, the routine's code, or its table, the
routine's stack lies below the caller's frame, and total correctness
gives the `ok`. The routines' aligned loads and stores need each
array 32-byte aligned, which the wrappers' types promise: each polynomial is an
`MldsaPoly`, which `#[repr(C, align(32))]` aligns, and each table a `Coeffs`,
which `#[repr(C, align(32))]` aligns. A theorem whose postcondition assumes the
tables or the input bounds it names is restated with them as hypotheses.
`admin/prove bytes` checks and regenerates the HOL contracts and
`admin/prove lean` checks the pointwise bytes, tables and bindings.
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

The probe need only return. Without AVX2, the wrappers run the translated
portable routines in natural order. The same rejection loops also finish
short AVX2 batches.
-/

open Aeneas Aeneas.Std Result rind.spec.mldsa rind.x86_64.mldsa

namespace rind.x86_64.MlDsaRoutines

open Classical

/-- The CPU has AVX2, so each wrapper in `low::x86_64::mldsa` runs
s2n-bignum's routine. -/
def HasAvx2 : Prop := ∃ t, low.x86_64.cpu.HaveAvx2.check = ok (some t)

/-- The CPU probe returns, whether or not the processor supports AVX2. -/
def Simd : Prop := ∃ o, low.x86_64.cpu.HaveAvx2.check = ok o

/-- SHA-3 already requires the same CPU probe to return. -/
theorem _root_.rind.x86_64.RunsSha3.mldsa (h : RunsSha3) : Simd := h.2.2.1

theorem simd_cases (hv : Simd) : low.x86_64.cpu.HaveAvx2.check = ok none ∨ HasAvx2 := by
  obtain ⟨o, ho⟩ := hv
  cases o with
  | none => exact Or.inl ho
  | some t => exact Or.inr ⟨t, ho⟩

theorem not_avx2 (h : low.x86_64.cpu.HaveAvx2.check = ok none) : ¬ HasAvx2 := by
  intro ⟨t, ht⟩
  rw [h] at ht
  cases Result.ok_injective ht

/-- With AVX2, the dispatch takes the AVX2 arm. -/
theorem run_avx2 {α : Type} (hv : HasAvx2) (f : Option low.x86_64.cpu.HaveAvx2 → Result α)
    (g : Result α) (hg : ∀ t, f (some t) = g) :
    (do let o ← low.x86_64.cpu.HaveAvx2.check; f o) = g := by
  obtain ⟨t, ht⟩ := hv
  rw [ht, bind_ok, hg]

/-! ## Rounding -/

/-- `MLDSA_DECOMPOSE_32_SUBROUTINE_CORRECT`.
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/x86/proofs/mldsa_decompose_32.ml#L1298 -/
theorem decompose32_axiom (a1 a : Coeffs) (ha : Canonical a) :
  low.x86_64.mldsa_decompose_32.mldsa_decompose_32 a1 a
    ⦃ out => ∀ i, parts out i = holDecompose 523776 (unsigned a i) ⦄ :=
  WP.spec_mono (mldsa_decompose_32_generated a1 a (fun i hi => ha ⟨i, hi⟩)) fun _ h i =>
    Prod.ext (h.1 i.val i.isLt) (h.2.1 i.val i.isLt)

/-- `MLDSA_DECOMPOSE_88_SUBROUTINE_CORRECT`.
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/x86/proofs/mldsa_decompose_88.ml#L1295 -/
theorem decompose88_axiom (a1 a : Coeffs) (ha : Canonical a) :
  low.x86_64.mldsa_decompose_88.mldsa_decompose_88 a1 a
    ⦃ out => ∀ i, parts out i = holDecompose 190464 (unsigned a i) ⦄ :=
  WP.spec_mono (mldsa_decompose_88_generated a1 a (fun i hi => ha ⟨i, hi⟩)) fun _ h i =>
    Prod.ext (h.1 i.val i.isLt) (h.2.1 i.val i.isLt)

/-- `MLDSA_POLY_USE_HINT_32_SUBROUTINE_CORRECT`.
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/x86/proofs/mldsa_poly_use_hint_32.ml#L1254 -/
theorem useHint32_axiom (a h : Coeffs) (ha : Canonical a) (hh : ∀ i, unsigned h i ≤ 1) :
  low.x86_64.mldsa_poly_use_hint_32.mldsa_poly_use_hint_32 a h
    ⦃ out => ∀ i, (out.val[i.val]!).bv =
      BitVec.ofNat 32 (holUseHint32 (unsigned h i) (unsigned a i)) ⦄ :=
  WP.spec_mono (mldsa_poly_use_hint_32_generated a h (fun i hi => ha ⟨i, hi⟩)
    (fun i hi => hh ⟨i, hi⟩)) fun _ hout i => hout.1 i.val i.isLt

/-- `MLDSA_POLY_USE_HINT_88_SUBROUTINE_CORRECT`.
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/x86/proofs/mldsa_poly_use_hint_88.ml#L1536 -/
theorem useHint88_axiom (a h : Coeffs) (ha : Canonical a) (hh : ∀ i, unsigned h i ≤ 1) :
  low.x86_64.mldsa_poly_use_hint_88.mldsa_poly_use_hint_88 a h
    ⦃ out => ∀ i, (out.val[i.val]!).bv =
      BitVec.ofNat 32 (holUseHint88 (unsigned h i) (unsigned a i)) ⦄ :=
  WP.spec_mono (mldsa_poly_use_hint_88_generated a h (fun i hi => ha ⟨i, hi⟩)
    (fun i hi => hh ⟨i, hi⟩)) fun _ hout i => hout.1 i.val i.isLt

/-- Both mutable outputs of the ML-DSA-65/87 wrapper are Algorithm 36's parts. -/
theorem decompose32_spec (hcpu : Simd) (dst a : Coeffs) (ha : Canonical a) :
    low.x86_64.mldsa.mldsa_decompose_32 dst a ⦃ out => ∀ i,
      (((parts out i).1 : Int), (parts out i).2) = decompose 261888 (coeff a ha i) ⦄ := by
  unfold low.x86_64.mldsa.mldsa_decompose_32
  rcases simd_cases hcpu with hn | havx
  · simp only [hn, bind_ok]
    exact natural_decompose32_spec dst a ha
  rw [run_avx2 havx _ _ fun _ => rfl]
  apply WP.spec_mono (decompose32_axiom dst a ha)
  intro out hout i
  rw [hout i]
  exact decompose_eq (coeff a ha i) 261888

/-- Both mutable outputs of the ML-DSA-44 wrapper are Algorithm 36's parts. -/
theorem decompose88_spec (hcpu : Simd) (dst a : Coeffs) (ha : Canonical a) :
    low.x86_64.mldsa.mldsa_decompose_88 dst a ⦃ out => ∀ i,
      (((parts out i).1 : Int), (parts out i).2) = decompose 95232 (coeff a ha i) ⦄ := by
  unfold low.x86_64.mldsa.mldsa_decompose_88
  rcases simd_cases hcpu with hn | havx
  · simp only [hn, bind_ok]
    exact natural_decompose88_spec dst a ha
  rw [run_avx2 havx _ _ fun _ => rfl]
  apply WP.spec_mono (decompose88_axiom dst a ha)
  intro out hout i
  rw [hout i]
  exact decompose_eq (coeff a ha i) 95232

/-- The in-place ML-DSA-65/87 wrapper applies Algorithm 40 to each coefficient. -/
theorem useHint32_spec (hcpu : Simd) (a h : Coeffs) (ha : Canonical a) (b : Fin 256 → Bool)
    (hh : ∀ i, unsigned h i = (b i).toNat) :
    low.x86_64.mldsa.mldsa_poly_use_hint_32 a h ⦃ out => ∀ i : Fin 256,
      (out.val[i.val]!).bv = BitVec.ofInt 32 (useHint 261888 (b i) (coeff a ha i)) ⦄ := by
  unfold low.x86_64.mldsa.mldsa_poly_use_hint_32
  rcases simd_cases hcpu with hn | havx
  · simp only [hn, bind_ok]
    exact natural_useHint32_spec a h ha b hh
  rw [run_avx2 havx _ _ fun _ => rfl]
  apply WP.spec_mono (useHint32_axiom a h ha (fun i => by rw [hh]; cases b i <;> decide))
  intro out hout i
  rw [hout i, hh i, ← useHint32_eq]
  rfl

/-- The in-place ML-DSA-44 wrapper applies Algorithm 40 to each coefficient. -/
theorem useHint88_spec (hcpu : Simd) (a h : Coeffs) (ha : Canonical a) (b : Fin 256 → Bool)
    (hh : ∀ i, unsigned h i = (b i).toNat) :
    low.x86_64.mldsa.mldsa_poly_use_hint_88 a h ⦃ out => ∀ i : Fin 256,
      (out.val[i.val]!).bv = BitVec.ofInt 32 (useHint 95232 (b i) (coeff a ha i)) ⦄ := by
  unfold low.x86_64.mldsa.mldsa_poly_use_hint_88
  rcases simd_cases hcpu with hn | havx
  · simp only [hn, bind_ok]
    exact natural_useHint88_spec a h ha b hh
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
overlap each other. The generator reads the Lean proofs on the emitted
blocks, which permit that aliasing and read the first 16 words of `QDATA`. -/

open low.generic.mldsa_poly
open mldsaCall (Rows word)
open rind.spec.s2n.mldsa (accSum montInv)
open MlDsaTables

theorem q_data_eq :
    (low.x86_64.mldsa.qdata.QDATA : Std.Array I32 624#usize).val.map (·.val) = completeQdata := by
  decide +kernel

private theorem acc_table :
    ((low.x86_64.mldsa.qdata.QDATA : Std.Array I32 624#usize).val.take 16).map (·.bv) = point.qwords 4 := by
  rw [point.registered_tables.2.2.2, show pointwiseAccConsts = completeQdata.take 16 by decide +kernel,
    ← q_data_eq, ← List.map_take, List.map_map]
  exact List.map_congr_left fun _ _ => BitVec.ofInt_toInt.symm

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
    point.Bounded L.val bound (word p) := by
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
theorem acc_modEq (out S : ℤ) (h : out ≡ S * montInv [ZMOD 8380417]) :
    out * 2 ^ 32 ≡ S [ZMOD 8380417] := by
  have h2 : montInv * 2 ^ 32 ≡ 1 [ZMOD 8380417] := rind.spec.s2n.mldsa.montInv_mul.1
  calc out * 2 ^ 32 ≡ S * montInv * 2 ^ 32 [ZMOD 8380417] := h.mul_right _
    _ = S * (montInv * 2 ^ 32) := by ring
    _ ≡ S * 1 [ZMOD 8380417] := h2.mul_left _
    _ = S := by ring

/-- The rows' words at coefficient `i` are the slices' coefficients. -/
theorem sum_words {L : Usize} (ra rb : Rows L) (a b : Slice MldsaPoly) (hra : ra.val = a.val)
    (hrb : rb.val = b.val) (i : ℕ) (hi : i < 256) (n : ℕ) :
    accSum (word ra) (word rb) i n =
      ∑ k ∈ Finset.range n, ((a.val[k]!).val[i]!).val * ((b.val[k]!).val[i]!).val := by
  induction n with
  | zero => simp [accSum]
  | succ k ih =>
    rw [accSum, ih, Finset.sum_range_succ, word_row ra k i hi, word_row rb k i hi, hra, hrb]

/-- For the 4, 5, or 7 rows of ML-DSA-44, ML-DSA-65, or ML-DSA-87, the
dispatch writes each coefficient of the rows' pointwise products, summed,
times `2 ^ -32` mod `q`, in `[-q + 1, q - 1]`. -/
theorem pointwiseAcc_spec (hcpu : Simd) (c : Coeffs) (a b : Slice MldsaPoly)
    (hab : a.length = b.length) (hL : a.length = 4 ∨ a.length = 5 ∨ a.length = 7)
    (ha : ∀ k < a.length, ∀ j < 256, |((a.val[k]!).val[j]!).val| ≤ 8380416)
    (hb : ∀ k < b.length, ∀ j < 256, |((b.val[k]!).val[j]!).val| ≤ 75423752) :
    low.x86_64.mldsa.mldsa_pointwise_acc c a b ⦃ out => ∀ i < 256,
      (out.val[i]!).val * 2 ^ 32 ≡ ∑ k ∈ Finset.range a.length,
        ((a.val[k]!).val[i]!).val * ((b.val[k]!).val[i]!).val [ZMOD 8380417] ∧
      |(out.val[i]!).val| ≤ 8380416 ⦄ := by
  unfold low.x86_64.mldsa.mldsa_pointwise_acc
  have hlen : Slice.len a = Slice.len b := UScalar.eq_of_val_eq (by simp [hab])
  rcases simd_cases hcpu with hn | ⟨t, ht⟩
  · simp only [massert, hlen, ite_true, bind_ok, hn]
    exact MlDsaPortable.mldsa_pointwise_acc_spec c a b hab hL ha hb
  simp only [massert, hlen, ite_true, bind_ok, ht, Slice.len_val]
  rcases hL with h | h | h <;> rw [← hab, h] <;>
    step with rows_spec as ⟨ra, hra⟩ <;> step with rows_spec as ⟨rb, hrb⟩
  all_goals
    have h₁ := bounded_of ra a hra (by simp [h]) _ ha
    have h₂ := bounded_of rb b hrb (by simp [← hab, h]) _ hb
    first
    | apply WP.spec_mono (point.mldsa_pointwise_acc_l4_spec c ra rb _ acc_table h₁ h₂)
    | apply WP.spec_mono (point.mldsa_pointwise_acc_l5_spec c ra rb _ acc_table h₁ h₂)
    | apply WP.spec_mono (point.mldsa_pointwise_acc_l7_spec c ra rb _ acc_table h₁ h₂)
    intro out hout i hi
    obtain ⟨hcong, hbound⟩ := hout i hi
    refine ⟨acc_modEq _ _ ?_, hbound⟩
    rwa [sum_words ra rb a b hra hrb i hi] at hcong

/-! ## The NTTs and the rest -/

open rind.spec.s2n rind.spec.s2n.mldsa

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
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/x86/proofs/mldsa_ntt.ml#L4700 -/
theorem ntt_axiom (a : Coeffs) (qdata : Std.Array I32 624#usize)
    (hq : qdata.val.map (·.val) = completeQdata) (hb : ∀ i < 256, |(a.val[i]!).val| ≤ 8380416) :
    low.x86_64.mldsa_ntt.mldsa_ntt a qdata ⦃ r => ∀ i < 256,
      (r.val[i]!).val ≡ mldsa.forwardNtt (ints a) i [ZMOD 8380417] ∧ |(r.val[i]!).val| ≤ 42035261 ⦄ :=
  mldsa_ntt_generated a qdata (table_words qdata hq) hb

/-- `MLDSA_INTT_SUBROUTINE_CORRECT`, whose conclusion assumes the table and its
input's coefficients at most `q - 1` in magnitude.
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/x86/proofs/mldsa_intt.ml#L4540 -/
theorem intt_axiom (a : Coeffs) (qdata : Std.Array I32 624#usize)
    (hq : qdata.val.map (·.val) = completeQdata) (hb : ∀ i < 256, |(a.val[i]!).val| ≤ 8380416) :
    low.x86_64.mldsa_intt.mldsa_intt a qdata ⦃ r => ∀ i < 256,
      (r.val[i]!).val ≡ mldsa.inverseNtt (ints a) i [ZMOD 8380417] ∧ |(r.val[i]!).val| ≤ 8380416 ⦄ :=
  mldsa_intt_generated a qdata (table_words qdata hq) hb

/-- The single-row case of the Lean result, with the opposite table
order and the wider bound on the first input. -/
theorem pointwise_axiom (c a b : Coeffs) (consts : Std.Array I32 16#usize)
    (hq : consts.val.map (·.val) = pointwiseConsts)
    (ha : ∀ i < 256, |(a.val[i]!).val| ≤ 75423752) (hb : ∀ i < 256, |(b.val[i]!).val| ≤ 75423752) :
    low.x86_64.mldsa_pointwise.mldsa_pointwise c a b consts ⦃ r => ∀ i < 256,
      (r.val[i]!).val ≡ pointwise (ints a) (ints b) i [ZMOD 8380417] ∧
        |(r.val[i]!).val| ≤ 8380416 ⦄ :=
  WP.spec_mono (point.mldsa_pointwise_spec c a b consts
    ((table_words consts hq).trans point.registered_tables.2.2.1.symm) ha hb) fun r hr i hi => by
    obtain ⟨hc, hbound⟩ := hr i hi
    refine ⟨?_, hbound⟩
    simp only [accSum, Nat.mul_zero, Nat.add_zero, zero_add] at hc
    exact hc.trans (Int.mod_modEq _ _).symm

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
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/x86/proofs/mldsa_reduce.ml#L554 -/
theorem reduce_axiom (a : Coeffs) (hb : ∀ i < 256, (a.val[i]!).val ≤ 0x7fbfffff) :
    low.x86_64.mldsa_reduce.mldsa_reduce a ⦃ r => ∀ i < 256,
      (r.val[i]!).val ≡ (a.val[i]!).val [ZMOD 8380417] ∧
        -6283009 ≤ (r.val[i]!).val ∧ (r.val[i]!).val ≤ 6283008 ⦄ :=
  mldsa_reduce_generated a hb

/-- `MLDSA_CADDQ_SUBROUTINE_CORRECT`, whose `rem` is the remainder in `[0, q)`,
as Lean's `%` on integers is.
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/x86/proofs/mldsa_caddq.ml#L409 -/
theorem caddq_axiom (a : Coeffs) (hb : ∀ i < 256, |(a.val[i]!).val| < 8380417) :
    low.x86_64.mldsa_caddq.mldsa_caddq a ⦃ r => ∀ i < 256,
      (r.val[i]!).val = (a.val[i]!).val % 8380417 ⦄ :=
  WP.spec_mono (mldsa_caddq_generated a hb) fun _ h => h.1

/-- `MLDSA_CHKNORM_SUBROUTINE_CORRECT`, for a bound below `2 ^ 31`, which the
wrapper passes zero-extended, as the theorem's `word_zx bound` reads it: 1 if
a coefficient's magnitude reaches the bound, else 0.
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/x86/proofs/mldsa_chknorm.ml#L372 -/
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

-- Prove the signed subtraction once, without reducing the concrete word widths.
private theorem unpack_signed (w c x : ℕ) (y : BitVec 32) (hw : 2 ^ w ≤ 2 ^ 31)
    (hc : c < 2 ^ 31) (hx : x < 2 ^ w)
    (hd : y.toNat % 2 ^ 32 = (BitVec.ofNat 32 c - (BitVec.ofNat w x).setWidth 32).toNat % 2 ^ 32) :
    y.toInt = (c : ℤ) - x := by
  have hb := y.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at hd
  rw [BitVec.toInt_eq_toNat_cond]
  split_ifs <;> omega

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
    exact unpack_signed 18 (2 ^ 17) _ (r'.val[i]!).bv (by decide) (by decide)
      (Nat.mod_lt _ (by decide)) hd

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
    exact unpack_signed 20 (2 ^ 19) _ (r'.val[i]!).bv (by decide) (by decide)
      (Nat.mod_lt _ (by decide)) hd

/-- `MLDSA_REJ_UNIFORM_SUBROUTINE_CORRECT`, whose conclusion assumes the table,
for its 840-byte input: it returns how many coefficients it kept and writes
them, leaving the rest of `r` unspecified.
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/x86/proofs/mldsa_rej_uniform_VARIABLE_TIME.ml#L4122 -/
theorem rejUniform_axiom (r : Coeffs) (buf : Std.Array U8 840#usize) (t : Std.Array U8 2048#usize)
    (ht : t.val.map (·.val) = rejUniformTable) :
    low.x86_64.mldsa_rej_uniform_vartime.mldsa_rej_uniform_vartime r buf t ⦃ res =>
      res.1.val = (rejOut buf.val).length ∧
        ∀ i < (rejOut buf.val).length, (res.2.val[i]!).val = (((rejOut buf.val)[i]! : ℕ) : ℤ) ⦄ :=
  mldsa_rej_uniform_vartime_generated r buf t ht

/-- `MLDSA_REJ_UNIFORM_ETA2_SUBROUTINE_CORRECT`, whose conclusion assumes the
table, for its 136-byte input: it returns how many coefficients it kept and
writes them, each `x` as `word_sx` reads its 4-bit `2 - x mod 5`.
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/x86/proofs/mldsa_rej_uniform_eta2_VARIABLE_TIME.ml#L8344 -/
theorem rejEta2_axiom (r : Coeffs) (buf : Std.Array U8 136#usize) (t : Std.Array U8 2048#usize)
    (ht : t.val.map (·.val) = rejUniformTable) :
    low.x86_64.mldsa_rej_uniform_eta2_vartime.mldsa_rej_uniform_eta2_vartime r buf t ⦃ res =>
      res.1.val = (rejEta2Out buf.val).length ∧
        ∀ i < (rejEta2Out buf.val).length, (res.2.val[i]!).val = (rejEta2Out buf.val)[i]! ⦄ :=
  mldsa_rej_uniform_eta2_vartime_generated r buf t ht

/-- `MLDSA_REJ_UNIFORM_ETA4_SUBROUTINE_CORRECT`, likewise for its 272-byte
input, each `x` as `4 - x`.
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/x86/proofs/mldsa_rej_uniform_eta4_VARIABLE_TIME.ml#L7328 -/
theorem rejEta4_axiom (r : Coeffs) (buf : Std.Array U8 272#usize) (t : Std.Array U8 2048#usize)
    (ht : t.val.map (·.val) = rejUniformTable) :
    low.x86_64.mldsa_rej_uniform_eta4_vartime.mldsa_rej_uniform_eta4_vartime r buf t ⦃ res =>
      res.1.val = (rejEta4Out buf.val).length ∧
        ∀ i < (rejEta4Out buf.val).length, (res.2.val[i]!).val = (rejEta4Out buf.val)[i]! ⦄ :=
  mldsa_rej_uniform_eta4_vartime_generated r buf t ht

/-! ### rind's tables are s2n-bignum's -/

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

/-- `rowStep` on the row alone, as its entries' own list. -/
private def rowStepL (m : ℕ) (st : List ℕ × ℕ) (i : ℕ) : List ℕ × ℕ :=
  if m.testBit i then (st.1.set st.2 i, st.2 + 1) else st

/-- Mask `m`'s row on its own, starting from zeros. -/
private def rowLocal (m : ℕ) : List ℕ := ((List.range 8).foldl (rowStepL m) (List.replicate 8 0, 0)).1

/-- Each of `rowStepL`'s writes keeps the row's 8 entries, and the first `k`
bits fill at most `k` of them. -/
private theorem rowStepL_inv (m : ℕ) (B : List ℕ) (hB : B.length = 8) :
    ∀ k, ((List.range k).foldl (rowStepL m) (B, 0)).1.length = 8 ∧
      ((List.range k).foldl (rowStepL m) (B, 0)).2 ≤ k
  | 0 => by simp [hB]
  | k + 1 => by
    obtain ⟨h1, h2⟩ := rowStepL_inv m B hB k
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize List.foldl (rowStepL m) (B, 0) (List.range k) = st at h1 h2 ⊢
    obtain ⟨L, n⟩ := st
    simp only at h1 h2
    by_cases hb : m.testBit k
    · simp only [rowStepL, hb, ite_true, List.length_set, h1]
      exact ⟨trivial, by omega⟩
    · simp only [rowStepL, hb, Bool.false_eq_true, ite_false, h1]
      exact ⟨trivial, by omega⟩

/-- Mask `m`'s inner loop over the table, with its row's entries `B` at `8 * m`,
is `rowStepL` on `B` alone: each entry it writes lands in the row. -/
private theorem rowStep_local (m : ℕ) (A B C : List ℕ) (hA : A.length = 8 * m) (hB : B.length = 8) :
    ∀ k, k ≤ 8 → (List.range k).foldl (rowStep m) (A ++ B ++ C, 0) =
        (A ++ ((List.range k).foldl (rowStepL m) (B, 0)).1 ++ C, ((List.range k).foldl (rowStepL m) (B, 0)).2)
  | 0, _ => by simp
  | k + 1, hk => by
    have h3 := rowStep_local m A B C hA hB k (by omega)
    obtain ⟨h1, h2⟩ := rowStepL_inv m B hB k
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, h3]
    generalize List.foldl (rowStepL m) (B, 0) (List.range k) = st at h1 h2 ⊢
    obtain ⟨L, n⟩ := st
    simp only at h1 h2
    by_cases hb : m.testBit k
    · simp only [rowStep, rowStepL, hb, ite_true]
      rw [List.append_assoc, List.set_append_right _ _ (by omega), hA, Nat.add_sub_cancel_left,
        List.set_append_left _ _ (by omega), List.append_assoc]
    · simp only [rowStep, rowStepL, hb, Bool.false_eq_true, ite_false]

private theorem rowLocal_length (m : ℕ) : (rowLocal m).length = 8 :=
  (rowStepL_inv m (List.replicate 8 0) (by simp) 8).1

private theorem rowFill_local (m : ℕ) (A C : List ℕ) (hA : A.length = 8 * m) :
    rowFill m (A ++ List.replicate 8 0 ++ C) = A ++ rowLocal m ++ C := by
  rw [rowFill, rowStep_local m A (List.replicate 8 0) C hA (by simp) 8 le_rfl]
  rfl

private theorem rows_length : ∀ k, ((List.range k).flatMap rowLocal).length = 8 * k
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, rows_length k, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, rowLocal_length]
    omega

/-- The first `k` masks fill the table's first `k` rows and leave the rest zero. -/
private theorem tableFill_rows : ∀ k, k ≤ 256 →
    (List.range k).foldl (fun t m => rowFill m t) (List.replicate 2048 0) =
      (List.range k).flatMap rowLocal ++ List.replicate (2048 - 8 * k) 0
  | 0, _ => by simp only [List.range_zero, List.foldl_nil, List.flatMap_nil, List.nil_append, Nat.mul_zero,
      Nat.sub_zero]
  | k + 1, hk => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, tableFill_rows k (by omega),
      show 2048 - 8 * k = 8 + (2048 - 8 * (k + 1)) by omega, List.replicate_add, ← List.append_assoc,
      rowFill_local k _ _ (rows_length k), List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

/-- The rows, each built on its own, are s2n-bignum's table: a check on 256 rows
of 8 entries rather than on 2048 writes into the whole table. -/
private theorem tableRows_eq : (List.range 256).flatMap rowLocal = rejUniformTable := by decide +kernel

private theorem tableFill_eq : tableFill = rejUniformTable := by
  rw [tableFill, tableFill_rows 256 le_rfl, tableRows_eq, show 2048 - 8 * 256 = 0 from rfl,
    List.replicate_zero, List.append_nil]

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

/-! ### Coefficient order

FIPS 204's NTT-domain coefficient `i` sits at position `layout i` of the
routines' arrays: an involution on both paths. The
proofs `admin/prove` copies between targets read an NTT-domain array through
`nttPoly`, `layout_lt`, and `layout_layout` alone, so they hold for aarch64's
order too. -/

/-- Where the routines keep NTT-domain coefficient `i`: AVX2 uses
`nttunpackUnorder`; the portable backend keeps FIPS order. -/
noncomputable def layout (i : ℕ) : ℕ := if HasAvx2 then nttunpackUnorder i else i

theorem layout_avx2 (h : HasAvx2) (i : ℕ) : layout i = nttunpackUnorder i := by
  simp only [layout, h, ↓reduceIte]

theorem layout_portable (h : ¬ HasAvx2) (i : ℕ) : layout i = i := by
  simp only [layout, h, ↓reduceIte]

theorem layout_lt (i : ℕ) (hi : i < 256) : layout i < 256 := by
  by_cases h : HasAvx2
  · rw [layout_avx2 h]
    exact nttunpackUnorder_lt i hi
  · rw [layout_portable h]
    exact hi

theorem layout_layout (i : ℕ) (hi : i < 256) : layout (layout i) = i := by
  by_cases h : HasAvx2
  · rw [layout_avx2 h, layout_avx2 h]
    exact nttunpackUnorder_invol i hi
  · simp only [layout_portable h]

/-- The NTT-domain polynomial an array of coefficients holds, in FIPS 204's order. -/
noncomputable def nttPoly (a : Coeffs) : Poly := mldsa.poly fun i => ints a (layout i)

theorem nttPoly_get (a : Coeffs) (i : ℕ) (hi : i < 256) :
    (nttPoly a)[i]! = ofInt (a.val[layout i]!).val :=
  mldsa.poly_get _ i hi

private theorem nttPoly_natural (hn : low.x86_64.cpu.HaveAvx2.check = ok none) (a : Coeffs) :
    nttPoly a = MlDsaPortable.natural a := by
  simp only [nttPoly, layout_portable (not_avx2 hn)]
  rfl

/-- The forward NTT is FIPS 204's `NTT`, for coefficients at most `q - 1` in
magnitude, and leaves them at most `75423752`. -/
theorem mldsa_ntt_spec (hcpu : Simd) (a : Coeffs) (hb : ∀ i < 256, |(a.val[i]!).val| ≤ 8380416) :
    low.x86_64.mldsa.mldsa_ntt a ⦃ r => nttPoly r = ntt (toPoly a) ∧
      ∀ i < 256, |(r.val[i]!).val| ≤ 75423752 ⦄ := by
  unfold low.x86_64.mldsa.mldsa_ntt
  rcases simd_cases hcpu with hn | havx
  · simp only [hn, bind_ok]
    simp only [nttPoly_natural hn]
    exact MlDsaPortable.mldsa_ntt_spec a hb
  rw [run_avx2 havx _ _ fun _ => rfl]
  apply WP.spec_mono (ntt_axiom a _ q_data_eq hb)
  intro r hr
  refine ⟨?_, fun i hi => le_trans (hr i hi).2 (by norm_num)⟩
  ext i hi
  have hl := layout_lt i hi
  have hinv : nttunpackUnorder (layout i) = i := by
    have := layout_layout i hi
    simpa only [layout_avx2 havx] using this
  rw [← getElem!_pos (nttPoly r) i hi, ← getElem!_pos (ntt (toPoly a)) i hi, nttPoly_get r i hi,
    ofInt_of_modEq (hr _ hl).1, mldsa.forwardNtt_eq _ _ hl, hinv, armForwardNtt_eq _ i hi]
  rfl

/-- The inverse NTT is FIPS 204's `NTT⁻¹` times `2 ^ 32`, for coefficients at
most `q - 1` in magnitude, and leaves them at most that. -/
theorem mldsa_intt_spec (hcpu : Simd) (a : Coeffs) (hb : ∀ i < 256, |(a.val[i]!).val| ≤ 8380416) :
    low.x86_64.mldsa.mldsa_intt a ⦃ r =>
      (∀ i < 256, (toPoly r)[i]! = (2 : Zq) ^ 32 * (nttInv (nttPoly a))[i]!) ∧
      ∀ i < 256, |(r.val[i]!).val| ≤ 8380416 ⦄ := by
  unfold low.x86_64.mldsa.mldsa_intt
  rcases simd_cases hcpu with hn | havx
  · simp only [hn, bind_ok]
    simp only [nttPoly_natural hn]
    exact MlDsaPortable.mldsa_intt_spec a hb
  rw [run_avx2 havx _ _ fun _ => rfl]
  apply WP.spec_mono (intt_axiom a _ q_data_eq hb)
  intro r hr
  refine ⟨fun i hi => ?_, fun i hi => (hr i hi).2⟩
  rw [toPoly_get r i hi, ofInt_of_modEq (hr i hi).1, mldsa.inverseNtt_eq, armInverseNtt_eq _ i hi]
  simp only [nttPoly, layout_avx2 havx]

/-- The pointwise product is the coefficients' product times `2 ^ -32`, for
coefficients at most `75423752` in magnitude, and leaves them at most `q - 1`. -/
theorem mldsa_pointwise_spec (hcpu : Simd) (c a b : Coeffs)
    (ha : ∀ i < 256, |(a.val[i]!).val| ≤ 75423752) (hb : ∀ i < 256, |(b.val[i]!).val| ≤ 75423752) :
    low.x86_64.mldsa.mldsa_pointwise c a b ⦃ r => (∀ i < 256,
      (nttPoly r)[i]! * (2 : Zq) ^ 32 = (nttPoly a)[i]! * (nttPoly b)[i]!) ∧
      ∀ i < 256, |(r.val[i]!).val| ≤ 8380416 ⦄ := by
  unfold low.x86_64.mldsa.mldsa_pointwise
  rcases simd_cases hcpu with hn | havx
  · simp only [hn, bind_ok]
    simp only [nttPoly_natural hn]
    exact natural_pointwise_spec c a b ha hb
  rw [run_avx2 havx _ _ fun _ => rfl]
  apply WP.spec_mono (pointwise_axiom c a b _ pointwise_qdata_eq ha hb)
  intro r hr
  refine ⟨fun i hi => ?_, fun i hi => (hr i hi).2⟩
  have hl := layout_lt i hi
  rw [nttPoly_get r i hi, ofInt_of_modEq (hr _ hl).1, pointwise_eq, mul_assoc, montInv_two_pow_32,
    mul_one, nttPoly_get a i hi, nttPoly_get b i hi]
  simp only [layout_avx2 havx]
  rfl

/-- `nttunpack` puts natural-order coefficients in the NTT's order. -/
theorem mldsa_nttunpack_spec (hcpu : Simd) (a : Coeffs) :
    low.x86_64.mldsa.mldsa_nttunpack a ⦃ r => ∀ j < 256, r.val[layout j]! = a.val[j]! ⦄ := by
  unfold low.x86_64.mldsa.mldsa_nttunpack
  rcases simd_cases hcpu with hn | havx
  · simp only [hn, bind_ok]
    apply WP.spec_mono (MlDsaPortable.mldsa_nttunpack_spec a)
    intro r hr j _
    rw [hr, layout_portable (not_avx2 hn)]
  rw [run_avx2 havx _ _ fun _ => rfl]
  apply WP.spec_mono (nttunpack_axiom a)
  intro r hr j hj
  have hinv : nttunpackUnorder (layout j) = j := by
    have := layout_layout j hj
    simpa only [layout_avx2 havx] using this
  rw [hr _ (layout_lt j hj), hinv]

/-- `caddq`'s wrapper: each coefficient's representative in `[0, q)`. -/
theorem mldsa_caddq_spec (hcpu : Simd) (a : Coeffs) (hb : ∀ i < 256, |(a.val[i]!).val| < 8380417) :
    low.x86_64.mldsa.mldsa_caddq a ⦃ r => ∀ i < 256, (r.val[i]!).val = (a.val[i]!).val % 8380417 ⦄ := by
  unfold low.x86_64.mldsa.mldsa_caddq
  rcases simd_cases hcpu with hn | havx
  · simp only [hn, bind_ok]
    exact MlDsaPortable.mldsa_caddq_spec a hb
  rw [run_avx2 havx _ _ fun _ => rfl]
  exact caddq_axiom a hb

/-- `mldsa_chknorm`: 1 if a coefficient's magnitude reaches the bound, else 0. -/
theorem chknorm_spec (hcpu : Simd) (a : Coeffs) (bound : U64) (hbound : bound.val < 2 ^ 31)
    (hb : ∀ i < 256, |(a.val[i]!).val| < 2 ^ 31) :
    low.x86_64.mldsa.mldsa_chknorm a bound ⦃ r =>
      r.val = if ∃ i < 256, (bound.val : ℤ) ≤ |(a.val[i]!).val| then 1 else 0 ⦄ := by
  unfold low.x86_64.mldsa.mldsa_chknorm
  rcases simd_cases hcpu with hn | havx
  · simp only [hn, bind_ok]
    exact MlDsaPortable.mldsa_chknorm_spec a bound hbound hb
  rw [run_avx2 havx _ _ fun _ => rfl]
  exact chknorm_axiom a bound hbound hb

/-- The 17-bit `z` unpacking: each coefficient is `2 ^ 17` less its 18-bit
field, least significant first. -/
theorem mldsa_polyz_unpack_17_spec (hcpu : Simd) (r : Coeffs) (b : Std.Array U8 576#usize) :
    low.x86_64.mldsa.mldsa_polyz_unpack_17 r b ⦃ r' => ∀ i < 256,
      (r'.val[i]!).val = 2 ^ 17 - ((rind.spec.leNat b.val / 2 ^ (18 * i) % 2 ^ 18 : ℕ) : ℤ) ⦄ := by
  unfold low.x86_64.mldsa.mldsa_polyz_unpack_17
  rcases simd_cases hcpu with hn | havx
  · simp only [hn, bind_ok]
    exact MlDsaPortable.mldsa_polyz_unpack_17_spec r b
  rw [run_avx2 havx _ _ fun _ => rfl]
  exact polyzUnpack17_axiom r b

/-- The 19-bit `z` unpacking, likewise for 20-bit fields. -/
theorem mldsa_polyz_unpack_19_spec (hcpu : Simd) (r : Coeffs) (b : Std.Array U8 640#usize) :
    low.x86_64.mldsa.mldsa_polyz_unpack_19 r b ⦃ r' => ∀ i < 256,
      (r'.val[i]!).val = 2 ^ 19 - ((rind.spec.leNat b.val / 2 ^ (20 * i) % 2 ^ 20 : ℕ) : ℤ) ⦄ := by
  unfold low.x86_64.mldsa.mldsa_polyz_unpack_19
  rcases simd_cases hcpu with hn | havx
  · simp only [hn, bind_ok]
    exact MlDsaPortable.mldsa_polyz_unpack_19_spec r b
  rw [run_avx2 havx _ _ fun _ => rfl]
  exact polyzUnpack19_axiom r b

/-- `mldsa_reduce` keeps each coefficient modulo `q` and brings it within
`6283009` in magnitude, for coefficients at most `2 ^ 24` in magnitude. -/
theorem mldsa_reduce_spec (hcpu : Simd) (a : Coeffs) (ha : ∀ i < 256, |(a.val[i]!).val| ≤ 2 ^ 24) :
    low.x86_64.mldsa.mldsa_reduce a ⦃ r => ∀ i < 256,
      (r.val[i]!).val ≡ (a.val[i]!).val [ZMOD 8380417] ∧ |(r.val[i]!).val| ≤ 6283009 ⦄ := by
  unfold low.x86_64.mldsa.mldsa_reduce
  rcases simd_cases hcpu with hn | havx
  · simp only [hn, bind_ok]
    apply WP.spec_mono (MlDsaPortable.mldsa_reduce_spec a ha)
    intro r hr i hi
    exact ⟨(hr i hi).1, le_trans (hr i hi).2 (by decide)⟩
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
theorem rej_uniform_dispatch (hcpu : Simd) (r : Coeffs) (offset : Usize) (buf : Slice U8)
    (Q : Usize × Coeffs → Prop)
    (hfast : offset.val = 0 → buf.length % 24 = 0 → ∀ (c : Usize) (r1 : Coeffs),
      c.val = (rejOut buf.val).length →
      (∀ i < (rejOut buf.val).length, (r1.val[i]!).val = (((rejOut buf.val)[i]! : ℕ) : ℤ)) → Q (c, r1))
    (hslow : low.generic.mldsa_poly.mldsa_rej_uniform_vartime r offset buf ⦃ Q ⦄) :
    low.x86_64.mldsa.mldsa_rej_uniform_vartime r offset buf ⦃ Q ⦄ := by
  unfold low.x86_64.mldsa.mldsa_rej_uniform_vartime
  obtain ⟨cpu, ht⟩ := hcpu
  rw [ht, bind_ok]
  by_cases hl : buf.length = 840
  · rw [try_from_ok 840#usize buf hl, bind_ok]
    cases cpu
    · exact hslow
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
    cases cpu
    · exact hslow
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
theorem rej_eta2_dispatch (hcpu : Simd) (r : Coeffs) (offset : Usize) (buf : Slice U8)
    (Q : Usize × Coeffs → Prop)
    (hfast : offset.val = 0 → buf.length = 136 → ∀ (c : Usize) (r1 : Coeffs),
      c.val = (rejEta2Out buf.val).length →
      (∀ k < (rejEta2Out buf.val).length, (r1.val[k]!).val = (rejEta2Out buf.val)[k]!) → Q (c, r1))
    (hslow : low.generic.mldsa_poly.mldsa_rej_uniform_eta2_vartime r offset buf ⦃ Q ⦄) :
    low.x86_64.mldsa.mldsa_rej_uniform_eta2_vartime r offset buf ⦃ Q ⦄ := by
  unfold low.x86_64.mldsa.mldsa_rej_uniform_eta2_vartime
  obtain ⟨cpu, ht⟩ := hcpu
  rw [ht, bind_ok]
  by_cases hl : buf.length = 136
  · rw [try_from_ok 136#usize buf hl, bind_ok]
    cases cpu
    · exact hslow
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
    cases cpu
    · exact hslow
    dsimp only
    split <;> exact hslow

/-- `mldsa_rej_uniform_eta4_vartime`, likewise from 272 bytes. -/
theorem rej_eta4_dispatch (hcpu : Simd) (r : Coeffs) (offset : Usize) (buf : Slice U8)
    (Q : Usize × Coeffs → Prop)
    (hfast : offset.val = 0 → buf.length = 272 → ∀ (c : Usize) (r1 : Coeffs),
      c.val = (rejEta4Out buf.val).length →
      (∀ k < (rejEta4Out buf.val).length, (r1.val[k]!).val = (rejEta4Out buf.val)[k]!) → Q (c, r1))
    (hslow : low.generic.mldsa_poly.mldsa_rej_uniform_eta4_vartime r offset buf ⦃ Q ⦄) :
    low.x86_64.mldsa.mldsa_rej_uniform_eta4_vartime r offset buf ⦃ Q ⦄ := by
  unfold low.x86_64.mldsa.mldsa_rej_uniform_eta4_vartime
  obtain ⟨cpu, ht⟩ := hcpu
  rw [ht, bind_ok]
  by_cases hl : buf.length = 272
  · rw [try_from_ok 272#usize buf hl, bind_ok]
    cases cpu
    · exact hslow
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
    cases cpu
    · exact hslow
    dsimp only
    split <;> exact hslow

end rind.x86_64.MlDsaRoutines
