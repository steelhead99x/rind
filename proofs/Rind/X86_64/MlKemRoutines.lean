module
import Rind.X86_64.Generated.S2nBignum
public import Rind.X86_64.Rejection
public import Rind.X86_64.MlKemCoding
public import Rind.X86_64.MlKemTables
public import Rind.S2nMlKem
public import Rind.MlKemPacking
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec Spec Spec.MLKEM rind.spec.mlkem rind.spec.s2n rind.x86_64.mlkem

/-!
# ML-KEM's polynomial routines on x86_64 with AVX2

The generated axioms restate the HOL Light theorems about the AVX2 routines
x86_64's ML-KEM runs, about the opaque Rust function around it, which the
translated wrapper in `low::x86_64::mlkem` calls once `HaveAvx2::check` finds
AVX2 (`HasAvx2`): s2n-bignum's, at the revision rind transliterates
(ff331f43), for the NTTs, the mulcache, base multiplication, Montgomery
conversion, 12-bit unpacking, the reordering into the
AVX2 layout, and rejection sampling, rind's fork of s2n-bignum's, whose
`thirdparty/s2n-bignum/RIND.md` records the load and output range fixes,
for reduction and 12-bit packing, and
mlkem-native's, at the revision
`admin/import-mlkem-native` imports (4d69d6b0), for ciphertext compression.
Each theorem's preconditions on memory hold for every call from safe Rust: a
`&mut` result cannot overlap an input, the routine's code, or its table, the
routine's stack lies below the caller's frame, and each array of coefficients
the AVX2 routines' aligned loads and stores reach is 32-byte aligned, since
each wrapper takes it as an `MlkemPoly`, an `MlkemMulCache`, an array of them,
or `QData`, types `#[repr(C, align(32))]` aligns whose sizes are multiples of
32 bytes. Their total correctness (`ensures`) gives the `ok`. A theorem whose
postcondition assumes the input bounds it names is restated with them as
hypotheses, which is weaker. `admin/prove bytes` checks the code and compression
tables and regenerates the contracts from HOL Light and the Rust bindings.
`MlKemTables` holds s2n-bignum's `qdata_full`, which `admin/prove` writes
from its HOL Light sources, and the kernel checks rind's `Q_DATA` against it
(`q_data_eq`). The rejection sampler's 4096-byte table is too long a literal
for Lean to elaborate: the table and the assembly routine stay opaque, while
the dispatching wrapper is translated, and `admin/prove` checks the table's
text is s2n-bignum's. aarch64's wrapper stays opaque.

ML-KEM-512 runs `mlkem_basemul_k2` and ML-KEM-1024 `mlkem_basemul_k4`, beside
ML-KEM-768's `mlkem_basemul_k3`; ML-KEM-512 and ML-KEM-768 compress to 10 and 4
bits, and ML-KEM-1024 to 11 and 5.

The specs after them state what each wrapper computes in FIPS 203's terms,
which `mid::mlkem`'s proof builds on. The AVX2 routines keep a polynomial in
the NTT domain in their own order: position `p` holds FIPS 203's coefficient
`avx2Layout p` (`LHolds`), which s2n-bignum's 12-bit unpacking and the
reordering after rejection sampling write (`avxUnorder_eq`) and its packing
reads back (`avxOrder_layout`). So the forward NTT reads FIPS 203's order and
writes the layout (`mlkem_ntt_spec`), the inverse NTT reads the layout and
writes FIPS 203's order (`mlkem_intt_spec`), and the mulcache and the base
multiplications stay in the layout (`mlkem_mulcache_compute_spec`,
`mlkem_basemul_k2_spec`, `mlkem_basemul_k3_spec`, `mlkem_basemul_k4_spec`); reduction and Montgomery conversion work coefficient
by coefficient (`mlkem_reduce_spec`, `mlkem_tomont_spec`); `ByteEncode_12` and
`ByteDecode_12` read and write the layout (`mlkem_tobytes_spec`,
`mlkem_frombytes_spec`); and compression, of a polynomial in FIPS 203's order,
is `ByteEncode_d(Compress_d(f))` (`mlkem_compress_d4_spec`,
`mlkem_compress_d5_spec`, `mlkem_compress_d10_spec`, `mlkem_compress_d11_spec`). The base multiplication and the inverse NTT scale
by Montgomery's factor `2 ^ 16` in opposite directions, so each spec states
its input or output times it.
-/

namespace rind.x86_64

namespace MlKemRoutines

open MlKemCoding MlKemTables
open low.generic.mlkem (MlkemPoly MlkemMulCache)
open low.x86_64.mlkem (QData)

/-- The integers an array of `i16`s holds, as s2n-bignum's specs index them. -/
def coeff (a : List I16) : ℕ → ℤ := fun i => (a[i]!).val

/-- The words an array of `i16`s holds, as numbers. -/
def words (a : List I16) : List ℕ := a.map (·.bv.toNat)

/-- The CPU has AVX2, so each wrapper in `low::x86_64::mlkem` runs
s2n-bignum's or mlkem-native's routine. -/
def HasAvx2 : Prop := ∃ t, low.x86_64.cpu.HaveAvx2.check = ok (some t)

/-! ## s2n-bignum's contracts -/

private theorem qdata_words (q : QData) (h : q.val.map (·.val) = qdataFull) :
    q.val.map (·.bv) = qdataFull.map (BitVec.ofInt 16) := by
  rw [← h, List.map_map]
  exact List.map_congr_left fun _ _ => BitVec.ofInt_toInt.symm

/-- `MLKEM_NTT_SUBROUTINE_CORRECT`, which assumes its input's coefficients
below `2^13` in magnitude,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/mlkem_ntt.ml#L1256 -/
theorem mlkem_ntt_axiom (a : MlkemPoly) (qdata : QData)
    (hq : qdata.val.map (·.val) = qdataFull) (hb : ∀ i < 256, |(a.val[i]!).val| ≤ 8191) :
    low.x86_64.mlkem_ntt.mlkem_ntt a qdata ⦃ r => ∀ i < 256,
      (r.val[i]!).val ≡ avx2ForwardNtt (coeff a.val) i [ZMOD 3329] ∧ |(r.val[i]!).val| ≤ 23594 ⦄ :=
  mlkem_ntt_generated a qdata (qdata_words qdata hq) hb

/-- `MLKEM_INTT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/mlkem_intt.ml#L1248 -/
theorem mlkem_intt_axiom (a : MlkemPoly) (qdata : QData)
    (hq : qdata.val.map (·.val) = qdataFull) :
    low.x86_64.mlkem_intt.mlkem_intt a qdata ⦃ r => ∀ i < 256,
      (r.val[i]!).val ≡ avx2InverseNtt (coeff a.val) i [ZMOD 3329] ∧ |(r.val[i]!).val| ≤ 26631 ⦄ :=
  mlkem_intt_generated a qdata (qdata_words qdata hq)

/-- `MLKEM_MULCACHE_COMPUTE_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/mlkem_mulcache_compute.ml#L321 -/
theorem mlkem_mulcache_compute_axiom (x : MlkemMulCache) (a : MlkemPoly)
    (qdata : QData) (hq : qdata.val.map (·.val) = qdataFull) :
    low.x86_64.mlkem_mulcache_compute.mlkem_mulcache_compute x a qdata ⦃ r => ∀ i < 128,
      (r.val[i]!).val ≡ avx2Mulcache (coeff a.val) i [ZMOD 3329] ∧ |(r.val[i]!).val| ≤ 3328 ⦄ :=
  mlkem_mulcache_compute_generated x a qdata (qdata_words qdata hq)

/-- What `mlkem_basemul_k3` writes at position `32 * j + i` of block `j`:
`pmulaccred0_k3` in an even block and `pmulaccred0_odd_k3` in an odd one, of
the three factors' coefficients at positions `32 * j + i` and
`32 * j + 16 + i` and their mulcaches at `16 * j + i`. -/
def basemulLo (x0 y0 t0 x1 y1 t1 x2 y2 t2 : ℕ → ℤ) (j i : ℕ) : ℤ :=
  (if j % 2 = 0 then pmulaccred0K3 else pmulaccred0OddK3)
    (x0 (32 * j + i)) (x0 (32 * j + 16 + i)) (y0 (32 * j + i)) (y0 (32 * j + 16 + i)) (t0 (16 * j + i))
    (x1 (32 * j + i)) (x1 (32 * j + 16 + i)) (y1 (32 * j + i)) (y1 (32 * j + 16 + i)) (t1 (16 * j + i))
    (x2 (32 * j + i)) (x2 (32 * j + 16 + i)) (y2 (32 * j + i)) (y2 (32 * j + 16 + i)) (t2 (16 * j + i))

/-- What `mlkem_basemul_k3` writes at position `32 * j + 16 + i`:
`pmulaccred1_k3` of the same arguments. -/
def basemulHi (x0 y0 t0 x1 y1 t1 x2 y2 t2 : ℕ → ℤ) (j i : ℕ) : ℤ :=
  pmulaccred1K3
    (x0 (32 * j + i)) (x0 (32 * j + 16 + i)) (y0 (32 * j + i)) (y0 (32 * j + 16 + i)) (t0 (16 * j + i))
    (x1 (32 * j + i)) (x1 (32 * j + 16 + i)) (y1 (32 * j + i)) (y1 (32 * j + 16 + i)) (t1 (16 * j + i))
    (x2 (32 * j + i)) (x2 (32 * j + 16 + i)) (y2 (32 * j + i)) (y2 (32 * j + 16 + i)) (t2 (16 * j + i))

/-- `MLKEM_BASEMUL_K3_SUBROUTINE_CORRECT`, which assumes the first factor's
coefficients at most `2^12` in magnitude; its three polynomials, and the
second factor's, are consecutive in memory, as `a`'s and `b`'s are, and their
mulcaches as `bt`'s are. Its `a k i j`, `b k i j`, `c k i j`, `d k i j`, and
`dz k i j` are polynomial `k`'s coefficients at `32 * j + i` and
`32 * j + 16 + i` of the first and second factors and its mulcache's at
`16 * j + i`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/mlkem_basemul_k3.ml#L1548 -/
theorem mlkem_basemul_k3_axiom (r : MlkemPoly)
    (a b : Std.Array MlkemPoly 3#usize) (bt : Std.Array MlkemMulCache 3#usize)
    (ha : ∀ k < 3, ∀ i < 256, |((a.val[k]!).val[i]!).val| ≤ 4096) :
    low.x86_64.mlkem_basemul_k3.mlkem_basemul_k3 r a b bt ⦃ r' => ∀ j < 8, ∀ i < 16,
      (r'.val[32 * j + i]!).val ≡ basemulLo
        (coeff (a.val[0]!).val) (coeff (b.val[0]!).val) (coeff (bt.val[0]!).val)
        (coeff (a.val[1]!).val) (coeff (b.val[1]!).val) (coeff (bt.val[1]!).val)
        (coeff (a.val[2]!).val) (coeff (b.val[2]!).val) (coeff (bt.val[2]!).val) j i [ZMOD 3329] ∧
      (r'.val[32 * j + 16 + i]!).val ≡ basemulHi
        (coeff (a.val[0]!).val) (coeff (b.val[0]!).val) (coeff (bt.val[0]!).val)
        (coeff (a.val[1]!).val) (coeff (b.val[1]!).val) (coeff (bt.val[1]!).val)
        (coeff (a.val[2]!).val) (coeff (b.val[2]!).val) (coeff (bt.val[2]!).val) j i [ZMOD 3329] ⦄ :=
  WP.spec_mono (mlkem_basemul_k3_generated r a b bt) fun r' ⟨h0, h1, h2⟩ j hj i hi => by
    have hb : ∀ k < 3, ∀ n < 256, |((a.val[k]!).val[n]!).bv.toInt| ≤ ((2 : ℕ) : ℤ) ^ 12 :=
      fun k hk n hn => le_of_le_of_eq (ha k hk n hn) (by norm_num)
    refine ⟨?_, ?_⟩
    · obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' j
      · have := h0 i hi t (by omega) (by and_intros <;> exact hb _ (by omega) _ (by omega))
        rw [show 32 * (2 * t) + i + 16 = 32 * (2 * t) + 16 + i by omega] at this
        simp only [basemulLo, coeff, if_pos (show 2 * t % 2 = 0 by omega)]
        exact_mod_cast this
      · have := h1 i hi t (by omega) (by and_intros <;> exact hb _ (by omega) _ (by omega))
        rw [show 32 * (2 * t + 1) + i + 16 = 32 * (2 * t + 1) + 16 + i by omega] at this
        simp only [basemulLo, coeff, if_neg (show ¬(2 * t + 1) % 2 = 0 by omega)]
        exact_mod_cast this
    · have := h2 i hi j hj (by and_intros <;> exact hb _ (by omega) _ (by omega))
      rw [show 32 * j + i + 16 = 32 * j + 16 + i by omega] at this
      simp only [basemulHi, coeff]
      exact_mod_cast this

/-- What `mlkem_basemul_k2` writes at position `32 * j + i` of block `j`:
`pmulaccred0` in an even block and `pmulaccred0_odd` in an odd one, as
`basemulLo` reads them for three polynomials. -/
def basemulLo2 (x0 y0 t0 x1 y1 t1 : ℕ → ℤ) (j i : ℕ) : ℤ :=
  (if j % 2 = 0 then pmulaccred0K2 else pmulaccred0OddK2)
    (x0 (32 * j + i)) (x0 (32 * j + 16 + i)) (y0 (32 * j + i)) (y0 (32 * j + 16 + i)) (t0 (16 * j + i))
    (x1 (32 * j + i)) (x1 (32 * j + 16 + i)) (y1 (32 * j + i)) (y1 (32 * j + 16 + i)) (t1 (16 * j + i))

/-- What `mlkem_basemul_k2` writes at position `32 * j + 16 + i`: `pmulaccred1`. -/
def basemulHi2 (x0 y0 t0 x1 y1 t1 : ℕ → ℤ) (j i : ℕ) : ℤ :=
  pmulaccred1K2
    (x0 (32 * j + i)) (x0 (32 * j + 16 + i)) (y0 (32 * j + i)) (y0 (32 * j + 16 + i)) (t0 (16 * j + i))
    (x1 (32 * j + i)) (x1 (32 * j + 16 + i)) (y1 (32 * j + i)) (y1 (32 * j + 16 + i)) (t1 (16 * j + i))

/-- `MLKEM_BASEMUL_K2_SUBROUTINE_CORRECT`, which assumes the first factor's
coefficients at most `2^12` in magnitude, for two polynomials laid out as
`mlkem_basemul_k3_axiom`'s three are,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/mlkem_basemul_k2.ml#L1078 -/
theorem mlkem_basemul_k2_axiom (r : MlkemPoly)
    (a b : Std.Array MlkemPoly 2#usize) (bt : Std.Array MlkemMulCache 2#usize)
    (ha : ∀ k < 2, ∀ i < 256, |((a.val[k]!).val[i]!).val| ≤ 4096) :
    low.x86_64.mlkem_basemul_k2.mlkem_basemul_k2 r a b bt ⦃ r' => ∀ j < 8, ∀ i < 16,
      (r'.val[32 * j + i]!).val ≡ basemulLo2
        (coeff (a.val[0]!).val) (coeff (b.val[0]!).val) (coeff (bt.val[0]!).val)
        (coeff (a.val[1]!).val) (coeff (b.val[1]!).val) (coeff (bt.val[1]!).val) j i [ZMOD 3329] ∧
      (r'.val[32 * j + 16 + i]!).val ≡ basemulHi2
        (coeff (a.val[0]!).val) (coeff (b.val[0]!).val) (coeff (bt.val[0]!).val)
        (coeff (a.val[1]!).val) (coeff (b.val[1]!).val) (coeff (bt.val[1]!).val) j i [ZMOD 3329] ⦄ :=
  WP.spec_mono (mlkem_basemul_k2_generated r a b bt) fun r' ⟨h0, h1, h2⟩ j hj i hi => by
    have hb : ∀ k < 2, ∀ n < 256, |((a.val[k]!).val[n]!).bv.toInt| ≤ ((2 : ℕ) : ℤ) ^ 12 :=
      fun k hk n hn => le_of_le_of_eq (ha k hk n hn) (by norm_num)
    refine ⟨?_, ?_⟩
    · obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' j
      · have := h0 i hi t (by omega) (by and_intros <;> exact hb _ (by omega) _ (by omega))
        rw [show 32 * (2 * t) + i + 16 = 32 * (2 * t) + 16 + i by omega] at this
        simp only [basemulLo2, coeff, if_pos (show 2 * t % 2 = 0 by omega)]
        exact_mod_cast this
      · have := h1 i hi t (by omega) (by and_intros <;> exact hb _ (by omega) _ (by omega))
        rw [show 32 * (2 * t + 1) + i + 16 = 32 * (2 * t + 1) + 16 + i by omega] at this
        simp only [basemulLo2, coeff, if_neg (show ¬(2 * t + 1) % 2 = 0 by omega)]
        exact_mod_cast this
    · have := h2 i hi j hj (by and_intros <;> exact hb _ (by omega) _ (by omega))
      rw [show 32 * j + i + 16 = 32 * j + 16 + i by omega] at this
      simp only [basemulHi2, coeff]
      exact_mod_cast this

/-- What `mlkem_basemul_k4` writes at position `32 * j + i` of block `j`:
`pmulaccred0_k4` in an even block and `pmulaccred0_odd_k4` in an odd one. -/
def basemulLo4 (x0 y0 t0 x1 y1 t1 x2 y2 t2 x3 y3 t3 : ℕ → ℤ) (j i : ℕ) : ℤ :=
  (if j % 2 = 0 then pmulaccred0K4 else pmulaccred0OddK4)
    (x0 (32 * j + i)) (x0 (32 * j + 16 + i)) (y0 (32 * j + i)) (y0 (32 * j + 16 + i)) (t0 (16 * j + i))
    (x1 (32 * j + i)) (x1 (32 * j + 16 + i)) (y1 (32 * j + i)) (y1 (32 * j + 16 + i)) (t1 (16 * j + i))
    (x2 (32 * j + i)) (x2 (32 * j + 16 + i)) (y2 (32 * j + i)) (y2 (32 * j + 16 + i)) (t2 (16 * j + i))
    (x3 (32 * j + i)) (x3 (32 * j + 16 + i)) (y3 (32 * j + i)) (y3 (32 * j + 16 + i)) (t3 (16 * j + i))

/-- What `mlkem_basemul_k4` writes at position `32 * j + 16 + i`: `pmulaccred1_k4`. -/
def basemulHi4 (x0 y0 t0 x1 y1 t1 x2 y2 t2 x3 y3 t3 : ℕ → ℤ) (j i : ℕ) : ℤ :=
  pmulaccred1K4
    (x0 (32 * j + i)) (x0 (32 * j + 16 + i)) (y0 (32 * j + i)) (y0 (32 * j + 16 + i)) (t0 (16 * j + i))
    (x1 (32 * j + i)) (x1 (32 * j + 16 + i)) (y1 (32 * j + i)) (y1 (32 * j + 16 + i)) (t1 (16 * j + i))
    (x2 (32 * j + i)) (x2 (32 * j + 16 + i)) (y2 (32 * j + i)) (y2 (32 * j + 16 + i)) (t2 (16 * j + i))
    (x3 (32 * j + i)) (x3 (32 * j + 16 + i)) (y3 (32 * j + i)) (y3 (32 * j + 16 + i)) (t3 (16 * j + i))

/-- `MLKEM_BASEMUL_K4_SUBROUTINE_CORRECT`, which assumes the first factor's
coefficients at most `2^12` in magnitude, for four polynomials laid out as
`mlkem_basemul_k3_axiom`'s three are,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/mlkem_basemul_k4.ml#L2025 -/
theorem mlkem_basemul_k4_axiom (r : MlkemPoly)
    (a b : Std.Array MlkemPoly 4#usize) (bt : Std.Array MlkemMulCache 4#usize)
    (ha : ∀ k < 4, ∀ i < 256, |((a.val[k]!).val[i]!).val| ≤ 4096) :
    low.x86_64.mlkem_basemul_k4.mlkem_basemul_k4 r a b bt ⦃ r' => ∀ j < 8, ∀ i < 16,
      (r'.val[32 * j + i]!).val ≡ basemulLo4
        (coeff (a.val[0]!).val) (coeff (b.val[0]!).val) (coeff (bt.val[0]!).val)
        (coeff (a.val[1]!).val) (coeff (b.val[1]!).val) (coeff (bt.val[1]!).val)
        (coeff (a.val[2]!).val) (coeff (b.val[2]!).val) (coeff (bt.val[2]!).val)
        (coeff (a.val[3]!).val) (coeff (b.val[3]!).val) (coeff (bt.val[3]!).val) j i [ZMOD 3329] ∧
      (r'.val[32 * j + 16 + i]!).val ≡ basemulHi4
        (coeff (a.val[0]!).val) (coeff (b.val[0]!).val) (coeff (bt.val[0]!).val)
        (coeff (a.val[1]!).val) (coeff (b.val[1]!).val) (coeff (bt.val[1]!).val)
        (coeff (a.val[2]!).val) (coeff (b.val[2]!).val) (coeff (bt.val[2]!).val)
        (coeff (a.val[3]!).val) (coeff (b.val[3]!).val) (coeff (bt.val[3]!).val) j i [ZMOD 3329] ⦄ :=
  WP.spec_mono (mlkem_basemul_k4_generated r a b bt) fun r' ⟨h0, h1, h2⟩ j hj i hi => by
    have hb : ∀ k < 4, ∀ n < 256, |((a.val[k]!).val[n]!).bv.toInt| ≤ ((2 : ℕ) : ℤ) ^ 12 :=
      fun k hk n hn => le_of_le_of_eq (ha k hk n hn) (by norm_num)
    refine ⟨?_, ?_⟩
    · obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' j
      · have := h0 i hi t (by omega) (by and_intros <;> exact hb _ (by omega) _ (by omega))
        rw [show 32 * (2 * t) + i + 16 = 32 * (2 * t) + 16 + i by omega] at this
        simp only [basemulLo4, coeff, if_pos (show 2 * t % 2 = 0 by omega)]
        exact_mod_cast this
      · have := h1 i hi t (by omega) (by and_intros <;> exact hb _ (by omega) _ (by omega))
        rw [show 32 * (2 * t + 1) + i + 16 = 32 * (2 * t + 1) + 16 + i by omega] at this
        simp only [basemulLo4, coeff, if_neg (show ¬(2 * t + 1) % 2 = 0 by omega)]
        exact_mod_cast this
    · have := h2 i hi j hj (by and_intros <;> exact hb _ (by omega) _ (by omega))
      rw [show 32 * j + i + 16 = 32 * j + 16 + i by omega] at this
      simp only [basemulHi4, coeff]
      exact_mod_cast this

/-- `MLKEM_REDUCE_SUBROUTINE_CORRECT`, whose `rem` is the remainder in
`[0, 3329)`, as Lean's `%` on integers is, in rind's fork of s2n-bignum,
whose VEX constant loads `thirdparty/s2n-bignum/RIND.md` lists as changed,
from `mlkem_reduce_generated`, which `admin/hol-axioms` generates from its
statement. -/
theorem mlkem_reduce_axiom (a : MlkemPoly) :
    low.x86_64.mlkem_reduce.mlkem_reduce a ⦃ r => ∀ i < 256, (r.val[i]!).val = (a.val[i]!).val % 3329 ⦄ :=
  WP.spec_mono (mlkem_reduce_generated a) fun _ h i hi => h i hi

/-- `MLKEM_TOMONT_SUBROUTINE_CORRECT`, from `mlkem_tomont_generated`, which
`admin/hol-axioms` generates from its statement. -/
theorem mlkem_tomont_axiom (a : MlkemPoly) :
    low.x86_64.mlkem_tomont.mlkem_tomont a ⦃ r => ∀ i < 256,
      (r.val[i]!).val ≡ tomont3329 (coeff a.val) i [ZMOD 3329] ∧ |(r.val[i]!).val| ≤ 3328 ⦄ :=
  WP.spec_mono (mlkem_tomont_generated a) fun _ h i hi => h i hi

/-- A 16-bit word below `2 ^ 15` is its own signed value. -/
theorem toInt_of_lt {x : I16} (h : x.bv.toNat < 2 ^ 15) : x.val = (x.bv.toNat : ℤ) := by
  show x.bv.toInt = _
  rw [BitVec.toInt_eq_toNat_cond]
  split_ifs with h' <;> [rfl; omega]

/-- `MLKEM_FROMBYTES_SUBROUTINE_CORRECT`: the 384 bytes' 12-bit words, each
widened, in `unpermute_list`'s order, from `mlkem_frombytes_generated`, which
`admin/hol-axioms` generates from its statement, for the words the bytes encode. -/
theorem mlkem_frombytes_axiom (r : MlkemPoly) (a : Std.Array U8 384#usize) :
    low.x86_64.mlkem_frombytes.mlkem_frombytes r a ⦃ r' => ∀ i < 256,
      (r'.val[i]!).val = (((wordsOfNum 12 256 (leNat a.val))[avxUnorder i]! : ℕ) : ℤ) ⦄ :=
  WP.spec_mono (mlkem_frombytes_generated r a) fun r' h i hi => by
    have hu : avxUnorder i < 256 := by unfold avxUnorder; omega
    have hw := h ((wordsOfNum 12 256 (leNat a.val)).map (BitVec.ofNat 12))
      (by rw [map_toNat_ofNat_wordsOfNum]; exact leNat_eq_numOfWords _ 12 256 (by norm_num) (by simp))
      (by simp [wordsOfNum])
    have hd := numOfWords_eq_digit hw i
    rw [getElem!_map_of_lt _ _ (by simp; omega), getElem!_map_of_lt _ _ (by simp [unpermuteList_length]; omega),
      getElem!_map_of_lt _ _ (by simp [unpermuteList_length]; omega), unpermuteList_getElem! _ hi,
      getElem!_map_of_lt _ _ (by simp [wordsOfNum]; omega), wordsOfNum_getElem! _ _ _ hu] at hd
    rw [wordsOfNum_getElem! _ _ _ hu]
    have hb := (r'.val[i]!).bv.isLt
    have h12 : leNat a.val / 2 ^ (12 * avxUnorder i) % 2 ^ 12 < 2 ^ 12 := Nat.mod_lt _ (by norm_num)
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hd
    rw [toInt_of_lt (by omega)]
    omega

/-- A nonnegative `i16` is its bits' value. -/
theorem i16_nonneg (x : I16) (h : 0 ≤ x.val) : x.val = (x.bv.toNat : ℤ) := by
  have hc := BitVec.toInt_eq_toNat_cond x.bv
  have hl := x.bv.isLt
  change 0 ≤ x.bv.toInt at h
  change x.bv.toInt = _
  split_ifs at hc <;> omega

/-- `MLKEM_TOBYTES_SUBROUTINE_CORRECT`, which assumes coefficients in `[0, q)`:
their 12-bit words, packed in `permute_list`'s order,
thirdparty/s2n-bignum/x86/proofs/mlkem_tobytes.ml#L401 -/
theorem mlkem_tobytes_axiom (r : Std.Array U8 384#usize) (a : MlkemPoly)
    (ha : ∀ i < 256, 0 ≤ (a.val[i]!).val ∧ (a.val[i]!).val ≤ 3328) :
    low.x86_64.mlkem_tobytes.mlkem_tobytes r a ⦃ r' => leNat r'.val = numOfWords 12 (words (permuteList a.val)) ⦄ :=
  WP.spec_mono (mlkem_tobytes_generated r a) fun _ h => by
    have hl : ∀ i < 256, (a.val[i]!).bv.toNat < 3329 := by
      intro i hi
      obtain ⟨hn, hu⟩ := ha i hi
      rw [i16_nonneg _ hn] at hu
      omega
    have hw := h (a.val.map (·.bv)) (by simp [List.map_map, Function.comp_def]) (by simp)
      (by
        intro i hi
        simp at hi
        rw [getElem!_map_of_lt _ _ (by simp; omega)]
        exact hl i hi)
    rw [hw]
    congr 1
    simp only [permuteList, words, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro i hi
    have hu : avxOrder i < 256 := by
      rw [List.mem_range] at hi
      unfold avxOrder
      omega
    rw [getElem!_map_of_lt _ _ (by simp; omega), BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by have := hl _ hu; omega)

/-- `MLKEM_UNPACK_SUBROUTINE_CORRECT`: the coefficients in `unpermute_list`'s
order, from `mlkem_unpack_generated`, which `admin/hol-axioms` generates from
its statement, for the input's own words. -/
theorem mlkem_unpack_axiom (a : MlkemPoly) :
    low.x86_64.mlkem_unpack.mlkem_unpack a ⦃ r => ∀ i < 256, r.val[i]! = a.val[avxUnorder i]! ⦄ :=
  WP.spec_mono (mlkem_unpack_generated a) fun r h i hi => by
    have hu : avxUnorder i < 256 := by unfold avxUnorder; omega
    have hw := h (a.val.map (·.bv)) (by simp [List.map_map, Function.comp_def]) (by simp)
    have hd := numOfWords_eq_digit hw i
    rw [getElem!_map_of_lt _ _ (by simp; omega), getElem!_map_of_lt _ _ (by rw [unpermuteList_length]; omega),
      unpermuteList_getElem! _ hi, getElem!_map_of_lt _ _ (by simp; omega),
      Nat.mod_eq_of_lt (r.val[i]!).bv.isLt, Nat.mod_eq_of_lt (a.val[avxUnorder i]!).bv.isLt] at hd
    have hb := BitVec.eq_of_toNat_eq hd
    revert hb
    generalize r.val[i]! = x
    generalize a.val[avxUnorder i]! = y
    cases x; cases y; simp_all

/-- `MLKEM_REJ_UNIFORM_SUBROUTINE_CORRECT`, for an input a whole number of
12-byte blocks, as it requires, about the routine called with its table,
the precondition `admin/prove` checks: it returns how many coefficients it
kept and writes them, leaving the rest of `r` unspecified,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/mlkem_rej_uniform_VARIABLE_TIME.ml#L1075 -/
theorem mlkem_rej_uniform_vartime_unchecked_axiom (r : MlkemPoly) (input : Slice U8)
    (hlen : input.length % 12 = 0) :
    (do
      let t ← low.x86_64.mlkem.MLKEM_REJ_UNIFORM_TABLE
      low.x86_64.mlkem_rej_uniform_vartime.mlkem_rej_uniform_vartime_unchecked r input t) ⦃ res =>
      res.1.val = (rejOut input.val).length ∧
        ∀ i < (rejOut input.val).length, (res.2.val[i]!).val = (((rejOut input.val)[i]! : ℕ) : ℤ) ⦄ :=
  mlkem_rej_uniform_vartime_unchecked_generated r input hlen

/-- `mlkem_rej_uniform_vartime_unchecked_axiom` through the wrapper, whose assertions its hypotheses pass. -/
theorem mlkem_rej_uniform_vartime_axiom (r : MlkemPoly) (input : Slice U8)
    (hlen : input.length % 12 = 0) :
    (do
      let t ← low.x86_64.mlkem.MLKEM_REJ_UNIFORM_TABLE
      low.x86_64.mlkem_rej_uniform_vartime.mlkem_rej_uniform_vartime r input t) ⦃ res =>
      res.1.val = (rejOut input.val).length ∧
        ∀ i < (rejOut input.val).length, (res.2.val[i]!).val = (((rejOut input.val)[i]! : ℕ) : ℤ) ⦄ := by
  unfold low.x86_64.mlkem_rej_uniform_vartime.mlkem_rej_uniform_vartime
  have h : core.num.Usize.is_multiple_of input.len 12#usize = ok true := by
    simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of]
    simpa [Slice.len_val] using hlen
  simp only [h, bind_ok, massert, ↓reduceIte]
  exact mlkem_rej_uniform_vartime_unchecked_axiom r input hlen

/-! ## mlkem-native's contracts

Each assumes coefficients in `[0, q)`. Each theorem is about its routine
called with mlkem-native's table for it, which `admin/prove bytes` checks the
static is. `admin/prove` checks each wrapper is this one, which passes that
static:

```rust
pub(crate) fn mlkem_compress_d4(r: &mut [u8; 128], a: &MlkemPoly) {
    // SAFETY: `r` and `a` are the sizes the routine writes and reads, `a`'s
    // type and the table's make them 32-byte aligned for its aligned loads,
    // and `super::mlkem` calls this only with AVX2.
    unsafe {
        asm_call!(unsafe extern "sysv64" mlkem_poly_compress_d4_avx2_asm(r, a, &COMPRESS_D4_DATA))
    }
}

pub(crate) fn mlkem_compress_d5(r: &mut [u8; 160], a: &MlkemPoly) {
    // SAFETY: as for `mlkem_compress_d4`.
    unsafe {
        asm_call!(unsafe extern "sysv64" mlkem_poly_compress_d5_avx2_asm(r, a, &COMPRESS_D5_DATA))
    }
}

pub(crate) fn mlkem_compress_d10(r: &mut [u8; 320], a: &MlkemPoly) {
    // SAFETY: as for `mlkem_compress_d4`.
    unsafe {
        asm_call!(unsafe extern "sysv64" mlkem_poly_compress_d10_avx2_asm(r, a, &COMPRESS_D10_DATA))
    }
}

pub(crate) fn mlkem_compress_d11(r: &mut [u8; 352], a: &MlkemPoly) {
    // SAFETY: as for `mlkem_compress_d4`.
    unsafe {
        asm_call!(unsafe extern "sysv64" mlkem_poly_compress_d11_avx2_asm(r, a, &COMPRESS_D11_DATA))
    }
}

```
-/

private theorem compress_bounds (a : MlkemPoly)
    (ha : ∀ i < 256, 0 ≤ (a.val[i]!).val ∧ (a.val[i]!).val ≤ 3328) :
    ∀ i < 256, 0 ≤ ((a.val.map (fun x : I16 => x.bv))[i]!).toInt ∧ ((a.val.map (fun x : I16 => x.bv))[i]!).toInt ≤ 3328 := by
  intro i hi
  rw [getElem!_map_of_lt _ _ (by simp; omega)]
  exact ha i hi

/-- `MLKEM_POLY_COMPRESS_D4_SUBROUTINE_CORRECT`,
https://github.com/pq-code-package/mlkem-native/blob/4d69d6b0358e678e3a694ea1bb8404a41770f68e/proofs/hol_light/x86_64/proofs/mlkem_poly_compress_d4_avx2_asm.ml#L468 -/
theorem mlkem_compress_d4_axiom (r : Std.Array U8 128#usize) (a : MlkemPoly)
    (ha : ∀ i < 256, 0 ≤ (a.val[i]!).val ∧ (a.val[i]!).val ≤ 3328) :
    low.x86_64.mlkem_compress.mlkem_compress_d4 r a ⦃ r' =>
      leNat r'.val = numOfWords 4 ((words a.val).map (compressD 4)) ⦄ :=
  WP.spec_mono (mlkem_compress_d4_generated r a (by simp) (compress_bounds a ha)) fun _ h => by
    simpa only [words, List.map_map, Function.comp_def] using h

/-- `MLKEM_POLY_COMPRESS_D5_SUBROUTINE_CORRECT`,
https://github.com/pq-code-package/mlkem-native/blob/4d69d6b0358e678e3a694ea1bb8404a41770f68e/proofs/hol_light/x86_64/proofs/mlkem_poly_compress_d5_avx2_asm.ml#L739 -/
theorem mlkem_compress_d5_axiom (r : Std.Array U8 160#usize) (a : MlkemPoly)
    (ha : ∀ i < 256, 0 ≤ (a.val[i]!).val ∧ (a.val[i]!).val ≤ 3328) :
    low.x86_64.mlkem_compress.mlkem_compress_d5 r a ⦃ r' =>
      leNat r'.val = numOfWords 5 ((words a.val).map (compressD 5)) ⦄ :=
  WP.spec_mono (mlkem_compress_d5_generated r a (by simp) (compress_bounds a ha)) fun _ h => by
    simpa only [words, List.map_map, Function.comp_def] using h

/-- `MLKEM_POLY_COMPRESS_D10_SUBROUTINE_CORRECT`,
https://github.com/pq-code-package/mlkem-native/blob/4d69d6b0358e678e3a694ea1bb8404a41770f68e/proofs/hol_light/x86_64/proofs/mlkem_poly_compress_d10_avx2_asm.ml#L934 -/
theorem mlkem_compress_d10_axiom (r : Std.Array U8 320#usize) (a : MlkemPoly)
    (ha : ∀ i < 256, 0 ≤ (a.val[i]!).val ∧ (a.val[i]!).val ≤ 3328) :
    low.x86_64.mlkem_compress.mlkem_compress_d10 r a ⦃ r' =>
      leNat r'.val = numOfWords 10 ((words a.val).map (compressD 10)) ⦄ :=
  WP.spec_mono (mlkem_compress_d10_generated r a (by simp) (compress_bounds a ha)) fun _ h => by
    simpa only [words, List.map_map, Function.comp_def] using h

/-- `MLKEM_POLY_COMPRESS_D11_SUBROUTINE_CORRECT`,
https://github.com/pq-code-package/mlkem-native/blob/4d69d6b0358e678e3a694ea1bb8404a41770f68e/proofs/hol_light/x86_64/proofs/mlkem_poly_compress_d11_avx2_asm.ml#L1001 -/
theorem mlkem_compress_d11_axiom (r : Std.Array U8 352#usize) (a : MlkemPoly)
    (ha : ∀ i < 256, 0 ≤ (a.val[i]!).val ∧ (a.val[i]!).val ≤ 3328) :
    low.x86_64.mlkem_compress.mlkem_compress_d11 r a ⦃ r' =>
      leNat r'.val = numOfWords 11 ((words a.val).map (compressD 11)) ⦄ :=
  WP.spec_mono (mlkem_compress_d11_generated r a (by simp) (compress_bounds a ha)) fun _ h => by
    simpa only [words, List.map_map, Function.comp_def] using h

/-! ## rind's table is s2n-bignum's -/

theorem q_data_eq : (low.x86_64.mlkem.Q_DATA : Std.Array I16 624#usize).val.map (·.val) = qdataFull := by
  decide +kernel

/-! ## The layout -/

/-- `avx_unorder` is the layout the NTT writes. -/
theorem avxUnorder_eq : ∀ p < 256, avxUnorder p = avx2Layout p := by
  decide +kernel

/-- `avx_order` undoes the layout. -/
theorem avxOrder_layout : ∀ p < 256, avxOrder p < 256 ∧ avx2Layout (avxOrder p) = p := by
  decide +kernel

theorem avx2Layout_lt : ∀ p < 256, avx2Layout p < 256 := by
  decide +kernel

/-- `a` holds `F` in the AVX2 layout, each coefficient in `[lo, hi]`:
position `p` holds `F`'s coefficient `avx2Layout p`. -/
def LHolds (lo hi : ℤ) (a : List I16) (F : Polynomial) : Prop :=
  ∀ p < 256, lo ≤ (a[p]!).val ∧ (a[p]!).val ≤ hi ∧ (((a[p]!).val : ℤ) : Zq) = F[avx2Layout p]!

theorem LHolds.mono {lo hi lo' hi' : ℤ} {a : List I16} {F : Polynomial} (h : LHolds lo hi a F)
    (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : LHolds lo' hi' a F :=
  fun p hp => ⟨le_trans h1 (h p hp).1, le_trans (h p hp).2.1 h2, (h p hp).2.2⟩

/-! ## The routines in FIPS 203's terms -/

theorem cast_of_modEq {x y : ℤ} (h : x ≡ y [ZMOD 3329]) : (x : Zq) = (y : Zq) :=
  (ZMod.intCast_eq_intCast_iff x y 3329).2 h

/-- The polynomial `a`'s values are congruent to. -/
theorem poly_coeff (a : List I16) (F : Polynomial) (h : ∀ p < 256, ((a[p]!).val : Zq) = F[p]!) :
    poly (coeff a) = F := by
  ext i hi
  rw [← getElem!_pos (poly (coeff a)) i hi, ← getElem!_pos F i hi, poly_get _ _ hi]
  exact h i hi

theorem two_pow_16_unit : IsUnit ((2 : Zq) ^ 16) := ⟨⟨2 ^ 16, 169, by decide, by decide⟩, rfl⟩

/-- `NTTInv` is linear, here in the scaling the inverse NTT's Montgomery
factor needs. -/
theorem NTTInv_scale (f G : Polynomial) (h : ∀ p < 256, (2 : Zq) ^ 16 * f[p]! = G[p]!) (k : ℕ) (hk : k < 256) :
    (2 : Zq) ^ 16 * (NTTInv f)[k]! = (NTTInv G)[k]! := by
  apply two_pow_16_unit.mul_left_cancel
  rw [← inverse_sum f k hk, ← inverse_sum G k hk, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := bitRev_lt j (Finset.mem_range.1 hj)
  have : k % 2 < 2 := Nat.mod_lt _ (by norm_num)
  rw [← h _ (by omega)]
  ring

theorem run_avx2 {α : Type} (hv : HasAvx2) (f : Option low.x86_64.cpu.HaveAvx2 → Result α)
    (g : Result α) (hg : ∀ t, f (some t) = g) :
    (do let o ← low.x86_64.cpu.HaveAvx2.check; f o) = g := by
  obtain ⟨t, ht⟩ := hv
  rw [ht, bind_ok, hg]

/-- With AVX2, the rejection sampling wrapper runs s2n-bignum's routine with its table. -/
theorem mlkem_rej_uniform_vartime_spec (hv : HasAvx2) (r : MlkemPoly) (input : Slice U8)
    (hlen : input.length % 12 = 0) :
    low.x86_64.mlkem.mlkem_rej_uniform_vartime r input ⦃ res =>
      res.1.val = (rejOut input.val).length ∧
        ∀ i < (rejOut input.val).length, (res.2.val[i]!).val = (((rejOut input.val)[i]! : ℕ) : ℤ) ⦄ := by
  obtain ⟨t, ht⟩ := hv
  unfold low.x86_64.mlkem.mlkem_rej_uniform_vartime
  simp only [ht, bind_ok]
  exact mlkem_rej_uniform_vartime_axiom r input hlen

/-- `mlkem_ntt` is FIPS 203's `NTT`, of coefficients below `2 ^ 13` in
magnitude in FIPS 203's order, written in the AVX2 layout. -/
theorem mlkem_ntt_spec (hv : HasAvx2) (a : MlkemPoly) (F : Polynomial)
    (h : Holds (-8191) 8191 256 a.val F) :
    low.x86_64.mlkem.mlkem_ntt a ⦃ r => LHolds (-23594) 23594 r.val (NTT F) ⦄ := by
  obtain ⟨t, ht⟩ := hv
  unfold low.x86_64.mlkem.mlkem_ntt
  simp only [ht, bind_ok]
  apply WP.spec_mono (mlkem_ntt_axiom a _ q_data_eq (fun i hi => abs_le.2 ⟨(h i hi).1, (h i hi).2.1⟩))
  intro r hr p hp
  obtain ⟨hc, hb⟩ := hr p hp
  refine ⟨(abs_le.1 hb).1, (abs_le.1 hb).2, ?_⟩
  rw [cast_of_modEq hc, avx2ForwardNtt_eq _ _ hp, poly_coeff a.val F (fun q hq => (h q hq).2.2)]

/-- `G` times `2 ^ -16`. -/
def unscale (G : Polynomial) : Polynomial := Vector.ofFn fun i => ((inverseMod : ℤ) : Zq) * G[i]

theorem unscale_get (G : Polynomial) (p : ℕ) (hp : p < 256) :
    (unscale G)[p]! = ((inverseMod : ℤ) : Zq) * G[p]! := by
  rw [getElem!_pos _ p hp, getElem!_pos G p hp]
  simp [unscale]

/-- `mlkem_intt` is FIPS 203's `NTTInv` of `G`, of coefficients `G` times
`2 ^ -16` in the AVX2 layout, written in FIPS 203's order. -/
theorem mlkem_intt_spec (hv : HasAvx2) (a : MlkemPoly) (G : Polynomial)
    (h : ∀ p < 256, 2 ^ 16 * ((a.val[p]!).val : Zq) = G[avx2Layout p]!) :
    low.x86_64.mlkem.mlkem_intt a ⦃ r => Holds (-26631) 26631 256 r.val (NTTInv G) ⦄ := by
  obtain ⟨t, ht⟩ := hv
  unfold low.x86_64.mlkem.mlkem_intt
  simp only [ht, bind_ok]
  apply WP.spec_mono (mlkem_intt_axiom a _ q_data_eq)
  intro r hr p hp
  obtain ⟨hc, hb⟩ := hr p hp
  refine ⟨(abs_le.1 hb).1, (abs_le.1 hb).2, ?_⟩
  have hu : ∀ q < 256, ((coeff a.val q : ℤ) : Zq) = (unscale G)[avx2Layout q]! := by
    intro q hq
    rw [unscale_get _ _ (avx2Layout_lt q hq), ← h q hq, ← mul_assoc, mul_comm ((inverseMod : ℤ) : Zq),
      inverseMod_eq, one_mul]
    rfl
  rw [cast_of_modEq hc, avx2InverseNtt_eq _ _ hu p hp]
  refine NTTInv_scale _ G (fun q hq => ?_) p hp
  rw [unscale_get _ _ hq, ← mul_assoc, inverseMod_eq, one_mul]

/-- `t` is `F`'s mulcache in the AVX2 layout: entry `16 * j + i` is the
coefficient at position `32 * j + 16 + i` times the root `MultiplyNTTs`
multiplies its pair by, negated in odd blocks. -/
def CacheHolds (t : List I16) (F : Polynomial) : Prop :=
  ∀ j < 8, ∀ i < 16, ((t[16 * j + i]!).val : Zq) =
    (-1) ^ (j % 2) * (F[avx2Layout (32 * j + 16 + i)]! * ζ ^ (2 * bitRev 7 (avx2Layout (32 * j + i) / 2) + 1))

theorem mlkem_mulcache_compute_spec (hv : HasAvx2) (x : MlkemMulCache) (a : MlkemPoly)
    (F : Polynomial) (h : ∀ p < 256, ((a.val[p]!).val : Zq) = F[avx2Layout p]!) :
    low.x86_64.mlkem.mlkem_mulcache_compute x a ⦃ r => CacheHolds r.val F ⦄ := by
  obtain ⟨t, ht⟩ := hv
  unfold low.x86_64.mlkem.mlkem_mulcache_compute
  simp only [ht, bind_ok]
  apply WP.spec_mono (mlkem_mulcache_compute_axiom x a _ q_data_eq)
  intro r hr j hj i hi
  rw [cast_of_modEq (hr (16 * j + i) (by omega)).1]
  exact avx2Mulcache_eq (coeff a.val) F h j i hj hi

theorem add_get (f g : Polynomial) (p : ℕ) (hp : p < 256) : (f + g)[p]! = f[p]! + g[p]! := by
  rw [getElem!_pos (f + g) p hp, getElem!_pos f p hp, getElem!_pos g p hp]
  show (Vector.zipWith (· + ·) f g)[p] = _
  simp

theorem cache_avx2 (y : ℕ → ℤ) (Y : Polynomial) (hy : Avx2Holds y Y) (t : List I16) (ht : CacheHolds t Y)
    (j i : ℕ) (hj : j < 8) (hi : i < 16) :
    ((coeff t (16 * j + i) : ℤ) : Zq) = avx2Mulcache y (16 * j + i) := by
  rw [avx2Mulcache_eq y Y hy j i hj hi]
  exact ht j hj i hi

/-- `mlkem_basemul_k3` is the scalar product of three pairs of polynomials in
the NTT domain, `MultiplyNTTs` summed, times `2 ^ -16`, in the AVX2 layout:
each first factor's coefficients at most `2 ^ 12` in magnitude, and each second
factor's mulcache beside it. -/
theorem mlkem_basemul_k3_spec (hv : HasAvx2) (r : MlkemPoly)
    (a b : Std.Array MlkemPoly 3#usize) (bt : Std.Array MlkemMulCache 3#usize)
    (X Y : ℕ → Polynomial) (ha : ∀ k < 3, ∀ i < 256, |((a.val[k]!).val[i]!).val| ≤ 4096)
    (hX : ∀ k < 3, Avx2Holds (coeff (a.val[k]!).val) (X k))
    (hY : ∀ k < 3, Avx2Holds (coeff (b.val[k]!).val) (Y k))
    (hT : ∀ k < 3, CacheHolds (bt.val[k]!).val (Y k)) :
    low.x86_64.mlkem.mlkem_basemul_k3 r a b bt ⦃ r' => ∀ p < 256,
      (2 : Zq) ^ 16 * ((r'.val[p]!).val : Zq) =
        (MultiplyNTTs (X 0) (Y 0) + MultiplyNTTs (X 1) (Y 1) + MultiplyNTTs (X 2) (Y 2))[avx2Layout p]! ⦄ := by
  obtain ⟨t, ht⟩ := hv
  unfold low.x86_64.mlkem.mlkem_basemul_k3
  simp only [ht, bind_ok]
  apply WP.spec_mono (mlkem_basemul_k3_axiom r a b bt ha)
  intro r' hr p hp
  have hx0 := hX 0 (by omega)
  have hx1 := hX 1 (by omega)
  have hx2 := hX 2 (by omega)
  have hy0 := hY 0 (by omega)
  have hy1 := hY 1 (by omega)
  have hy2 := hY 2 (by omega)
  have ht0 := cache_avx2 _ _ hy0 _ (hT 0 (by omega))
  have ht1 := cache_avx2 _ _ hy1 _ (hT 1 (by omega))
  have ht2 := cache_avx2 _ _ hy2 _ (hT 2 (by omega))
  have hl := avx2Layout_lt p hp
  rw [add_get _ _ _ hl, add_get _ _ _ hl]
  obtain ⟨j, i, hj, hi, rfl | rfl⟩ : ∃ j i, j < 8 ∧ i < 16 ∧ (p = 32 * j + i ∨ p = 32 * j + 16 + i) :=
    ⟨p / 32, if p % 32 < 16 then p % 32 else p % 32 - 16, by omega, by split_ifs <;> omega,
      by split_ifs <;> omega⟩
  · rw [cast_of_modEq (hr j hj i hi).1, basemulLo]
    split_ifs with hj2
    · exact pmulaccred0K3_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx0 hy0 hx1 hy1 hx2 hy2 j i hj hi hj2
        (ht0 j i hj hi) (ht1 j i hj hi) (ht2 j i hj hi)
    · exact pmulaccred0OddK3_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx0 hy0 hx1 hy1 hx2 hy2 j i hj hi (by omega)
        (ht0 j i hj hi) (ht1 j i hj hi) (ht2 j i hj hi)
  · rw [cast_of_modEq (hr j hj i hi).2, basemulHi]
    exact pmulaccred1K3_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx0 hy0 hx1 hy1 hx2 hy2 j i hj hi

/-- `mlkem_basemul_k2` is `mlkem_basemul_k3_spec`'s scalar product, of two pairs. -/
theorem mlkem_basemul_k2_spec (hv : HasAvx2) (r : MlkemPoly)
    (a b : Std.Array MlkemPoly 2#usize) (bt : Std.Array MlkemMulCache 2#usize)
    (X Y : ℕ → Polynomial) (ha : ∀ k < 2, ∀ i < 256, |((a.val[k]!).val[i]!).val| ≤ 4096)
    (hX : ∀ k < 2, Avx2Holds (coeff (a.val[k]!).val) (X k))
    (hY : ∀ k < 2, Avx2Holds (coeff (b.val[k]!).val) (Y k))
    (hT : ∀ k < 2, CacheHolds (bt.val[k]!).val (Y k)) :
    low.x86_64.mlkem.mlkem_basemul_k2 r a b bt ⦃ r' => ∀ p < 256,
      (2 : Zq) ^ 16 * ((r'.val[p]!).val : Zq) =
        (MultiplyNTTs (X 0) (Y 0) + MultiplyNTTs (X 1) (Y 1))[avx2Layout p]! ⦄ := by
  obtain ⟨t, ht⟩ := hv
  unfold low.x86_64.mlkem.mlkem_basemul_k2
  simp only [ht, bind_ok]
  apply WP.spec_mono (mlkem_basemul_k2_axiom r a b bt ha)
  intro r' hr p hp
  have hx0 := hX 0 (by omega)
  have hx1 := hX 1 (by omega)
  have hy0 := hY 0 (by omega)
  have hy1 := hY 1 (by omega)
  have ht0 := cache_avx2 _ _ hy0 _ (hT 0 (by omega))
  have ht1 := cache_avx2 _ _ hy1 _ (hT 1 (by omega))
  have hl := avx2Layout_lt p hp
  rw [add_get _ _ _ hl]
  obtain ⟨j, i, hj, hi, rfl | rfl⟩ : ∃ j i, j < 8 ∧ i < 16 ∧ (p = 32 * j + i ∨ p = 32 * j + 16 + i) :=
    ⟨p / 32, if p % 32 < 16 then p % 32 else p % 32 - 16, by omega, by split_ifs <;> omega,
      by split_ifs <;> omega⟩
  · rw [cast_of_modEq (hr j hj i hi).1, basemulLo2]
    split_ifs with hj2
    · exact pmulaccred0K2_eq _ _ _ _ _ _ _ _ _ _ hx0 hy0 hx1 hy1 j i hj hi hj2
        (ht0 j i hj hi) (ht1 j i hj hi)
    · exact pmulaccred0OddK2_eq _ _ _ _ _ _ _ _ _ _ hx0 hy0 hx1 hy1 j i hj hi (by omega)
        (ht0 j i hj hi) (ht1 j i hj hi)
  · rw [cast_of_modEq (hr j hj i hi).2, basemulHi2]
    exact pmulaccred1K2_eq _ _ _ _ _ _ _ _ _ _ hx0 hy0 hx1 hy1 j i hj hi

/-- `mlkem_basemul_k4` is `mlkem_basemul_k3_spec`'s scalar product, of four pairs. -/
theorem mlkem_basemul_k4_spec (hv : HasAvx2) (r : MlkemPoly)
    (a b : Std.Array MlkemPoly 4#usize) (bt : Std.Array MlkemMulCache 4#usize)
    (X Y : ℕ → Polynomial) (ha : ∀ k < 4, ∀ i < 256, |((a.val[k]!).val[i]!).val| ≤ 4096)
    (hX : ∀ k < 4, Avx2Holds (coeff (a.val[k]!).val) (X k))
    (hY : ∀ k < 4, Avx2Holds (coeff (b.val[k]!).val) (Y k))
    (hT : ∀ k < 4, CacheHolds (bt.val[k]!).val (Y k)) :
    low.x86_64.mlkem.mlkem_basemul_k4 r a b bt ⦃ r' => ∀ p < 256,
      (2 : Zq) ^ 16 * ((r'.val[p]!).val : Zq) =
        (MultiplyNTTs (X 0) (Y 0) + MultiplyNTTs (X 1) (Y 1) + MultiplyNTTs (X 2) (Y 2) +
          MultiplyNTTs (X 3) (Y 3))[avx2Layout p]! ⦄ := by
  obtain ⟨t, ht⟩ := hv
  unfold low.x86_64.mlkem.mlkem_basemul_k4
  simp only [ht, bind_ok]
  apply WP.spec_mono (mlkem_basemul_k4_axiom r a b bt ha)
  intro r' hr p hp
  have hx0 := hX 0 (by omega)
  have hx1 := hX 1 (by omega)
  have hx2 := hX 2 (by omega)
  have hx3 := hX 3 (by omega)
  have hy0 := hY 0 (by omega)
  have hy1 := hY 1 (by omega)
  have hy2 := hY 2 (by omega)
  have hy3 := hY 3 (by omega)
  have ht0 := cache_avx2 _ _ hy0 _ (hT 0 (by omega))
  have ht1 := cache_avx2 _ _ hy1 _ (hT 1 (by omega))
  have ht2 := cache_avx2 _ _ hy2 _ (hT 2 (by omega))
  have ht3 := cache_avx2 _ _ hy3 _ (hT 3 (by omega))
  have hl := avx2Layout_lt p hp
  rw [add_get _ _ _ hl, add_get _ _ _ hl, add_get _ _ _ hl]
  obtain ⟨j, i, hj, hi, rfl | rfl⟩ : ∃ j i, j < 8 ∧ i < 16 ∧ (p = 32 * j + i ∨ p = 32 * j + 16 + i) :=
    ⟨p / 32, if p % 32 < 16 then p % 32 else p % 32 - 16, by omega, by split_ifs <;> omega,
      by split_ifs <;> omega⟩
  · rw [cast_of_modEq (hr j hj i hi).1, basemulLo4]
    split_ifs with hj2
    · exact pmulaccred0K4_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx0 hy0 hx1 hy1 hx2 hy2 hx3 hy3
        j i hj hi hj2 (ht0 j i hj hi) (ht1 j i hj hi) (ht2 j i hj hi) (ht3 j i hj hi)
    · exact pmulaccred0OddK4_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx0 hy0 hx1 hy1 hx2 hy2 hx3 hy3
        j i hj hi (by omega) (ht0 j i hj hi) (ht1 j i hj hi) (ht2 j i hj hi) (ht3 j i hj hi)
  · rw [cast_of_modEq (hr j hj i hi).2, basemulHi4]
    exact pmulaccred1K4_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx0 hy0 hx1 hy1 hx2 hy2 hx3 hy3 j i hj hi

/-- `mlkem_reduce` reduces each coefficient into `[0, q)`, keeping it modulo `q`. -/
theorem mlkem_reduce_spec (hv : HasAvx2) (a : MlkemPoly) :
    low.x86_64.mlkem.mlkem_reduce a ⦃ r => ∀ p < 256, 0 ≤ (r.val[p]!).val ∧ (r.val[p]!).val ≤ 3328 ∧
      (((r.val[p]!).val : ℤ) : Zq) = (((a.val[p]!).val : ℤ) : Zq) ⦄ := by
  obtain ⟨t, ht⟩ := hv
  unfold low.x86_64.mlkem.mlkem_reduce
  simp only [ht, bind_ok]
  apply WP.spec_mono (mlkem_reduce_axiom a)
  intro r hr p hp
  rw [hr p hp, cast_rem]
  exact ⟨Int.emod_nonneg _ (by norm_num), by
    have := Int.emod_lt_of_pos (a.val[p]!).val (by norm_num : (0 : ℤ) < 3329); omega, rfl⟩

/-- `mlkem_tomont` multiplies each coefficient by `2 ^ 16`, modulo `q`. -/
theorem mlkem_tomont_spec (hv : HasAvx2) (a : MlkemPoly) :
    low.x86_64.mlkem.mlkem_tomont a ⦃ r => ∀ p < 256, -3328 ≤ (r.val[p]!).val ∧ (r.val[p]!).val ≤ 3328 ∧
      (((r.val[p]!).val : ℤ) : Zq) = 2 ^ 16 * (((a.val[p]!).val : ℤ) : Zq) ⦄ := by
  obtain ⟨t, ht⟩ := hv
  unfold low.x86_64.mlkem.mlkem_tomont
  simp only [ht, bind_ok]
  apply WP.spec_mono (mlkem_tomont_axiom a)
  intro r hr p hp
  obtain ⟨hc, hb⟩ := hr p hp
  refine ⟨(abs_le.1 hb).1, (abs_le.1 hb).2, ?_⟩
  rw [cast_of_modEq hc, tomont3329_eq]
  rfl

/-- `mlkem_unpack` moves a polynomial in FIPS 203's order into the AVX2
layout. -/
theorem mlkem_unpack_spec (hv : HasAvx2) (a : MlkemPoly) (lo hi : ℤ) (F : Polynomial)
    (h : Holds lo hi 256 a.val F) :
    low.x86_64.mlkem.mlkem_unpack a ⦃ r => LHolds lo hi r.val F ⦄ := by
  obtain ⟨t, ht⟩ := hv
  unfold low.x86_64.mlkem.mlkem_unpack
  simp only [ht, bind_ok]
  apply WP.spec_mono (mlkem_unpack_axiom a)
  intro r hr p hp
  rw [hr p hp, avxUnorder_eq p hp]
  exact h _ (avx2Layout_lt p hp)

/-- A byte string whose packing is `l`'s, bit for bit. -/
theorem bits_of_leNat (n : ℕ) (r : List U8) (hr : r.length = n) (N : ℕ) (h : leNat r = N) (k : ℕ) :
    bit (toVec n r hr) k = N.testBit k := by
  rw [bit_toVec, ← h, leNat_testBit]

/-- `mlkem_frombytes` unpacks each coefficient of FIPS 203's `ByteDecode_12`
as its raw 12-bit field into the AVX2 layout: in `[0, 4096)`, so congruent to
the spec's modulo `q` but not yet reduced, which the `mlkem_reduce` after it
does. -/
theorem mlkem_frombytes_spec (hv : HasAvx2) (r : MlkemPoly) (a : Std.Array U8 384#usize) :
    low.x86_64.mlkem.mlkem_frombytes r a ⦃ r' =>
      LHolds 0 4095 r'.val (ByteDecode (toVec (32 * 12) a.val a.property) (by omega)) ⦄ := by
  obtain ⟨t, ht⟩ := hv
  unfold low.x86_64.mlkem.mlkem_frombytes
  simp only [ht, bind_ok]
  apply WP.spec_mono (mlkem_frombytes_axiom r a)
  intro r' hr p hp
  have hq := avx2Layout_lt p hp
  have hw : (wordsOfNum 12 256 (leNat a.val))[avx2Layout p]! =
      leNat a.val / 2 ^ (12 * avx2Layout p) % 2 ^ 12 := by
    rw [wordsOfNum, getElem!_pos _ _ (by simpa using hq)]
    simp
  rw [hr p hp, avxUnorder_eq p hp, hw]
  have hlt : leNat a.val / 2 ^ (12 * avx2Layout p) % 2 ^ 12 < 2 ^ 12 := Nat.mod_lt _ (by positivity)
  refine ⟨by positivity, by norm_num at hlt ⊢; omega, ?_⟩
  rw [ByteDecode_get _ _ _ hq]
  have hsum : (∑ j : Fin 12, (bit (toVec (32 * 12) a.val a.property) (avx2Layout p * 12 + j)).toNat * 2 ^ j.val) =
      leNat a.val / 2 ^ (12 * avx2Layout p) % 2 ^ 12 := by
    rw [mod_two_pow_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [bit_toVec, Nat.testBit_div_two_pow, leNat_testBit, Nat.mul_comm (avx2Layout p), Nat.add_comm]
  rw [hsum]
  simp [m]
  rfl

/-- The words of coefficients in `[0, q)` in the AVX2 layout, in
`permute_list`'s order, are FIPS 203's coefficients' values. -/
theorem words_permute (a : MlkemPoly) (F : Polynomial) (h : LHolds 0 3328 a.val F)
    (p : ℕ) (hp : p < 256) : (words (permuteList a.val))[p]! = (F[p]!).val := by
  obtain ⟨ho, hl⟩ := avxOrder_layout p hp
  obtain ⟨h0, h1, hF⟩ := h _ ho
  rw [hl] at hF
  have hlen : p < (permuteList a.val).length := by simp [permuteList, hp]
  have hlen' : avxOrder p < a.val.length := by simp [ho]
  rw [words, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen,
    Option.map_some, Option.getD_some]
  simp only [permuteList, List.getElem_map, List.getElem_range]
  rw [← hF, i16_nonneg _ h0, Int.cast_natCast, ZMod.val_natCast]
  have := i16_nonneg _ h0
  exact (Nat.mod_eq_of_lt (show _ < 3329 by omega)).symm

/-- `mlkem_tobytes` is FIPS 203's `ByteEncode_12`, of coefficients in `[0, q)`
in the AVX2 layout. -/
theorem mlkem_tobytes_spec (hv : HasAvx2) (r : Std.Array U8 384#usize) (a : MlkemPoly)
    (F : Polynomial) (h : LHolds 0 3328 a.val F) :
    low.x86_64.mlkem.mlkem_tobytes r a ⦃ r' =>
      toVec (32 * 12) r'.val r'.property = ByteEncode 12 F ⦄ := by
  obtain ⟨t, ht⟩ := hv
  unfold low.x86_64.mlkem.mlkem_tobytes
  simp only [ht, bind_ok]
  apply WP.spec_mono (mlkem_tobytes_axiom r a (fun i hi => ⟨(h i hi).1, (h i hi).2.1⟩))
  intro r' hr'
  exact byteEncode12_of_words F _ (words_permute a F h) _
    (fun k _ => bits_of_leNat _ r'.val r'.property _ hr' k)

/-- The words of coefficients in `[0, q)` are their values in `Zq`. -/
theorem words_getElem (a : MlkemPoly) (F : Polynomial) (h : Holds 0 3328 256 a.val F)
    (p : ℕ) (hp : p < 256) : (words a.val)[p]! = (F[p]!).val := by
  obtain ⟨h0, h1, hF⟩ := h p hp
  have hlen : p < a.val.length := by simp [hp]
  rw [words, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen,
    Option.map_some, Option.getD_some, ← hF, ← getElem!_pos a.val p hlen, i16_nonneg _ h0,
    Int.cast_natCast, ZMod.val_natCast]
  have := i16_nonneg _ h0
  exact (Nat.mod_eq_of_lt (show _ < 3329 by omega)).symm

theorem compress_words (d : ℕ) (a : MlkemPoly) (F : Polynomial)
    (h : Holds 0 3328 256 a.val F) (p : ℕ) (hp : p < 256) :
    ((words a.val).map (compressD d))[p]! = compressD d (F[p]!).val := by
  have hlen : p < (words a.val).length := by simp [words, hp]
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen,
    Option.map_some, Option.getD_some, ← getElem!_pos _ p hlen, words_getElem a F h p hp]

/-- `mlkem_compress_d10` is FIPS 203's `ByteEncode_10(Compress_10(F))`, of
coefficients in `[0, q)` in FIPS 203's order. -/
theorem mlkem_compress_d10_spec (hv : HasAvx2) (r : Std.Array U8 320#usize) (a : MlkemPoly)
    (F : Polynomial) (h : Holds 0 3328 256 a.val F) :
    low.x86_64.mlkem.mlkem_compress_d10 r a ⦃ r' =>
      toVec (32 * 10) r'.val r'.property = ByteEncode 10 (Polynomial.Compress 10 F) ⦄ := by
  obtain ⟨t, ht⟩ := hv
  unfold low.x86_64.mlkem.mlkem_compress_d10
  simp only [ht, bind_ok]
  apply WP.spec_mono (mlkem_compress_d10_axiom r a fun i hi => ⟨(h i hi).1, (h i hi).2.1⟩)
  intro r' hr'
  exact byteEncode_compress_of_words 10 (by omega) F _ (compress_words 10 a F h) _
    (fun k _ => bits_of_leNat _ r'.val r'.property _ hr' k)

/-- `mlkem_compress_d4` is FIPS 203's `ByteEncode_4(Compress_4(F))`, of
coefficients in `[0, q)` in FIPS 203's order. -/
theorem mlkem_compress_d4_spec (hv : HasAvx2) (r : Std.Array U8 128#usize) (a : MlkemPoly)
    (F : Polynomial) (h : Holds 0 3328 256 a.val F) :
    low.x86_64.mlkem.mlkem_compress_d4 r a ⦃ r' =>
      toVec (32 * 4) r'.val r'.property = ByteEncode 4 (Polynomial.Compress 4 F) ⦄ := by
  obtain ⟨t, ht⟩ := hv
  unfold low.x86_64.mlkem.mlkem_compress_d4
  simp only [ht, bind_ok]
  apply WP.spec_mono (mlkem_compress_d4_axiom r a fun i hi => ⟨(h i hi).1, (h i hi).2.1⟩)
  intro r' hr'
  exact byteEncode_compress_of_words 4 (by omega) F _ (compress_words 4 a F h) _
    (fun k _ => bits_of_leNat _ r'.val r'.property _ hr' k)

/-- `mlkem_compress_d5` is FIPS 203's `ByteEncode_5(Compress_5(F))`, of
coefficients in `[0, q)` in FIPS 203's order. -/
theorem mlkem_compress_d5_spec (hv : HasAvx2) (r : Std.Array U8 160#usize) (a : MlkemPoly)
    (F : Polynomial) (h : Holds 0 3328 256 a.val F) :
    low.x86_64.mlkem.mlkem_compress_d5 r a ⦃ r' =>
      toVec (32 * 5) r'.val r'.property = ByteEncode 5 (Polynomial.Compress 5 F) ⦄ := by
  obtain ⟨t, ht⟩ := hv
  unfold low.x86_64.mlkem.mlkem_compress_d5
  simp only [ht, bind_ok]
  apply WP.spec_mono (mlkem_compress_d5_axiom r a fun i hi => ⟨(h i hi).1, (h i hi).2.1⟩)
  intro r' hr'
  exact byteEncode_compress_of_words 5 (by omega) F _ (compress_words 5 a F h) _
    (fun k _ => bits_of_leNat _ r'.val r'.property _ hr' k)

/-- `mlkem_compress_d11` is FIPS 203's `ByteEncode_11(Compress_11(F))`, of
coefficients in `[0, q)` in FIPS 203's order. -/
theorem mlkem_compress_d11_spec (hv : HasAvx2) (r : Std.Array U8 352#usize) (a : MlkemPoly)
    (F : Polynomial) (h : Holds 0 3328 256 a.val F) :
    low.x86_64.mlkem.mlkem_compress_d11 r a ⦃ r' =>
      toVec (32 * 11) r'.val r'.property = ByteEncode 11 (Polynomial.Compress 11 F) ⦄ := by
  obtain ⟨t, ht⟩ := hv
  unfold low.x86_64.mlkem.mlkem_compress_d11
  simp only [ht, bind_ok]
  apply WP.spec_mono (mlkem_compress_d11_axiom r a fun i hi => ⟨(h i hi).1, (h i hi).2.1⟩)
  intro r' hr'
  exact byteEncode_compress_of_words 11 (by omega) F _ (compress_words 11 a F h) _
    (fun k _ => bits_of_leNat _ r'.val r'.property _ hr' k)

end MlKemRoutines

end rind.x86_64
