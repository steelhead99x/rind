module
public import Rind.Portable.MlKemPortableBytes
public import Rind.Portable.MlKemGeneric
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec Spec Spec.MLKEM rind.spec.mlkem rind.spec.s2n rind.portable.mlkem

/-!
# Portable ML-KEM polynomial operations in FIPS 203 order

The shared construction uses the same bounds on every backend. The portable
Rust NTTs give tighter bounds, and the products and encodings already use
the standard's order. No CPU probes or layout conversions are needed.
-/

namespace rind.portable

namespace MlKemLayout

open MlKemCoding MlKemRoutines
export MlKemRoutines (add_get)
open low.generic.mlkem (MlkemPoly MlkemMulCache)

/-- The portable routines have no CPU requirements. -/
def Simd : Prop := True

/-- pyca/verified-garbage's routines never run on the portable backend, so
nothing is asked of the CPU. -/
def KeyPairProbe (_ : ℕ) : Prop := True

@[inherit_doc KeyPairProbe]
def EncapsProbe (_ : ℕ) : Prop := True

/-- pyca/verified-garbage's encapsulation does not run at any rank. -/
def NoEncaps (_ : ℕ) : Prop := True

theorem keyPair_check (_ : KeyPairProbe 3) : ∃ o, low.generic.mlkem768_vg.KeyPair.check = ok o := ⟨none, rfl⟩

theorem encaps_check (_ : EncapsProbe 3) : ∃ o, low.generic.mlkem768_vg.Encaps.check = ok o := ⟨none, rfl⟩

theorem noEncaps_iff : NoEncaps 3 ↔ low.generic.mlkem768_vg.Encaps.check = ok none :=
  ⟨fun _ => rfl, fun _ => trivial⟩

theorem keyPairProbe_of_ne {k : ℕ} (_ : k ≠ 3) : KeyPairProbe k := trivial

theorem encapsProbe_of_ne {k : ℕ} (_ : k ≠ 3) : EncapsProbe k := trivial

theorem noEncaps_of_ne {k : ℕ} (_ : k ≠ 3) : NoEncaps k := trivial

/-- The NTT-domain coefficient memory slot `p` holds: FIPS 203's own order. -/
def lay (p : ℕ) : ℕ := p

theorem lay_lt : ∀ p < 256, lay p < 256 := fun _ h => h

/-- `a` holds `F` in the NTT domain's order, each coefficient in `[lo, hi]`. -/
def NHolds (lo hi : ℤ) (a : List I16) (F : Polynomial) : Prop :=
  ∀ p < 256, lo ≤ (a[p]!).val ∧ (a[p]!).val ≤ hi ∧ (((a[p]!).val : ℤ) : Zq) = F[lay p]!

/-- `a`'s values are congruent to `F`'s coefficients, in the NTT domain's order. -/
def NCongr (a : List I16) (F : Polynomial) : Prop := ∀ p < 256, (((a[p]!).val : ℤ) : Zq) = F[lay p]!

/-- `a`'s values times Montgomery's factor `2 ^ 16` are `F`'s coefficients,
in the NTT domain's order. -/
def NMont (a : List I16) (F : Polynomial) : Prop :=
  ∀ p < 256, (2 : Zq) ^ 16 * (((a[p]!).val : ℤ) : Zq) = F[lay p]!

theorem NHolds.mono {lo hi lo' hi' : ℤ} {a : List I16} {F : Polynomial} (h : NHolds lo hi a F)
    (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : NHolds lo' hi' a F :=
  fun p hp => ⟨le_trans h1 (h p hp).1, le_trans (h p hp).2.1 h2, (h p hp).2.2⟩

theorem NHolds.ncongr {lo hi : ℤ} {a : List I16} {F : Polynomial} (h : NHolds lo hi a F) : NCongr a F :=
  fun p hp => (h p hp).2.2

/-- On portable, the NTT domain's order is FIPS 203's. -/
theorem nholds_iff {lo hi : ℤ} {a : List I16} {F : Polynomial} : NHolds lo hi a F ↔ Holds lo hi 256 a F :=
  Iff.rfl

/-- `t` is `F`'s mulcache, as `mlkem_mulcache_compute` writes it. -/
abbrev CacheHolds := MlKemPortable.CacheHolds

theorem CacheHolds.congr {t t' : List I16} {F : Polynomial} (h : ∀ i < 128, (t[i]!).val = (t'[i]!).val)
    (ht : CacheHolds t F) : CacheHolds t' F := fun i hi => by rw [← h i hi]; exact ht i hi

/-- The scalar product of `n` polynomials' NTTs, as FIPS 203 sums it. -/
def dot : ℕ → (ℕ → Polynomial) → (ℕ → Polynomial) → Polynomial
  | 0, _, _ => Polynomial.zero
  | 1, X, Y => MultiplyNTTs (X 0) (Y 0)
  | n + 2, X, Y => dot (n + 1) X Y + MultiplyNTTs (X (n + 1)) (Y (n + 1))

/-- The 12-bit decoding of 384 bytes. -/
abbrev decode12 (b : Std.Array U8 384#usize) : Polynomial :=
  ByteDecode (toVec (32 * 12) b.val b.property) (by omega)

/-! ## The routines -/

/-- `mlkem_ntt` is FIPS 203's `NTT`, of coefficients below `2 ^ 13` in magnitude. -/
theorem poly_ntt_spec (_ : Simd) (a : MlkemPoly) (F : Polynomial)
    (h : Holds (-8191) 8191 256 a.val F) :
    low.generic.mlkem_poly.mlkem_ntt a ⦃ r => NHolds (-23594) 23594 r.val (NTT F) ⦄ :=
  WP.spec_mono (MlKemPortable.mlkem_ntt_spec a F h) fun _ hr p hp =>
    ⟨le_trans (by norm_num) (hr p hp).1, le_trans (hr p hp).2.1 (by norm_num), (hr p hp).2.2⟩

/-- `mlkem_intt` is FIPS 203's `NTTInv` of `G`, of coefficients `G` times `2 ^ -16`. -/
theorem poly_intt_spec (_ : Simd) (a : MlkemPoly) (G : Polynomial) (h : NMont a.val G) :
    low.generic.mlkem_poly.mlkem_intt a ⦃ r => Holds (-26631) 26631 256 r.val (NTTInv G) ⦄ :=
  WP.spec_mono (MlKemPortable.mlkem_intt_spec a G h) fun _ hr p hp =>
    ⟨le_trans (by norm_num) (hr p hp).1, le_trans (hr p hp).2.1 (by norm_num), (hr p hp).2.2⟩

theorem poly_mulcache_spec (_ : Simd) (x : MlkemMulCache) (a : MlkemPoly)
    (F : Polynomial) (h : NCongr a.val F) :
    low.generic.mlkem_poly.mlkem_mulcache_compute x a ⦃ r => CacheHolds r.val F ⦄ :=
  MlKemPortable.mlkem_mulcache_compute_spec x a F h

/-- `mlkem_basemul_k2` is the scalar product of two pairs of polynomials in
the NTT domain, `MultiplyNTTs` summed, times `2 ^ -16`: each first factor's
coefficients at most `2 ^ 12` in magnitude, and each second factor's mulcache
beside it. -/
theorem poly_basemul2_spec (_ : Simd) (r : MlkemPoly)
    (a b : Std.Array MlkemPoly 2#usize) (bt : Std.Array MlkemMulCache 2#usize)
    (X Y : ℕ → Polynomial) (ha : ∀ k < 2, ∀ i < 256, |((a.val[k]!).val[i]!).val| ≤ 4096)
    (hX : ∀ k < 2, NCongr (a.val[k]!).val (X k)) (hY : ∀ k < 2, NCongr (b.val[k]!).val (Y k))
    (hT : ∀ k < 2, CacheHolds (bt.val[k]!).val (Y k)) :
    low.generic.mlkem_poly.mlkem_basemul_k2 r a b bt ⦃ r' => NMont r'.val (dot 2 X Y) ⦄ :=
  MlKemPortable.mlkem_basemul_k2_spec r a b bt X Y ha hX hY hT

/-- `mlkem_basemul_k3`, of three pairs, as `poly_basemul2_spec` states. -/
theorem poly_basemul3_spec (_ : Simd) (r : MlkemPoly)
    (a b : Std.Array MlkemPoly 3#usize) (bt : Std.Array MlkemMulCache 3#usize)
    (X Y : ℕ → Polynomial) (ha : ∀ k < 3, ∀ i < 256, |((a.val[k]!).val[i]!).val| ≤ 4096)
    (hX : ∀ k < 3, NCongr (a.val[k]!).val (X k)) (hY : ∀ k < 3, NCongr (b.val[k]!).val (Y k))
    (hT : ∀ k < 3, CacheHolds (bt.val[k]!).val (Y k)) :
    low.generic.mlkem_poly.mlkem_basemul_k3 r a b bt ⦃ r' => NMont r'.val (dot 3 X Y) ⦄ :=
  MlKemPortable.mlkem_basemul_k3_spec r a b bt X Y ha hX hY hT

/-- `mlkem_basemul_k4`, of four pairs, as `poly_basemul2_spec` states. -/
theorem poly_basemul4_spec (_ : Simd) (r : MlkemPoly)
    (a b : Std.Array MlkemPoly 4#usize) (bt : Std.Array MlkemMulCache 4#usize)
    (X Y : ℕ → Polynomial) (ha : ∀ k < 4, ∀ i < 256, |((a.val[k]!).val[i]!).val| ≤ 4096)
    (hX : ∀ k < 4, NCongr (a.val[k]!).val (X k)) (hY : ∀ k < 4, NCongr (b.val[k]!).val (Y k))
    (hT : ∀ k < 4, CacheHolds (bt.val[k]!).val (Y k)) :
    low.generic.mlkem_poly.mlkem_basemul_k4 r a b bt ⦃ r' => NMont r'.val (dot 4 X Y) ⦄ :=
  MlKemPortable.mlkem_basemul_k4_spec r a b bt X Y ha hX hY hT

/-- `mlkem_reduce` reduces each coefficient into `[0, q)`, keeping it modulo `q`. -/
theorem poly_reduce_spec (_ : Simd) (a : MlkemPoly) :
    low.generic.mlkem_poly.mlkem_reduce a ⦃ r => ∀ p < 256, 0 ≤ (r.val[p]!).val ∧ (r.val[p]!).val ≤ 3328 ∧
      (((r.val[p]!).val : ℤ) : Zq) = (((a.val[p]!).val : ℤ) : Zq) ⦄ :=
  MlKemPortable.mlkem_reduce_spec a

/-- `mlkem_tomont` multiplies by `2 ^ 16`, keeping the NTT domain's order. -/
theorem poly_tomont_spec (_ : Simd) (a : MlkemPoly) (G : Polynomial) (h : NMont a.val G) :
    low.generic.mlkem_poly.mlkem_tomont a ⦃ r => NHolds (-3328) 3328 r.val G ⦄ :=
  WP.spec_mono (MlKemPortable.mlkem_tomont_spec a) fun _ hr p hp =>
    ⟨(hr p hp).1, (hr p hp).2.1, by
      rw [(hr p hp).2.2, show (65536 : Zq) = 2 ^ 16 by decide]; exact h p hp⟩

/-- `mlkem_frombytes` is FIPS 203's `ByteDecode_12`, each coefficient its raw
12-bit field, not yet reduced. -/
theorem poly_frombytes_spec (_ : Simd) (r : MlkemPoly) (a : Std.Array U8 384#usize) :
    low.generic.mlkem.mlkem_frombytes r a ⦃ r' => NHolds 0 4095 r'.val (decode12 a) ⦄ :=
  MlKemGeneric.mlkem_frombytes_spec r a

/-- `mlkem_tobytes` is FIPS 203's `ByteEncode_12`, of coefficients in `[0, q)`. -/
theorem poly_tobytes_spec (_ : Simd) (r : Std.Array U8 384#usize) (a : MlkemPoly) (F : Polynomial)
    (h : NHolds 0 3328 a.val F) :
    low.generic.mlkem_poly.mlkem_tobytes r a ⦃ r' =>
      toVec (32 * 12) r'.val r'.property = ByteEncode 12 F ⦄ :=
  MlKemPortable.mlkem_tobytes_spec r a F h

/-- `mlkem_unpack` moves a sampled polynomial into the NTT domain's order,
which on portable is where it is. -/
theorem poly_unpack_spec (_ : Simd) (a : MlkemPoly) (lo hi : ℤ) (F : Polynomial)
    (h : Holds lo hi 256 a.val F) :
    low.generic.mlkem.mlkem_unpack a ⦃ r => NHolds lo hi r.val F ⦄ := by
  simp only [low.generic.mlkem.mlkem_unpack]
  exact (WP.spec_ok _).2 h

theorem poly_compress_d10_spec (_ : Simd) (r : Std.Array U8 320#usize) (a : MlkemPoly)
    (F : Polynomial) (h : Holds 0 3328 256 a.val F) :
    low.generic.mlkem.mlkem_compress_d10 r a ⦃ r' =>
      toVec (32 * 10) r'.val r'.property = ByteEncode 10 (Polynomial.Compress 10 F) ⦄ :=
  MlKemGeneric.mlkem_compress_d10_spec r a F h

theorem poly_compress_d4_spec (_ : Simd) (r : Std.Array U8 128#usize) (a : MlkemPoly)
    (F : Polynomial) (h : Holds 0 3328 256 a.val F) :
    low.generic.mlkem.mlkem_compress_d4 r a ⦃ r' =>
      toVec (32 * 4) r'.val r'.property = ByteEncode 4 (Polynomial.Compress 4 F) ⦄ :=
  MlKemGeneric.mlkem_compress_d4_spec r a F h

theorem poly_compress_d11_spec (_ : Simd) (r : Std.Array U8 352#usize) (a : MlkemPoly)
    (F : Polynomial) (h : Holds 0 3328 256 a.val F) :
    low.generic.mlkem.mlkem_compress_d11 r a ⦃ r' =>
      toVec (32 * 11) r'.val r'.property = ByteEncode 11 (Polynomial.Compress 11 F) ⦄ :=
  MlKemGeneric.mlkem_compress_d11_spec r a F h

theorem poly_compress_d5_spec (_ : Simd) (r : Std.Array U8 160#usize) (a : MlkemPoly)
    (F : Polynomial) (h : Holds 0 3328 256 a.val F) :
    low.generic.mlkem.mlkem_compress_d5 r a ⦃ r' =>
      toVec (32 * 5) r'.val r'.property = ByteEncode 5 (Polynomial.Compress 5 F) ⦄ :=
  MlKemGeneric.mlkem_compress_d5_spec r a F h

/-- Rejection sampling of a whole number of 24-byte blocks: it returns how
many coefficients it kept and writes them. -/
theorem poly_rej_spec (_ : Simd) (r : MlkemPoly) (input : Slice U8) (hlen : input.length % 24 = 0) :
    low.generic.mlkem_poly.mlkem_rej_uniform_vartime r input ⦃ res =>
      res.1.val = (rejOut input.val).length ∧
        ∀ i < (rejOut input.val).length, (res.2.val[i]!).val = (((rejOut input.val)[i]! : ℕ) : ℤ) ⦄ := by
  have hle : input.length ≤ Usize.max := input.property
  have hmax : Usize.max % 24 = 15 := by
    rw [Usize.max_def, Usize.numBits_def, UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  exact MlKemPortable.mlkem_rej_uniform_vartime_spec r input (by omega) (by omega)

end MlKemLayout

end rind.portable
