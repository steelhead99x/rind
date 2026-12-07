module
public import Rind.X86_64.MlKemRoutines
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec Spec Spec.MLKEM rind.spec.mlkem rind.spec.s2n

/-!
# ML-KEM's routines on x86_64, as both targets' proofs take them

`MlKemPoly` and the proofs above it are written once, here, and `admin/prove`
writes aarch64's copies. Each states a routine through this file's names,
which `Rind.Aarch64.MlKemLayout` gives aarch64's meaning: a polynomial in the
NTT domain sits in memory in `lay`'s order, which on x86_64 is the AVX2
layout, and the routines run where `Simd` holds, here where
`HaveAvx2::check` finds AVX2. ML-KEM-768's key generation runs rind's
arithmetic where `NoVgKeyPair` holds, here where the CPU lacks the AVX-512
that pyca/verified-garbage's key generation takes, and a rank-4 matrix's
sampling asks the CPU for AVX-512 too (`Probes8x`), a hypothesis aarch64's
copies drop.
-/

namespace rind.x86_64

namespace MlKemLayout

open MlKemCoding MlKemRoutines
open low.generic.mlkem (MlkemPoly MlkemMulCache)

/-- What the CPU needs for the routines below: AVX2. -/
def Simd : Prop := HasAvx2

/-- pyca/verified-garbage's key generation and decapsulation do not run here:
their CPU check finds no token. -/
def NoVgKeyPair : Prop := low.x86_64.mlkem768_vg.KeyPair.check = ok none

/-- The CPU probe for AVX-512 answers, as `sample_ntt` asks it for a rank-4
matrix: the eight-way sampler runs where it finds the features, and the
four-way one on each half where it does not. -/
def Probes8x (k : ℕ) : Prop := k = 4 → ∃ o, low.x86_64.cpu.HaveAvx512ForMlKem.check = ok o

/-- The NTT-domain coefficient memory slot `p` holds, in the AVX2 layout: a
map from slots to FIPS 203's indices, not the reverse. -/
def lay (p : ℕ) : ℕ := avx2Layout p

theorem lay_lt : ∀ p < 256, lay p < 256 := avx2Layout_lt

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

/-- `t` is `F`'s mulcache, as `mlkem_mulcache_compute` writes it. -/
abbrev CacheHolds := MlKemRoutines.CacheHolds

theorem CacheHolds.congr {t t' : List I16} {F : Polynomial} (h : ∀ i < 128, (t[i]!).val = (t'[i]!).val)
    (ht : CacheHolds t F) : CacheHolds t' F := fun j hj i hi => by rw [← h (16 * j + i) (by omega)]; exact ht j hj i hi

theorem add_get (f g : Polynomial) (p : ℕ) (hp : p < 256) : (f + g)[p]! = f[p]! + g[p]! :=
  MlKemRoutines.add_get f g p hp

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
theorem poly_ntt_spec (hv : Simd) (a : MlkemPoly) (F : Polynomial)
    (h : Holds (-8191) 8191 256 a.val F) :
    low.x86_64.mlkem.mlkem_ntt a ⦃ r => NHolds (-23594) 23594 r.val (NTT F) ⦄ :=
  mlkem_ntt_spec hv a F h

/-- `mlkem_intt` is FIPS 203's `NTTInv` of `G`, of coefficients `G` times `2 ^ -16`. -/
theorem poly_intt_spec (hv : Simd) (a : MlkemPoly) (G : Polynomial) (h : NMont a.val G) :
    low.x86_64.mlkem.mlkem_intt a ⦃ r => Holds (-26631) 26631 256 r.val (NTTInv G) ⦄ :=
  mlkem_intt_spec hv a G h

theorem poly_mulcache_spec (hv : Simd) (x : MlkemMulCache) (a : MlkemPoly)
    (F : Polynomial) (h : NCongr a.val F) :
    low.x86_64.mlkem.mlkem_mulcache_compute x a ⦃ r => CacheHolds r.val F ⦄ :=
  mlkem_mulcache_compute_spec hv x a F h

/-- `mlkem_basemul_k2` is the scalar product of two pairs of polynomials in
the NTT domain, `MultiplyNTTs` summed, times `2 ^ -16`: each first factor's
coefficients at most `2 ^ 12` in magnitude, and each second factor's mulcache
beside it. -/
theorem poly_basemul2_spec (hv : Simd) (r : MlkemPoly)
    (a b : Std.Array MlkemPoly 2#usize) (bt : Std.Array MlkemMulCache 2#usize)
    (X Y : ℕ → Polynomial) (ha : ∀ k < 2, ∀ i < 256, |((a.val[k]!).val[i]!).val| ≤ 4096)
    (hX : ∀ k < 2, NCongr (a.val[k]!).val (X k)) (hY : ∀ k < 2, NCongr (b.val[k]!).val (Y k))
    (hT : ∀ k < 2, CacheHolds (bt.val[k]!).val (Y k)) :
    low.x86_64.mlkem.mlkem_basemul_k2 r a b bt ⦃ r' => NMont r'.val (dot 2 X Y) ⦄ :=
  mlkem_basemul_k2_spec hv r a b bt X Y ha hX hY hT

/-- `mlkem_basemul_k3`, of three pairs, as `poly_basemul2_spec` states. -/
theorem poly_basemul3_spec (hv : Simd) (r : MlkemPoly)
    (a b : Std.Array MlkemPoly 3#usize) (bt : Std.Array MlkemMulCache 3#usize)
    (X Y : ℕ → Polynomial) (ha : ∀ k < 3, ∀ i < 256, |((a.val[k]!).val[i]!).val| ≤ 4096)
    (hX : ∀ k < 3, NCongr (a.val[k]!).val (X k)) (hY : ∀ k < 3, NCongr (b.val[k]!).val (Y k))
    (hT : ∀ k < 3, CacheHolds (bt.val[k]!).val (Y k)) :
    low.x86_64.mlkem.mlkem_basemul_k3 r a b bt ⦃ r' => NMont r'.val (dot 3 X Y) ⦄ :=
  mlkem_basemul_k3_spec hv r a b bt X Y ha hX hY hT

/-- `mlkem_basemul_k4`, of four pairs, as `poly_basemul2_spec` states. -/
theorem poly_basemul4_spec (hv : Simd) (r : MlkemPoly)
    (a b : Std.Array MlkemPoly 4#usize) (bt : Std.Array MlkemMulCache 4#usize)
    (X Y : ℕ → Polynomial) (ha : ∀ k < 4, ∀ i < 256, |((a.val[k]!).val[i]!).val| ≤ 4096)
    (hX : ∀ k < 4, NCongr (a.val[k]!).val (X k)) (hY : ∀ k < 4, NCongr (b.val[k]!).val (Y k))
    (hT : ∀ k < 4, CacheHolds (bt.val[k]!).val (Y k)) :
    low.x86_64.mlkem.mlkem_basemul_k4 r a b bt ⦃ r' => NMont r'.val (dot 4 X Y) ⦄ :=
  mlkem_basemul_k4_spec hv r a b bt X Y ha hX hY hT

/-- `mlkem_reduce` reduces each coefficient into `[0, q)`, keeping it modulo `q`. -/
theorem poly_reduce_spec (hv : Simd) (a : MlkemPoly) :
    low.x86_64.mlkem.mlkem_reduce a ⦃ r => ∀ p < 256, 0 ≤ (r.val[p]!).val ∧ (r.val[p]!).val ≤ 3328 ∧
      (((r.val[p]!).val : ℤ) : Zq) = (((a.val[p]!).val : ℤ) : Zq) ⦄ :=
  mlkem_reduce_spec hv a

/-- `mlkem_tomont` multiplies by `2 ^ 16`, keeping the NTT domain's order. -/
theorem poly_tomont_spec (hv : Simd) (a : MlkemPoly) (G : Polynomial) (h : NMont a.val G) :
    low.x86_64.mlkem.mlkem_tomont a ⦃ r => NHolds (-3328) 3328 r.val G ⦄ :=
  WP.spec_mono (mlkem_tomont_spec hv a) fun _ hr p hp =>
    ⟨(hr p hp).1, (hr p hp).2.1, by rw [(hr p hp).2.2]; exact h p hp⟩

/-- `mlkem_frombytes` is FIPS 203's `ByteDecode_12`, each coefficient its raw
12-bit field, not yet reduced. -/
theorem poly_frombytes_spec (hv : Simd) (r : MlkemPoly) (a : Std.Array U8 384#usize) :
    low.x86_64.mlkem.mlkem_frombytes r a ⦃ r' => NHolds 0 4095 r'.val (decode12 a) ⦄ :=
  mlkem_frombytes_spec hv r a

/-- `mlkem_tobytes` is FIPS 203's `ByteEncode_12`, of coefficients in `[0, q)`. -/
theorem poly_tobytes_spec (hv : Simd) (r : Std.Array U8 384#usize) (a : MlkemPoly) (F : Polynomial)
    (h : NHolds 0 3328 a.val F) :
    low.x86_64.mlkem.mlkem_tobytes r a ⦃ r' =>
      toVec (32 * 12) r'.val r'.property = ByteEncode 12 F ⦄ :=
  mlkem_tobytes_spec hv r a F h

/-- `mlkem_unpack` moves a sampled polynomial into the NTT domain's order. -/
theorem poly_unpack_spec (hv : Simd) (a : MlkemPoly) (lo hi : ℤ) (F : Polynomial)
    (h : Holds lo hi 256 a.val F) :
    low.x86_64.mlkem.mlkem_unpack a ⦃ r => NHolds lo hi r.val F ⦄ :=
  mlkem_unpack_spec hv a lo hi F h

theorem poly_compress_d10_spec (hv : Simd) (r : Std.Array U8 320#usize) (a : MlkemPoly)
    (F : Polynomial) (h : Holds 0 3328 256 a.val F) :
    low.x86_64.mlkem.mlkem_compress_d10 r a ⦃ r' =>
      toVec (32 * 10) r'.val r'.property = ByteEncode 10 (Polynomial.Compress 10 F) ⦄ :=
  mlkem_compress_d10_spec hv r a F h

theorem poly_compress_d4_spec (hv : Simd) (r : Std.Array U8 128#usize) (a : MlkemPoly)
    (F : Polynomial) (h : Holds 0 3328 256 a.val F) :
    low.x86_64.mlkem.mlkem_compress_d4 r a ⦃ r' =>
      toVec (32 * 4) r'.val r'.property = ByteEncode 4 (Polynomial.Compress 4 F) ⦄ :=
  mlkem_compress_d4_spec hv r a F h

theorem poly_compress_d11_spec (hv : Simd) (r : Std.Array U8 352#usize) (a : MlkemPoly)
    (F : Polynomial) (h : Holds 0 3328 256 a.val F) :
    low.x86_64.mlkem.mlkem_compress_d11 r a ⦃ r' =>
      toVec (32 * 11) r'.val r'.property = ByteEncode 11 (Polynomial.Compress 11 F) ⦄ :=
  mlkem_compress_d11_spec hv r a F h

theorem poly_compress_d5_spec (hv : Simd) (r : Std.Array U8 160#usize) (a : MlkemPoly)
    (F : Polynomial) (h : Holds 0 3328 256 a.val F) :
    low.x86_64.mlkem.mlkem_compress_d5 r a ⦃ r' =>
      toVec (32 * 5) r'.val r'.property = ByteEncode 5 (Polynomial.Compress 5 F) ⦄ :=
  mlkem_compress_d5_spec hv r a F h

/-- Rejection sampling of a whole number of 24-byte blocks: it returns how
many coefficients it kept and writes them. -/
theorem poly_rej_spec (hv : Simd) (r : MlkemPoly) (input : Slice U8) (hlen : input.length % 24 = 0) :
    low.x86_64.mlkem.mlkem_rej_uniform_vartime r input ⦃ res =>
      res.1.val = (rejOut input.val).length ∧
        ∀ i < (rejOut input.val).length, (res.2.val[i]!).val = (((rejOut input.val)[i]! : ℕ) : ℤ) ⦄ :=
  mlkem_rej_uniform_vartime_axiom hv r input (by omega)

end MlKemLayout

end rind.x86_64
