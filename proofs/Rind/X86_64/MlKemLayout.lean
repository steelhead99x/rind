module
public import Rind.X86_64.MlKemRoutines
public import Rind.X86_64.MlKemGeneric
public import Rind.X86_64.MlKemPortableBytes
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec Spec Spec.MLKEM rind.spec.mlkem rind.spec.s2n rind.x86_64.mlkem

/-!
# ML-KEM's routines on x86_64, as both targets' proofs take them

`MlKemPoly` and the proofs above it are written once, here, and `admin/prove`
writes aarch64's copies. Each states a routine through this file's names,
which `Rind.Aarch64.MlKemLayout` gives aarch64's meaning: a polynomial in the
NTT domain sits in memory in `lay`'s order, and the routines run where `Simd`
holds, here where `HaveAvx2::check` returns. Where it finds AVX2 the routines
are s2n-bignum's and mlkem-native's and `lay` is the AVX2 layout; where it
does not, they are `low::generic`'s Rust, which `MlKemPortable` proves, and
`lay` is FIPS 203's order. A rank-4 matrix's sampling asks the CPU for
AVX-512 too (`Probes8x`), a hypothesis aarch64's copies drop.
-/

namespace rind.x86_64

namespace MlKemLayout

open MlKemCoding MlKemRoutines
open low.generic.mlkem (MlkemPoly MlkemMulCache)

/-- What the CPU needs for the routines below: that `HaveAvx2::check`
returns, finding AVX2 or not. -/
def Simd : Prop := ∃ o, low.x86_64.cpu.HaveAvx2.check = ok o

/-- The CPU probe for AVX-512 answers, as `sample_ntt` asks it for a rank-4
matrix: the fused eight-way sampler runs where it finds AVX-512 with
VBMI/VBMI2, eight-way SHAKE128 squeezing where it has AVX-512 F+VL without
VBMI/VBMI2, and the four-way sampler on each half otherwise. -/
def Probes8x (k : ℕ) : Prop := k = 4 → ∃ o, low.x86_64.cpu.HaveAvx512ForMlKem.check = ok o

/-- The CPU probe for pyca/verified-garbage's key generation and
decapsulation answers, which rind asks for a rank-3 matrix. -/
def KeyPairProbe (k : ℕ) : Prop := k = 3 → ∃ o, low.x86_64.mlkem768_vg.KeyPair.check = ok o

/-- The CPU probe for pyca/verified-garbage's encapsulation answers, which
rind asks for a rank-3 matrix. -/
def EncapsProbe (k : ℕ) : Prop := k = 3 → ∃ o, low.x86_64.mlkem768_vg.Encaps.check = ok o

/-- pyca/verified-garbage's encapsulation does not run at rank `k`: it handles
only rank 3, and there its probe finds nothing. -/
def NoEncaps (k : ℕ) : Prop := k = 3 → low.x86_64.mlkem768_vg.Encaps.check = ok none

theorem keyPair_check (h : KeyPairProbe 3) : ∃ o, low.x86_64.mlkem768_vg.KeyPair.check = ok o := h rfl

theorem encaps_check (h : EncapsProbe 3) : ∃ o, low.x86_64.mlkem768_vg.Encaps.check = ok o := h rfl

theorem noEncaps_iff : NoEncaps 3 ↔ low.x86_64.mlkem768_vg.Encaps.check = ok none :=
  ⟨fun h => h rfl, fun h _ => h⟩

theorem keyPairProbe_of_ne {k : ℕ} (h : k ≠ 3) : KeyPairProbe k := fun h3 => absurd h3 h

theorem encapsProbe_of_ne {k : ℕ} (h : k ≠ 3) : EncapsProbe k := fun h3 => absurd h3 h

theorem noEncaps_of_ne {k : ℕ} (h : k ≠ 3) : NoEncaps k := fun h3 => absurd h3 h

theorem simd_cases (hv : Simd) : HasAvx2 ∨ low.x86_64.cpu.HaveAvx2.check = ok none := by
  obtain ⟨o, ho⟩ := hv
  cases o with
  | none => exact Or.inr ho
  | some t => exact Or.inl ⟨t, ho⟩

theorem not_avx2 (h : low.x86_64.cpu.HaveAvx2.check = ok none) : ¬ HasAvx2 := fun ⟨t, ht⟩ => by
  rw [h] at ht
  cases Result.ok_injective ht

open Classical in
/-- The NTT-domain coefficient memory slot `p` holds: with AVX2 the AVX2
layout, a map from slots to FIPS 203's indices, not the reverse, and without
it FIPS 203's order. -/
noncomputable def lay (p : ℕ) : ℕ := if HasAvx2 then avx2Layout p else p

theorem lay_avx2 (h : HasAvx2) (p : ℕ) : lay p = avx2Layout p := by simp [lay, h]

theorem lay_portable (h : ¬ HasAvx2) (p : ℕ) : lay p = p := by simp [lay, h]

theorem lay_lt : ∀ p < 256, lay p < 256 := fun p hp => by
  by_cases h : HasAvx2
  · rw [lay_avx2 h]; exact avx2Layout_lt p hp
  · rw [lay_portable h]; exact hp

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

/-- `t` is `F`'s mulcache, as `mlkem_mulcache_compute` writes it: s2n-bignum's
with AVX2, in its blocks, and the portable one without. -/
def CacheHolds (t : List I16) (F : Polynomial) : Prop :=
  (HasAvx2 → MlKemRoutines.CacheHolds t F) ∧ (¬ HasAvx2 → MlKemPortable.CacheHolds t F)

theorem CacheHolds.congr {t t' : List I16} {F : Polynomial} (h : ∀ i < 128, (t[i]!).val = (t'[i]!).val)
    (ht : CacheHolds t F) : CacheHolds t' F :=
  ⟨fun hv j hj i hi => by rw [← h (16 * j + i) (by omega)]; exact ht.1 hv j hj i hi,
    fun hv i hi => by rw [← h i hi]; exact ht.2 hv i hi⟩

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
    low.x86_64.mlkem.mlkem_ntt a ⦃ r => NHolds (-23594) 23594 r.val (NTT F) ⦄ := by
  rcases simd_cases hv with hc | hc
  · exact WP.spec_mono (mlkem_ntt_spec hc a F h) fun r hr p hp => by rw [lay_avx2 hc]; exact hr p hp
  · unfold low.x86_64.mlkem.mlkem_ntt
    simp only [hc, bind_ok]
    refine WP.spec_mono (MlKemPortable.mlkem_ntt_spec a F h) fun r hr p hp => ?_
    rw [lay_portable (not_avx2 hc)]
    exact ⟨le_trans (by norm_num) (hr p hp).1, le_trans (hr p hp).2.1 (by norm_num), (hr p hp).2.2⟩

/-- `mlkem_intt` is FIPS 203's `NTTInv` of `G`, of coefficients `G` times `2 ^ -16`. -/
theorem poly_intt_spec (hv : Simd) (a : MlkemPoly) (G : Polynomial) (h : NMont a.val G) :
    low.x86_64.mlkem.mlkem_intt a ⦃ r => Holds (-26631) 26631 256 r.val (NTTInv G) ⦄ := by
  rcases simd_cases hv with hc | hc
  · exact mlkem_intt_spec hc a G fun p hp => by rw [← lay_avx2 hc]; exact h p hp
  · unfold low.x86_64.mlkem.mlkem_intt
    simp only [hc, bind_ok]
    refine WP.spec_mono (MlKemPortable.mlkem_intt_spec a G fun p hp => ?_) fun r hr p hp =>
      ⟨le_trans (by norm_num) (hr p hp).1, le_trans (hr p hp).2.1 (by norm_num), (hr p hp).2.2⟩
    have := h p hp; rwa [lay_portable (not_avx2 hc)] at this

theorem poly_mulcache_spec (hv : Simd) (x : MlkemMulCache) (a : MlkemPoly)
    (F : Polynomial) (h : NCongr a.val F) :
    low.x86_64.mlkem.mlkem_mulcache_compute x a ⦃ r => CacheHolds r.val F ⦄ := by
  rcases simd_cases hv with hc | hc
  · exact WP.spec_mono (mlkem_mulcache_compute_spec hc x a F fun p hp => by rw [← lay_avx2 hc]; exact h p hp)
      fun r hr => ⟨fun _ => hr, fun hn => absurd hc hn⟩
  · unfold low.x86_64.mlkem.mlkem_mulcache_compute
    simp only [hc, bind_ok]
    exact WP.spec_mono (MlKemPortable.mlkem_mulcache_compute_spec x a F fun p hp => by
      have := h p hp; rwa [lay_portable (not_avx2 hc)] at this)
      fun r hr => ⟨fun ha => absurd ha (not_avx2 hc), fun _ => hr⟩

/-- `mlkem_basemul_k2` is the scalar product of two pairs of polynomials in
the NTT domain, `MultiplyNTTs` summed, times `2 ^ -16`: each first factor's
coefficients at most `2 ^ 12` in magnitude, and each second factor's mulcache
beside it. -/
theorem poly_basemul2_spec (hv : Simd) (r : MlkemPoly)
    (a b : Std.Array MlkemPoly 2#usize) (bt : Std.Array MlkemMulCache 2#usize)
    (X Y : ℕ → Polynomial) (ha : ∀ k < 2, ∀ i < 256, |((a.val[k]!).val[i]!).val| ≤ 4096)
    (hX : ∀ k < 2, NCongr (a.val[k]!).val (X k)) (hY : ∀ k < 2, NCongr (b.val[k]!).val (Y k))
    (hT : ∀ k < 2, CacheHolds (bt.val[k]!).val (Y k)) :
    low.x86_64.mlkem.mlkem_basemul_k2 r a b bt ⦃ r' => NMont r'.val (dot 2 X Y) ⦄ := by
  rcases simd_cases hv with hc | hc
  · refine WP.spec_mono (mlkem_basemul_k2_spec hc r a b bt X Y ha
      (fun k hk p hp => by rw [← lay_avx2 hc]; exact hX k hk p hp)
      (fun k hk p hp => by rw [← lay_avx2 hc]; exact hY k hk p hp) fun k hk => (hT k hk).1 hc) ?_
    intro r' hr p hp
    rw [lay_avx2 hc]
    exact hr p hp
  · have hn := not_avx2 hc
    unfold low.x86_64.mlkem.mlkem_basemul_k2
    simp only [hc, bind_ok]
    refine WP.spec_mono (MlKemPortable.mlkem_basemul_k2_spec r a b bt X Y ha
      (fun k hk p hp => by have := hX k hk p hp; rwa [lay_portable hn] at this)
      (fun k hk p hp => by have := hY k hk p hp; rwa [lay_portable hn] at this) fun k hk => (hT k hk).2 hn) ?_
    intro r' hr p hp
    rw [lay_portable hn]
    exact hr p hp


/-- `mlkem_basemul_k3`, of three pairs, as `poly_basemul2_spec` states. -/
theorem poly_basemul3_spec (hv : Simd) (r : MlkemPoly)
    (a b : Std.Array MlkemPoly 3#usize) (bt : Std.Array MlkemMulCache 3#usize)
    (X Y : ℕ → Polynomial) (ha : ∀ k < 3, ∀ i < 256, |((a.val[k]!).val[i]!).val| ≤ 4096)
    (hX : ∀ k < 3, NCongr (a.val[k]!).val (X k)) (hY : ∀ k < 3, NCongr (b.val[k]!).val (Y k))
    (hT : ∀ k < 3, CacheHolds (bt.val[k]!).val (Y k)) :
    low.x86_64.mlkem.mlkem_basemul_k3 r a b bt ⦃ r' => NMont r'.val (dot 3 X Y) ⦄ := by
  rcases simd_cases hv with hc | hc
  · refine WP.spec_mono (mlkem_basemul_k3_spec hc r a b bt X Y ha
      (fun k hk p hp => by rw [← lay_avx2 hc]; exact hX k hk p hp)
      (fun k hk p hp => by rw [← lay_avx2 hc]; exact hY k hk p hp) fun k hk => (hT k hk).1 hc) ?_
    intro r' hr p hp
    rw [lay_avx2 hc]
    exact hr p hp
  · have hn := not_avx2 hc
    unfold low.x86_64.mlkem.mlkem_basemul_k3
    simp only [hc, bind_ok]
    refine WP.spec_mono (MlKemPortable.mlkem_basemul_k3_spec r a b bt X Y ha
      (fun k hk p hp => by have := hX k hk p hp; rwa [lay_portable hn] at this)
      (fun k hk p hp => by have := hY k hk p hp; rwa [lay_portable hn] at this) fun k hk => (hT k hk).2 hn) ?_
    intro r' hr p hp
    rw [lay_portable hn]
    exact hr p hp


/-- `mlkem_basemul_k4`, of four pairs, as `poly_basemul2_spec` states. -/
theorem poly_basemul4_spec (hv : Simd) (r : MlkemPoly)
    (a b : Std.Array MlkemPoly 4#usize) (bt : Std.Array MlkemMulCache 4#usize)
    (X Y : ℕ → Polynomial) (ha : ∀ k < 4, ∀ i < 256, |((a.val[k]!).val[i]!).val| ≤ 4096)
    (hX : ∀ k < 4, NCongr (a.val[k]!).val (X k)) (hY : ∀ k < 4, NCongr (b.val[k]!).val (Y k))
    (hT : ∀ k < 4, CacheHolds (bt.val[k]!).val (Y k)) :
    low.x86_64.mlkem.mlkem_basemul_k4 r a b bt ⦃ r' => NMont r'.val (dot 4 X Y) ⦄ := by
  rcases simd_cases hv with hc | hc
  · refine WP.spec_mono (mlkem_basemul_k4_spec hc r a b bt X Y ha
      (fun k hk p hp => by rw [← lay_avx2 hc]; exact hX k hk p hp)
      (fun k hk p hp => by rw [← lay_avx2 hc]; exact hY k hk p hp) fun k hk => (hT k hk).1 hc) ?_
    intro r' hr p hp
    rw [lay_avx2 hc]
    exact hr p hp
  · have hn := not_avx2 hc
    unfold low.x86_64.mlkem.mlkem_basemul_k4
    simp only [hc, bind_ok]
    refine WP.spec_mono (MlKemPortable.mlkem_basemul_k4_spec r a b bt X Y ha
      (fun k hk p hp => by have := hX k hk p hp; rwa [lay_portable hn] at this)
      (fun k hk p hp => by have := hY k hk p hp; rwa [lay_portable hn] at this) fun k hk => (hT k hk).2 hn) ?_
    intro r' hr p hp
    rw [lay_portable hn]
    exact hr p hp

/-- `mlkem_reduce` reduces each coefficient into `[0, q)`, keeping it modulo `q`. -/
theorem poly_reduce_spec (hv : Simd) (a : MlkemPoly) :
    low.x86_64.mlkem.mlkem_reduce a ⦃ r => ∀ p < 256, 0 ≤ (r.val[p]!).val ∧ (r.val[p]!).val ≤ 3328 ∧
      (((r.val[p]!).val : ℤ) : Zq) = (((a.val[p]!).val : ℤ) : Zq) ⦄ := by
  rcases simd_cases hv with hc | hc
  · exact mlkem_reduce_spec hc a
  · exact WP.spec_mono (MlKemPortable.mlkem_reduce_fallback_spec a hc) fun r hr p hp => hr p hp

/-- `mlkem_tomont` multiplies by `2 ^ 16`, keeping the NTT domain's order. -/
theorem poly_tomont_spec (hv : Simd) (a : MlkemPoly) (G : Polynomial) (h : NMont a.val G) :
    low.x86_64.mlkem.mlkem_tomont a ⦃ r => NHolds (-3328) 3328 r.val G ⦄ := by
  rcases simd_cases hv with hc | hc
  · exact WP.spec_mono (mlkem_tomont_spec hc a) fun _ hr p hp =>
      ⟨(hr p hp).1, (hr p hp).2.1, by rw [(hr p hp).2.2]; exact h p hp⟩
  · exact WP.spec_mono (MlKemPortable.mlkem_tomont_fallback_spec a hc) fun _ hr p hp =>
      ⟨(hr p hp).1, (hr p hp).2.1, by
        rw [(hr p hp).2.2, show (65536 : Zq) = 2 ^ 16 by decide]; exact h p hp⟩

/-- `mlkem_frombytes` is FIPS 203's `ByteDecode_12`, each coefficient its raw
12-bit field, not yet reduced. -/
theorem poly_frombytes_spec (hv : Simd) (r : MlkemPoly) (a : Std.Array U8 384#usize) :
    low.x86_64.mlkem.mlkem_frombytes r a ⦃ r' => NHolds 0 4095 r'.val (decode12 a) ⦄ := by
  rcases simd_cases hv with hc | hc
  · exact WP.spec_mono (mlkem_frombytes_spec hc r a) fun r hr p hp => by rw [lay_avx2 hc]; exact hr p hp
  · unfold low.x86_64.mlkem.mlkem_frombytes
    simp only [hc, bind_ok]
    exact WP.spec_mono (MlKemGeneric.mlkem_frombytes_spec r a) fun r hr p hp => by
      rw [lay_portable (not_avx2 hc)]; exact hr p hp

/-- `mlkem_tobytes` is FIPS 203's `ByteEncode_12`, of coefficients in `[0, q)`. -/
theorem poly_tobytes_spec (hv : Simd) (r : Std.Array U8 384#usize) (a : MlkemPoly) (F : Polynomial)
    (h : NHolds 0 3328 a.val F) :
    low.x86_64.mlkem.mlkem_tobytes r a ⦃ r' =>
      toVec (32 * 12) r'.val r'.property = ByteEncode 12 F ⦄ := by
  rcases simd_cases hv with hc | hc
  · exact mlkem_tobytes_spec hc r a F fun p hp => by rw [← lay_avx2 hc]; exact h p hp
  · unfold low.x86_64.mlkem.mlkem_tobytes
    simp only [hc, bind_ok]
    exact MlKemPortable.mlkem_tobytes_spec r a F fun p hp => by
      have := h p hp; rwa [lay_portable (not_avx2 hc)] at this

/-- `mlkem_unpack` moves a sampled polynomial into the NTT domain's order. -/
theorem poly_unpack_spec (hv : Simd) (a : MlkemPoly) (lo hi : ℤ) (F : Polynomial)
    (h : Holds lo hi 256 a.val F) :
    low.x86_64.mlkem.mlkem_unpack a ⦃ r => NHolds lo hi r.val F ⦄ := by
  rcases simd_cases hv with hc | hc
  · exact WP.spec_mono (mlkem_unpack_spec hc a lo hi F h) fun r hr p hp => by rw [lay_avx2 hc]; exact hr p hp
  · unfold low.x86_64.mlkem.mlkem_unpack
    simp only [hc, bind_ok, low.generic.mlkem.mlkem_unpack, WP.spec_ok]
    intro p hp
    rw [lay_portable (not_avx2 hc)]
    exact h p hp

theorem poly_compress_d10_spec (hv : Simd) (r : Std.Array U8 320#usize) (a : MlkemPoly)
    (F : Polynomial) (h : Holds 0 3328 256 a.val F) :
    low.x86_64.mlkem.mlkem_compress_d10 r a ⦃ r' =>
      toVec (32 * 10) r'.val r'.property = ByteEncode 10 (Polynomial.Compress 10 F) ⦄ := by
  rcases simd_cases hv with hc | hc
  · exact mlkem_compress_d10_spec hc r a F h
  · unfold low.x86_64.mlkem.mlkem_compress_d10
    simp only [hc, bind_ok]
    exact MlKemGeneric.mlkem_compress_d10_spec r a F h

theorem poly_compress_d4_spec (hv : Simd) (r : Std.Array U8 128#usize) (a : MlkemPoly)
    (F : Polynomial) (h : Holds 0 3328 256 a.val F) :
    low.x86_64.mlkem.mlkem_compress_d4 r a ⦃ r' =>
      toVec (32 * 4) r'.val r'.property = ByteEncode 4 (Polynomial.Compress 4 F) ⦄ := by
  rcases simd_cases hv with hc | hc
  · exact mlkem_compress_d4_spec hc r a F h
  · unfold low.x86_64.mlkem.mlkem_compress_d4
    simp only [hc, bind_ok]
    exact MlKemGeneric.mlkem_compress_d4_spec r a F h

theorem poly_compress_d11_spec (hv : Simd) (r : Std.Array U8 352#usize) (a : MlkemPoly)
    (F : Polynomial) (h : Holds 0 3328 256 a.val F) :
    low.x86_64.mlkem.mlkem_compress_d11 r a ⦃ r' =>
      toVec (32 * 11) r'.val r'.property = ByteEncode 11 (Polynomial.Compress 11 F) ⦄ := by
  rcases simd_cases hv with hc | hc
  · exact mlkem_compress_d11_spec hc r a F h
  · unfold low.x86_64.mlkem.mlkem_compress_d11
    simp only [hc, bind_ok]
    exact MlKemGeneric.mlkem_compress_d11_spec r a F h

theorem poly_compress_d5_spec (hv : Simd) (r : Std.Array U8 160#usize) (a : MlkemPoly)
    (F : Polynomial) (h : Holds 0 3328 256 a.val F) :
    low.x86_64.mlkem.mlkem_compress_d5 r a ⦃ r' =>
      toVec (32 * 5) r'.val r'.property = ByteEncode 5 (Polynomial.Compress 5 F) ⦄ := by
  rcases simd_cases hv with hc | hc
  · exact mlkem_compress_d5_spec hc r a F h
  · unfold low.x86_64.mlkem.mlkem_compress_d5
    simp only [hc, bind_ok]
    exact MlKemGeneric.mlkem_compress_d5_spec r a F h

/-- Rejection sampling of a whole number of 24-byte blocks: it returns how
many coefficients it kept and writes them. -/
theorem poly_rej_spec (hv : Simd) (r : MlkemPoly) (input : Slice U8) (hlen : input.length % 24 = 0) :
    low.x86_64.mlkem.mlkem_rej_uniform_vartime r input ⦃ res =>
      res.1.val = (rejOut input.val).length ∧
        ∀ i < (rejOut input.val).length, (res.2.val[i]!).val = (((rejOut input.val)[i]! : ℕ) : ℤ) ⦄ := by
  rcases simd_cases hv with hc | hc
  · exact mlkem_rej_uniform_vartime_spec hc r input (by omega)
  · unfold low.x86_64.mlkem.mlkem_rej_uniform_vartime
    simp only [hc, bind_ok]
    have hle : input.length ≤ Usize.max := input.property
    have hmax : Usize.max % 24 = 15 := by
      rw [Usize.max_def, Usize.numBits_def, UScalarTy.Usize_numBits_eq]
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
    exact MlKemPortable.mlkem_rej_uniform_vartime_spec r input (by omega) (by omega)

end MlKemLayout

end rind.x86_64
