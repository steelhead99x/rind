module
public import Rind.X86_64.Funs
public import Rind.X86_64.MlKem.Types
@[expose] public section
open Aeneas Aeneas.Std Result rind.x86_64.mlkem
set_option linter.dupNamespace false

namespace rind.x86_64

/-! ML-KEM's polynomial routines, which the translated wrappers in
`low::x86_64::mlkem` call after checking the CPU: with AVX2, s2n-bignum's
routines, whose contracts `Rind.X86_64.MlKemRoutines` states, the NTTs and
mulcache taking the wrappers' `Q_DATA` and the rejection sampler the opaque
table below, and mlkem-native's AVX2 compression, behind wrappers that pass
their tables themselves. Without AVX2 they call `low::generic::mlkem_poly` and
`low::generic::mlkem`, which the family's translation holds and
`Rind.X86_64.MlKemPortable` proves. -/

opaque low.x86_64.mlkem_ntt.mlkem_ntt
  : low.generic.mlkem.MlkemPoly → low.x86_64.mlkem.QData → Result low.generic.mlkem.MlkemPoly

opaque low.x86_64.mlkem_intt.mlkem_intt
  : low.generic.mlkem.MlkemPoly → low.x86_64.mlkem.QData → Result low.generic.mlkem.MlkemPoly

opaque low.x86_64.mlkem_mulcache_compute.mlkem_mulcache_compute
  : low.generic.mlkem.MlkemMulCache → low.generic.mlkem.MlkemPoly → low.x86_64.mlkem.QData →
    Result low.generic.mlkem.MlkemMulCache

opaque low.x86_64.mlkem_basemul_k2.mlkem_basemul_k2
  : low.generic.mlkem.MlkemPoly → Array low.generic.mlkem.MlkemPoly 2#usize →
    Array low.generic.mlkem.MlkemPoly 2#usize → Array low.generic.mlkem.MlkemMulCache 2#usize → Result low.generic.mlkem.MlkemPoly

opaque low.x86_64.mlkem_basemul_k3.mlkem_basemul_k3
  : low.generic.mlkem.MlkemPoly → Array low.generic.mlkem.MlkemPoly 3#usize →
    Array low.generic.mlkem.MlkemPoly 3#usize → Array low.generic.mlkem.MlkemMulCache 3#usize → Result low.generic.mlkem.MlkemPoly

opaque low.x86_64.mlkem_basemul_k4.mlkem_basemul_k4
  : low.generic.mlkem.MlkemPoly → Array low.generic.mlkem.MlkemPoly 4#usize →
    Array low.generic.mlkem.MlkemPoly 4#usize → Array low.generic.mlkem.MlkemMulCache 4#usize → Result low.generic.mlkem.MlkemPoly

opaque low.x86_64.mlkem_reduce.mlkem_reduce
  : low.generic.mlkem.MlkemPoly → Result low.generic.mlkem.MlkemPoly

opaque low.x86_64.mlkem_tomont.mlkem_tomont
  : low.generic.mlkem.MlkemPoly → Result low.generic.mlkem.MlkemPoly

opaque low.x86_64.mlkem_frombytes.mlkem_frombytes
  : low.generic.mlkem.MlkemPoly → Array Std.U8 384#usize → Result low.generic.mlkem.MlkemPoly

opaque low.x86_64.mlkem_tobytes.mlkem_tobytes
  : Array Std.U8 384#usize → low.generic.mlkem.MlkemPoly → Result (Array Std.U8 384#usize)

opaque low.x86_64.mlkem_unpack.mlkem_unpack
  : low.generic.mlkem.MlkemPoly → Result low.generic.mlkem.MlkemPoly

opaque low.x86_64.mlkem_compress.mlkem_compress_d4
  : Array Std.U8 128#usize → low.generic.mlkem.MlkemPoly → Result (Array Std.U8 128#usize)

opaque low.x86_64.mlkem_compress.mlkem_compress_d5
  : Array Std.U8 160#usize → low.generic.mlkem.MlkemPoly → Result (Array Std.U8 160#usize)

opaque low.x86_64.mlkem_compress.mlkem_compress_d10
  : Array Std.U8 320#usize → low.generic.mlkem.MlkemPoly → Result (Array Std.U8 320#usize)

opaque low.x86_64.mlkem_compress.mlkem_compress_d11
  : Array Std.U8 352#usize → low.generic.mlkem.MlkemPoly → Result (Array Std.U8 352#usize)

/-- ML-KEM's rejection sampler's table, too long a literal for Lean to
elaborate: `admin/prove` checks its text is s2n-bignum's. -/
opaque low.x86_64.mlkem.MLKEM_REJ_UNIFORM_TABLE : Result (Array I8 4096#usize)

opaque low.x86_64.mlkem_rej_uniform_vartime.mlkem_rej_uniform_vartime_unchecked
  : low.generic.mlkem.MlkemPoly → Slice Std.U8 → Array I8 4096#usize →
    Result (Std.U64 × low.generic.mlkem.MlkemPoly)

/-! The eight-way ML-KEM sampler's load and store, which go through raw
pointers, modelled by hand. `admin/prove` fails unless this quote is still
that Rust:

```rust
fn load(bytes: &[u8; 64]) -> __m512i {
    // SAFETY: `bytes` is 64 bytes, exactly the width of one `__m512i`.
    unsafe { _mm512_loadu_si512(bytes.as_ptr().cast()) }
}

fn store_low(out: &mut [i16], v: __m512i) {
    let mask = if out.len() < 32 {
        (1u32 << out.len()) - 1
    } else {
        u32::MAX
    };
    // SAFETY: the mask writes only the first `out.len()` elements, up to 32.
    unsafe { _mm512_mask_storeu_epi16(out.as_mut_ptr(), mask, v) }
}

```

An unaligned load reads 64 bytes into a vector, byte 0 lowest, and the masked
store writes a vector's elements in order, element 0 first, whose bits of its
mask are set: the first `out.len()`, up to 32. -/

/-- `load`: the vector of `bytes`, byte 0 lowest. -/
def low.x86_64.mlkem_sample_poly_ntt_8x.load (bytes : Array Std.U8 64#usize) :
    Result core.core_arch.x86.__m512i :=
  ok (rind.simd.ofBytes64 fun i => (bytes.val[i]!).bv)

/-- `store_low`: `out`'s first 32 elements replaced by `v`'s 16-bit elements. -/
def low.x86_64.mlkem_sample_poly_ntt_8x.store_low (out : Slice Std.I16)
    (v : core.core_arch.x86.__m512i) : Result (Slice Std.I16) :=
  ok (Slice.from (out.val.mapIdx fun k x => if k < 32 then ⟨rind.simd.lane16x32 v k⟩ else x) (by
    rw [List.length_mapIdx]; exact out.property))

/-! pyca/verified-garbage's ML-KEM-768 routines, behind their Rust wrappers,
whose contracts `Rind.X86_64.VgMlKem` states. -/

opaque low.x86_64.mlkem768_vg.Encaps.check_ek
  : low.x86_64.mlkem768_vg.Encaps → Array Std.U8 1184#usize → Result Bool

opaque low.x86_64.mlkem768_vg.Encaps.encaps
  :
  low.x86_64.mlkem768_vg.Encaps → Array Std.U8 1184#usize → Option (Array
    Std.U8 32#usize) → Array Std.U8 32#usize → Result (Option ((Array
    Std.U8 32#usize) × (Array Std.U8 1088#usize)))

opaque low.x86_64.mlkem768_vg.KeyPair.keygen
  :
  low.x86_64.mlkem768_vg.KeyPair → Array Std.U8 64#usize → Result (Option
    (Array Std.U8 2400#usize))

opaque low.x86_64.mlkem768_vg.KeyPair.decaps
  :
  low.x86_64.mlkem768_vg.KeyPair → Array Std.U8 2400#usize → Array Std.U8
    1088#usize → Result (Option (Array Std.U8 32#usize))

/-- Whether ML-KEM-768's key generation interleaves its matrix sampling with
its noise and public-key hash, a check of the CPU that reads no input,
modelled by hand, since the translation leaves `crate::low` opaque.
`admin/prove` fails unless this quote is still that Rust:

```rust
pub(crate) fn mlkem_keygen_interleaves() -> bool {
    use x86_64::cpu::{HaveAvx2, HaveAvx512Vl};

    HaveAvx2::check().is_some() && HaveAvx512Vl::check().is_none()
}

```
-/
def low.mlkem_keygen_interleaves : Result Bool := do
  let a ← low.x86_64.cpu.HaveAvx2.check
  if a.isSome then
    let b ← low.x86_64.cpu.HaveAvx512Vl.check
    ok b.isNone
  else ok false

/-- Whether x86_64 runs the eight-way AVX-512 Keccak-f permutation, a check
of the CPU that reads no input, modelled by hand, since the translation
leaves `crate::low` opaque. `admin/prove` fails unless this quote is still
that Rust:

```rust
pub(crate) fn mlkem_sample_8x_keccak() -> bool {
    use x86_64::cpu::HaveAvx512Vl;

    HaveAvx512Vl::check().is_some()
}

```
-/
def low.mlkem_sample_8x_keccak : Result Bool := do
  let a ← low.x86_64.cpu.HaveAvx512Vl.check
  ok a.isSome

end rind.x86_64
