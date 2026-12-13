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

end rind.x86_64
