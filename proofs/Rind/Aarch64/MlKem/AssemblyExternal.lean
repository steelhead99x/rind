module
public import Rind.Aarch64.Funs
public import Rind.Aarch64.MlKem.Types
@[expose] public section
open Aeneas Aeneas.Std Result rind.aarch64.mlkem
set_option linter.dupNamespace false

namespace rind.aarch64

/-! s2n-bignum's ML-KEM polynomial routines, whose contracts
`Rind.Aarch64.MlKemRoutines` states: the NTTs, mulcache, and sampler take the
tables the translated wrappers in `low::aarch64::mlkem` pass, and the rest
are called directly. mlkem-native's NEON ciphertext compression follows,
behind wrappers that take only the destination and polynomial, except
`mlkem_compress_d5`'s, which also passes its table itself. -/

opaque low.aarch64.mlkem_ntt.mlkem_ntt
  : low.generic.mlkem.MlkemPoly → Array Std.I16 80#usize → Array Std.I16 384#usize →
    Result low.generic.mlkem.MlkemPoly

opaque low.aarch64.mlkem_intt.mlkem_intt
  : low.generic.mlkem.MlkemPoly → Array Std.I16 80#usize → Array Std.I16 384#usize →
    Result low.generic.mlkem.MlkemPoly

opaque low.aarch64.mlkem_mulcache_compute.mlkem_mulcache_compute
  : low.generic.mlkem.MlkemMulCache → low.generic.mlkem.MlkemPoly → Array Std.I16 128#usize →
    Array Std.I16 128#usize → Result low.generic.mlkem.MlkemMulCache

/-- The sampler behind its wrapper, which passes rind's table, too long a
literal for Lean to elaborate: `admin/prove` checks the table's text is
s2n-bignum's, and that the wrapper is this one, which passes it:

```rust
pub(crate) fn mlkem_rej_uniform_vartime(r: &mut MlkemPoly, input: &[u8]) -> u64 {
    super::mlkem_rej_uniform_vartime::mlkem_rej_uniform_vartime(r, input, &MLKEM_REJ_UNIFORM_TABLE)
}

```
-/
opaque low.aarch64.mlkem.mlkem_rej_uniform_vartime
  : low.generic.mlkem.MlkemPoly → Slice Std.U8 → Result (Std.U64 × low.generic.mlkem.MlkemPoly)

opaque low.aarch64.mlkem_basemul_k2.mlkem_basemul_k2
  : low.generic.mlkem.MlkemPoly → Array low.generic.mlkem.MlkemPoly 2#usize →
    Array low.generic.mlkem.MlkemPoly 2#usize → Array low.generic.mlkem.MlkemMulCache 2#usize → Result low.generic.mlkem.MlkemPoly

opaque low.aarch64.mlkem_basemul_k3.mlkem_basemul_k3
  : low.generic.mlkem.MlkemPoly → Array low.generic.mlkem.MlkemPoly 3#usize →
    Array low.generic.mlkem.MlkemPoly 3#usize → Array low.generic.mlkem.MlkemMulCache 3#usize → Result low.generic.mlkem.MlkemPoly

opaque low.aarch64.mlkem_basemul_k4.mlkem_basemul_k4
  : low.generic.mlkem.MlkemPoly → Array low.generic.mlkem.MlkemPoly 4#usize →
    Array low.generic.mlkem.MlkemPoly 4#usize → Array low.generic.mlkem.MlkemMulCache 4#usize → Result low.generic.mlkem.MlkemPoly

opaque low.aarch64.mlkem_reduce.mlkem_reduce
  : low.generic.mlkem.MlkemPoly → Result low.generic.mlkem.MlkemPoly

opaque low.aarch64.mlkem_tobytes.mlkem_tobytes
  : Array Std.U8 384#usize → low.generic.mlkem.MlkemPoly → Result (Array Std.U8 384#usize)

opaque low.aarch64.mlkem_tomont.mlkem_tomont
  : low.generic.mlkem.MlkemPoly → Result low.generic.mlkem.MlkemPoly

opaque low.aarch64.mlkem.mlkem_compress_d4
  : Array Std.U8 128#usize → low.generic.mlkem.MlkemPoly → Result (Array Std.U8 128#usize)

opaque low.aarch64.mlkem.mlkem_compress_d5
  : Array Std.U8 160#usize → low.generic.mlkem.MlkemPoly → Result (Array Std.U8 160#usize)

opaque low.aarch64.mlkem.mlkem_compress_d10
  : Array Std.U8 320#usize → low.generic.mlkem.MlkemPoly → Result (Array Std.U8 320#usize)

opaque low.aarch64.mlkem.mlkem_compress_d11
  : Array Std.U8 352#usize → low.generic.mlkem.MlkemPoly → Result (Array Std.U8 352#usize)

end rind.aarch64
