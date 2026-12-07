module
public import Rind.Armv7.Funs
public import Rind.S2nGcm
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.s2n

/-!
# GHASH on armv7's crypto extension

`low::arm::ghashv8_armx`'s `GhashTable` runs aws-lc's `gcm_init_v8` and
`gcm_ghash_v8`, which `proofs/hol-light/armv7/gcm_init_v8.ml` and
`gcm_ghash_v8.ml` prove, on s2n-bignum's AArch32 model of the bytes rind's
build emits, compute SP 800-38D's GHASH: the first stores the first two
powers of the key twisted, as s2n-bignum's `h_power` of `ghash_twist`, with
their Karatsuba middle halves, and the second folds whole blocks into the
state as `nist_ghash` does under the key whose powers the table holds. Each
axiom here restates one of those theorems, at rind's commit, about the opaque
Rust wrapper around the routine, over `Rind.S2nGcm`'s transliterations of
`h_power`, `ghash_twist`, `karatsuba_mid`, `byteswap128`, and `nist_ghash`.
`Rind.Armv7.AesGcm` composes them into `GhashFor`.

Trusted: each restatement, and that each call meets its theorem's premises,
which every call safe Rust makes does: the table is 16-byte aligned
(`repr(align(16))`) and 256 bytes of its own, no Rust object wraps the address
space or overlaps the code, `ghash` skips the routine for no blocks, a
slice on armv7 spans fewer than 2^31 bytes, so `16 * n < 2 ^ 32`, the return
address is an A32 or T32 `bx` target, the AAPCS keeps sp 4-aligned, and the
64 bytes below sp that `gcm_ghash_v8` saves registers to neither wrap the
address space nor overlap the code, the accumulator, the table, or the input.
For each routine HOL Light also proves that the code, state, table and input
addresses, block count, incoming stack pointer and caller's return address
determine its trace through return (`GCM_INIT_V8_SAFE`, `GCM_GHASH_V8_SAFE`).
-/

namespace rind.armv7

open low.arm.ghashv8_armx (GhashTable)

/-- The table's first 48 bytes as the routines read them: three little-endian
values, `bytes128` at its address and 16 and 32 bytes on. -/
opaque hwTableValue : GhashTable → BitVec 128 × BitVec 128 × BitVec 128

/-- The three values `gcm_init_v8` stores for the key `h`: the twisted key
and its square, halves swapped, and between them their Karatsuba middle
halves. -/
def v8Table (h : BitVec 128) : BitVec 128 × BitVec 128 × BitVec 128 :=
  (byteswap128 (hPower (ghashTwist h) 0),
   karatsubaMid (hPower (ghashTwist h) 1) ++ karatsubaMid (hPower (ghashTwist h) 0),
   byteswap128 (hPower (ghashTwist h) 1))

/-- `GCM_INIT_V8_SUBROUTINE_CORRECT`: `new` passes `h` as two words, the
big-endian values of its first and last eight bytes, whose join is
`blockBE h`, and the routine stores `v8Table` of that key. -/
@[step]
axiom ghashv8_table_new_spec (h : Std.Array U8 16#usize) (token : low.arm.cpu.HaveCryptoExt) :
    GhashTable.new h token ⦃ t => hwTableValue t = v8Table (blockBE h.val) ⦄

/-- `GCM_GHASH_V8_SUBROUTINE_CORRECT`: the routine reads `xi` and each block
as little-endian values, whose byte reversals are their `blockBE`s, and
folds the blocks into `xi` as `nist_ghash` does under the key `h` whose
`v8Table` the table holds. With no blocks, `ghash` returns `xi` without
calling the routine, which loads a block before checking the length, and
`nist_ghash` returns it too. -/
@[step]
axiom ghashv8_table_ghash_spec (t : GhashTable) (h : BitVec 128) (ht : hwTableValue t = v8Table h)
    (xi : Std.Array U8 16#usize) (input : Slice (Std.Array U8 16#usize)) :
    GhashTable.ghash t xi input ⦃ r =>
      blockBE r.val = nistGhash h (blockBE xi.val) (input.val.map fun b => blockBE b.val) ⦄

end rind.armv7
