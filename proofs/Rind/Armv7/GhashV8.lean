module
public import Rind.Armv7.Generated.Aes
public import Rind.Armv7.Aes.Funs
public import Rind.Armv7.GhashFold
public import Rind.S2nGcm
@[expose] public section
open rind.armv7.aes
open Aeneas Aeneas.Std Result rind.vale rind.s2n

/-!
# GHASH on armv7's crypto extension

`low::arm::ghashv8_armx`'s `GhashTable` runs aws-lc's `gcm_init_v8` and
`gcm_ghash_v8`. `Rind.Armv7.Generated.Aes` states, from the HOL Light theorems
in `proofs/hol-light/armv7/gcm_init_v8.ml` and `gcm_ghash_v8.ml`, that the
first stores the first two powers of the key twisted, as s2n-bignum's
`h_power` of `ghash_twist`, with their Karatsuba middle halves, and that the
second folds whole blocks into the state as `nist_ghash` does under the key
whose powers the table holds. Aeneas translates what surrounds the two calls,
the key's split into big-endian halves and the return for no blocks, and the
theorems here prove `GhashTable` over both. `Rind.Armv7.AesGcm` composes them
into `GhashFor`.

For each routine HOL Light also proves that the code, state, table and input
addresses, block count, incoming stack pointer and caller's return address
determine its trace through return (`GCM_INIT_V8_SAFE`, `GCM_GHASH_V8_SAFE`).
-/

namespace rind.armv7

open low.arm.ghashv8_armx (GhashTable)

/-- The table's first 48 bytes as the routines read them: three little-endian
values. -/
def hwTableValue (t : GhashTable) : BitVec 128 × BitVec 128 × BitVec 128 :=
  let value (i : Nat) := (t.htable.val[i]!.val[1]!).bv ++ (t.htable.val[i]!.val[0]!).bv
  (value 0, value 1, value 2)

/-- The three values `gcm_init_v8` stores for the key `h`: the twisted key
and its square, halves swapped, and between them their Karatsuba middle
halves. -/
def v8Table (h : BitVec 128) : BitVec 128 × BitVec 128 × BitVec 128 :=
  (byteswap128 (hPower (ghashTwist h) 0),
   karatsubaMid (hPower (ghashTwist h) 1) ++ karatsubaMid (hPower (ghashTwist h) 0),
   byteswap128 (hPower (ghashTwist h) 1))

/-- `new` stores `v8Table` of `h`'s big-endian value. -/
@[step]
theorem ghashv8_table_new_spec (h : Std.Array U8 16#usize) (token : low.arm.cpu.HaveCryptoExt) :
    GhashTable.new h token ⦃ t => hwTableValue t = v8Table (blockBE h.val) ⦄ := by
  unfold GhashTable.new
  generalize hb : core.num.U128.from_be_bytes h = x
  have hkey : x.bv = blockBE h.val := hb ▸ from_be_blockBE h
  simp only [lift, bind_ok, HShiftRight.hShiftRight, UScalar.shiftRight_IScalar,
    show (64#i32).val ≥ 0 by decide, ite_true, show (64#i32).toNat = 64 by decide,
    UScalar.shiftRight, show 64 < UScalarTy.U128.numBits by decide]
  apply WP.spec_mono (gcm_init_v8_spec_generated token _ _)
  intro t hs
  rw [hwTableValue, v8Table, Prod.mk.injEq, Prod.mk.injEq]
  simp only [Array.make_val, List.getElem!_cons_zero, List.getElem!_cons_succ] at hs
  have hj : (UScalar.cast .U64 (⟨x.bv.ushiftRight 64⟩ : U128)).bv ++ (UScalar.cast .U64 x).bv = x.bv :=
    halves_eq x.bv
  rw [hj, hkey] at hs
  exact hs

/-- `ghash` folds the blocks into `xi` as `nist_ghash` does. With none, it
returns `xi` without calling the routine, which loads a block before checking
the length, and `nist_ghash` returns it too. -/
@[step]
theorem ghashv8_table_ghash_spec (t : GhashTable) (h : BitVec 128)
    (ht : hwTableValue t = v8Table h) (xi : Std.Array U8 16#usize)
    (input : Slice (Std.Array U8 16#usize)) (hl : 16 * input.length < 2 ^ 32) :
    GhashTable.ghash t xi input ⦃ r =>
      blockBE r.val = nistGhash h (blockBE xi.val) (input.val.map fun b => blockBE b.val) ⦄ := by
  unfold GhashTable.ghash
  by_cases hn : input.length = 0
  · have he : input.val = [] := List.length_eq_zero_iff.mp hn
    simp [core.slice.Slice.is_empty, Slice.length, he, nistGhash]
  simp only [core.slice.Slice.is_empty, hn, decide_false, bind_ok, Bool.false_eq_true, ite_false]
  simp only [hwTableValue, v8Table, Prod.mk.injEq] at ht
  have hs := gcm_ghash_v8_spec_generated t.token xi t input h
    (input.val.map fun b => rind.simd.loadBytes b.val)
    hl (by omega) (by simp [Slice.length]) ht.1 ht.2.1 ht.2.2
    (fun i hi => by
      rw [getElem!_pos input.val i hi, getElem!_pos _ i (by simpa [Slice.length] using hi), List.getElem_map])
  apply WP.spec_mono hs
  intro r hr
  simp only [blockBE, hr, reverseBytesQuad32_involutive, List.map_map, Function.comp_def]

end rind.armv7
