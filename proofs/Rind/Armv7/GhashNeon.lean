module
public import Rind.Armv7.Generated.Aes
public import Rind.Armv7.Aes.Funs
public import Rind.Armv7.GhashFold
public import Rind.S2nGcm
@[expose] public section
open rind.armv7.aes
open Aeneas Aeneas.Std Result rind.vale rind.s2n

/-!
# GHASH on armv7's NEON

`low::arm::ghash_armv4`'s `NeonTable` runs aws-lc's `gcm_init_neon` and
`gcm_ghash_neon`. `Rind.Armv7.Generated.Aes` states, from the HOL Light
theorems in `proofs/hol-light/armv7/gcm_init_neon.ml` and `gcm_ghash_neon.ml`,
that the first stores the key twisted, as s2n-bignum's `ghash_twist` does, and
that the second folds whole blocks into the state as `nist_ghash` does under
the key whose twist the table holds. Aeneas translates what surrounds the two
calls, the key's split into big-endian halves and the return for no blocks,
and the theorems here prove `NeonTable` over both. `Rind.Armv7.AesGcm`
composes them into `GhashFor`: the table `new` builds hashes as GHASH does.

For each routine HOL Light also proves that the code, state, table and input
addresses, block count, and caller's return address determine its trace
through return (`GCM_INIT_NEON_SAFE`, `GCM_GHASH_NEON_SAFE`).
-/

namespace rind.armv7

open low.arm.ghash_armv4 (NeonTable)

/-- The table's 16 bytes as the routines read them: their little-endian value. -/
def neonTableValue (t : NeonTable) : BitVec 128 := (t.htable.val[1]!).bv ++ (t.htable.val[0]!).bv

/-- `new` stores the twist of `h`'s big-endian value. -/
@[step]
theorem neon_table_new_spec (h : Std.Array U8 16#usize) (token : low.arm.cpu.HaveNeon) :
    NeonTable.new h token ⦃ t => neonTableValue t = ghashTwist (blockBE h.val) ⦄ := by
  unfold NeonTable.new
  generalize hb : core.num.U128.from_be_bytes h = x
  have hkey : x.bv = blockBE h.val := hb ▸ from_be_blockBE h
  simp only [lift, bind_ok, HShiftRight.hShiftRight, UScalar.shiftRight_IScalar,
    show (64#i32).val ≥ 0 by decide, ite_true, show (64#i32).toNat = 64 by decide,
    UScalar.shiftRight, show 64 < UScalarTy.U128.numBits by decide]
  apply WP.spec_mono (gcm_init_neon_spec_generated token _ _)
  intro t hs
  simp only [Array.make_val, List.getElem!_cons_zero, List.getElem!_cons_succ] at hs
  have hj : (UScalar.cast .U64 (⟨x.bv.ushiftRight 64⟩ : U128)).bv ++ (UScalar.cast .U64 x).bv = x.bv :=
    halves_eq x.bv
  rw [hj, hkey] at hs
  exact hs

/-- `ghash` folds the blocks into `xi` as `nist_ghash` does. With none, it
returns `xi` without calling the routine, which loads a block before checking
the length, and `nist_ghash` returns it too. -/
@[step]
theorem neon_table_ghash_spec (t : NeonTable) (h : BitVec 128)
    (ht : neonTableValue t = ghashTwist h) (xi : Std.Array U8 16#usize)
    (input : Slice (Std.Array U8 16#usize)) (hl : 16 * input.length < 2 ^ 32) :
    NeonTable.ghash t xi input ⦃ r =>
      blockBE r.val = nistGhash h (blockBE xi.val) (input.val.map fun b => blockBE b.val) ⦄ := by
  unfold NeonTable.ghash
  by_cases hn : input.length = 0
  · have he : input.val = [] := List.length_eq_zero_iff.mp hn
    simp [core.slice.Slice.is_empty, Slice.length, he, nistGhash]
  simp only [core.slice.Slice.is_empty, hn, decide_false, bind_ok, Bool.false_eq_true, ite_false]
  have hs := gcm_ghash_neon_spec_generated t.token xi t input h
    (input.val.map fun b => rind.simd.loadBytes b.val)
    hl (by omega) (by simp [Slice.length]) ht
    (fun i hi => by
      rw [getElem!_pos input.val i hi, getElem!_pos _ i (by simpa [Slice.length] using hi), List.getElem_map])
  apply WP.spec_mono hs
  intro r hr
  simp only [blockBE, hr, reverseBytesQuad32_involutive, List.map_map, Function.comp_def]

end rind.armv7
