module
public import Rind.X86_64.S2nBignum
public import Rind.X86_64.PointSelect
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# P-521's comb select, where rind runs

What `Rind.X86_64.P521Keygen`, which `admin/prove` also writes for aarch64,
needs of `bignum_aff_point_select_p521`: row `index` of a 16-row table, or
zeros. `Rind.X86_64.PointSelect` proves it for whichever select
`HaveAvx2::check` picks, which `Runs` says returns; aarch64's own
`P521Select.lean` states it from `Rind.Aarch64.PointSelect`.
-/

namespace rind.x86_64

theorem p521_aff_select (h : Runs) :
    ∀ (z : Std.Array U64 18#usize) (table : Slice U64) (index : U8), table.length = 288 →
      low.x86_64.bignum_point_select.bignum_aff_point_select_p521 z table index ⦃ r =>
        r.val = if 1 ≤ index.val ∧ index.val ≤ 16 then (table.val.drop (18 * (index.val - 1))).take 18
          else List.replicate 18 0#u64 ⦄ :=
  bignum_aff_point_select_p521_rows16 h.2.2.2

end rind.x86_64
