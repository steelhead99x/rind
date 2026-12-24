module
public import Rind.Armv7.AesModesApi
import Rind.HaclAesEq
@[expose] public section

open Aeneas Aeneas.Std Result rind.vale rind.simd rind.modes

namespace rind.armv7
open rind.armv7.aes

/-- The ARMv7 API at the full counter width, on the AES-128 and AES-256
inputs covered by HACL*'s Spec.Agile.CTR. -/
theorem aes_ctr128_apply_keystream_spec (h : RunsAes) (alg : Algorithm) (key : List (BitVec 8))
    (c : mid.aes.AesCtr) (hc : AesCtrIs alg key 128 c) (counter_block : Std.Array U8 16#usize)
    (inout : Slice U8) (hi : Ctr128Inputs alg key (bvs counter_block.val) (bvs inout.val)) :
    c.apply_keystream counter_block inout ⦃ r =>
      r.1 = .Ok () ∧ bvs r.2.val = aesCtr128 alg key (bvs counter_block.val) (bvs inout.val) hi ⦄ := by
  rw [← rind.hacl.aesCtr_128]
  have hmax : inout.length ≤ Usize.max := Slice.length_ineq inout
  have h64 := usize_lt_2_64
  have hlen : ¬ 2 ^ 128 < (inout.length + 15) / 16 := by omega
  simpa only [hlen, not_false_eq_true, false_implies, true_implies, true_and] using
    aes_ctr_apply_keystream_spec h alg key 128 c hc counter_block inout (by simpa [bvs, Slice.length] using hi.2.2)

end rind.armv7
