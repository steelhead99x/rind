module
public import Rind.GcmCounter
@[expose] public section
open Aeneas Aeneas.Std rind.vale rind.simd

/-! # GCTR as SP 800-38A's CTR mode with a 32-bit counter -/

namespace rind.modes

/-- GCTR from the counter block of a 96-bit nonce and a 32-bit count is SP 800-38A's CTR mode counting in the
block's last 32 bits. -/
theorem gctr_eq_aesCtr (alg : Algorithm) (key n : List (BitVec 8)) (hn : n.length = 12) (c : Nat)
    (p : List (BitVec 8)) :
    gctrEncrypt (reverseBytesQuad32 (leBytesToQuad32 (n ++ be32 c))) p alg (seqNat8ToSeqNat32LE key) =
      aesCtr alg key 32 (n ++ be32 c) p := by
  symm
  refine eq_gctr _ _ _ _ _ (by simp [aesCtr]) fun j hj => ?_
  rw [getElem!_pos _ j (by simpa [aesCtr] using hj), ksByte, inc32_nonce_counter n hn]
  simp only [aesCtr, List.getElem_map, List.getElem_range]
  rw [be128_ctrBlock n hn, aesBlock, leQuad32ToBytes_getElem! _ (Nat.mod_lt _ (by norm_num))]

end rind.modes
