module
public import Rind.GcmStreamProof
public import Rind.GcmCounter
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd rind.modes

namespace rind.gcm

/-- The translated CTR call starts at the requested block of Vale's GCTR. -/
private theorem ctr_output (d : Spec) (m : Nat) (input out : Bytes) (c : U32)
    (hc : c.val = (1 + m) % 2^32)
    (ho : out.map (·.bv) = aesCtr d.alg d.key 32 (d.nonce.val.map (·.bv) ++ be32 c.val)
      (input.map (·.bv))) : Output d (16 * m) input out := by
  have hl : out.length = input.length := by simpa [aesCtr] using congrArg List.length ho
  have hn : (d.nonce.val.map (·.bv)).length = 12 := by simp
  refine ⟨hl, fun i hi => ?_⟩
  rw [← getElem!_bvs _ (by omega : i < out.length), ho, aesCtr,
    getElem!_range_map _ (by simpa using hi : i < (input.map (·.bv)).length), getElem!_bvs _ hi,
    be128_ctrBlock _ hn, hc, Nat.mod_add_mod, aesBlock,
    leQuad32ToBytes_getElem! _ (by omega), ksByte, Spec.j, initial_nonce_counter _ _ hn,
    show (16 * m + i) / 16 = m + i / 16 by omega, show (16 * m + i) % 16 = i % 16 by omega,
    inc32_nonce_counter _ hn, Nat.add_assoc]

/-- The counter block a CTR call's nonce and count make, counted from J₀. -/
theorem counter_block (d : Spec) (m c : Nat) (hc : c = (1 + m) % 2^32) :
    leBytesToQuad32 (d.nonce.val.map (·.bv) ++ be32 c) = reverseBytesQuad32 (inc32 d.j m) := by
  have hn : (d.nonce.val.map (·.bv)).length = 12 := by simp
  rw [Spec.j, initial_nonce_counter _ _ hn, inc32_nonce_counter _ hn, hc]

/-- The two translated methods meet the steps' contract, for every initial accumulator. -/
theorem methods_correct (d : Spec) (ctr : U32 → Slice U8 → Result (Slice U8))
    (ghash : Block → Slice Block → Result Block)
    (hc : ∀ c (input : Slice U8), input.length < 2^63 → ctr c input ⦃ out =>
      out.val.map (·.bv) = aesCtr d.alg d.key 32 (d.nonce.val.map (·.bv) ++ be32 c.val) (input.val.map (·.bv)) ⦄)
    (hg : ∀ xi (blocks : Slice Block), (blocks.val.flatMap (·.val)).length ≤ Usize.max →
      (blocks.val.flatMap (·.val)).length < 2^63 → ghash xi blocks ⦃ out =>
        poly out = hash d (poly xi) (blocks.val.flatMap (·.val)) ⦄) :
    Correct d (2^63) ctr ghash :=
  ⟨by decide, fun m c input hm hi => WP.spec_mono
    (hc c input (hi.trans_lt (by decide))) fun _ ho => ctr_output d m _ _ _ hm ho, hg⟩

end rind.gcm
