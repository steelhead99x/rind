module
public import Rind.X86_64.Ed25519Msm
public import Rind.X86_64.P256Ecdsa
public import Rind.Core
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

namespace rind.x86_64

/-- A one-byte counter's string, `int_to_string(ctr, 1)`. -/
theorem leBytesOf_one (i : U8) : leBytesOf 1 i.val = [i] := by
  have := leBytesOf_leNat [i]
  simpa [leNat] using this

/-- RFC 9381 §5.4.4's byte framing. The decoder accepts exactly `ptLen +
cLen + qLen` bytes and returns `Gamma`, `c`, and `s` in wire order. Both
suites use `cLen = 16` and `qLen = 32`. Point and scalar validation follow
this split in the caller. -/
theorem vrf_split_proof (pointLen : Usize) (proof : Slice U8) :
    high.vrf.split_proof pointLen proof ⦃ parts =>
      if proof.length = pointLen.val + 16 + 32 then
        ∃ gamma challenge response, parts = some (gamma, challenge, response) ∧
          gamma.val ++ challenge.val ++ response.val = proof.val
      else parts = none ⦄ := by
  have responseLen (response : Slice U8) : response.len = 32#usize ↔ response.val.length = 32 := by
    constructor
    · intro h
      simpa [Slice.length] using congrArg UScalar.val h
    · intro h
      apply UScalar.eq_of_val_eq
      simpa [Slice.length] using h
  by_cases hgamma : pointLen.val ≤ proof.val.length
  · by_cases hchallenge : 16 ≤ proof.val.length - pointLen.val
    · have hresponse : proof.val.length - pointLen.val - 16 = 32 ↔
          proof.val.length = pointLen.val + 16 + 32 := by omega
      by_cases hlen : proof.val.length = pointLen.val + 16 + 32
      all_goals
        first | have htail := hresponse.mpr hlen | have htail := mt hresponse.mp hlen
        simp only [Slice.length, hlen, ite_true, ite_false]
        simp [high.vrf.split_proof, core.slice.Slice.split_first_chunk, Slice.length,
          core.option.Option.Insts.CoreOpsTry_traitTry.branch,
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
          core.result.Result.ok, core.array.TryFromSharedArraySlice.try_from,
          hgamma, hchallenge, responseLen, htail, List.append_assoc, -List.drop_drop]
    · have hlen : proof.val.length ≠ pointLen.val + 16 + 32 := by omega
      simp [high.vrf.split_proof, core.slice.Slice.split_first_chunk, Slice.length,
        core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
        hgamma, hchallenge, hlen]
  · have hlen : proof.val.length ≠ pointLen.val + 16 + 32 := by omega
    simp [high.vrf.split_proof, core.slice.Slice.split_first_chunk, Slice.length,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, hgamma, hlen]

/-- The challenge comparison is the strings' equality. -/
theorem vrf_challenge_eq (s : Slice U8) (a : Std.Array U8 16#usize) :
    Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 s a ⦃ r => r ↔ s.val = a.val ⦄ := by
  unfold Slice.Insts.CoreCmpPartialEqArray.eq
  apply WP.spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec _ _ _ (fun x y => by simp [liftFun2]))
  intro r hr
  rw [hr, Slice.eq_iff, Array.val_to_slice]

/-- The response decoder accepts exactly the canonical little-endian scalars. -/
theorem vrf_edwards_response (x : Std.Array U8 32#usize) :
    mid.edwards25519.Scalar.from_canonical_bytes x ⦃ o =>
      if leNat x.val < n25519 then ∃ s, o = some s ∧ wordsNat s.val = leNat x.val else o = none ⦄ := by
  have order : mid.edwards25519.Scalar.ORDER = mid.ed25519.ORDER := by
    unfold mid.edwards25519.Scalar.ORDER mid.ed25519.ORDER
    rfl
  simpa only [mid.edwards25519.Scalar.from_canonical_bytes, mid.ed25519.Scalar.try_from_le_bytes,
    order, low.ct.into_public, bind_ok] using try_from_le_bytes_spec x

/-- The challenge's sixteen bytes denote a little-endian integer below the order. -/
theorem vrf_edwards_challenge (c : Slice U8) (hc : c.val.length = 16) :
    high.vrf.edwards25519_challenge c ⦃ s => wordsNat s.val = leNat c.val ⦄ := by
  unfold high.vrf.edwards25519_challenge high.vrf.CHALLENGE_LEN
  let buf := Array.repeat 32#usize 0#u8
  step with Msm.index_mut_to_spec buf 16#usize (by decide) as ⟨pre, back, hl, hback⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ pre c (by simp [hl, Slice.length, hc])
    as ⟨copied, hcopied⟩
  have hlen : copied.length = (16#usize).val := by simp [Slice.length, hcopied, hc]
  have hn : leNat (back copied).val = leNat c.val := by
    rw [hback copied hlen, hcopied, leNat_append]
    have hz : leNat (List.replicate 16 (0#u8)) = 0 := by decide +kernel
    change leNat c.val + 256 ^ c.val.length * leNat (List.replicate 16 (0#u8)) = leNat c.val
    rw [hz, Nat.mul_zero, Nat.add_zero]
  have hbound : leNat c.val < n25519 := by
    have hb := leNat_lt c.val
    rw [hc] at hb
    exact hb.trans (by decide +kernel)
  step with vrf_edwards_response (back copied) as ⟨o, ho⟩
  simp only [hn, hbound, ite_true] at ho
  obtain ⟨s, rfl, hs⟩ := ho
  simp [core.option.Option.expect, hs]

/-- The response decoder accepts exactly the canonical big-endian scalars. -/
theorem vrf_p256_response (x : Std.Array U8 32#usize) :
    mid.p256.Scalar.from_bytes_below_n x ⦃ o =>
      if beNat x.val < n256 then ∃ s, o = some s ∧ wordsNat s.val = beNat x.val else o = none ⦄ := by
  unfold mid.p256.Scalar.from_bytes_below_n
  step with P256.be_to_u64x4_spec x as ⟨a, ha⟩
  unfold mid.p256.Scalar.reduce_mod_n mid.p256.Scalar.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step as ⟨r, hr⟩
  unfold mid.p256.Scalar.private_eq
  simp only [lift, bind_ok, low.ct.into_public]
  step with bignum_eq_spec r.to_slice a.to_slice as ⟨flag, hf⟩
  simp only [Array.val_to_slice, hr, ha] at hf
  by_cases h : beNat x.val < n256
  · simp [h, hf, Nat.mod_eq_of_lt h, core.bool.Bool.then_some, ha]
  · have hn : beNat x.val % n256 ≠ beNat x.val := by
      exact fun he => h (he ▸ Nat.mod_lt _ P256.n256_pos)
    simp [h, hf, hn, core.bool.Bool.then_some]

end rind.x86_64
