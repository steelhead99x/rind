module
public import Rind.X86_64.NistBytes
public import Rind.X86_64.P384Ecdsa
public import Rind.X86_64.Xmd
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.xmd

set_option exponentiation.threshold 1152

namespace rind.x86_64

namespace P521

private theorem be_slice_to_u64x9_spec (s : Slice U8) :
    mid.util.big_endian_slice_to_u64x9 s ⦃ o =>
      if s.length = 72 then ∃ w, o = some w ∧ wordsNat w.val = beNat s.val else o = none ⦄ := by
  unfold mid.util.big_endian_slice_to_u64x9
  step*
  rcases r with a | _
  · obtain ⟨ha, hl⟩ := r_post
    simp only [core.result.Result.ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch]
    step*
  · simp [core.result.Result.ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, r_post]

private theorem reduce_mod_n_spec (h : Runs) (a : mid.p521.Scalar) :
    mid.p521.Scalar.reduce_mod_n a ⦃ r => wordsNat r.val = wordsNat a.val % n521 ⦄ := by
  unfold mid.p521.Scalar.reduce_mod_n mid.p521.Scalar.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step*

abbrev scNat (s : mid.p521.Scalar) := wordsNat s.val

private theorem CURVE_ORDER_val : wordsNat mid.p521.CURVE_ORDER.val = n521 := by decide +kernel

private theorem scalar_add_spec (a b : mid.p521.Scalar) (ha : scNat a < n521) (hb : scNat b < n521) :
    mid.p521.Scalar.add a b ⦃ r => scNat r = (scNat a + scNat b) % n521 ⦄ := by
  unfold mid.p521.Scalar.add mid.p521.Scalar.Insts.CoreDefaultDefault.default core.default.DefaultArray.default
  simp only [Array.to_slice_mut, lift, bind_ok]
  step with bignum_modadd_spec (Array.repeat 9#usize core.default.DefaultU64.default).to_slice a.to_slice b.to_slice mid.p521.CURVE_ORDER.to_slice (by simp) (by simp) (by simp)
    (by simpa only [Array.val_to_slice, CURVE_ORDER_val] using ha)
    (by simpa only [Array.val_to_slice, CURVE_ORDER_val] using hb) as ⟨s, hl, hw⟩
  change wordsNat _ = _
  rw [Array.from_slice_val _ s (by simpa using hl)]
  simpa only [scNat, Array.val_to_slice, CURVE_ORDER_val] using hw

private theorem scale_high (a : mid.p521.Scalar) (ha : scNat a < n521) :
    mid.p521.Scalar.mont_mul a mid.p521.CURVE_ORDER_MM ⦃ r => scNat r = 2^576 * scNat a % n521 ⦄ := by
  unfold mid.p521.Scalar.mont_mul mid.p521.Scalar.Insts.CoreDefaultDefault.default core.default.DefaultArray.default
  simp only [Array.to_slice_mut, lift, bind_ok]
  step with bignum_montmul_spec (Array.repeat 9#usize core.default.DefaultU64.default).to_slice a.to_slice mid.p521.CURVE_ORDER_MM.to_slice mid.p521.CURVE_ORDER.to_slice (by simp) (by simp) (by simp) as ⟨s, hl, hw⟩
  simp only [Array.length_to_slice, Array.val_to_slice, CURVE_ORDER_val] at hw
  let inv : Nat := 3456741608341858044226647312734204742178973885991393882627514146021406702243005561891980523351771275216371199276427210526853736535481236138591504083100465013
  have bound : wordsNat mid.p521.CURVE_ORDER_MM.val ≤ n521 := by decide +kernel
  have hw' := hw (by decide +kernel) (Nat.mul_le_mul (ha.le.trans (by decide +kernel : n521 ≤ 2^576)) bound)
    inv (by decide +kernel)
  have mm : inv * wordsNat mid.p521.CURVE_ORDER_MM.val % n521 = 2^576 % n521 := by decide +kernel
  change wordsNat _ = _
  rw [Array.from_slice_val _ _ (by simpa using hl), hw',
    show inv * wordsNat a.val * wordsNat mid.p521.CURVE_ORDER_MM.val =
      (inv * wordsNat mid.p521.CURVE_ORDER_MM.val) * wordsNat a.val by ring,
    Nat.mul_mod, mm, ← Nat.mul_mod]

end P521

namespace P256

private theorem scale_high (a : mid.p256.Scalar) (ha : scNat a < n256) :
    mid.p256.Scalar.mont_mul a mid.p256.CURVE_ORDER_MM ⦃ r => scNat r = 2^256 * scNat a % n256 ⦄ := by
  apply WP.spec_mono (scalar_mont_mul_spec _ _ ha (by simpa [scNat, CURVE_ORDER_MM_val] using n256MM_spec.1))
  intro r h
  have c : scNat mid.p256.CURVE_ORDER_MM = n256MM := CURVE_ORDER_MM_val
  rw [h, c,
    show n256RInv * scNat a * n256MM = (n256RInv * n256MM) * scNat a by ring,
    Nat.mul_mod, n256MM_spec.2, ← Nat.mul_mod]

/-- HashToScalar reduces the RFC expansion modulo the order, including zero.
Invalid domain separation tags return the expansion error. -/
theorem hash_to_scalar (h : Runs) (h64 : System.Platform.numBits = 64) (sha : Sha256Blocks)
    (msg : Slice (Slice U8)) (dst : Slice U8)
    (bound : valid 48 32 dst.length → rind.xmd.HashBounds
      (xmdTraitOps mid.sha2.Sha256Context.Insts.RindMidHash_to_curveXmd 64#usize 32#usize)
      maxInput (xmdParts msg).flatten (bv dst.val)) :
    mid.p256.hash_to_curve.hash_to_scalar msg dst ⦃ r =>
      match expand sha256.hash 64 32 (xmdParts msg).flatten (bv dst.val) 48 with
      | none => r = .Err .WrongLength
      | some b => ∃ a, r = .Ok a ∧ scNat a = beNat (ofBv b) % n256 ⦄ := by
  unfold mid.p256.hash_to_curve.hash_to_scalar
  step with new_secret_spec h
  simp only [Array.to_slice_mut, lift, bind_ok]
  let buf := Array.repeat 48#usize 0#u8
  have run := expand_array_spec mid.sha2.Sha256Context.Insts.RindMidHash_to_curveXmd
    64#usize 32#usize (by with_unfolding_all rfl) (by with_unfolding_all rfl) (sha256_trait_contract h64 sha) msg dst buf bound
  step with run as ⟨r, written, post⟩
  cases he : expand sha256.hash 64 32 (xmdParts msg).flatten (bv dst.val) 48 with
  | none =>
    rw [he] at post
    subst r
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  | some bytes =>
    rw [he] at post
    obtain ⟨rfl, hw⟩ := post
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    let arr := buf.from_slice written
    have arrBytes : arr.val = ofBv bytes := hw
    step with core.slice.Slice.split_at.spec arr.to_slice 16#usize (by simp [arr]) as ⟨hi, lo, hhi, hlo, hiBytes, loBytes⟩
    have lowLen : lo.length = 32 := by scalar_tac
    step with be_slice_to_u64x4_spec lo as ⟨o, ho⟩
    rw [ite_eq_left lowLen] at ho
    obtain ⟨b, rfl, hb⟩ := ho
    simp only [core.option.Option.expect, ofOption, bind_ok]
    step with reduce_mod_n_spec b as ⟨low, hlow⟩
    step with be_short_spec hi (by scalar_tac) as ⟨o, a, eqA, ha⟩
    rw [eqA]
    simp only [core.option.Option.expect, ofOption, bind_ok]
    have hiLen : hi.val.length = 16 := hhi
    have small : scNat a < n256 := by
      rw [scNat, ha]
      have bound := beNat_lt hi.val
      rw [hiLen] at bound
      exact bound.trans_le (by decide +kernel)
    step with scale_high a small as ⟨shifted, hs⟩
    step with scalar_add_spec low shifted (by rw [scNat, hlow]; exact Nat.mod_lt _ (by decide +kernel))
      (by rw [hs]; exact Nat.mod_lt _ (by decide +kernel)) as ⟨v, hv⟩
    refine ⟨v, rfl, ?_⟩
    have eq : hi.val ++ lo.val = ofBv bytes := by
      rw [hiBytes, loBytes, List.take_append_drop, Array.val_to_slice, arrBytes]
    have lval : scNat low = beNat lo.val % _ := hlow.trans (by rw [hb])
    have aval : scNat a = beNat hi.val := ha
    rw [hv, hs, lval, aval, Nat.add_mod_mod, Nat.mod_add_mod,
      ← eq, beNat_append, show lo.val.length = 32 from lowLen]
    congr 1
    ring

end P256

namespace P384

private theorem scale_high (a : mid.p384.Scalar) (ha : scNat a < n384) :
    mid.p384.Scalar.mont_mul a mid.p384.CURVE_ORDER_MM ⦃ r => scNat r = 2^384 * scNat a % n384 ⦄ := by
  apply WP.spec_mono (scalar_mont_mul_spec _ _ ha (by simpa [scNat, CURVE_ORDER_MM_val] using n384MM_spec.1))
  intro r h
  have c : scNat mid.p384.CURVE_ORDER_MM = n384MM := CURVE_ORDER_MM_val
  rw [h, c,
    show n384RInv * scNat a * n384MM = (n384RInv * n384MM) * scNat a by ring,
    Nat.mul_mod, n384MM_spec.2, ← Nat.mul_mod]

/-- HashToScalar reduces the RFC expansion modulo the order, including zero.
Invalid domain separation tags return the expansion error. -/
theorem hash_to_scalar (h : Runs) (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    (msg : Slice (Slice U8)) (dst : Slice U8)
    (bound : valid 72 48 dst.length → rind.xmd.HashBounds
      (xmdTraitOps mid.sha2.Sha384Context.Insts.RindMidHash_to_curveXmd 128#usize 48#usize)
      (2 ^ 64 - 1) (xmdParts msg).flatten (bv dst.val)) :
    mid.p384.hash_to_curve.hash_to_scalar msg dst ⦃ r =>
      match expand sha384Bytes 128 48 (xmdParts msg).flatten (bv dst.val) 72 with
      | none => r = .Err .WrongLength
      | some b => ∃ a, r = .Ok a ∧ scNat a = beNat (ofBv b) % n384 ⦄ := by
  unfold mid.p384.hash_to_curve.hash_to_scalar
  step with new_secret_spec h
  simp only [Array.to_slice_mut, lift, bind_ok]
  let buf := Array.repeat 72#usize 0#u8
  have run := expand_array_spec mid.sha2.Sha384Context.Insts.RindMidHash_to_curveXmd
    128#usize 48#usize (by with_unfolding_all rfl) (by with_unfolding_all rfl) (sha384_trait_contract h64 sha) msg dst buf bound
  step with run as ⟨r, written, post⟩
  cases he : expand sha384Bytes 128 48 (xmdParts msg).flatten (bv dst.val) 72 with
  | none =>
    rw [he] at post
    subst r
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  | some bytes =>
    rw [he] at post
    obtain ⟨rfl, hw⟩ := post
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    let arr := buf.from_slice written
    have arrBytes : arr.val = ofBv bytes := hw
    step with core.slice.Slice.split_at.spec arr.to_slice 24#usize (by simp [arr]) as ⟨hi, lo, hhi, hlo, hiBytes, loBytes⟩
    have lowLen : lo.length = 48 := by scalar_tac
    step with be_slice_to_u64x6_spec lo as ⟨o, ho⟩
    rw [ite_eq_left lowLen] at ho
    obtain ⟨b, rfl, hb⟩ := ho
    simp only [core.option.Option.expect, ofOption, bind_ok]
    step with reduce_mod_n_spec b as ⟨low, hlow⟩
    step with be_short_spec hi (by scalar_tac) as ⟨o, a, eqA, ha⟩
    rw [eqA]
    simp only [core.option.Option.expect, ofOption, bind_ok]
    have hiLen : hi.val.length = 24 := hhi
    have small : scNat a < n384 := by
      rw [scNat, ha]
      have bound := beNat_lt hi.val
      rw [hiLen] at bound
      exact bound.trans_le (by decide +kernel)
    step with scale_high a small as ⟨shifted, hs⟩
    step with scalar_add_spec low shifted (by rw [scNat, hlow]; exact Nat.mod_lt _ (by decide +kernel))
      (by rw [hs]; exact Nat.mod_lt _ (by decide +kernel)) as ⟨v, hv⟩
    refine ⟨v, rfl, ?_⟩
    have eq : hi.val ++ lo.val = ofBv bytes := by
      rw [hiBytes, loBytes, List.take_append_drop, Array.val_to_slice, arrBytes]
    have lval : scNat low = beNat lo.val % _ := hlow.trans (by rw [hb])
    have aval : scNat a = beNat hi.val := ha
    rw [hv, hs, lval, aval, Nat.add_mod_mod, Nat.mod_add_mod,
      ← eq, beNat_append, show lo.val.length = 48 from lowLen]
    congr 1
    ring

end P384

namespace P521

/-- HashToScalar reduces the RFC expansion modulo the order, including zero.
Invalid domain separation tags return the expansion error. -/
theorem hash_to_scalar (h : Runs) (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    (msg : Slice (Slice U8)) (dst : Slice U8)
    (bound : valid 98 64 dst.length → rind.xmd.HashBounds
      (xmdTraitOps mid.sha2.Sha512Context.Insts.RindMidHash_to_curveXmd 128#usize 64#usize)
      (2 ^ 64 - 1) (xmdParts msg).flatten (bv dst.val)) :
    mid.p521.hash_to_curve.hash_to_scalar msg dst ⦃ r =>
      match expand sha512Bytes 128 64 (xmdParts msg).flatten (bv dst.val) 98 with
      | none => r = .Err .WrongLength
      | some b => ∃ a, r = .Ok a ∧ scNat a = beNat (ofBv b) % n521 ⦄ := by
  unfold mid.p521.hash_to_curve.hash_to_scalar
  step with new_secret_spec h
  simp only [Array.to_slice_mut, lift, bind_ok]
  let buf := Array.repeat 98#usize 0#u8
  have run := expand_array_spec mid.sha2.Sha512Context.Insts.RindMidHash_to_curveXmd
    128#usize 64#usize (by with_unfolding_all rfl) (by with_unfolding_all rfl) (sha512_trait_contract h64 sha) msg dst buf bound
  step with run as ⟨r, written, post⟩
  cases he : expand sha512Bytes 128 64 (xmdParts msg).flatten (bv dst.val) 98 with
  | none =>
    rw [he] at post
    subst r
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  | some bytes =>
    rw [he] at post
    obtain ⟨rfl, hw⟩ := post
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    let arr := buf.from_slice written
    have arrBytes : arr.val = ofBv bytes := hw
    step with core.slice.Slice.split_at.spec arr.to_slice 26#usize (by simp [arr]) as ⟨hi, lo, hhi, hlo, hiBytes, loBytes⟩
    have lowLen : lo.length = 72 := by scalar_tac
    step with be_slice_to_u64x9_spec lo as ⟨o, ho⟩
    rw [ite_eq_left lowLen] at ho
    obtain ⟨b, rfl, hb⟩ := ho
    simp only [core.option.Option.expect, ofOption, bind_ok]
    step with reduce_mod_n_spec h b as ⟨low, hlow⟩
    step with be_short_spec hi (by scalar_tac) as ⟨o, a, eqA, ha⟩
    rw [eqA]
    simp only [core.option.Option.expect, ofOption, bind_ok]
    have hiLen : hi.val.length = 26 := hhi
    have small : scNat a < n521 := by
      rw [scNat, ha]
      have bound := beNat_lt hi.val
      rw [hiLen] at bound
      exact bound.trans_le (by decide +kernel)
    step with scale_high a small as ⟨shifted, hs⟩
    step with scalar_add_spec low shifted (by rw [scNat, hlow]; exact Nat.mod_lt _ (by decide +kernel))
      (by rw [hs]; exact Nat.mod_lt _ (by decide +kernel)) as ⟨v, hv⟩
    refine ⟨v, rfl, ?_⟩
    have eq : hi.val ++ lo.val = ofBv bytes := by
      rw [hiBytes, loBytes, List.take_append_drop, Array.val_to_slice, arrBytes]
    have lval : scNat low = beNat lo.val % _ := hlow.trans (by rw [hb])
    have aval : scNat a = beNat hi.val := ha
    rw [hv, hs, lval, aval, Nat.add_mod_mod, Nat.mod_add_mod,
      ← eq, beNat_append, show lo.val.length = 72 from lowLen]
    congr 1
    ring

end P521

end rind.x86_64
