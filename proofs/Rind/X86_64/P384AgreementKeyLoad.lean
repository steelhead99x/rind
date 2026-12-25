module
public import Rind.X86_64.KeyLoad
public import Rind.X86_64.P384Agreement
public import Rind.X86_64.Dispatch
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.nist rind.x86_64.curves

/-! The agreement API for P-384 PKCS#8 and SEC 1 keys, over the curve proof and the shared dispatch model. -/

namespace rind.x86_64

namespace P384

/-! ### The agreement API -/

/-- A key and its public key, as the agreement's `load` returns them, for the
scalar `d`. -/
def AgreeLoaded (kp : mid.p384.PrivateKey × high.agreement.PublicKey) (d : Nat) : Prop :=
  wordsNat kp.1.scalar.val = d ∧
    high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref kp.2 ⦃ b => p384PublicKey d b.val ⦄

/-- What the agreement's `load` makes of a decoded SEC 1 key. -/
theorem decoded_tail_spec (h : Runs) (hvg : RunsP384) (algorithm : high.agreement.Algorithm)
    (d : high.sec1.Decoded) :
    (do
      let r1 ← mid.p384.PrivateKey.from_bytes d.private_key
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let «public» ←
          high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.encode_public val algorithm
        match d.public_key with
        | none => ok (core.result.Result.Ok (val, «public»))
        | some encoded =>
          let s ← high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref «public»
          let b ← high.sec1.is_public_key s encoded
          if b
          then ok (core.result.Result.Ok (val, «public»))
          else
            let e ←
              core.convert.IntoFrom.into error.Error.Insts.CoreConvertFromKeyFormatError
                error.KeyFormatError.MismatchedSec1PublicKey
            ok (core.result.Result.Err e)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (mid.p384.PrivateKey × high.agreement.PublicKey) (core.convert.FromSame error.Error) residual)
      ⦃ r => ecLoad n384 p384PublicKey x962Compress384 AgreeLoaded d.private_key.val
        (d.public_key.map (·.val)) r ⦄ := by
  step with from_bytes_spec d.private_key as ⟨r1, hr1⟩
  unfold ecLoad
  split_ifs at hr1 ⊢ with hrange
  · obtain ⟨k, rfl, hk⟩ := hr1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with encode_public_key_spec h hvg k algorithm (hk ▸ hrange.1) (hk ▸ hrange.2) as ⟨pk, hpk⟩
    rw [hk] at hpk
    rcases hpub : d.public_key with _ | enc
    · obtain ⟨s, hs⟩ := WP.spec_exists hpk
      simp only [WP.spec_ok, Option.map_none]
      refine ⟨s.val, hs, ?_⟩
      rw [ite_eq_left (by simp)]
      exact ⟨_, rfl, hk, hpk⟩
    · simp only [Option.map_some]
      have hpk' := hpk
      step with hpk' as ⟨s, hs⟩
      step with is_own_public_key_spec s enc _ hs as ⟨b, hb⟩
      split
      · rename_i hbt
        simp only [WP.spec_ok]
        refine ⟨s.val, hs, ?_⟩
        rw [ite_eq_left (by simpa using hb.mp hbt)]
        exact ⟨_, rfl, hk, hpk⟩
      · rename_i hbf
        simp only [error.Error.Insts.CoreConvertFromKeyFormatError.from, bind_ok, WP.spec_ok]
        refine ⟨s.val, hs, ?_⟩
        rw [ite_eq_right (by simpa using fun h => hbf (hb.mpr h))]
        trivial
  · subst hr1
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem load_pkcs8_spec (h : Runs) (hvg : RunsP384) (algorithm : high.agreement.Algorithm)
    (der : Slice U8) :
    high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.load algorithm (.Pkcs8 der) ⦃ r =>
      ecLoadDer n384 p384PublicKey x962Compress384 AgreeLoaded
        (rind.der.decodeSec1Pkcs8 rind.der.secp384r1Oid) der.val r ⦄ := by
  unfold high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.load
  step with new_secret_spec h
  step with p384_oid_spec as ⟨oi, hoi⟩
  step with sec1_decode_pkcs8_spec der oi as ⟨r, hr⟩
  rw [hoi] at hr
  unfold ecLoadDer
  rcases r with d | e
  · rw [hr]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact decoded_tail_spec h hvg algorithm d
  · rw [hr]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem load_sec1_spec (h : Runs) (hvg : RunsP384) (algorithm : high.agreement.Algorithm)
    (der : Slice U8) :
    high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.load algorithm (.Sec1 der) ⦃ r =>
      ecLoadDer n384 p384PublicKey x962Compress384 AgreeLoaded
        (rind.der.decodeSec1 rind.der.secp384r1Oid) der.val r ⦄ := by
  unfold high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.load
  step with new_secret_spec h
  step with p384_oid_spec as ⟨oi, hoi⟩
  step with sec1_decode_spec der oi as ⟨r, hr⟩
  rw [hoi] at hr
  unfold ecLoadDer
  rcases r with d | e
  · rw [hr]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact decoded_tail_spec h hvg algorithm d
  · rw [hr]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- A key `Keyed::private_key` keeps, from what `load` returned for `d`. -/
theorem keyed_private_key_spec (k : mid.p384.PrivateKey) (pk : high.agreement.PublicKey) (d : Nat)
    (hk : AgreeLoaded (k, pk) d) :
    high.agreement.Keyed.private_key high.curve.P384.Insts.RindHighAgreementAgreePrivateKey k pk ⦃ key => p384Key d key ⦄ := by
  obtain ⟨hk, hpk⟩ := hk
  subst hk
  exact private_key_spec k pk hpk

end P384

/-- A P-384 agreement key loaded from PKCS#8: refused unless its DER decodes,
as `decodeSec1Pkcs8` states, to a key on P-384 whose private key, read
big-endian, is in [1, n), with no public key or its own, and otherwise that
key. -/
theorem p384_from_pkcs8 (h : Runs) (hvg : RunsP384) (der : Slice U8) :
    high.agreement.PrivateKey.from_pkcs8 high.agreement.ECDH_P384 der ⦃ key =>
      ecLoadDer n384 p384PublicKey x962Compress384 (fun key d => p384Key d key)
        (rind.der.decodeSec1Pkcs8 rind.der.secp384r1Oid) der.val key ⦄ := by
  unfold high.agreement.PrivateKey.from_pkcs8 high.agreement.ECDH_P384 high.agreement.Algorithm.load
    high.agreement.Keyed.load
  step with P384.load_pkcs8_spec h hvg _ der as ⟨r, hr⟩
  rcases r with ⟨k, pk⟩ | e
  · obtain ⟨d, hd⟩ := ecLoadDer_ok hr
    step with P384.keyed_private_key_spec k pk d hd as ⟨key, hkey⟩
    refine ecLoadDer_ok_map ?_ hr
    intro d' hd'
    have : d' = d := hd'.1.symm.trans hd.1
    subst this
    exact hkey
  · simp only [WP.spec_ok]
    exact ecLoadDer_err_map hr

/-- A P-384 agreement key loaded from SEC 1: as `p384_from_pkcs8`, decoded as
`decodeSec1` states. -/
theorem p384_from_sec1 (h : Runs) (hvg : RunsP384) (der : Slice U8) :
    high.agreement.PrivateKey.from_sec1 high.agreement.ECDH_P384 der ⦃ key =>
      ecLoadDer n384 p384PublicKey x962Compress384 (fun key d => p384Key d key)
        (rind.der.decodeSec1 rind.der.secp384r1Oid) der.val key ⦄ := by
  unfold high.agreement.PrivateKey.from_sec1 high.agreement.ECDH_P384 high.agreement.Algorithm.load
    high.agreement.Keyed.load
  step with P384.load_sec1_spec h hvg _ der as ⟨r, hr⟩
  rcases r with ⟨k, pk⟩ | e
  · obtain ⟨d, hd⟩ := ecLoadDer_ok hr
    step with P384.keyed_private_key_spec k pk d hd as ⟨key, hkey⟩
    refine ecLoadDer_ok_map ?_ hr
    intro d' hd'
    have : d' = d := hd'.1.symm.trans hd.1
    subst this
    exact hkey
  · simp only [WP.spec_ok]
    exact ecLoadDer_err_map hr

end rind.x86_64
