module
public import Rind.X86_64.KeyLoad
public import Rind.X86_64.P521Keygen
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# P-521 agreement keys loaded from SEC 1 and PKCS#8

The agreement API's `from_pkcs8` and `from_sec1` for P-521, as
`Rind.X86_64.KeyLoad`'s `ecLoadDer` states for P-256 and P-384: refused unless
their DER decodes, as `Rind.Der.Keys`'s `decodeSec1Pkcs8` and `decodeSec1`
state, which accept only DER's encoding of the key, and otherwise loaded from
the private key it holds, read big-endian at any length by `from_bytes_spec`,
checked against the public key it may hold. `admin/prove` writes the aarch64
proof from this file by renaming the target.
-/

namespace rind.x86_64

theorem p521_oid_spec :
    high.curve.P521.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.oid ⦃ o =>
      oidToDer o = rind.der.secp521r1Oid ⦄ := by
  unfold high.curve.P521.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.oid
  step with rind.der.secp521r1_spec as ⟨o, ho⟩
  simp [oidToDer_oidOfDer, ho]

/-- X9.62's compressed encoding of the P-521 point whose uncompressed
encoding is `b`: 2 or 3 by the parity of y's last byte, then x. -/
def x962Compress521 (b : List U8) : List U8 :=
  (2#u8 ||| (b.getLastD 0#u8 &&& 1#u8)) :: b.slice 1 67

namespace P521

/-- `sec1::is_public_key` against an uncompressed P-521 point `s`. -/
theorem sec1_is_public_key_spec (s enc : Slice U8) (xy : List U8) (hs : s.val = 4#u8 :: xy)
    (hxyl : xy.length = 132) :
    high.sec1.is_public_key s enc ⦃ b =>
      b ↔ enc.val = 4#u8 :: xy ∨ enc.val = x962Compress521 (4#u8 :: xy) ∨
        enc.val = x962Hybrid (4#u8 :: xy) ⦄ := by
  unfold high.sec1.is_public_key
  step with P256.split_first_spec s as ⟨o, ho⟩
  rw [hs] at ho
  obtain ⟨t, rfl, ht⟩ := ho
  simp only
  step*
  have hi1 : i1.val = 66 := by
    rw [i1_post]; simp only [Slice.len_val]; rw [Slice.length, ht, hxyl]
  rw [hi1, ht] at x_post2 x_post3
  have hyne : (xy.drop 66) ≠ [] := by simp [hxyl]
  have hlast : (4#u8 :: xy).getLastD 0#u8 = (xy.drop 66).getLast hyne := by
    have hxne : xy ≠ [] := by intro h; simp [h] at hxyl
    rw [List.getLastD_eq_getLast?, List.getLast?_cons, List.getLast_drop, List.getLast?_eq_some_getLast hxne]
    rfl
  have hcomp : x962Compress521 (4#u8 :: xy) = (2#u8 ||| ((xy.drop 66).getLast hyne &&& 1#u8)) :: x.val := by
    rw [x962Compress521, hlast, x_post2]; simp [List.slice]
  have hhyb : x962Hybrid (4#u8 :: xy) = (6#u8 ||| ((xy.drop 66).getLast hyne &&& 1#u8)) :: xy := by
    rw [x962Hybrid, hlast]; simp
  rw [hcomp, hhyb]
  step with P256.split_first_spec enc as ⟨o1, ho1⟩
  rcases he : enc.val with _ | ⟨tag, rest⟩
  · rw [he] at ho1
    subst ho1
    simp only
    step with slice_eq_spec enc s as ⟨b, hb⟩
    rw [hb, he, hs]; simp
  · rw [he] at ho1
    obtain ⟨cs, rfl, hcs⟩ := ho1
    simp only
    have hy : y.val.getLast? = some ((xy.drop 66).getLast hyne) := by
      rw [x_post3, List.getLast?_eq_some_getLast hyne]
    have h4ne2 : (4#u8 : U8) ≠ 2#u8 := by decide
    have h4ne3 : (4#u8 : U8) ≠ 3#u8 := by decide
    have h4ne6 : (4#u8 : U8) ≠ 6#u8 := by decide
    have h4ne7 : (4#u8 : U8) ≠ 7#u8 := by decide
    generalize (4#u8 : U8) = four at hs h4ne2 h4ne3 h4ne6 h4ne7 ⊢
    have hc23 := compress_tag ((List.drop 66 xy).getLast hyne)
    have hh67 := hybrid_tag ((List.drop 66 xy).getLast hyne)
    generalize hc : (2#u8 ||| (List.drop 66 xy).getLast hyne &&& 1#u8) = c at hc23
    generalize hh : (6#u8 ||| (List.drop 66 xy).getLast hyne &&& 1#u8) = h6 at hh67
    have hch : c ≠ h6 := by
      rcases hc23 with h | h <;> rcases hh67 with h' | h' <;> rw [h, h'] <;> decide
    have hcase : ∀ u : U8, u ≠ four → u ≠ h6 →
        (do
          let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 cs x
          if b = true then do
              let o2 ← core.slice.Slice.last y
              core.option.Option.is_some_and
                high.sec1.is_public_key.closure.Insts.CoreOpsFunctionFnOnceTupleShared2U8Bool
                o2 u
            else ok false) ⦃ b => b = true ↔
              u :: rest = four :: xy ∨ u :: rest = c :: x.val ∨ u :: rest = h6 :: xy ⦄ := by
      intro u hu hu6
      step with slice_eq_spec cs x as ⟨b, hb⟩
      rw [hcs] at hb
      split
      · have hr : rest = x.val := hb.mp ‹_›
        simp only [core.slice.Slice.last, bind_ok, hy, core.option.Option.is_some_and,
          high.sec1.is_public_key.closure.Insts.CoreOpsFunctionFnOnceTupleShared2U8Bool.call_once,
          Shared0U8.Insts.CoreOpsBitBitAndU8U8.bitand, lift, WP.spec_ok, hc]
        simp [hr, hu, hu6]
      · have hr : rest ≠ x.val := fun h => ‹¬b = true› (hb.mpr h)
        simp [hr, hu, hu6]
    have hcaseH : ∀ u : U8, u ≠ four → u ≠ c →
        (do
          let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 cs t
          if b = true then do
              let o2 ← core.slice.Slice.last y
              core.option.Option.is_some_and
                high.sec1.is_public_key.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2U8Bool
                o2 u
            else ok false) ⦃ b => b = true ↔
              u :: rest = four :: xy ∨ u :: rest = c :: x.val ∨ u :: rest = h6 :: xy ⦄ := by
      intro u hu huc
      step with slice_eq_spec cs t as ⟨b, hb⟩
      rw [hcs, ht] at hb
      split
      · have hr : rest = xy := hb.mp ‹_›
        simp only [core.slice.Slice.last, bind_ok, hy, core.option.Option.is_some_and,
          high.sec1.is_public_key.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2U8Bool.call_once,
          Shared0U8.Insts.CoreOpsBitBitAndU8U8.bitand, lift, WP.spec_ok, hh]
        simp [hr, hu, huc]
      · have hr : rest ≠ xy := fun h => ‹¬b = true› (hb.mpr h)
        simp [hr, hu, huc]
    conv => lhs; whnf
    split
    · exact hcase _ (fun h => h4ne2 (h ▸ UScalar.eq_of_val_eq rfl))
        (by rcases hh67 with h | h <;> rw [h] <;> decide)
    · exact hcase _ (fun h => h4ne3 (h ▸ UScalar.eq_of_val_eq rfl))
        (by rcases hh67 with h | h <;> rw [h] <;> decide)
    · exact hcaseH _ (fun h => h4ne6 (h ▸ UScalar.eq_of_val_eq rfl))
        (by rcases hc23 with h | h <;> rw [h] <;> decide)
    · exact hcaseH _ (fun h => h4ne7 (h ▸ UScalar.eq_of_val_eq rfl))
        (by rcases hc23 with h | h <;> rw [h] <;> decide)
    · rename_i hn2 hn3 hn6 hn7
      step with slice_eq_spec enc s as ⟨b, hb⟩
      rw [hb, he, hs]
      have hnc : tag ≠ c := by
        rintro rfl
        rcases hc23 with h | h
        · exact hn2 (h.trans (UScalar.eq_of_val_eq rfl))
        · exact hn3 (h.trans (UScalar.eq_of_val_eq rfl))
      have hnh : tag ≠ h6 := by
        rintro rfl
        rcases hh67 with h | h
        · exact hn6 (h.trans (UScalar.eq_of_val_eq rfl))
        · exact hn7 (h.trans (UScalar.eq_of_val_eq rfl))
      simp [hnc, hnh]

/-- `sec1::is_public_key` of a key's own uncompressed public key. -/
theorem is_own_public_key_spec (s enc : Slice U8) (d : Nat) (hs : p521PublicKey d s.val) :
    high.sec1.is_public_key s enc ⦃ b => b ↔ enc.val = s.val ∨ enc.val = x962Compress521 s.val ∨
      enc.val = x962Hybrid s.val ⦄ := by
  obtain ⟨hl, h4, -⟩ := hs
  obtain ⟨xy, hxy⟩ : ∃ xy, s.val = 4#u8 :: xy := by
    revert h4; cases s.val with
    | nil => simp
    | cons a t => intro h4; simp at h4; exact ⟨t, by rw [h4]⟩
  have hxyl : xy.length = 132 := by
    have := congrArg List.length hxy; rw [hl] at this; simp at this; omega
  rw [hxy]
  exact sec1_is_public_key_spec s enc xy hxy hxyl

/-! ### The agreement API -/

/-- A key and its public key, as the agreement's `load` returns them, for the
scalar `d`. -/
def AgreeLoaded (kp : mid.p521.PrivateKey × high.agreement.PublicKey) (d : Nat) : Prop :=
  wordsNat kp.1.scalar.val = d ∧
    high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref kp.2 ⦃ b => p521PublicKey d b.val ⦄

/-- What the agreement's `load` makes of a decoded SEC 1 key. -/
theorem decoded_tail_spec (h : Runs) (algorithm : high.agreement.Algorithm)
    (d : high.sec1.Decoded) :
    (do
      let r1 ← mid.p521.PrivateKey.from_bytes d.private_key
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let «public» ←
          high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.encode_public val algorithm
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
          (mid.p521.PrivateKey × high.agreement.PublicKey) (core.convert.FromSame error.Error) residual)
      ⦃ r => ecLoad n521 p521PublicKey x962Compress521 AgreeLoaded d.private_key.val
        (d.public_key.map (·.val)) r ⦄ := by
  step with from_bytes_spec h d.private_key as ⟨r1, hr1⟩
  unfold ecLoad
  split_ifs at hr1 ⊢ with hrange
  · obtain ⟨k, rfl, hk⟩ := hr1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with encode_public_key_spec h k algorithm (hk ▸ hrange.1) (hk ▸ hrange.2) as ⟨pk, hpk⟩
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

theorem load_pkcs8_spec (h : Runs) (algorithm : high.agreement.Algorithm)
    (der : Slice U8) :
    high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.load algorithm (.Pkcs8 der) ⦃ r =>
      ecLoadDer n521 p521PublicKey x962Compress521 AgreeLoaded
        (rind.der.decodeSec1Pkcs8 rind.der.secp521r1Oid) der.val r ⦄ := by
  unfold high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.load
  step with new_secret_spec h
  step with p521_oid_spec as ⟨oi, hoi⟩
  step with sec1_decode_pkcs8_spec der oi as ⟨r, hr⟩
  rw [hoi] at hr
  unfold ecLoadDer
  rcases r with d | e
  · rw [hr]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact decoded_tail_spec h algorithm d
  · rw [hr]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem load_sec1_spec (h : Runs) (algorithm : high.agreement.Algorithm)
    (der : Slice U8) :
    high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.load algorithm (.Sec1 der) ⦃ r =>
      ecLoadDer n521 p521PublicKey x962Compress521 AgreeLoaded
        (rind.der.decodeSec1 rind.der.secp521r1Oid) der.val r ⦄ := by
  unfold high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.load
  step with new_secret_spec h
  step with p521_oid_spec as ⟨oi, hoi⟩
  step with sec1_decode_spec der oi as ⟨r, hr⟩
  rw [hoi] at hr
  unfold ecLoadDer
  rcases r with d | e
  · rw [hr]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact decoded_tail_spec h algorithm d
  · rw [hr]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- A key `Keyed::private_key` keeps, from what `load` returned for `d`. -/
theorem keyed_private_key_spec (k : mid.p521.PrivateKey) (pk : high.agreement.PublicKey) (d : Nat)
    (hk : AgreeLoaded (k, pk) d) :
    high.agreement.Keyed.private_key high.agreement.p521Agree k pk ⦃ key => p521Key d key ⦄ := by
  obtain ⟨hk, hpk⟩ := hk
  subst hk
  exact private_key_spec k pk hpk

end P521

/-! ## The agreement API -/

/-- A P-521 agreement key loaded from PKCS#8: refused unless its DER decodes,
as `decodeSec1Pkcs8` states, to a key on P-521 whose private key, read
big-endian, is in [1, n), with no public key or its own, and otherwise that
key. -/
theorem p521_from_pkcs8 (h : Runs) (der : Slice U8) :
    high.agreement.PrivateKey.from_pkcs8 high.agreement.ECDH_P521 der ⦃ key =>
      ecLoadDer n521 p521PublicKey x962Compress521 (fun key d => p521Key d key)
        (rind.der.decodeSec1Pkcs8 rind.der.secp521r1Oid) der.val key ⦄ := by
  unfold high.agreement.PrivateKey.from_pkcs8 high.agreement.ECDH_P521 high.agreement.Algorithm.load
    high.agreement.Keyed.load
  simp only [P521.p521Agree_load]
  step with P521.load_pkcs8_spec h _ der as ⟨r, hr⟩
  rcases r with ⟨k, pk⟩ | e
  · obtain ⟨d, hd⟩ := ecLoadDer_ok hr
    step with P521.keyed_private_key_spec k pk d hd as ⟨key, hkey⟩
    refine ecLoadDer_ok_map ?_ hr
    intro d' hd'
    have : d' = d := hd'.1.symm.trans hd.1
    subst this
    exact hkey
  · simp only [WP.spec_ok]
    exact ecLoadDer_err_map hr

/-- A P-521 agreement key loaded from SEC 1: as `p521_from_pkcs8`, decoded as
`decodeSec1` states. -/
theorem p521_from_sec1 (h : Runs) (der : Slice U8) :
    high.agreement.PrivateKey.from_sec1 high.agreement.ECDH_P521 der ⦃ key =>
      ecLoadDer n521 p521PublicKey x962Compress521 (fun key d => p521Key d key)
        (rind.der.decodeSec1 rind.der.secp521r1Oid) der.val key ⦄ := by
  unfold high.agreement.PrivateKey.from_sec1 high.agreement.ECDH_P521 high.agreement.Algorithm.load
    high.agreement.Keyed.load
  simp only [P521.p521Agree_load]
  step with P521.load_sec1_spec h _ der as ⟨r, hr⟩
  rcases r with ⟨k, pk⟩ | e
  · obtain ⟨d, hd⟩ := ecLoadDer_ok hr
    step with P521.keyed_private_key_spec k pk d hd as ⟨key, hkey⟩
    refine ecLoadDer_ok_map ?_ hr
    intro d' hd'
    have : d' = d := hd'.1.symm.trans hd.1
    subst this
    exact hkey
  · simp only [WP.spec_ok]
    exact ecLoadDer_err_map hr

end rind.x86_64
