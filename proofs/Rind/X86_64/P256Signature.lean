module
public import Rind.X86_64.Nist.Funs
public import Rind.X86_64.P256KeyCheck
public import Rind.Slice
public import Rind.X86_64.Rfc6979
public import Rind.X86_64.Sha512
public import Rind.Der.EcdsaSig
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.nist

/-!
# P-256 ECDSA through the signature API

The `p256_ecdsa_*` theorems state what the signature API's `ecdsa` module
returns for `P256_SHA256_FIXED`, and verifies for `P256_SHA256_ASN1`, whose
DER signatures `Rind.Der.EcdsaSig` decodes, in terms of `Rind.Spec`'s ECDSA, through the
dispatch `Rind.X86_64.EcdsaDispatch` models, with SHA-256 as
`Rind.X86_64.Hmac` states it. A signing key checks its public key as
`Rind.X86_64.P256KeyCheck` states. `admin/prove` writes the aarch64 proof
from this file by renaming the target.
-/

namespace rind.x86_64

open P256

namespace P256

theorem static_public_key_uncompressed_spec (h : Runs) (hvg : RunsP256) (k : mid.p256.StaticPrivateKey)
    (hk0 : 0 < scNat k.scalar) (hk : scNat k.scalar < n256) :
    mid.p256.StaticPrivateKey.public_key_uncompressed k ⦃ b => p256PublicKey (scNat k.scalar) b.val ⦄ := by
  obtain ⟨x, y, hq, hc⟩ := g_mult _ hk0 hk
  have := public_key_uncompressed_spec h hvg k hk x y hq hc
  refine WP.spec_mono this fun b ⟨h4, hxy⟩ => ⟨b.property, h4, ?_⟩
  rw [hq, hxy]

/-- The build of a signing key's cached public key: X9.62's uncompressed
encoding of its scalar times G, in the first 65 bytes. -/
theorem point_build_spec (h : Runs) (hvg : RunsP256) (key : P256SigningKey) (d : Nat) (hs : SigningKeyOf key d) :
    high.ecdsa.SigningKey.public_key_uncompressed.closure.Insts.CoreOpsFunctionFnOnceTupleEncodedPoint.call_once
      P256C key () ⦃ ep => ep.len.val = 65 ∧ p256PublicKey d (ep.bytes.val.take 65) ⦄ := by
  obtain ⟨hsd, hd0, hd, -⟩ := hs
  unfold high.ecdsa.SigningKey.public_key_uncompressed.closure.Insts.CoreOpsFunctionFnOnceTupleEncodedPoint.call_once
    high.ecdsa.EncodedPoint.Insts.CoreDefaultDefault.default
  simp only [mid.p256.StaticPrivateKey.Insts.RindHighCurvePrivateKeyScalar.public_key_encode_uncompressed]
  step*
  have hsl : s.length = 133 := by simp [Slice.length, s_post, Array.repeat]
  simp only [mid.p256.PublicKey.BYTES, mid.p256.FieldElement.BYTES, core.slice.Slice.get_mut,
    core.slice.index.SliceIndexRangeUsizeSlice.get_mut]
  step*
  rw [ite_eq_left (by simp [hsl]; scalar_tac)]
  simp only [bind_ok]
  step with static_public_key_uncompressed_spec h hvg key.private_key (hsd ▸ hd0) (hsd ▸ hd) as ⟨a, ha⟩
  have hx : x.val = 65 := by scalar_tac
  have ha65 : a.val.length = 65 := a.property
  have hcp : core.slice.Slice.copy_from_slice core.marker.CopyU8
      (Slice.from (List.slice (0#usize).val x.val s.val) (by simp [List.slice])) a.to_slice =
      ok a.to_slice := by
    simp [core.slice.Slice.copy_from_slice, Slice.len, List.slice, hx, hsl, ha65]
  simp only [lift, bind_ok, hcp, core.result.Result.expect, WP.spec_ok]
  have hl : a.to_slice.length = x.val - (0#usize).val := by simp [Slice.length, hx, ha65]
  simp only [hl, ↓reduceDIte, to_slice_mut_back_post]
  refine ⟨by simp [Slice.len, ha65], ?_⟩
  have hs : s.val.length = 133 := hsl
  rw [Array.from_slice_val _ _ (by simp [hs])]
  have := take_setSlice! s.val a.val 0 (by omega)
  simp only [Nat.zero_add, List.take_zero, List.nil_append, ha65] at this
  rw [← hsd]
  simpa [this] using ha

theorem signing_new_spec (k : mid.p256.StaticPrivateKey)
    (hk0 : 0 < scNat k.scalar) (hk : scNat k.scalar < n256) :
    high.ecdsa.SigningKey.new P256C k ⦃ key => SigningKeyOf key (scNat k.scalar) ⦄ := by
  unfold high.ecdsa.SigningKey.new
  obtain ⟨c, hcn, hco⟩ := encoded_point_cache_new
  simp only [hcn, bind_ok, WP.spec_ok]
  exact ⟨rfl, hk0, hk, hco _⟩

/-- A signing key's public key: X9.62's uncompressed encoding of its scalar
times G, in the first 65 bytes, built on the first read and kept. -/
theorem public_key_bytes_spec (h : Runs) (hvg : RunsP256) (key : P256SigningKey) (d : Nat)
    (hs : SigningKeyOf key d) :
    high.ecdsa.SigningKey.public_key_uncompressed P256C key ⦃ ep =>
      ep.len.val = 65 ∧ p256PublicKey d (ep.bytes.val.take 65) ⦄ := by
  unfold high.ecdsa.SigningKey.public_key_uncompressed
  exact rind.reuseCache.get_or_build_now_spec
    (high.ecdsa.SigningKey.public_key_uncompressed.closure.Insts.CoreOpsFunctionFnOnceTupleEncodedPoint P256C)
    key.public_key key _ hs.2.2.2 (point_build_spec h hvg key d hs)

/-- An encoded point's bytes. -/
theorem encoded_point_as_ref_spec (ep : high.ecdsa.EncodedPoint) (h : ep.len.val ≤ 133) :
    high.ecdsa.EncodedPoint.Insts.CoreConvertAsRefSliceU8.as_ref ep ⦃ s =>
      s.val = ep.bytes.val.take ep.len.val ⦄ := by
  unfold high.ecdsa.EncodedPoint.Insts.CoreConvertAsRefSliceU8.as_ref
  step*
  simp [s_post, List.slice, Array.val_to_slice]

theorem signing_generate_spec (h : Runs) (hfill : getrandom.Returns 32#usize) :
    high.ecdsa.SigningKey.generate P256C ⦃ r =>
      (∀ key, r = .Ok key → ∃ d, SigningKeyOf key d) ∧ ∀ e, r = .Err e → e = .RngFailed ⦄ := by
  unfold high.ecdsa.SigningKey.generate
  step with new_secret_spec h
  step with static_generate_spec h _ (system_draws_at hfill) () trivial as ⟨rr, hrr⟩
  obtain ⟨hok, herr⟩ := hrr
  rcases rr with k | e
  · obtain ⟨hk0, hk⟩ := hok k rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with signing_new_spec k hk0 hk as ⟨key, hkey⟩
    exact ⟨fun key' h' => by cases h'; exact ⟨_, hkey⟩, fun e h => nomatch h⟩
  · simpa [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
      using herr e rfl

theorem split_first_spec {T : Type} (s : Slice T) :
    core.slice.Slice.split_first s ⦃ o =>
      match s.val with
      | [] => o = none
      | x :: rest => ∃ t : Slice T, o = some (x, t) ∧ t.val = rest ⦄ := by
  unfold core.slice.Slice.split_first
  split <;> rename_i h <;> simp [h]

end P256

theorem compress_tag (b : U8) : (2#u8 ||| (b &&& 1#u8)) = 2#u8 ∨ (2#u8 ||| (b &&& 1#u8)) = 3#u8 := by
  have : ∀ v : BitVec 8, (2#8 ||| (v &&& 1#8)) = 2#8 ∨ (2#8 ||| (v &&& 1#8)) = 3#8 := by decide
  rcases this b.bv with h | h
  · left; exact (UScalar.eq_equiv_bv_eq _ _).mpr h
  · right; exact (UScalar.eq_equiv_bv_eq _ _).mpr h

theorem hybrid_tag (b : U8) : (6#u8 ||| (b &&& 1#u8)) = 6#u8 ∨ (6#u8 ||| (b &&& 1#u8)) = 7#u8 := by
  have : ∀ v : BitVec 8, (6#8 ||| (v &&& 1#8)) = 6#8 ∨ (6#8 ||| (v &&& 1#8)) = 7#8 := by decide
  rcases this b.bv with h | h
  · left; exact (UScalar.eq_equiv_bv_eq _ _).mpr h
  · right; exact (UScalar.eq_equiv_bv_eq _ _).mpr h

/-- X9.62's compressed encoding of the point whose uncompressed encoding is
`b`: 2 or 3 by the parity of y's last byte, then x. -/
def x962Compress (b : List U8) : List U8 :=
  (2#u8 ||| (b.getLastD 0#u8 &&& 1#u8)) :: b.slice 1 33

/-- X9.62's hybrid encoding of the point whose uncompressed encoding is `b`:
6 or 7 by the parity of y's last byte, then x and y. -/
def x962Hybrid (b : List U8) : List U8 :=
  (6#u8 ||| (b.getLastD 0#u8 &&& 1#u8)) :: b.drop 1

namespace P256

/-- `sec1::is_public_key` against an uncompressed point `s`. -/
theorem sec1_is_public_key_spec (s enc : Slice U8) (xy : List U8) (hs : s.val = 4#u8 :: xy)
    (hxyl : xy.length = 64) :
    high.sec1.is_public_key s enc ⦃ b =>
      b ↔ enc.val = 4#u8 :: xy ∨ enc.val = x962Compress (4#u8 :: xy) ∨
        enc.val = x962Hybrid (4#u8 :: xy) ⦄ := by
  unfold high.sec1.is_public_key
  step with split_first_spec s as ⟨o, ho⟩
  rw [hs] at ho
  obtain ⟨t, rfl, ht⟩ := ho
  simp only
  step*
  have hi1 : i1.val = 32 := by
    rw [i1_post]; simp only [Slice.len_val]; rw [Slice.length, ht, hxyl]
  rw [hi1, ht] at x_post2 x_post3
  have hyne : (xy.drop 32) ≠ [] := by simp [hxyl]
  have hlast : (4#u8 :: xy).getLastD 0#u8 = (xy.drop 32).getLast hyne := by
    have hxne : xy ≠ [] := by intro h; simp [h] at hxyl
    rw [List.getLastD_eq_getLast?, List.getLast?_cons, List.getLast_drop, List.getLast?_eq_some_getLast hxne]
    rfl
  have hcomp : x962Compress (4#u8 :: xy) = (2#u8 ||| ((xy.drop 32).getLast hyne &&& 1#u8)) :: x.val := by
    rw [x962Compress, hlast, x_post2]; simp [List.slice]
  have hhyb : x962Hybrid (4#u8 :: xy) = (6#u8 ||| ((xy.drop 32).getLast hyne &&& 1#u8)) :: xy := by
    rw [x962Hybrid, hlast]; simp
  rw [hcomp, hhyb]
  step with split_first_spec enc as ⟨o1, ho1⟩
  rcases he : enc.val with _ | ⟨tag, rest⟩
  · rw [he] at ho1
    subst ho1
    simp only
    step with slice_eq_spec enc s as ⟨b, hb⟩
    rw [hb, he, hs]; simp
  · rw [he] at ho1
    obtain ⟨cs, rfl, hcs⟩ := ho1
    simp only
    have hy : y.val.getLast? = some ((xy.drop 32).getLast hyne) := by
      rw [x_post3, List.getLast?_eq_some_getLast hyne]
    have h4ne2 : (4#u8 : U8) ≠ 2#u8 := by decide
    have h4ne3 : (4#u8 : U8) ≠ 3#u8 := by decide
    have h4ne6 : (4#u8 : U8) ≠ 6#u8 := by decide
    have h4ne7 : (4#u8 : U8) ≠ 7#u8 := by decide
    generalize (4#u8 : U8) = four at hs h4ne2 h4ne3 h4ne6 h4ne7 ⊢
    have hc23 := compress_tag ((List.drop 32 xy).getLast hyne)
    have hh67 := hybrid_tag ((List.drop 32 xy).getLast hyne)
    generalize hc : (2#u8 ||| (List.drop 32 xy).getLast hyne &&& 1#u8) = c at hc23
    generalize hh : (6#u8 ||| (List.drop 32 xy).getLast hyne &&& 1#u8) = h6 at hh67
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

theorem is_public_key_spec (h : Runs) (hvg : RunsP256) (key : P256SigningKey) (d : Nat)
    (hs : SigningKeyOf key d) (enc : Slice U8) :
    high.ecdsa.SigningKey.is_public_key P256C key enc ⦃ b =>
      ∃ B, p256PublicKey d B ∧ (b ↔ enc.val = B ∨ enc.val = x962Compress B ∨ enc.val = x962Hybrid B) ⦄ := by
  obtain ⟨hsd, hd0, hd, hown⟩ := hs
  apply is_public_key_of h key enc (hsd ▸ hd0) (hsd ▸ hd)
  swap
  · intro m h4 hm
    obtain ⟨ep, hl, hpk⟩ := WP.spec_exists (public_key_bytes_spec h hvg key d ⟨hsd, hd0, hd, hown⟩)
    cases m
    · refine ⟨_, hpk, ?_⟩
      simp only [Bool.false_eq_true, false_iff, not_or]
      refine ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩
      · have := hm.mpr ⟨by rw [Slice.length, he]; exact hpk.1, by rw [hsd, he]; exact hpk.2.2⟩
        exact Bool.false_ne_true this
      · rw [he, x962Compress, List.head?_cons, Option.some.injEq] at h4
        rcases compress_tag ((ep.bytes.val.take 65).getLastD 0#u8) with h | h <;> rw [h] at h4 <;>
          exact absurd h4 (by decide)
      · rw [he, x962Hybrid, List.head?_cons, Option.some.injEq] at h4
        rcases hybrid_tag ((ep.bytes.val.take 65).getLastD 0#u8) with h | h <;> rw [h] at h4 <;>
          exact absurd h4 (by decide)
    · obtain ⟨hl65, hq⟩ := hm.mp rfl
      exact ⟨enc.val, ⟨hl65, h4, hsd ▸ hq⟩, by simp⟩
  have hs : SigningKeyOf key d := ⟨hsd, hd0, hd, hown⟩
  step with public_key_bytes_spec h hvg key d hs as ⟨ep, hl, hpk⟩
  step with encoded_point_as_ref_spec ep (by rw [hl]; decide) as ⟨sl, hsl⟩
  rw [hl] at hsl
  obtain ⟨xy, hxy⟩ : ∃ xy, ep.bytes.val.take 65 = 4#u8 :: xy := by
    have h4 := hpk.2.1
    revert h4
    cases ep.bytes.val.take 65 with
    | nil => simp
    | cons a t => intro h4; simp at h4; exact ⟨t, by rw [h4]⟩
  have hxyl : xy.length = 64 := by
    have := congrArg List.length hxy; rw [hpk.1] at this; simp at this; omega
  apply WP.spec_mono (sec1_is_public_key_spec sl enc xy (by rw [hsl, hxy]) hxyl)
  intro b hb
  exact ⟨_, hxy ▸ hpk, hb⟩

theorem from_scalar_spec (h : Runs) (hvg : RunsP256) (sk pk : Slice U8) :
    high.ecdsa.SigningKey.from_private_key_and_public_key P256C sk pk ⦃ r =>
      if sk.length ≠ 32 then r = .Err (.KeyRejected .WrongLength)
      else if 0 < beNat sk.val ∧ beNat sk.val < n256 then
        ∃ b, p256PublicKey (beNat sk.val) b ∧
          if pk.val = b ∨ pk.val = x962Compress b ∨ pk.val = x962Hybrid b then ∃ key, r = .Ok key ∧ SigningKeyOf key (beNat sk.val)
          else r = .Err (.KeyRejected .MismatchedPublicKey)
      else r = .Err (.KeyRejected .ScalarOutOfRange) ⦄ := by
  unfold high.ecdsa.SigningKey.from_private_key_and_public_key
  step with new_secret_spec h
  simp only [mid.p256.Scalar.Insts.RindHighCurveScalar.LEN_BYTES, mid.p256.Scalar.BYTES]
  by_cases hl : sk.length = 32
  · have hne : (Slice.len sk != 32#usize) = false := by
      simp only [bne_eq_false_iff_eq]
      apply UScalar.eq_of_val_eq
      simpa [Slice.len, Slice.length] using hl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hl, ne_eq, not_true_eq_false]
    simp only [mid.p256.StaticPrivateKey.Insts.RindHighCurvePrivateKeyScalar.from_bytes,
      mid.p256.StaticPrivateKey.from_bytes]
    step with new_secret_spec h
    step with from_bytes_spec sk as ⟨r, hr⟩
    split_ifs at hr ⊢ with hin
    · obtain ⟨k, rfl, hk⟩ := hr
      simp only [core.result.Result.map, P.Insts.CoreOpsFunctionFnOnceTuplePrivateKeyStaticPrivateKey.call_once,
        mid.p256.StaticPrivateKey.constructor, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      have hk' : scNat k.scalar = beNat sk.val := hk
      step with signing_new_spec k (hk' ▸ hin.1) (hk' ▸ hin.2) as ⟨key, hkey⟩
      rw [hk'] at hkey
      step with is_public_key_spec h hvg key _ hkey pk as ⟨b, B, hB, hb⟩
      split
      · rename_i hbt
        simp only [WP.spec_ok]
        refine ⟨_, hB, ?_⟩
        rw [ite_eq_left (hb.mp hbt)]
        exact ⟨_, rfl, hkey⟩
      · rename_i hbf
        simp only [error.Error.Insts.CoreConvertFromKeyFormatError.from, bind_ok, WP.spec_ok]
        refine ⟨_, hB, ?_⟩
        rw [ite_eq_right (fun h => hbf (hb.mpr h))]
        trivial
    · subst hr
      simp [core.result.Result.map, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · have hne : (Slice.len sk != 32#usize) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h'
      exact hl (by simpa [Slice.len, Slice.length] using congrArg UScalar.val h')
    simp [hne, hl, error.Error.Insts.CoreConvertFromKeyFormatError.from]

/-- `EncodedPoint::copy_from` of bytes that fit an encoded point. -/
theorem encoded_point_copy_from_spec (bytes : Slice U8) (hN : bytes.length ≤ 133) :
    high.ecdsa.EncodedPoint.copy_from bytes ⦃ r => ∃ p, r = .Ok p ∧ p.len.val = bytes.length ∧
      p.bytes.val.take bytes.length = bytes.val ⦄ := by
  unfold high.ecdsa.EncodedPoint.copy_from high.ecdsa.EncodedPoint.Insts.CoreDefaultDefault.default
  step*
  have hsl : s.length = 133 := by simp [Slice.length, s_post]
  have hle : bytes.len ≤ s.length := by scalar_tac
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeToUsizeSlice.get_mut, hle,
    ↓reduceIte]
  step*
  rw [span1_post]
  have hbl : bytes.length = bytes.len.val := by simp [Slice.length, Slice.len]
  have hs : s.val.length = 133 := hsl
  refine ⟨_, rfl, hbl.symm, ?_⟩
  split_ifs
  simp only [to_slice_mut_back_post]
  rw [Array.from_slice_val _ _ (by simp [hs])]
  have := take_setSlice! s.val bytes.val 0 (by simp [Slice.length] at hN; omega)
  simpa using this

end P256

/-- A public key for ECDSA on P-256 with SHA-256 and fixed-length signatures,
whose point is `Q`. -/
def EcdsaPublicKeyOf (pk : high.signature.ecdsa.PublicKey) (Q : P256Point) : Prop :=
  ∃ vk : P256VerifyingKey, VKey Q vk.public_key ∧ pk.key = .P256Sha256Fixed vk

/-- A key pair whose private scalar is `d`, for ECDSA on P-256 with SHA-256
and fixed-length signatures, holding its public key: the scalar times G, and
that point's X9.62 uncompressed encoding. -/
def EcdsaKeyPairOf (kp : high.signature.ecdsa.KeyPair) (d : Nat) : Prop :=
  (∃ signing, kp.key = .P256Sha256Fixed signing ∧ SigningKeyOf signing d) ∧
    EcdsaPublicKeyOf kp.«public» (p256Pow p256G d) ∧
    kp.«public».point.len.val = 65 ∧ p256PublicKey d (kp.«public».point.bytes.val.take 65)

open Classical in
/-- An ECDSA verification's result: accepted exactly when `sig` is 64 bytes,
the big-endian r and s of a valid signature of `e` under `Q`. -/
def ecdsaVerdict (Q : P256Point) (e : Nat) (sig : List U8) (r : core.result.Result Unit error.Error) : Prop :=
  r = if sig.length = 64 ∧ ecdsaP256Verifies Q e (beNat (sig.take 32)) (beNat (sig.drop 32)) then .Ok ()
    else .Err .BadSignature

open Classical in
/-- A DER ECDSA verification's result: accepted exactly when `sig` is the DER
`Ecdsa-Sig-Value` of an r and s, each in its fewest bytes, that are a valid
signature of `e` under `Q`. -/
def ecdsaDerVerdict (Q : P256Point) (e : Nat) (sig : List U8) (r : core.result.Result Unit error.Error) : Prop :=
  r = if ∃ rr ss, sig = rind.der.derSig rr ss ∧ ecdsaP256Verifies Q e rr ss then .Ok () else .Err .BadSignature

/-- The integer ECDSA signs for `msg`: FIPS 180-4's SHA-256 of it, read
big-endian, mod n. -/
def sha256E (msg : List U8) : Nat :=
  (BitVec.fromBEBytes (sha256.hash (bv msg))).toNat % n256

/-- The integer ECDSA signs for `msg` with any hash `H`: its digest's first
`k` bytes, `k` the length of a scalar, read big-endian, mod `n`. -/
def digestE (H : List Byte → List Byte) (k n : Nat) (msg : List U8) : Nat :=
  beNat ((ofBv (H (bv msg))).take k) % n

/-- The digest the ECDSA layer hashes `msg` to, with any hash that meets
`HashSpec`. -/
theorem ecdsa_digest_spec {T C S : Type} {inst : high.hash.Hash T C S} {H : List Byte → List Byte}
    {B L : Nat} {Abs : List U8 → S → Prop} {CAbs : List U8 → C → Prop}
    (hs : HashSpec inst H B L maxInput Abs CAbs) (msg : Slice U8) (hm : msg.length ≤ maxInput) :
    ∃ d dg, inst.hash msg = ok d ∧
      high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d = ok dg ∧
      dg.length = L ∧ dg.val = ofBv (H (bv msg.val)) := by
  obtain ⟨d, hd, hL, hdb⟩ : ∃ d, inst.hash msg = ok d ∧ outLen d.algorithm = L ∧
      digestBytes d = H (bv msg.val) := by
    have h1 := hs.hash_spec msg hm
    generalize inst.hash msg = r at h1 ⊢
    cases r <;> simp_all
  obtain ⟨dg, hdg, hdl, hdv⟩ : ∃ dg, high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d = ok dg ∧
      dg.length = outLen d.algorithm ∧ bv dg.val = digestBytes d := by
    have h1 := digest_as_ref_spec d
    generalize high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d = r at h1 ⊢
    cases r <;> simp_all
  exact ⟨d, dg, hd, hdg, hdl.trans hL, by rw [← hdb, ← hdv, ofBv_bv]⟩

/-- The digest the ECDSA layer hashes `msg` to, given the block functions'
contracts, encodes `sha256E`'s integer. -/
theorem ecdsa_sha256_spec (hsha : Sha256Blocks) (msg : Slice U8) (hm : msg.length ≤ maxInput) :
    ∃ d dg, Sha256Sig.HashInst.hash msg = ok d ∧
      high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d = ok dg ∧ 32 ≤ dg.length ∧
      beNat (dg.val.take 32) % n256 = sha256E msg.val := by
  obtain ⟨d, hd, hL, hdb⟩ : ∃ d, Sha256Hash.hash msg = ok d ∧ outLen d.algorithm = 32 ∧
      digestBytes d = sha256.hash (bv msg.val) := by
    have h1 := (sha256_hashSpec hsha).hash_spec msg hm
    generalize Sha256Hash.hash msg = r at h1 ⊢
    cases r <;> simp_all
  obtain ⟨dg, hdg, hdl, hdv⟩ : ∃ dg, high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d = ok dg ∧
      dg.length = outLen d.algorithm ∧ bv dg.val = digestBytes d := by
    have h1 := digest_as_ref_spec d
    generalize high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d = r at h1 ⊢
    cases r <;> simp_all
  refine ⟨d, dg, hd, hdg, by omega, ?_⟩
  rw [List.take_of_length_le (by simp only [Slice.length] at hdl; omega), sha256E, ← hdb, ← hdv,
    bv, toNat_fromBEBytes]

namespace P256

/-- What the generic layer's verification outcome says, as a verdict on `e`. -/
theorem verdict_of_outcome {Q : P256Point} {dg sig : List U8} {r : core.result.Result Unit error.Error}
    (h : ecdsaVerifyOutcome Q dg sig r) : ecdsaVerdict Q (beNat (dg.take 32) % n256) sig r := by
  unfold ecdsaVerifyOutcome at h
  unfold ecdsaVerdict
  rcases h with ⟨h1, h2, rfl⟩ | ⟨hv, rfl⟩
  · rw [ite_eq_left ⟨h1, h2⟩]
  · rw [ite_eq_right hv]

/-- What `load::<P256, Sha256, Fixed>` makes of a signing key whose scalar is
`d`: a key pair holding it, and its public key, which parses as its own
point. -/
theorem load_tail_spec (h : Runs) (hvg : RunsP256) (hheld : Held) (signing : P256SigningKey) (d : Nat)
    (hs : SigningKeyOf signing d)
    (wrapSigning : P256SigningKey → high.signature.ecdsa.EcdsaKey)
    (wrapVerifying : P256VerifyingKey → high.signature.ecdsa.Key) :
    (do
      let point ← high.ecdsa.SigningKey.public_key_uncompressed P256C signing
      let s ← high.ecdsa.EncodedPoint.Insts.CoreConvertAsRefSliceU8.as_ref point
      let r ← high.ecdsa.VerifyingKey.from_x962_uncompressed P256C s
      let key ← core.result.Result.expect error.Error.Insts.CoreFmtDebug r (toStr "its own point")
      ok (core.result.Result.Ok (E := error.Error)
        { key := wrapSigning signing, «public» := { key := wrapVerifying key, point } }
        : core.result.Result high.signature.ecdsa.KeyPair error.Error)) ⦃ r =>
      ∃ vk ep, r = .Ok { key := wrapSigning signing, «public» := { key := wrapVerifying vk, point := ep } } ∧
        VKey (p256Pow p256G d) vk.public_key ∧ ep.len.val = 65 ∧ p256PublicKey d (ep.bytes.val.take 65) ⦄ := by
  obtain ⟨-, hd0, hd, -⟩ := id hs
  step with public_key_bytes_spec h hvg signing d hs as ⟨ep, hl, hpk⟩
  step with encoded_point_as_ref_spec ep (by rw [hl]; decide) as ⟨sl, hsl⟩
  rw [hl] at hsl
  step with ecdsa_vk_from_x962_spec h hheld sl as ⟨vr, hvr⟩
  obtain ⟨hl65, h4, hq⟩ := id hpk
  obtain ⟨x, y, hxy, hon⟩ := g_mult d hd0 hd
  rw [hq] at hxy
  rw [← hxy] at hon
  unfold x962Outcome at hvr
  rw [hsl, h4] at hvr
  simp only [↓reduceIte, hl65, hon] at hvr
  obtain ⟨vk, rfl, hvk⟩ := hvr
  simp only [core.result.Result.expect, bind_ok, WP.spec_ok]
  exact ⟨vk, _, rfl, by rw [hq]; exact hvk, hl, hpk⟩


/-- ECDSA's verification holds only of an r and s below n, so each fits 32
bytes. -/
theorem verifies_lt {Q : P256Point} {e r s : Nat} (h : ecdsaP256Verifies Q e r s) :
    r < 256 ^ 32 ∧ s < 256 ^ 32 := by
  obtain ⟨-, hr, -, hs, -⟩ := h
  have : n256 < 256 ^ 32 := by unfold n256; norm_num
  omega

/-- `verify_asn1`'s outcome under the key `Q`, for the message's digest `dg`:
`ecdsaDerVerdict` of the integer `verify` takes from it. -/
theorem ecdsa_verify_asn1_spec (h : Runs) (hvg : RunsP256) {H Ctx St : Type}
    (hinst : high.hash.SignatureHash H Ctx St) (key : P256VerifyingKey)
    (Q : P256Point) (hk : VKey Q key.public_key) (hQo : P256OrderOf Q) (msg sig dg : Slice U8)
    (d : high.digest.Digest) (hd : hinst.HashInst.hash msg = ok d)
    (hdg' : high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d = ok dg) (hdg : 32 ≤ dg.length) :
    high.ecdsa.VerifyingKey.verify_asn1 P256C hinst key msg sig ⦃ r =>
      ecdsaDerVerdict Q (beNat (dg.val.take 32) % n256) sig.val r ⦄ := by
  unfold high.ecdsa.VerifyingKey.verify_asn1 high.ecdsa.VerifyingKey.asn1_to_fixed high.ecdsa.der_to_fixed
  step with new_public_spec h
  simp only [mid.p256.Scalar.Insts.RindHighCurveScalar.LEN_BYTES, mid.p256.Scalar.BYTES]
  step with Std.Array.to_slice_mut_spec as ⟨s, back, hs, hb⟩
  step as ⟨i1, hi1⟩
  step as ⟨p, hp1, hp2, hp3⟩
  obtain ⟨s0, back0⟩ := p
  simp only at hp1 hp2 hp3 ⊢
  step with rind.der.der_to_fixed_correct sig s0 32 (by simp only [hp2, hi1]) (by norm_num) as ⟨x, hxl, hx⟩
  obtain ⟨b, f⟩ := x
  simp only at hxl hx ⊢
  have hf64 : f.length = 64 := by rw [hxl, hp2, hi1]
  have hV : ∀ r s, ecdsaP256Verifies Q (beNat (dg.val.take 32) % n256) r s → r < 256 ^ 32 ∧ s < 256 ^ 32 :=
    fun r s hv => verifies_lt hv
  split_ifs at hx with hex
  · obtain ⟨rfl, hall⟩ := hx
    simp only [core.result.Result.Insts.CoreOpsTry.branch]
    simp
    refine WP.spec_mono (ecdsa_verify_spec h hvg hinst key Q hk hQo msg f dg d hd hdg' hdg) fun r hr => ?_
    have hiff := rind.der.der_verifies_iff _ hV hall hex
    unfold ecdsaDerVerdict
    unfold ecdsaVerifyOutcome at hr
    rcases hr with ⟨-, hv, rfl⟩ | ⟨hv, rfl⟩
    · rw [ite_eq_left (hiff.mpr hv)]
    · rw [ite_eq_right (fun h' => hv ⟨hf64, hiff.mp h'⟩)]
  · subst hx
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, ecdsaDerVerdict,
      rind.der.der_verifies_none _ hV hex]

end P256

/-! ## The signature API, `high::signature::ecdsa`, through the modelled dispatch -/

/-- A generated key pair's private scalar is in [1, n), drawn from the system
random source, and it holds its public key; generation is refused only if a
draw fails or none of its 64 draws is in [1, n). The draws themselves are
outside the functional spec. -/
theorem p256_ecdsa_generate (h : Runs) (hvg : RunsP256) (hheld : Held) (hfill : getrandom.Returns 32#usize) :
    high.signature.ecdsa.KeyPair.generate high.signature.ecdsa.sign.P256_SHA256_FIXED ⦃ r =>
      (∀ kp, r = .Ok kp → ∃ d, EcdsaKeyPairOf kp d) ∧ ∀ e, r = .Err e → e = .RngFailed ⦄ := by
  unfold high.signature.ecdsa.KeyPair.generate high.signature.ecdsa.sign.P256_SHA256_FIXED
    high.signature.ecdsa.KeyPair.load
  simp only
  step with signing_generate_spec h hfill as ⟨r, hok, herr⟩
  rcases r with signing | e
  · obtain ⟨d, hd⟩ := hok signing rfl
    simp only
    apply WP.spec_mono (load_tail_spec h hvg hheld signing d hd (fun signing => .P256Sha256Fixed signing) (fun key => .P256Sha256Fixed key))
    rintro r ⟨vk, ep, rfl, hvk, hep, hpk⟩
    exact ⟨fun kp' h' => by cases h'; exact ⟨d, ⟨⟨signing, rfl, hd⟩, ⟨vk, hvk, rfl⟩, hep, hpk⟩⟩, fun e h => nomatch h⟩
  · simp only [WP.spec_ok]
    exact ⟨fun kp h => (nomatch h), fun e' h' => by cases h'; exact herr e rfl⟩

open Classical in
/-- A key pair loaded from a private scalar and the public key it claims:
refused unless the scalar is 32 bytes, in [1, n), and the public key is its
uncompressed, compressed, or hybrid encoding, and otherwise its private scalar is the
scalar. -/
theorem p256_ecdsa_from_scalar_and_public_key (h : Runs) (hvg : RunsP256) (hheld : Held) (sk pk : Slice U8) :
    high.signature.ecdsa.KeyPair.from_scalar_and_public_key high.signature.ecdsa.sign.P256_SHA256_FIXED
      sk pk ⦃ r =>
      if sk.length ≠ 32 then r = .Err (.KeyRejected .WrongLength)
      else if 0 < beNat sk.val ∧ beNat sk.val < n256 then
        ∃ b, p256PublicKey (beNat sk.val) b ∧
          if pk.val = b ∨ pk.val = x962Compress b ∨ pk.val = x962Hybrid b then ∃ kp, r = .Ok kp ∧ EcdsaKeyPairOf kp (beNat sk.val)
          else r = .Err (.KeyRejected .MismatchedPublicKey)
      else r = .Err (.KeyRejected .ScalarOutOfRange) ⦄ := by
  unfold high.signature.ecdsa.KeyPair.from_scalar_and_public_key high.signature.ecdsa.sign.P256_SHA256_FIXED
    high.signature.ecdsa.KeyPair.load
  simp only
  step with from_scalar_spec h hvg sk pk as ⟨r, hr⟩
  split_ifs at hr ⊢ with hl hin
  · subst hr; simp
  · obtain ⟨b, hb, hr⟩ := hr
    by_cases hm : pk.val = b ∨ pk.val = x962Compress b ∨ pk.val = x962Hybrid b
    · rw [ite_eq_left hm] at hr
      obtain ⟨key, rfl, hkey⟩ := hr
      simp only
      apply WP.spec_mono (load_tail_spec h hvg hheld key _ hkey (fun signing => .P256Sha256Fixed signing) (fun key => .P256Sha256Fixed key))
      rintro r ⟨vk, ep, rfl, hvk, hep, hpk⟩
      exact ⟨b, hb, by rw [ite_eq_left hm]; exact ⟨{ key := .P256Sha256Fixed key, «public» := { key := .P256Sha256Fixed vk, point := ep } }, rfl, ⟨⟨key, rfl, hkey⟩, ⟨vk, hvk, rfl⟩, hep, hpk⟩⟩⟩
    · rw [ite_eq_right hm] at hr
      subst hr
      simp only [WP.spec_ok]
      exact ⟨b, hb, by simp [hm]⟩
  · subst hr; simp

/-- A signature's bytes, if signing returns: the big-endian r and s of the
ECDSA signature of `msg`'s SHA-256 under the key pair's scalar, for some
nonce in [1, n), neither zero. Signing is refused only if the nonce's random
input cannot be drawn, a nonce draw fails, or none of a nonce's 64 draws is
in [1, n). The nonces, RFC 6979's hedged with that input, are
outside the functional spec. -/
theorem p256_ecdsa_sign (h : Runs) (hvg : RunsP256) (hfill : getrandom.Returns 16#usize)
    (hsha : Sha256Blocks) (kp : high.signature.ecdsa.KeyPair) (d : Nat) (hkp : EcdsaKeyPairOf kp d)
    (msg : Slice U8) (hm : msg.length ≤ maxInput) :
    high.signature.ecdsa.KeyPair.sign kp msg ⦃ r =>
      (∀ sig, r = .Ok sig → high.signature.ecdsa.Signature.Insts.CoreConvertAsRefSliceU8.as_ref sig ⦃ b =>
        b.length = 64 ∧ ∃ k, 0 < k ∧ k < n256 ∧
          ecdsaP256Sign d k (sha256E msg.val) = some (beNat (b.val.take 32), beNat (b.val.drop 32)) ∧
          beNat (b.val.take 32) ≠ 0 ∧ beNat (b.val.drop 32) ≠ 0 ⦄) ∧
      ∀ err, r = .Err err → err = .RngFailed ⦄div := by
  obtain ⟨⟨signing, hkey, hs⟩, -⟩ := hkp
  obtain ⟨hsd, -, hd, -⟩ := hs
  obtain ⟨dd, dg, hhash, hdg', hdg, he⟩ := ecdsa_sha256_spec hsha msg hm
  rw [← he]
  unfold high.signature.ecdsa.KeyPair.sign high.signature.Buffer.write high.signature.Buffer.new
  rw [hkey]
  simp only [lift, bind_ok, Array.to_slice_mut]
  apply WP.dspec_bind (ecdsa_sign_spec h hvg hfill Sha256Sig (drbg_sha256 hsha) signing (by rw [hsd]; exact hd) msg _ dg dd
    hhash hdg' hdg)
  rintro ⟨r, s1⟩ ⟨hok, herr⟩
  rw [hsd] at hok
  have hr : (Array.repeat 141#usize 0#u8).to_slice.length = 141 := by
    simp only [Slice.length, Array.val_to_slice]; exact (Array.repeat 141#usize 0#u8).property
  rw [hr] at hok herr
  rcases r with out | err
  · obtain ⟨hl64, hs1l, htake, k, hk0, hk, hsign, hr0, hs0⟩ := hok out rfl
    simp only [WP.dspec_ok]
    refine ⟨fun sig hsig => ?_, fun e h => (nomatch h)⟩
    cases hsig
    unfold high.signature.ecdsa.Signature.Insts.CoreConvertAsRefSliceU8.as_ref
    have hlen : out.len.val = 64 := by simpa [Slice.len, Slice.length] using hl64
    apply WP.spec_mono (buffer_as_ref_spec _ (by simp [hlen]))
    intro b hb
    have hbv : b.val = out.val := by
      rw [hb]
      simp only [hlen]
      rw [Array.from_slice_val _ _ (by simp only [Slice.length] at hs1l; rw [hs1l]; rfl)]
      exact htake
    have hbl : b.length = 64 := by simp only [Slice.length, hbv]; exact hl64
    rw [hbv] at ⊢
    exact ⟨hbl, k, hk0, hk, hsign, hr0, hs0⟩
  · simp only [WP.dspec_ok]
    refine ⟨fun sig h => (nomatch h), fun e h => ?_⟩
    cases h
    rcases herr err rfl with ⟨hlt, -⟩ | hrng
    · omega
    · exact hrng

/-- A key pair's public key's bytes: X9.62's uncompressed encoding of its
scalar times the generator. -/
theorem p256_ecdsa_key_pair_public_key (kp : high.signature.ecdsa.KeyPair) (d : Nat)
    (hkp : EcdsaKeyPairOf kp d) :
    (do
      let pk ← high.signature.ecdsa.KeyPair.public_key kp
      high.signature.ecdsa.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk) ⦃ b =>
      p256PublicKey d b.val ⦄ := by
  obtain ⟨-, -, hl, hpk⟩ := hkp
  unfold high.signature.ecdsa.KeyPair.public_key high.signature.ecdsa.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref
  simp only [bind_ok]
  step with P256.encoded_point_as_ref_spec kp.«public».point (by rw [hl]; decide) as ⟨b, hb⟩
  rw [hb, hl]
  exact hpk

/-- Verification with a key pair's public key: ECDSA's verification of
`msg`'s SHA-256 under its scalar times the generator. -/
theorem p256_ecdsa_key_pair_verify (h : Runs) (hvg : RunsP256)
    (hsha : Sha256Blocks) (kp : high.signature.ecdsa.KeyPair) (d : Nat) (hkp : EcdsaKeyPairOf kp d)
    (msg sig : Slice U8) (hm : msg.length ≤ maxInput) :
    (do
      let pk ← high.signature.ecdsa.KeyPair.public_key kp
      high.signature.ecdsa.PublicKey.verify pk msg sig) ⦃ r =>
      ecdsaVerdict (p256Pow p256G d) (sha256E msg.val) sig.val r ⦄ := by
  obtain ⟨⟨-, -, -, hd0, hd, -⟩, ⟨vk, hvk, hpkk⟩, -, -⟩ := hkp
  obtain ⟨dd, dg, hhash, hdg', hdg, he⟩ := ecdsa_sha256_spec hsha msg hm
  rw [← he]
  unfold high.signature.ecdsa.KeyPair.public_key high.signature.ecdsa.PublicKey.verify
  simp only [bind_ok]
  rw [hpkk]
  exact WP.spec_mono (ecdsa_verify_spec h hvg Sha256Sig vk _ hvk (g_mult_order d hd0 hd) msg sig dg dd hhash
    hdg' hdg)
    fun r hr => P256.verdict_of_outcome hr

/-- A P-256 public key parsed from what `sec1::uncompressed` gave:
refused unless it is an X9.62 uncompressed point on the curve, and
otherwise its verification is ECDSA's of a message's SHA-256 under that
point. -/
theorem p256_ecdsa_from_uncompressed (h : Runs) (hvg : RunsP256) (hheld : Held)
    (hsha : Sha256Blocks) (bytes : Slice U8) :
    high.signature.ecdsa.PublicKey.from_uncompressed high.signature.ecdsa.verify.P256_SHA256_FIXED bytes ⦃ r =>
      x962Outcome bytes.val (fun pk => ∀ (msg sig : Slice U8), msg.length ≤ maxInput →
        high.signature.ecdsa.PublicKey.verify pk msg sig ⦃ v =>
          ecdsaVerdict (some (x962Coords bytes.val)) (sha256E msg.val) sig.val v ⦄) r ⦄ := by
  unfold high.signature.ecdsa.PublicKey.from_uncompressed high.signature.ecdsa.verify.P256_SHA256_FIXED
    high.signature.ecdsa.parse_ecdsa_p256_sha256_fixed high.signature.ecdsa.EcdsaVerifier.parse_p256_sha256_fixed
  simp only
  step with ecdsa_vk_from_x962_spec h hheld bytes as ⟨r, hr⟩
  unfold x962Outcome at hr ⊢
  rcases hb : bytes.val.head? with _ | b0
  · simp only [hb] at hr ⊢; subst hr; simp
  · simp only [hb] at hr ⊢
    split_ifs at hr ⊢ with h4 hl hon
    · obtain ⟨vk, rfl, hvk⟩ := hr
      simp only [bind_ok]
      step with P256.encoded_point_copy_from_spec bytes (by simp [hl]) as ⟨p, ep, hp, _hpl, _hpt⟩
      subst hp
      simp only [WP.spec_ok]
      refine ⟨_, rfl, fun msg sig hm => ?_⟩
      obtain ⟨dd, dg, hhash, hdg', hdg, he⟩ := ecdsa_sha256_spec hsha msg hm
      rw [← he]
      exact WP.spec_mono (ecdsa_verify_spec h hvg Sha256Sig vk _ hvk (p256_order _ hvk.1 hvk.2.1) msg sig dg dd hhash
        hdg' hdg)
        fun r hr => P256.verdict_of_outcome hr
    · subst hr; simp
    · subst hr; simp
    · subst hr; simp

/-- A P-256 public key for DER signatures parsed from what
`sec1::uncompressed` gave: refused unless it is an X9.62 uncompressed point
on the curve, and otherwise its verification is ECDSA's of a message's
SHA-256 under that point, of the r and s a DER signature encodes. -/
theorem p256_ecdsa_from_uncompressed_asn1 (h : Runs) (hvg : RunsP256) (hheld : Held)
    (hsha : Sha256Blocks) (bytes : Slice U8) :
    high.signature.ecdsa.PublicKey.from_uncompressed high.signature.ecdsa.verify.P256_SHA256_ASN1 bytes ⦃ r =>
      x962Outcome bytes.val (fun pk => ∀ (msg sig : Slice U8), msg.length ≤ maxInput →
        high.signature.ecdsa.PublicKey.verify pk msg sig ⦃ v =>
          ecdsaDerVerdict (some (x962Coords bytes.val)) (sha256E msg.val) sig.val v ⦄) r ⦄ := by
  unfold high.signature.ecdsa.PublicKey.from_uncompressed high.signature.ecdsa.verify.P256_SHA256_ASN1
    high.signature.ecdsa.parse_ecdsa_p256_sha256_asn1 high.signature.ecdsa.EcdsaVerifier.parse_p256_sha256_asn1
  simp only
  step with ecdsa_vk_from_x962_spec h hheld bytes as ⟨r, hr⟩
  unfold x962Outcome at hr ⊢
  rcases hb : bytes.val.head? with _ | b0
  · simp only [hb] at hr ⊢; subst hr; simp
  · simp only [hb] at hr ⊢
    split_ifs at hr ⊢ with h4 hl hon
    · obtain ⟨vk, rfl, hvk⟩ := hr
      simp only [bind_ok]
      step with P256.encoded_point_copy_from_spec bytes (by simp [hl]) as ⟨p, ep, hp, _hpl, _hpt⟩
      subst hp
      simp only [WP.spec_ok]
      refine ⟨_, rfl, fun msg sig hm => ?_⟩
      obtain ⟨dd, dg, hhash, hdg', hdg, he⟩ := ecdsa_sha256_spec hsha msg hm
      rw [← he]
      exact P256.ecdsa_verify_asn1_spec h hvg Sha256Sig vk _ hvk (p256_order _ hvk.1 hvk.2.1) msg sig dg dd hhash
        hdg' hdg
    · subst hr; simp
    · subst hr; simp
    · subst hr; simp

end rind.x86_64
