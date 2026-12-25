module
public import Rind.X86_64.Nist.Funs
public import Rind.X86_64.P521KeyCheck
public import Rind.X86_64.P521KeyLoad
public import Rind.X86_64.P256Signature
public import Rind.X86_64.Sha512
import all Rind.ReuseCache
import all Rind.ReuseCache.TypesExternal
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.nist

/-!
# P-521 ECDSA through the signature API

The `p521_ecdsa_*` theorems state what the signature API's `ecdsa` module
returns for `P521_SHA512_FIXED`, and verifies for `P521_SHA512_ASN1`, whose
DER signatures `Rind.Der.EcdsaSig` decodes, in terms of `Rind.Spec`'s ECDSA,
through the dispatch `Rind.X86_64.EcdsaDispatch` models, with SHA-512 as
`Rind.X86_64.Sha512` states it. A signing key checks its public key as
`Rind.X86_64.P521KeyCheck` states. The proof is `Rind.X86_64.P384Signature`'s
at P-521's lengths: 66-byte scalars, 133-byte points, and 132-byte
signatures, whose SHA-512 digest of 64 bytes ECDSA reads whole. Its key
pairs loaded from PKCS#8 and SEC 1 are `Rind.X86_64.KeyLoad`'s `ecLoadDer`,
through `SigningKey::from_decoded`, as P-384's are. `admin/prove`
reuses this proof on aarch64 and armv7, with armv7's slice length bound.
-/

namespace rind.x86_64

open P521

/-- The one invariant of the cache in a P-521 signing key: X9.62's
uncompressed encoding of the key's scalar times G, in the first 133 bytes. -/
@[no_expose] def KeepsPublicKey521 (key : P521SigningKey) : Prop :=
  rind.reuseCache.Owns key.public_key fun ep =>
    ep.len.val = 133 ∧ p521PublicKey (scNat key.private_key.scalar) (ep.bytes.val.take 133)

/-- `ReuseCache::new` gives a new key it. -/
theorem KeepsPublicKey521.new : ∃ c, low.generic.reuse_cache.ReuseCache.new
    high.ecdsa.EncodedPoint.Insts.CoreDefaultDefault = ok c ∧
    ∀ key : P521SigningKey, key.public_key = c → KeepsPublicKey521 key :=
  have ⟨c, hc, h⟩ := rind.reuseCache.new_exists high.ecdsa.EncodedPoint.Insts.CoreDefaultDefault _
    (by simp [high.ecdsa.EncodedPoint.Insts.CoreDefaultDefault.default]; rfl)
  ⟨c, hc, by rintro _ rfl; exact h _⟩

/-- Every read of the kept public key gives it, if the read's build does. -/
theorem KeepsPublicKey521.get_or_build_now {F : Type} {key : P521SigningKey} (h : KeepsPublicKey521 key)
    {C : core.marker.Copy high.ecdsa.EncodedPoint} {D : core.default.Default high.ecdsa.EncodedPoint}
    (B : core.ops.function.FnOnce F Unit high.ecdsa.EncodedPoint) (build : F)
    (hbuild : B.call_once build () ⦃ ep =>
      ep.len.val = 133 ∧ p521PublicKey (scNat key.private_key.scalar) (ep.bytes.val.take 133) ⦄) :
    low.generic.reuse_cache.ReuseCache.get_or_build_now C D B key.public_key build ⦃ ep =>
      ep.len.val = 133 ∧ p521PublicKey (scNat key.private_key.scalar) (ep.bytes.val.take 133) ⦄ :=
  rind.reuseCache.get_or_build_now_spec B key.public_key build _ h hbuild

/-- A P-521 signing key whose private scalar is `d`, in [1, n). -/
def SigningKeyOf521 (key : P521SigningKey) (d : Nat) : Prop :=
  scNat key.private_key.scalar = d ∧ 0 < d ∧ d < n521 ∧ KeepsPublicKey521 key

namespace P521

theorem static_public_key_uncompressed_spec (h : Runs) (k : mid.p521.StaticPrivateKey)
    (hk0 : 0 < scNat k.scalar) (hk : scNat k.scalar < n521) :
    mid.p521.StaticPrivateKey.public_key_uncompressed k ⦃ b => p521PublicKey (scNat k.scalar) b.val ⦄ := by
  obtain ⟨x, y, hq, hc⟩ := p521_g_mult _ hk0 hk
  unfold mid.p521.StaticPrivateKey.public_key_uncompressed
  step with new_secret_spec h
  step with public_point_spec h k x y hk hq hc as ⟨pt, hx, hy, hpx, hpy⟩
  step with as_bytes_uncompressed_spec pt hx hy as ⟨b, hb4, hbc⟩
  exact ⟨b.property, hb4, by rw [hq, hbc, hpx, hpy]⟩

/-- The build of a signing key's cached public key: X9.62's uncompressed
encoding of its scalar times G, in the first 133 bytes. -/
theorem point_build_spec (h : Runs) (key : P521SigningKey) (d : Nat) (hs : SigningKeyOf521 key d) :
    high.ecdsa.SigningKey.public_key_uncompressed.closure.Insts.CoreOpsFunctionFnOnceTupleEncodedPoint.call_once
      P521C key () ⦃ ep => ep.len.val = 133 ∧ p521PublicKey d (ep.bytes.val.take 133) ⦄ := by
  obtain ⟨hsd, hd0, hd, -⟩ := hs
  unfold high.ecdsa.SigningKey.public_key_uncompressed.closure.Insts.CoreOpsFunctionFnOnceTupleEncodedPoint.call_once
    high.ecdsa.EncodedPoint.Insts.CoreDefaultDefault.default
  simp only [mid.p521.StaticPrivateKey.Insts.RindHighCurvePrivateKeyScalar.public_key_encode_uncompressed]
  step*
  have hsl : s.length = 133 := by simp [Slice.length, s_post, Array.repeat]
  simp only [mid.p521.PublicKey.BYTES, mid.p521.FieldElement.BYTES, core.slice.Slice.get_mut,
    core.slice.index.SliceIndexRangeUsizeSlice.get_mut]
  step*
  rw [ite_eq_left (by simp [hsl]; scalar_tac)]
  simp only [bind_ok]
  step with static_public_key_uncompressed_spec h key.private_key (hsd ▸ hd0) (hsd ▸ hd) as ⟨a, ha⟩
  have hx : x.val = 133 := by scalar_tac
  have ha133 : a.val.length = 133 := a.property
  have hcp : core.slice.Slice.copy_from_slice core.marker.CopyU8
      (Slice.from (List.slice (0#usize).val x.val s.val) (by simp [List.slice])) a.to_slice =
      ok a.to_slice := by
    simp [core.slice.Slice.copy_from_slice, Slice.len, List.slice, hx, hsl, ha133]
  simp only [lift, bind_ok, hcp, core.result.Result.expect, WP.spec_ok]
  have hl : a.to_slice.length = x.val - (0#usize).val := by simp [Slice.length, hx, ha133]
  simp only [hl, ↓reduceDIte, to_slice_mut_back_post]
  refine ⟨by simp [Slice.len, ha133], ?_⟩
  have hs : s.val.length = 133 := hsl
  rw [Array.from_slice_val _ _ (by simp [hs])]
  have := take_setSlice! s.val a.val 0 (by omega)
  simp only [Nat.zero_add, List.take_zero, List.nil_append, ha133] at this
  rw [← hsd]
  simpa [this] using ha

theorem signing_new_spec (k : mid.p521.StaticPrivateKey)
    (hk0 : 0 < scNat k.scalar) (hk : scNat k.scalar < n521) :
    high.ecdsa.SigningKey.new P521C k ⦃ key => SigningKeyOf521 key (scNat k.scalar) ⦄ := by
  unfold high.ecdsa.SigningKey.new
  obtain ⟨c, hcn, hco⟩ := KeepsPublicKey521.new
  simp only [hcn, bind_ok, WP.spec_ok]
  exact ⟨rfl, hk0, hk, hco _ rfl⟩

/-- A signing key's public key: X9.62's uncompressed encoding of its scalar
times G, in the first 133 bytes, built on the first read and kept. -/
theorem public_key_bytes_spec (h : Runs) (key : P521SigningKey) (d : Nat)
    (hs : SigningKeyOf521 key d) :
    high.ecdsa.SigningKey.public_key_uncompressed P521C key ⦃ ep =>
      ep.len.val = 133 ∧ p521PublicKey d (ep.bytes.val.take 133) ⦄ := by
  unfold high.ecdsa.SigningKey.public_key_uncompressed
  obtain rfl := hs.1
  exact hs.2.2.2.get_or_build_now
    (high.ecdsa.SigningKey.public_key_uncompressed.closure.Insts.CoreOpsFunctionFnOnceTupleEncodedPoint P521C)
    key (point_build_spec h key _ hs)

theorem signing_generate_spec (h : Runs) (hfill : getrandom.Returns 66#usize) :
    high.ecdsa.SigningKey.generate P521C ⦃ r =>
      (∀ key, r = .Ok key → ∃ d, SigningKeyOf521 key d) ∧ ∀ e, r = .Err e → e = .RngFailed ⦄ := by
  unfold high.ecdsa.SigningKey.generate
  step with new_secret_spec h
  simp only [high.curve.P521.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.generate_random_key]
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

theorem is_public_key_spec (h : Runs) (key : P521SigningKey) (d : Nat)
    (hs : SigningKeyOf521 key d) (enc : Slice U8) :
    high.ecdsa.SigningKey.is_public_key P521C key enc ⦃ b =>
      ∃ B, p521PublicKey d B ∧ (b ↔ enc.val = B ∨ enc.val = x962Compress521 B ∨ enc.val = x962Hybrid B) ⦄ := by
  obtain ⟨hsd, hd0, hd, hown⟩ := hs
  apply is_public_key_of h key enc (hsd ▸ hd0) (hsd ▸ hd)
  swap
  · intro m h4 hm
    obtain ⟨ep, hl, hpk⟩ := WP.spec_exists (public_key_bytes_spec h key d ⟨hsd, hd0, hd, hown⟩)
    cases m
    · refine ⟨_, hpk, ?_⟩
      simp only [Bool.false_eq_true, false_iff, not_or]
      refine ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩
      · have := hm.mpr ⟨by rw [Slice.length, he]; exact hpk.1, by rw [hsd, he]; exact hpk.2.2⟩
        exact Bool.false_ne_true this
      · rw [he, x962Compress521, List.head?_cons, Option.some.injEq] at h4
        rcases compress_tag ((ep.bytes.val.take 133).getLastD 0#u8) with h | h <;> rw [h] at h4 <;>
          exact absurd h4 (by decide)
      · rw [he, x962Hybrid, List.head?_cons, Option.some.injEq] at h4
        rcases hybrid_tag ((ep.bytes.val.take 133).getLastD 0#u8) with h | h <;> rw [h] at h4 <;>
          exact absurd h4 (by decide)
    · obtain ⟨hl133, hq⟩ := hm.mp rfl
      exact ⟨enc.val, ⟨hl133, h4, hsd ▸ hq⟩, by simp⟩
  have hs : SigningKeyOf521 key d := ⟨hsd, hd0, hd, hown⟩
  step with public_key_bytes_spec h key d hs as ⟨ep, hl, hpk⟩
  step with P256.encoded_point_as_ref_spec ep (by simp [hl]) as ⟨sl, hsl⟩
  rw [hl] at hsl
  obtain ⟨xy, hxy⟩ : ∃ xy, ep.bytes.val.take 133 = 4#u8 :: xy := by
    have h4 := hpk.2.1
    revert h4
    cases ep.bytes.val.take 133 with
    | nil => simp
    | cons a t => intro h4; simp at h4; exact ⟨t, by rw [h4]⟩
  have hxyl : xy.length = 132 := by
    have := congrArg List.length hxy; rw [hpk.1] at this; simp at this; omega
  apply WP.spec_mono (sec1_is_public_key_spec sl enc xy (by rw [hsl, hxy]) hxyl)
  intro b hb
  exact ⟨_, hxy ▸ hpk, hb⟩

theorem from_scalar_spec (h : Runs) (sk pk : Slice U8) :
    high.ecdsa.SigningKey.from_private_key_and_public_key P521C sk pk ⦃ r =>
      if sk.length ≠ 66 then r = .Err (.KeyRejected .WrongLength)
      else if 0 < beNat sk.val ∧ beNat sk.val < n521 then
        ∃ b, p521PublicKey (beNat sk.val) b ∧
          if pk.val = b ∨ pk.val = x962Compress521 b ∨ pk.val = x962Hybrid b then
            ∃ key, r = .Ok key ∧ SigningKeyOf521 key (beNat sk.val)
          else r = .Err (.KeyRejected .MismatchedPublicKey)
      else r = .Err (.KeyRejected .ScalarOutOfRange) ⦄ := by
  unfold high.ecdsa.SigningKey.from_private_key_and_public_key
  step with new_secret_spec h
  simp only [mid.p521.Scalar.Insts.RindHighCurveScalar.LEN_BYTES, mid.p521.Scalar.BYTES]
  by_cases hl : sk.length = 66
  · have hne : (Slice.len sk != 66#usize) = false := by
      simp only [bne_eq_false_iff_eq]
      apply UScalar.eq_of_val_eq
      simpa [Slice.len, Slice.length] using hl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hl, ne_eq, not_true_eq_false]
    simp only [mid.p521.StaticPrivateKey.Insts.RindHighCurvePrivateKeyScalar.from_bytes,
      mid.p521.StaticPrivateKey.from_bytes]
    step with new_secret_spec h
    step with from_bytes_spec h sk as ⟨r, hr⟩
    split_ifs at hr ⊢ with hin
    · obtain ⟨k, rfl, hk⟩ := hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      have hk' : scNat k.scalar = beNat sk.val := hk
      step with signing_new_spec k (hk' ▸ hin.1) (hk' ▸ hin.2) as ⟨key, hkey⟩
      rw [hk'] at hkey
      step with is_public_key_spec h key _ hkey pk as ⟨b, B, hB, hb⟩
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
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  · have hne : (Slice.len sk != 66#usize) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h'
      exact hl (by simpa [Slice.len, Slice.length] using congrArg UScalar.val h')
    simp [hne, hl, error.Error.Insts.CoreConvertFromKeyFormatError.from]

/-! ### Loading a signing key from SEC 1 and PKCS#8 -/

/-- What `SigningKey::from_decoded` makes of a decoded SEC 1 key: the
private key, read big-endian at any length by `from_bytes_spec`, refused
outside [1, n), and checked against the public key it may hold. -/
theorem from_decoded_spec (h : Runs) (d : high.sec1.Decoded) :
    high.ecdsa.SigningKey.from_decoded P521C d ⦃ r =>
      ecLoad n521 p521PublicKey x962Compress521 SigningKeyOf521 d.private_key.val
        (d.public_key.map (·.val)) r ⦄ := by
  unfold high.ecdsa.SigningKey.from_decoded
  simp only [mid.p521.StaticPrivateKey.Insts.RindHighCurvePrivateKeyScalar.from_bytes,
    mid.p521.StaticPrivateKey.from_bytes]
  step with new_secret_spec h
  step with from_bytes_spec h d.private_key as ⟨r, hr⟩
  unfold ecLoad
  split_ifs at hr ⊢ with hin
  · obtain ⟨k, rfl, hk⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hk' : scNat k.scalar = beNat d.private_key.val := hk
    step with signing_new_spec k (hk' ▸ hin.1) (hk' ▸ hin.2) as ⟨key, hkey⟩
    rw [hk'] at hkey
    rcases hpub : d.public_key with _ | enc
    · obtain ⟨ep, -, hpk⟩ := WP.spec_exists (public_key_bytes_spec h key _ hkey)
      simp only [WP.spec_ok, Option.map_none]
      refine ⟨_, hpk, ?_⟩
      rw [ite_eq_left (by simp)]
      exact ⟨_, rfl, hkey⟩
    · simp only [Option.map_some]
      step with is_public_key_spec h key _ hkey enc as ⟨b, B, hB, hb⟩
      split
      · rename_i hbt
        simp only [WP.spec_ok]
        refine ⟨B, hB, ?_⟩
        rw [ite_eq_left (by simpa using hb.mp hbt)]
        exact ⟨_, rfl, hkey⟩
      · rename_i hbf
        simp only [error.Error.Insts.CoreConvertFromKeyFormatError.from, bind_ok, WP.spec_ok]
        refine ⟨B, hB, ?_⟩
        rw [ite_eq_right (by simpa using fun h => hbf (hb.mpr h))]
        trivial
  · subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

theorem from_pkcs8_der_spec (h : Runs) (der : Slice U8) :
    high.ecdsa.SigningKey.from_pkcs8_der P521C der ⦃ r =>
      ecLoadDer n521 p521PublicKey x962Compress521 SigningKeyOf521
        (rind.der.decodeSec1Pkcs8 rind.der.secp521r1Oid) der.val r ⦄ := by
  unfold high.ecdsa.SigningKey.from_pkcs8_der
  step with new_secret_spec h
  step with p521_oid_spec as ⟨oi, hoi⟩
  step with sec1_decode_pkcs8_spec der oi as ⟨r, hr⟩
  rw [hoi] at hr
  unfold ecLoadDer
  rcases r with d | e
  · rw [hr]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact from_decoded_spec h d
  · rw [hr]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem from_sec1_der_spec (h : Runs) (der : Slice U8) :
    high.ecdsa.SigningKey.from_sec1_der P521C der ⦃ r =>
      ecLoadDer n521 p521PublicKey x962Compress521 SigningKeyOf521
        (rind.der.decodeSec1 rind.der.secp521r1Oid) der.val r ⦄ := by
  unfold high.ecdsa.SigningKey.from_sec1_der
  step with new_secret_spec h
  step with p521_oid_spec as ⟨oi, hoi⟩
  step with sec1_decode_spec der oi as ⟨r, hr⟩
  rw [hoi] at hr
  unfold ecLoadDer
  rcases r with d | e
  · rw [hr]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact from_decoded_spec h d
  · rw [hr]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]


end P521

/-- A public key for ECDSA on P-521 with SHA-512 and fixed-length signatures,
whose point is `Q`. -/
def EcdsaPublicKeyOf521 (pk : high.signature.ecdsa.PublicKey) (Q : nist.Point) : Prop :=
  ∃ vk : P521VerifyingKey, P521.VKey Q vk.public_key ∧ pk.key = .P521Sha512Fixed vk

/-- A key pair whose private scalar is `d`, for ECDSA on P-521 with SHA-512
and fixed-length signatures, holding its public key: the scalar times G, and
that point's X9.62 uncompressed encoding. -/
def EcdsaKeyPairOf521 (kp : high.signature.ecdsa.KeyPair) (d : Nat) : Prop :=
  (∃ signing, kp.key = .P521Sha512Fixed signing ∧ SigningKeyOf521 signing d) ∧
    EcdsaPublicKeyOf521 kp.«public» (p521Pow p521G d) ∧
    kp.«public».point.len.val = 133 ∧ p521PublicKey d (kp.«public».point.bytes.val.take 133)

open Classical in
/-- A P-521 ECDSA verification's result: accepted exactly when `sig` is 132
bytes, the big-endian r and s of a valid signature of `e` under `Q`. -/
def ecdsaVerdict521 (Q : nist.Point) (e : Nat) (sig : List U8) (r : core.result.Result Unit error.Error) :
    Prop :=
  r = if sig.length = 132 ∧ ecdsaP521Verifies Q e (beNat (sig.take 66)) (beNat (sig.drop 66)) then .Ok ()
    else .Err .BadSignature

open Classical in
/-- A P-521 DER ECDSA verification's result: accepted exactly when `sig` is
the DER `Ecdsa-Sig-Value` of an r and s, each in its fewest bytes, that are a
valid signature of `e` under `Q`. -/
def ecdsaDerVerdict521 (Q : nist.Point) (e : Nat) (sig : List U8) (r : core.result.Result Unit error.Error) :
    Prop :=
  r = if ∃ rr ss, sig = rind.der.derSig rr ss ∧ ecdsaP521Verifies Q e rr ss then .Ok () else .Err .BadSignature

/-- The integer ECDSA signs for `msg` on P-521: FIPS 180-4's SHA-512 of it,
read big-endian, mod n. -/
def sha512E (msg : List U8) : Nat :=
  beNat (sha512 msg) % n521

/-- The digest the ECDSA layer hashes `msg` to, given the SHA-512 block
routine's contract, encodes `sha512E`'s integer. -/
theorem ecdsa_sha512_spec (hsha : RunsSha512) (msg : Slice U8) (hm : msg.length ≤ maxInput) :
    ∃ d dg, Sha512Sig.HashInst.hash msg = ok d ∧
      high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d = ok dg ∧
      beNat (dg.val.take 66) % n521 = sha512E msg.val := by
  obtain ⟨d, hd, hL, hdb⟩ : ∃ d, Sha512Sig.HashInst.hash msg = ok d ∧ outLen d.id = 64 ∧
      digestBytes d = sha512Bytes (bv msg.val) := by
    have h1 := (sha512_hashSpec hsha).hash_spec msg hm
    generalize Sha512Sig.HashInst.hash msg = r at h1 ⊢
    cases r <;> simp_all
  obtain ⟨dg, hdg, hdl, hdv⟩ : ∃ dg, high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d = ok dg ∧
      dg.length = outLen d.id ∧ bv dg.val = digestBytes d := by
    have h1 := digest_as_ref_spec d
    generalize high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d = r at h1 ⊢
    cases r <;> simp_all
  refine ⟨d, dg, hd, hdg, ?_⟩
  have hdgv : dg.val = sha512 msg.val := by
    have := congrArg ofBv (hdv.trans hdb)
    rwa [ofBv_bv, sha512Bytes, ofBv_bv, ofBv_bv] at this
  rw [List.take_of_length_le (by simp only [Slice.length] at hdl; omega), sha512E, hdgv]

namespace P521

/-- What the generic layer's verification outcome says, as a verdict on `e`. -/
theorem verdict_of_outcome {Q : nist.Point} {dg sig : List U8} {r : core.result.Result Unit error.Error}
    (h : ecdsaVerifyOutcome Q dg sig r) : ecdsaVerdict521 Q (beNat (dg.take 66) % n521) sig r := by
  unfold ecdsaVerifyOutcome at h
  unfold ecdsaVerdict521
  rcases h with ⟨h1, h2, rfl⟩ | ⟨hv, rfl⟩
  · rw [ite_eq_left ⟨h1, h2⟩]
  · rw [ite_eq_right hv]

/-- What `load::<P521, Sha512, Fixed>` makes of a signing key whose scalar
is `d`: a key pair holding it, and its public key, which parses as its own
point. -/
theorem load_tail_spec (h : Runs) (hheld : Held) (signing : P521SigningKey) (d : Nat)
    (hs : SigningKeyOf521 signing d)
    (wrapSigning : P521SigningKey → high.signature.ecdsa.EcdsaKey)
    (wrapVerifying : P521VerifyingKey → high.signature.ecdsa.Key) :
    (do
      let point ← high.ecdsa.SigningKey.public_key_uncompressed P521C signing
      let s ← high.ecdsa.EncodedPoint.Insts.CoreConvertAsRefSliceU8.as_ref point
      let r ← high.ecdsa.VerifyingKey.from_x962_uncompressed P521C s
      let key ← core.result.Result.expect error.Error.Insts.CoreFmtDebug r (toStr "its own point")
      ok (core.result.Result.Ok (E := error.Error)
        { key := wrapSigning signing, «public» := { key := wrapVerifying key, point } }
        : core.result.Result high.signature.ecdsa.KeyPair error.Error)) ⦃ r =>
      ∃ vk ep, r = .Ok { key := wrapSigning signing, «public» := { key := wrapVerifying vk, point := ep } } ∧
        VKey (p521Pow p521G d) vk.public_key ∧ ep.len.val = 133 ∧ p521PublicKey d (ep.bytes.val.take 133) ⦄ := by
  obtain ⟨-, hd0, hd, -⟩ := id hs
  step with public_key_bytes_spec h signing d hs as ⟨ep, hl, hpk⟩
  step with P256.encoded_point_as_ref_spec ep (by simp [hl]) as ⟨sl, hsl⟩
  rw [hl] at hsl
  step with ecdsa_vk_from_x962_spec h hheld sl as ⟨vr, hvr⟩
  obtain ⟨hl133, h4, hq⟩ := id hpk
  obtain ⟨x, y, hxy, hon⟩ := p521_g_mult d hd0 hd
  rw [hq] at hxy
  rw [← hxy] at hon
  unfold x962Outcome at hvr
  rw [hsl, h4] at hvr
  simp only [↓reduceIte, hl133, hon] at hvr
  obtain ⟨vk, rfl, hvk⟩ := hvr
  simp only [core.result.Result.expect, bind_ok, WP.spec_ok]
  exact ⟨vk, _, rfl, by rw [hq]; exact hvk, hl, hpk⟩

end P521

namespace P521

/-- Every P-521 signing descriptor's PKCS#8 loader is failure-free. -/
theorem load_from_pkcs8_spec (h : Runs) (hheld : Held)
    (wrapSigning : P521SigningKey → high.signature.ecdsa.EcdsaKey)
    (wrapVerifying : P521VerifyingKey → high.signature.ecdsa.Key)
    (der : Slice U8) :
    high.signature.ecdsa.KeyPair.load P521C wrapSigning wrapVerifying (.Pkcs8 der) ⦃ r => True ⦄ := by
  unfold high.signature.ecdsa.KeyPair.load
  simp only
  step with from_pkcs8_der_spec h der as ⟨r, hr⟩
  rcases r with signing | e
  · obtain ⟨d, hd⟩ := ecLoadDer_ok hr
    apply WP.spec_mono (P521.load_tail_spec h hheld signing d hd wrapSigning wrapVerifying)
    rintro r ⟨vk, ep, rfl, -, -, -⟩
    simp
  · simp only [WP.spec_ok]

/-- Every P-521 signing descriptor's SEC 1 loader is failure-free. -/
theorem load_from_sec1_spec (h : Runs) (hheld : Held)
    (wrapSigning : P521SigningKey → high.signature.ecdsa.EcdsaKey)
    (wrapVerifying : P521VerifyingKey → high.signature.ecdsa.Key)
    (der : Slice U8) :
    high.signature.ecdsa.KeyPair.load P521C wrapSigning wrapVerifying (.Sec1 der) ⦃ r => True ⦄ := by
  unfold high.signature.ecdsa.KeyPair.load
  simp only
  step with from_sec1_der_spec h der as ⟨r, hr⟩
  rcases r with signing | e
  · obtain ⟨d, hd⟩ := ecLoadDer_ok hr
    apply WP.spec_mono (P521.load_tail_spec h hheld signing d hd wrapSigning wrapVerifying)
    rintro r ⟨vk, ep, rfl, -, -, -⟩
    simp
  · simp only [WP.spec_ok]

/-- Every P-521 signing descriptor's scalar-and-public-key loader is failure-free. -/
theorem load_from_scalar_spec (h : Runs) (hheld : Held)
    (wrapSigning : P521SigningKey → high.signature.ecdsa.EcdsaKey)
    (wrapVerifying : P521VerifyingKey → high.signature.ecdsa.Key)
    (sk pk : Slice U8) :
    high.signature.ecdsa.KeyPair.load P521C wrapSigning wrapVerifying (.Scalar sk pk) ⦃ r => True ⦄ := by
  unfold high.signature.ecdsa.KeyPair.load
  simp only
  step with from_scalar_spec h sk pk as ⟨r, hr⟩
  split_ifs at hr ⊢ with hl hin
  · subst hr
    simp
  · obtain ⟨b, hb, hr⟩ := hr
    by_cases hm : pk.val = b ∨ pk.val = x962Compress521 b ∨ pk.val = x962Hybrid b
    · rw [ite_eq_left hm] at hr
      obtain ⟨key, rfl, hkey⟩ := hr
      apply WP.spec_mono (P521.load_tail_spec h hheld key _ hkey wrapSigning wrapVerifying)
      rintro r ⟨vk, ep, rfl, -, -, -⟩
      simp [hm]
    · rw [ite_eq_right hm] at hr
      subst hr
      simp
  · subst hr
    simp

end P521

/-! ## The signature API, `high::signature::ecdsa`, through the modelled dispatch -/

/-- A generated P-521 key pair's private scalar is in [1, n), drawn from the
system random source, and it holds its public key; generation is refused only
if a draw fails or none of its 64 draws is in [1, n). The draws themselves
are outside the functional spec. -/
theorem p521_ecdsa_generate (h : Runs) (hheld : Held) (hfill : getrandom.Returns 66#usize) :
    high.signature.ecdsa.KeyPair.generate high.signature.ecdsa.sign.P521_SHA512_FIXED ⦃ r =>
      (∀ kp, r = .Ok kp → ∃ d, EcdsaKeyPairOf521 kp d) ∧ ∀ e, r = .Err e → e = .RngFailed ⦄ := by
  unfold high.signature.ecdsa.KeyPair.generate high.signature.ecdsa.sign.P521_SHA512_FIXED
    high.signature.ecdsa.KeyPair.load
  simp only
  step with signing_generate_spec h hfill as ⟨r, hok, herr⟩
  rcases r with signing | e
  · obtain ⟨d, hd⟩ := hok signing rfl
    simp only
    apply WP.spec_mono (load_tail_spec h hheld signing d hd (fun signing => .P521Sha512Fixed signing) (fun key => .P521Sha512Fixed key))
    rintro r ⟨vk, ep, rfl, hvk, hep, hpk⟩
    exact ⟨fun kp' h' => by cases h'; exact ⟨d, ⟨⟨signing, rfl, hd⟩, ⟨vk, hvk, rfl⟩, hep, hpk⟩⟩, fun e h => nomatch h⟩
  · simp only [WP.spec_ok]
    exact ⟨fun kp h => (nomatch h), fun e' h' => by cases h'; exact herr e rfl⟩

open Classical in
/-- A P-521 key pair loaded from a private scalar and the public key it
claims: refused unless the scalar is 66 bytes, in [1, n), and the public key
is its uncompressed, compressed, or hybrid encoding, and otherwise its
private scalar is the scalar. -/
theorem p521_ecdsa_from_scalar_and_public_key (h : Runs) (hheld : Held)
    (sk pk : Slice U8) :
    high.signature.ecdsa.KeyPair.from_scalar_and_public_key high.signature.ecdsa.sign.P521_SHA512_FIXED
      sk pk ⦃ r =>
      if sk.length ≠ 66 then r = .Err (.KeyRejected .WrongLength)
      else if 0 < beNat sk.val ∧ beNat sk.val < n521 then
        ∃ b, p521PublicKey (beNat sk.val) b ∧
          if pk.val = b ∨ pk.val = x962Compress521 b ∨ pk.val = x962Hybrid b then
            ∃ kp, r = .Ok kp ∧ EcdsaKeyPairOf521 kp (beNat sk.val)
          else r = .Err (.KeyRejected .MismatchedPublicKey)
      else r = .Err (.KeyRejected .ScalarOutOfRange) ⦄ := by
  unfold high.signature.ecdsa.KeyPair.from_scalar_and_public_key high.signature.ecdsa.sign.P521_SHA512_FIXED
    high.signature.ecdsa.KeyPair.load
  simp only
  step with from_scalar_spec h sk pk as ⟨r, hr⟩
  split_ifs at hr ⊢ with hl hin
  · subst hr; simp
  · obtain ⟨b, hb, hr⟩ := hr
    by_cases hm : pk.val = b ∨ pk.val = x962Compress521 b ∨ pk.val = x962Hybrid b
    · rw [ite_eq_left hm] at hr
      obtain ⟨key, rfl, hkey⟩ := hr
      simp only
      apply WP.spec_mono (load_tail_spec h hheld key _ hkey (fun signing => .P521Sha512Fixed signing) (fun key => .P521Sha512Fixed key))
      rintro r ⟨vk, ep, rfl, hvk, hep, hpk⟩
      exact ⟨b, hb, by rw [ite_eq_left hm]; exact ⟨{ key := .P521Sha512Fixed key, «public» := { key := .P521Sha512Fixed vk, point := ep } }, rfl, ⟨⟨key, rfl, hkey⟩, ⟨vk, hvk, rfl⟩, hep, hpk⟩⟩⟩
    · rw [ite_eq_right hm] at hr
      subst hr
      simp only [WP.spec_ok]
      exact ⟨b, hb, by simp [hm]⟩
  · subst hr; simp

/-- An ECDSA P-521 key pair loaded from PKCS#8: refused unless its DER
decodes, as `decodeSec1Pkcs8` states, to a key on P-521 whose private key,
read big-endian, is in [1, n), with no public key or its own, uncompressed,
compressed, or hybrid, and otherwise a key pair holding that scalar and its
public key. -/
theorem p521_ecdsa_from_pkcs8 (h : Runs) (hheld : Held) (der : Slice U8) :
    high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P521_SHA512_FIXED der ⦃ r =>
      ecLoadDer n521 p521PublicKey x962Compress521 EcdsaKeyPairOf521
        (rind.der.decodeSec1Pkcs8 rind.der.secp521r1Oid) der.val r ⦄ := by
  unfold high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P521_SHA512_FIXED
    high.signature.ecdsa.KeyPair.load
  simp only
  step with P521.from_pkcs8_der_spec h der as ⟨r, hr⟩
  rcases r with signing | e
  · obtain ⟨d, hd⟩ := ecLoadDer_ok hr
    simp only
    apply WP.spec_mono (P521.load_tail_spec h hheld signing d hd (fun signing => .P521Sha512Fixed signing) (fun key => .P521Sha512Fixed key))
    rintro r ⟨vk, ep, rfl, hvk, hep, hpk⟩
    refine ecLoadDer_ok_map ?_ hr
    intro d' hd'
    have : d' = d := hd'.1.symm.trans hd.1
    subst this
    exact ⟨⟨signing, rfl, hd⟩, ⟨vk, hvk, rfl⟩, hep, hpk⟩
  · simp only [WP.spec_ok]
    exact ecLoadDer_err_map hr

/-- An ECDSA P-521 key pair loaded from SEC 1: as `p521_ecdsa_from_pkcs8`,
decoded as `decodeSec1` states. -/
theorem p521_ecdsa_from_sec1 (h : Runs) (hheld : Held) (der : Slice U8) :
    high.signature.ecdsa.KeyPair.from_sec1 high.signature.ecdsa.sign.P521_SHA512_FIXED der ⦃ r =>
      ecLoadDer n521 p521PublicKey x962Compress521 EcdsaKeyPairOf521
        (rind.der.decodeSec1 rind.der.secp521r1Oid) der.val r ⦄ := by
  unfold high.signature.ecdsa.KeyPair.from_sec1 high.signature.ecdsa.sign.P521_SHA512_FIXED
    high.signature.ecdsa.KeyPair.load
  simp only
  step with P521.from_sec1_der_spec h der as ⟨r, hr⟩
  rcases r with signing | e
  · obtain ⟨d, hd⟩ := ecLoadDer_ok hr
    simp only
    apply WP.spec_mono (P521.load_tail_spec h hheld signing d hd (fun signing => .P521Sha512Fixed signing) (fun key => .P521Sha512Fixed key))
    rintro r ⟨vk, ep, rfl, hvk, hep, hpk⟩
    refine ecLoadDer_ok_map ?_ hr
    intro d' hd'
    have : d' = d := hd'.1.symm.trans hd.1
    subst this
    exact ⟨⟨signing, rfl, hd⟩, ⟨vk, hvk, rfl⟩, hep, hpk⟩
  · simp only [WP.spec_ok]
    exact ecLoadDer_err_map hr

/-- A P-521 signature's bytes, if signing returns: the big-endian r and s of
the ECDSA signature of `msg`'s SHA-512 under the key pair's scalar, for some
nonce in [1, n), neither zero. Signing is refused only if the nonce's random
input cannot be drawn, a nonce draw fails, or none of a nonce's 64 draws is
in [1, n). The nonces, RFC 6979's hedged with that input, are
outside the functional spec. -/
theorem p521_ecdsa_sign (h : Runs) (hdrbg : Drbg Sha512Sig.HashInst 66#usize) (hfill : getrandom.Returns 16#usize)
    (hsha : RunsSha512) (kp : high.signature.ecdsa.KeyPair) (d : Nat) (hkp : EcdsaKeyPairOf521 kp d)
    (msg : Slice U8) (hm : msg.length ≤ maxInput) :
    high.signature.ecdsa.KeyPair.sign kp msg ⦃ r =>
      (∀ sig, r = .Ok sig → high.signature.ecdsa.Signature.Insts.CoreConvertAsRefSliceU8.as_ref sig ⦃ b =>
        b.length = 132 ∧ ∃ k, 0 < k ∧ k < n521 ∧
          ecdsaP521Sign d k (sha512E msg.val) = some (beNat (b.val.take 66), beNat (b.val.drop 66)) ∧
          beNat (b.val.take 66) ≠ 0 ∧ beNat (b.val.drop 66) ≠ 0 ⦄) ∧
      ∀ err, r = .Err err → err = .RngFailed ⦄div := by
  obtain ⟨⟨signing, hkey, hs⟩, -⟩ := hkp
  obtain ⟨hsd, -, hd, -⟩ := hs
  obtain ⟨dd, dg, hhash, hdg', he⟩ := ecdsa_sha512_spec hsha msg hm
  rw [← he]
  unfold high.signature.ecdsa.KeyPair.sign
  rw [hkey]
  simp only
  apply WP.dspec_bind (ecdsa_sign_spec h hfill Sha512Sig hdrbg signing (by rw [hsd]; exact hd) msg _ dg dd
    hhash hdg')
  rintro ⟨r, s1⟩ ⟨hok, herr⟩
  rw [hsd] at hok
  have hr : (Array.repeat 141#usize 0#u8).to_slice.length = 141 := by
    simp only [Slice.length, Array.val_to_slice]; exact (Array.repeat 141#usize 0#u8).property
  rw [hr] at hok herr
  rcases r with out | err
  · obtain ⟨hl132, hs1l, htake, k, hk0, hk, hsign, hr0, hs0⟩ := hok out rfl
    apply WP.dspec_bind (WP.spec_dspec _ _ _ (buffer_from_slice_spec out (by rw [hl132]; decide)))
    intro buffer hb
    simp only [WP.dspec_ok]
    refine ⟨fun sig hsig => ?_, fun e h => (nomatch h)⟩
    cases hsig
    refine WP.spec_mono hb fun b hb => ?_
    exact ⟨by simpa only [Slice.length, hb] using hl132, hb ▸ ⟨k, hk0, hk, hsign, hr0, hs0⟩⟩
  · simp only [uncurry_apply_pair, WP.dspec_ok]
    refine ⟨fun sig h => (nomatch h), fun e h => ?_⟩
    cases h
    rcases herr err rfl with ⟨hlt, -⟩ | hrng
    · omega
    · exact hrng

/-- A P-521 key pair's public key's bytes: X9.62's uncompressed encoding of
its scalar times the generator. -/
theorem p521_ecdsa_key_pair_public_key (kp : high.signature.ecdsa.KeyPair) (d : Nat)
    (hkp : EcdsaKeyPairOf521 kp d) :
    (do
      let pk ← high.signature.ecdsa.KeyPair.public_key kp
      high.signature.ecdsa.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk) ⦃ b =>
      p521PublicKey d b.val ⦄ := by
  obtain ⟨-, -, hl, hpk⟩ := hkp
  unfold high.signature.ecdsa.KeyPair.public_key high.signature.ecdsa.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref
  simp only [bind_ok]
  step with P256.encoded_point_as_ref_spec kp.«public».point (by simp [hl]) as ⟨b, hb⟩
  rw [hb, hl]
  exact hpk

/-- Verification with a P-521 key pair's public key: ECDSA's verification
of `msg`'s SHA-512 under its scalar times the generator. -/
theorem p521_ecdsa_key_pair_verify (h : Runs)
    (hsha : RunsSha512) (kp : high.signature.ecdsa.KeyPair) (d : Nat) (hkp : EcdsaKeyPairOf521 kp d)
    (msg sig : Slice U8) (hm : msg.length ≤ maxInput) :
    (do
      let pk ← high.signature.ecdsa.KeyPair.public_key kp
      high.signature.ecdsa.PublicKey.verify pk msg sig) ⦃ r =>
      ecdsaVerdict521 (p521Pow p521G d) (sha512E msg.val) sig.val r ⦄ := by
  obtain ⟨⟨-, -, -, hd0, hd, -⟩, ⟨vk, hvk, hpkk⟩, -, -⟩ := hkp
  obtain ⟨dd, dg, hhash, hdg', he⟩ := ecdsa_sha512_spec hsha msg hm
  rw [← he]
  unfold high.signature.ecdsa.KeyPair.public_key high.signature.ecdsa.PublicKey.verify
  simp only [bind_ok]
  rw [hpkk]
  exact WP.spec_mono (ecdsa_verify_spec h Sha512Sig vk _ hvk msg sig dg dd
    hhash hdg')
    fun r hr => P521.verdict_of_outcome hr

/-- A P-521 public key parsed from what `sec1::uncompressed` gave:
refused unless it is an X9.62 uncompressed point on the curve, and
otherwise its verification is ECDSA's of a message's SHA-512 under that
point. -/
theorem p521_ecdsa_from_uncompressed (h : Runs) (hheld : Held)
    (hsha : RunsSha512) (bytes : Slice U8) :
    high.signature.ecdsa.PublicKey.from_uncompressed high.signature.ecdsa.verify.P521_SHA512_FIXED bytes ⦃ r =>
      P521.x962Outcome bytes.val (fun pk => ∀ (msg sig : Slice U8), msg.length ≤ maxInput →
        high.signature.ecdsa.PublicKey.verify pk msg sig ⦃ v =>
          ecdsaVerdict521 (some (p521Coords bytes.val)) (sha512E msg.val) sig.val v ⦄) r ⦄ := by
  unfold high.signature.ecdsa.PublicKey.from_uncompressed high.signature.ecdsa.verify.P521_SHA512_FIXED
    high.signature.ecdsa.parse_ecdsa_p521_sha512_fixed high.signature.ecdsa.EcdsaVerifier.parse_p521_sha512_fixed
  simp only
  step with ecdsa_vk_from_x962_spec h hheld bytes as ⟨r, hr⟩
  unfold P521.x962Outcome at hr ⊢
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
      obtain ⟨dd, dg, hhash, hdg', he⟩ := ecdsa_sha512_spec hsha msg hm
      rw [← he]
      exact WP.spec_mono (ecdsa_verify_spec h Sha512Sig vk _ hvk msg sig dg dd
        hhash hdg')
        fun r hr => P521.verdict_of_outcome hr
    · subst hr; simp
    · subst hr; simp
    · subst hr; simp

namespace P521

/-- ECDSA's verification holds only of an r and s below n, so each fits 66
bytes. -/
theorem verifies_lt {Q : nist.Point} {e r s : Nat} (h : ecdsaP521Verifies Q e r s) :
    r < 256 ^ 66 ∧ s < 256 ^ 66 := by
  obtain ⟨-, hr, -, hs, -⟩ := h
  have : n521 < 256 ^ 66 := by unfold n521; norm_num
  omega

/-- `verify_asn1`'s outcome under the key `Q`, for the message's digest `dg`:
`ecdsaDerVerdict521` of the integer `verify` takes from it. -/
theorem ecdsa_verify_asn1_spec (h : Runs) {H Ctx St : Type}
    (hinst : high.hash.SignatureHash H Ctx St) (key : P521VerifyingKey)
    (Q : nist.Point) (hk : VKey Q key.public_key) (msg sig dg : Slice U8)
    (d : high.digest.Digest) (hd : hinst.HashInst.hash msg = ok d)
    (hdg' : high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d = ok dg) :
    high.ecdsa.VerifyingKey.verify_asn1 P521C hinst key msg sig ⦃ r =>
      ecdsaDerVerdict521 Q (beNat (dg.val.take 66) % n521) sig.val r ⦄ := by
  unfold high.ecdsa.VerifyingKey.verify_asn1 high.ecdsa.VerifyingKey.asn1_to_fixed high.ecdsa.der_to_fixed
  step with new_public_spec h
  simp only [mid.p521.Scalar.Insts.RindHighCurveScalar.LEN_BYTES, mid.p521.Scalar.BYTES]
  step with Std.Array.to_slice_mut_spec as ⟨s, back, hs, hb⟩
  step as ⟨i1, hi1⟩
  step as ⟨p, hp1, hp2, hp3⟩
  obtain ⟨s0, back0⟩ := p
  simp only at hp1 hp2 hp3 ⊢
  step with rind.der.der_to_fixed_correct sig s0 66 (by simp only [hp2, hi1]) (by norm_num) as ⟨x, hxl, hx⟩
  obtain ⟨b, f⟩ := x
  simp only at hxl hx ⊢
  have hf132 : f.length = 132 := by rw [hxl, hp2, hi1]
  have hV : ∀ r s, ecdsaP521Verifies Q (beNat (dg.val.take 66) % n521) r s → r < 256 ^ 66 ∧ s < 256 ^ 66 :=
    fun r s hv => verifies_lt hv
  split_ifs at hx with hex
  · obtain ⟨rfl, hall⟩ := hx
    simp only [core.result.Result.Insts.CoreOpsTry.branch]
    simp
    refine WP.spec_mono (P521.ecdsa_verify_spec h hinst key Q hk msg f dg d hd hdg') fun r hr => ?_
    have hiff := rind.der.der_verifies_iff _ hV hall hex
    unfold ecdsaDerVerdict521
    unfold P521.ecdsaVerifyOutcome at hr
    rcases hr with ⟨-, hv, rfl⟩ | ⟨hv, rfl⟩
    · rw [ite_eq_left (hiff.mpr hv)]
    · rw [ite_eq_right (fun h' => hv ⟨hf132, hiff.mp h'⟩)]
  · subst hx
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, ecdsaDerVerdict521,
      rind.der.der_verifies_none _ hV hex]

end P521

/-- A P-521 public key for DER signatures parsed from what
`sec1::uncompressed` gave: refused unless it is an X9.62 uncompressed point
on the curve, and otherwise its verification is ECDSA's of a message's
SHA-512 under that point, of the r and s a DER signature encodes. -/
theorem p521_ecdsa_from_uncompressed_asn1 (h : Runs) (hheld : Held)
    (hsha : RunsSha512) (bytes : Slice U8) :
    high.signature.ecdsa.PublicKey.from_uncompressed high.signature.ecdsa.verify.P521_SHA512_ASN1 bytes ⦃ r =>
      P521.x962Outcome bytes.val (fun pk => ∀ (msg sig : Slice U8), msg.length ≤ maxInput →
        high.signature.ecdsa.PublicKey.verify pk msg sig ⦃ v =>
          ecdsaDerVerdict521 (some (p521Coords bytes.val)) (sha512E msg.val) sig.val v ⦄) r ⦄ := by
  unfold high.signature.ecdsa.PublicKey.from_uncompressed high.signature.ecdsa.verify.P521_SHA512_ASN1
    high.signature.ecdsa.parse_ecdsa_p521_sha512_asn1 high.signature.ecdsa.EcdsaVerifier.parse_p521_sha512_asn1
  simp only
  step with P521.ecdsa_vk_from_x962_spec h hheld bytes as ⟨r, hr⟩
  unfold P521.x962Outcome at hr ⊢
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
      obtain ⟨dd, dg, hhash, hdg', he⟩ := ecdsa_sha512_spec hsha msg hm
      rw [← he]
      exact P521.ecdsa_verify_asn1_spec h Sha512Sig vk _ hvk msg sig dg dd
        hhash hdg'
    · subst hr; simp
    · subst hr; simp
    · subst hr; simp

end rind.x86_64
