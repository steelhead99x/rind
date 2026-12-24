module
public import Rind.X86_64.Sha256Witnesses
public import Rind.X86_64.HashWitnesses
public import Rind.X86_64.Rfc6979
public import Rind.X86_64.NistKeyWitnesses
public import Rind.X86_64.EcdsaPanicFree
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.x86_64.witness
open rind.x86_64.nist

open keys

private theorem p521KeyPair : ∃ kp, EcdsaKeyPairOf521 kp 1 := by
  obtain ⟨c, -, hc⟩ := encoded_point_cache_new
  obtain ⟨pc, -, hp⟩ := P521.multiples_cache_new
  let signing : P521SigningKey := ⟨⟨scalarOne 9#usize⟩, c⟩
  let point : mid.p521.AffinePoint := ⟨Array.from (coords 9 id p521G) (by decide)⟩
  let vk : P521VerifyingKey := ⟨⟨point, pc⟩⟩
  let ep : high.ecdsa.EncodedPoint := ⟨Array.from (encode 66 p521G) (by decide), 133#usize⟩
  have hs : P521.scNat (scalarOne 9#usize) = 1 := by decide
  refine ⟨⟨.P521Sha512Fixed signing, ⟨.P521Sha512Fixed vk, ep⟩⟩,
    ⟨⟨signing, rfl, hs, by decide, by decide, hc _⟩, ⟨vk, ?_, rfl⟩, rfl, ?_⟩⟩
  · unfold P521.VKey
    rw [show p521Pow p521G 1 = p521G from rfl]
    refine ⟨?_, by decide, ?_, fun _ _ => hp _⟩
    · unfold p521OnCurve nist.OnCurve p521G
      dsimp only
      decide
    · change p521Affine p521G (coords 9 id p521G)
      unfold p521Affine
      decide
  · change p521PublicKey 1 (ep.bytes.val.take 133)
    refine ⟨by decide, by decide, ?_⟩
    rw [show p521Pow p521G 1 = p521G from rfl]
    decide

theorem p521AffineOfJacobian (h : Runs) : hypotheses_of% P521.Field.as_affine_spec := by
  obtain ⟨pt, hp⟩ := WP.spec_exists P521.infinity_spec
  exact ⟨h, pt, none, hp, trivial⟩

theorem p521EcdsaPublic : hypotheses_of% p521_ecdsa_key_pair_public_key := by
  obtain ⟨kp, hkp⟩ := p521KeyPair
  exact ⟨kp, 1, hkp, trivial⟩

theorem p256EcdsaPublic : hypotheses_of% p256_ecdsa_key_pair_public_key := by
  obtain ⟨kp, hkp⟩ := p256KeyPair
  exact ⟨kp, 1, hkp, trivial⟩

theorem p384EcdsaPublic : hypotheses_of% p384_ecdsa_key_pair_public_key := by
  obtain ⟨kp, hkp⟩ := p384KeyPair
  exact ⟨kp, 1, hkp, trivial⟩

private theorem emptyBound : emptyBytes.length ≤ maxInput := by
  unfold maxInput
  scalar_tac

theorem p256EcdsaVerify (h : Runs) (hv : RunsP256)
    (hs : Sha256Checks) : hypotheses_of% p256_ecdsa_key_pair_verify := by
  obtain ⟨kp, hkp⟩ := p256KeyPair
  exact ⟨h, hv, sha256Blocks hs,
    kp, 1, hkp, emptyBytes, (Array.repeat 64#usize 0#u8).to_slice, emptyBound, trivial⟩

private abbrev p256PublicBytes :=
  (Array.from (encode 32 p256G) (by decide) : Std.Array U8 65#usize).to_slice

theorem p256EcdsaNew (h : Runs) (hv : RunsP256)
    (hs : Sha256Checks) : hypotheses_of% p256_ecdsa_public_key_new := by
  exact ⟨h, hv, hs.2.1, sha256Blocks hs, p256PublicBytes, trivial⟩

theorem p256EcdsaNewAsn1 (h : Runs) (hv : RunsP256)
    (hs : Sha256Checks) : hypotheses_of% p256_ecdsa_public_key_new_asn1 :=
  p256EcdsaNew h hv hs

theorem p384EcdsaVerify (h : Runs) (hv : RunsP384)
    (hs : RunsSha512) : hypotheses_of% p384_ecdsa_key_pair_verify := by
  obtain ⟨kp, hkp⟩ := p384KeyPair
  exact ⟨h, hv, hs,
    kp, 1, hkp, emptyBytes, (Array.repeat 96#usize 0#u8).to_slice, emptyBound, trivial⟩

private abbrev p384PublicBytes :=
  (Array.from (encode 48 p384G) (by decide) : Std.Array U8 97#usize).to_slice

theorem p384EcdsaNew (h : Runs) (hv : RunsP384)
    (hs : RunsSha512) : hypotheses_of% p384_ecdsa_public_key_new := by
  exact ⟨h, hv, hs.held, hs, p384PublicBytes, trivial⟩

theorem p384EcdsaNewAsn1 (h : Runs) (hv : RunsP384)
    (hs : RunsSha512) : hypotheses_of% p384_ecdsa_public_key_new_asn1 :=
  p384EcdsaNew h hv hs

theorem p256EcdsaSha512Safe (h : Runs) (hv : RunsP256)
    (hs : RunsSha512) : hypotheses_of% p256_ecdsa_sha512_verify_panic_free :=
  ⟨h, hv, hs.held, hs, p256PublicBytes, trivial⟩

theorem p384EcdsaSha256Safe (h : Runs) (hv : RunsP384)
    (hs : Sha256Checks) : hypotheses_of% p384_ecdsa_sha256_verify_panic_free :=
  ⟨h, hv, hs.2.1, sha256Blocks hs, p384PublicBytes, trivial⟩

theorem p521EcdsaSha256Safe (h : Runs)
    (hs : Sha256Checks) : hypotheses_of% p521_ecdsa_sha256_verify_panic_free :=
  ⟨h, hs.2.1, sha256Blocks hs, emptyBytes, trivial⟩

theorem p256EcdsaLoad (h : Runs) (hv : RunsP256) (held : rind.x86_64.Held) :
    hypotheses_of% p256_ecdsa_from_pkcs8 :=
  ⟨h, hv, held, emptyBytes, trivial⟩

theorem p384EcdsaLoad (h : Runs) (hv : RunsP384) (held : rind.x86_64.Held) :
    hypotheses_of% p384_ecdsa_from_pkcs8 :=
  ⟨h, hv, held, emptyBytes, trivial⟩

theorem p521EcdsaLoad (h : Runs) (held : rind.x86_64.Held) : hypotheses_of% p521_ecdsa_from_pkcs8 :=
  ⟨h, held, emptyBytes, trivial⟩

theorem p521EcdsaNew (h : Runs) (hs : RunsSha512) : hypotheses_of% p521_ecdsa_public_key_new :=
  ⟨h, hs.held, hs, emptyBytes, trivial⟩

theorem p521EcdsaVerify (h : Runs) (hs : RunsSha512) :
    hypotheses_of% p521_ecdsa_key_pair_verify := by
  obtain ⟨kp, hkp⟩ := p521KeyPair
  exact ⟨h, hs, kp, 1, hkp, emptyBytes, (Array.repeat 132#usize 0#u8).to_slice, emptyBound, trivial⟩

theorem p256EcdsaGenerate (h : Runs) (hv : RunsP256) (held : rind.x86_64.Held)
    (hf : getrandom.Returns 32#usize) : hypotheses_of% p256_ecdsa_generate :=
  ⟨h, hv, held, hf, trivial⟩

theorem p256EcdsaFromScalar (h : Runs) (hv : RunsP256) (held : rind.x86_64.Held) :
    hypotheses_of% p256_ecdsa_from_scalar_and_public_key :=
  ⟨h, hv, held, emptyBytes, emptyBytes, trivial⟩

theorem p256EcdsaSign (h : Runs) (hv : RunsP256) (hs : Sha256Checks) (hf : getrandom.Returns 16#usize) :
    hypotheses_of% p256_ecdsa_sign := by
  obtain ⟨kp, hkp⟩ := p256KeyPair
  exact ⟨h, hv, hf, sha256Blocks hs, kp, 1, hkp, emptyBytes, emptyBound, trivial⟩

theorem p384EcdsaGenerate (h : Runs) (hv : RunsP384) (held : rind.x86_64.Held)
    (hf : getrandom.Returns 48#usize) : hypotheses_of% p384_ecdsa_generate :=
  ⟨h, hv, held, hf, trivial⟩

theorem p384EcdsaFromScalar (h : Runs) (hv : RunsP384) (held : rind.x86_64.Held) :
    hypotheses_of% p384_ecdsa_from_scalar_and_public_key :=
  ⟨h, hv, held, emptyBytes, emptyBytes, trivial⟩

theorem p384EcdsaSign (h : Runs) (hv : RunsP384) (hs : RunsHmac512) (hf : getrandom.Returns 16#usize) :
    hypotheses_of% p384_ecdsa_sign := by
  obtain ⟨kp, hkp⟩ := p384KeyPair
  exact ⟨h, hv, hf, hs, kp, 1, hkp, emptyBytes, emptyBound, trivial⟩

theorem p521EcdsaGenerate (h : Runs) (held : rind.x86_64.Held)
    (hf : getrandom.Returns 66#usize) : hypotheses_of% p521_ecdsa_generate :=
  ⟨h, held, hf, trivial⟩

theorem p521EcdsaFromScalar (h : Runs) (held : rind.x86_64.Held) :
    hypotheses_of% p521_ecdsa_from_scalar_and_public_key :=
  ⟨h, held, emptyBytes, emptyBytes, trivial⟩

theorem p521EcdsaSign (h : Runs) (hs : RunsHmac512) (hf : getrandom.Returns 16#usize) :
    hypotheses_of% p521_ecdsa_sign := by
  obtain ⟨kp, hkp⟩ := p521KeyPair
  have hd := drbg_spec (sha512_hashSpec hs.sha512)
    (key_sha512_spec hs) (by decide)
    ⟨⟨.SHA512, Array.repeat 64#usize 0#u8⟩, by
      simp [high.hash.Sha512.Insts.RindHighHashHashSha512ContextSha512State.ALGORITHM,
        high.digest.SHA512, high.digest.Digest.zeroed]⟩ 66#usize (by decide)
  exact ⟨h, hd, hf, hs.sha512, kp, 1, hkp, emptyBytes, emptyBound, trivial⟩

theorem p256SigningPkcs8 (h : Runs) (hv : RunsP256) (held : rind.x86_64.Held) :
    hypotheses_of% p256_signing_pkcs8_panic_free :=
  ⟨(fun signing => .P256Sha256Fixed signing), (fun key => .P256Sha256Fixed key), h, hv, held, emptyBytes, trivial⟩

theorem p256SigningSec1 (h : Runs) (hv : RunsP256) (held : rind.x86_64.Held) :
    hypotheses_of% p256_signing_sec1_panic_free :=
  ⟨(fun signing => .P256Sha256Fixed signing), (fun key => .P256Sha256Fixed key), h, hv, held, emptyBytes, trivial⟩

theorem p256SigningScalar (h : Runs) (hv : RunsP256) (held : rind.x86_64.Held) :
    hypotheses_of% p256_signing_scalar_panic_free :=
  ⟨(fun signing => .P256Sha256Fixed signing), (fun key => .P256Sha256Fixed key), h, hv, held, emptyBytes, emptyBytes, trivial⟩

theorem p384SigningPkcs8 (h : Runs) (hv : RunsP384) (held : rind.x86_64.Held) :
    hypotheses_of% p384_signing_pkcs8_panic_free :=
  ⟨(fun signing => .P384Sha384Fixed signing), (fun key => .P384Sha384Fixed key), h, hv, held, emptyBytes, trivial⟩

theorem p384SigningSec1 (h : Runs) (hv : RunsP384) (held : rind.x86_64.Held) :
    hypotheses_of% p384_signing_sec1_panic_free :=
  ⟨(fun signing => .P384Sha384Fixed signing), (fun key => .P384Sha384Fixed key), h, hv, held, emptyBytes, trivial⟩

theorem p384SigningScalar (h : Runs) (hv : RunsP384) (held : rind.x86_64.Held) :
    hypotheses_of% p384_signing_scalar_panic_free :=
  ⟨(fun signing => .P384Sha384Fixed signing), (fun key => .P384Sha384Fixed key), h, hv, held, emptyBytes, emptyBytes, trivial⟩

theorem p521SigningPkcs8 (h : Runs) (held : rind.x86_64.Held) :
    hypotheses_of% p521_signing_pkcs8_panic_free :=
  ⟨(fun signing => .P521Sha512Fixed signing), (fun key => .P521Sha512Fixed key), h, held, emptyBytes, trivial⟩

theorem p521SigningSec1 (h : Runs) (held : rind.x86_64.Held) :
    hypotheses_of% p521_signing_sec1_panic_free :=
  ⟨(fun signing => .P521Sha512Fixed signing), (fun key => .P521Sha512Fixed key), h, held, emptyBytes, trivial⟩

theorem p521SigningScalar (h : Runs) (held : rind.x86_64.Held) :
    hypotheses_of% p521_signing_scalar_panic_free :=
  ⟨(fun signing => .P521Sha512Fixed signing), (fun key => .P521Sha512Fixed key), h, held, emptyBytes, emptyBytes, trivial⟩

theorem ecdsaSigningPkcs8 (h : Runs) (hv256 : RunsP256) (hv384 : RunsP384)
    (held : rind.x86_64.Held) : hypotheses_of% ecdsa_signing_pkcs8_panic_free :=
  ⟨h, hv256, hv384, held, emptyBytes, trivial⟩

theorem ecdsaSigningSec1 (h : Runs) (hv256 : RunsP256) (hv384 : RunsP384)
    (held : rind.x86_64.Held) : hypotheses_of% ecdsa_signing_sec1_panic_free :=
  ⟨h, hv256, hv384, held, emptyBytes, trivial⟩

theorem ecdsaSigningScalar (h : Runs) (hv256 : RunsP256) (hv384 : RunsP384)
    (held : rind.x86_64.Held) : hypotheses_of% ecdsa_signing_scalar_panic_free :=
  ⟨h, hv256, hv384, held, emptyBytes, emptyBytes, trivial⟩

end rind.x86_64.witness
