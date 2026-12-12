module
public import Rind.PanicFree
public import Rind.Der.PanicFree
public import Rind.X86_64.KeyLoad
public import Rind.X86_64.P521Signature
public import Rind.X86_64.EcdsaPublicKey
-- BEGIN x86_64
public import Rind.X86_64.RsaLoad
-- END x86_64
public import Rind.X86_64.Ed25519Verify
-- BEGIN x86_64
public import Rind.X86_64.Ed25519Ifma
public import Rind.X86_64.Ed25519AvxIfma
-- END x86_64
public import Rind.X86_64.X25519
public import Rind.X86_64.P256Agree
public import Rind.X86_64.P384
public import Rind.X86_64.P521
public import Rind.X86_64.AesKw
-- BEGIN x86_64
public import Rind.X86_64.AesGcmApi
-- END x86_64
-- aarch64: public import Rind.X86_64.AesGcmAead
public import Rind.X86_64.GcmKey
public import Rind.X86_64.ChaCha20Poly1305Api
public import Rind.X86_64.MlKemApi
public import Rind.X86_64.XWing
public import Rind.X86_64.MlDsaApi
public import Rind.X86_64.MlDsaLoad
public import Rind.X86_64.MlDsaSpki
public import Rind.X86_64.SlhDsaApi
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# Hostile-input entry points never panic, on x86_64

Each theorem here states `PanicFree` for an entry point that takes untrusted
bytes: a key loader or point decoder for every input, and a verification,
decapsulation, agreement, AEAD open, or key unwrap for every hostile input
given a key its type's constructors made. Each follows from the entry
point's total-correctness theorem, under that theorem's hypotheses: outside
facts (`Runs`, `Held`, a CPU check's return), the hand models of untranslated
dispatch they name, the key invariants the constructors establish, and for a
message hashed in one call `maxInput` (`mid::sha2` refuses past `2^61 - 1`
bytes by `expect`). A verification reached only through its key's
constructor is stated within that constructor's post: every key it returns
verifies any message and signature without panicking.
-/

namespace rind.x86_64

/-! ## EC private keys -/

theorem p256_from_pkcs8_panic_free (h : Runs) (hvg : RunsP256) (der : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_pkcs8 high.agreement.ECDH_P256 der) :=
  .of_spec (p256_from_pkcs8 h hvg der)

theorem p256_from_sec1_panic_free (h : Runs) (hvg : RunsP256) (der : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_sec1 high.agreement.ECDH_P256 der) :=
  .of_spec (p256_from_sec1 h hvg der)

theorem p384_from_pkcs8_panic_free (h : Runs) (hvg : RunsP384) (der : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_pkcs8 high.agreement.ECDH_P384 der) :=
  .of_spec (p384_from_pkcs8 h hvg der)

theorem p384_from_sec1_panic_free (h : Runs) (hvg : RunsP384) (der : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_sec1 high.agreement.ECDH_P384 der) :=
  .of_spec (p384_from_sec1 h hvg der)

theorem p521_from_pkcs8_panic_free (h : Runs) (der : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_pkcs8 high.agreement.ECDH_P521 der) :=
  .of_spec (p521_from_pkcs8 h der)

theorem p521_from_sec1_panic_free (h : Runs) (der : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_sec1 high.agreement.ECDH_P521 der) :=
  .of_spec (p521_from_sec1 h der)

theorem p256_ecdsa_from_pkcs8_panic_free (h : Runs) (hvg : RunsP256) (hheld : Held) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P256_SHA256_FIXED der) :=
  .of_spec (p256_ecdsa_from_pkcs8 h hvg hheld der)

theorem p256_ecdsa_from_sec1_panic_free (h : Runs) (hvg : RunsP256) (hheld : Held) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_sec1 high.signature.ecdsa.sign.P256_SHA256_FIXED der) :=
  .of_spec (p256_ecdsa_from_sec1 h hvg hheld der)

theorem p384_ecdsa_from_pkcs8_panic_free (h : Runs) (hvg : RunsP384) (hheld : Held) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P384_SHA384_FIXED der) :=
  .of_spec (p384_ecdsa_from_pkcs8 h hvg hheld der)

theorem p384_ecdsa_from_sec1_panic_free (h : Runs) (hvg : RunsP384) (hheld : Held) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_sec1 high.signature.ecdsa.sign.P384_SHA384_FIXED der) :=
  .of_spec (p384_ecdsa_from_sec1 h hvg hheld der)

theorem p521_ecdsa_from_pkcs8_panic_free (h : Runs) (hheld : Held) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P521_SHA512_FIXED der) :=
  .of_spec (p521_ecdsa_from_pkcs8 h hheld der)

theorem p521_ecdsa_from_sec1_panic_free (h : Runs) (hheld : Held) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_sec1 high.signature.ecdsa.sign.P521_SHA512_FIXED der) :=
  .of_spec (p521_ecdsa_from_sec1 h hheld der)

/-! ## ECDSA public keys and verification -/

theorem P256.sec1Outcome_ok {α : Type} {bytes : List U8} {good : nist.Point → α → Prop} {a : α}
    (h : P256.sec1Outcome bytes good (.Ok a)) : ∃ Q, good Q a := by
  unfold P256.sec1Outcome at h
  repeat' split at h
  all_goals try (unfold x962Outcome at h; repeat' split at h)
  all_goals simp_all
  all_goals exact ⟨_, h⟩

theorem P384.sec1Outcome_ok {α : Type} {bytes : List U8} {good : nist.Point → α → Prop} {a : α}
    (h : P384.sec1Outcome bytes good (.Ok a)) : ∃ Q, good Q a := by
  unfold P384.sec1Outcome at h
  repeat' split at h
  all_goals try (unfold P384.x962Outcome at h; repeat' split at h)
  all_goals simp_all
  all_goals exact ⟨_, h⟩

theorem P521.sec1Outcome_ok {α : Type} {bytes : List U8} {good : nist.Point → α → Prop} {a : α}
    (h : P521.sec1Outcome bytes good (.Ok a)) : ∃ Q, good Q a := by
  unfold P521.sec1Outcome at h
  repeat' split at h
  all_goals try (unfold P521.x962Outcome at h; repeat' split at h)
  all_goals simp_all
  all_goals exact ⟨_, h⟩

/-- `PublicKey::new` for P-256 never panics, and neither does `verify` with
any key it returns. -/
theorem p256_ecdsa_verify_panic_free (h : Runs) (hvg : RunsP256) (hheld : Held)
    (hsha : Sha256Blocks) (bytes : Slice U8) :
    high.signature.ecdsa.PublicKey.new high.signature.ecdsa.verify.P256_SHA256_FIXED bytes ⦃ r =>
      ∀ pk, r = .Ok pk → ∀ msg sig : Slice U8, msg.length ≤ maxInput →
        PanicFree (high.signature.ecdsa.PublicKey.verify pk msg sig) ⦄ := by
  apply WP.spec_mono (p256_ecdsa_public_key_new h hvg hheld hsha bytes)
  rintro r hr pk rfl msg sig hm
  obtain ⟨_, hv⟩ := P256.sec1Outcome_ok hr
  exact .of_spec (hv msg sig hm)

theorem p256_ecdsa_verify_asn1_panic_free (h : Runs) (hvg : RunsP256) (hheld : Held)
    (hsha : Sha256Blocks) (bytes : Slice U8) :
    high.signature.ecdsa.PublicKey.new high.signature.ecdsa.verify.P256_SHA256_ASN1 bytes ⦃ r =>
      ∀ pk, r = .Ok pk → ∀ msg sig : Slice U8, msg.length ≤ maxInput →
        PanicFree (high.signature.ecdsa.PublicKey.verify pk msg sig) ⦄ := by
  apply WP.spec_mono (p256_ecdsa_public_key_new_asn1 h hvg hheld hsha bytes)
  rintro r hr pk rfl msg sig hm
  obtain ⟨_, hv⟩ := P256.sec1Outcome_ok hr
  exact .of_spec (hv msg sig hm)

theorem p384_ecdsa_verify_panic_free (h : Runs) (hvg : RunsP384) (hheld : Held)
    (hsha : RunsSha512) (bytes : Slice U8) :
    high.signature.ecdsa.PublicKey.new high.signature.ecdsa.verify.P384_SHA384_FIXED bytes ⦃ r =>
      ∀ pk, r = .Ok pk → ∀ msg sig : Slice U8, msg.length ≤ maxInput →
        PanicFree (high.signature.ecdsa.PublicKey.verify pk msg sig) ⦄ := by
  apply WP.spec_mono (p384_ecdsa_public_key_new h hvg hheld hsha bytes)
  rintro r hr pk rfl msg sig hm
  obtain ⟨_, hv⟩ := P384.sec1Outcome_ok hr
  exact .of_spec (hv msg sig hm)

theorem p384_ecdsa_verify_asn1_panic_free (h : Runs) (hvg : RunsP384) (hheld : Held)
    (hsha : RunsSha512) (bytes : Slice U8) :
    high.signature.ecdsa.PublicKey.new high.signature.ecdsa.verify.P384_SHA384_ASN1 bytes ⦃ r =>
      ∀ pk, r = .Ok pk → ∀ msg sig : Slice U8, msg.length ≤ maxInput →
        PanicFree (high.signature.ecdsa.PublicKey.verify pk msg sig) ⦄ := by
  apply WP.spec_mono (p384_ecdsa_public_key_new_asn1 h hvg hheld hsha bytes)
  rintro r hr pk rfl msg sig hm
  obtain ⟨_, hv⟩ := P384.sec1Outcome_ok hr
  exact .of_spec (hv msg sig hm)

theorem p521_ecdsa_verify_panic_free (h : Runs) (hheld : Held)
    (hsha : RunsSha512) (bytes : Slice U8) :
    high.signature.ecdsa.PublicKey.new high.signature.ecdsa.verify.P521_SHA512_FIXED bytes ⦃ r =>
      ∀ pk, r = .Ok pk → ∀ msg sig : Slice U8, msg.length ≤ maxInput →
        PanicFree (high.signature.ecdsa.PublicKey.verify pk msg sig) ⦄ := by
  apply WP.spec_mono (p521_ecdsa_public_key_new h hheld hsha bytes)
  rintro r hr pk rfl msg sig hm
  obtain ⟨_, hv⟩ := P521.sec1Outcome_ok hr
  exact .of_spec (hv msg sig hm)

theorem p521_ecdsa_verify_asn1_panic_free (h : Runs) (hheld : Held)
    (hsha : RunsSha512) (bytes : Slice U8) :
    high.signature.ecdsa.PublicKey.new high.signature.ecdsa.verify.P521_SHA512_ASN1 bytes ⦃ r =>
      ∀ pk, r = .Ok pk → ∀ msg sig : Slice U8, msg.length ≤ maxInput →
        PanicFree (high.signature.ecdsa.PublicKey.verify pk msg sig) ⦄ := by
  apply WP.spec_mono (p521_ecdsa_public_key_new_asn1 h hheld hsha bytes)
  rintro r hr pk rfl msg sig hm
  obtain ⟨_, hv⟩ := P521.sec1Outcome_ok hr
  exact .of_spec (hv msg sig hm)

/-! ## Ed25519 public keys and verification -/

/-- `PublicKey::new` for Ed25519 never panics, and neither does `verify` with
any key it returns, on CPUs without AVX-512 IFMA. -/
theorem ed25519_verify_panic_free (h : Runs) (hmsm : Msm.MsmRuns) (hs : RunsSha512) (hi : NoCurveIfma)
    (ha : NoAvxIfma) (key : Slice U8) :
    high.signature.ed25519.PublicKey.new key ⦃ r =>
      ∀ pk, r = .Ok pk → ∀ msg sig : Slice U8, msg.length + 64 < 2 ^ 64 →
        PanicFree (high.signature.ed25519.PublicKey.verify pk msg sig) ⦄ := by
  apply WP.spec_mono (ed25519_public_key_new h hmsm hs hi ha key)
  rintro r hr pk rfl msg sig hm
  split_ifs at hr
  simp at hr
  exact .of_spec (hr msg sig hm)

-- BEGIN x86_64
/-- As `ed25519_verify_panic_free`, on CPUs whose AVX-512 IFMA verifies. -/
theorem ed25519_verify_ifma_panic_free (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    {t : low.x86_64.curve25519_ifma.Curve25519Ifma} (hi : CurveIfma (some t)) (key : Slice U8) :
    high.signature.ed25519.PublicKey.new key ⦃ r =>
      ∀ pk, r = .Ok pk → ∀ msg sig : Slice U8,
        PanicFree (high.signature.ed25519.PublicKey.verify pk msg sig) ⦄ := by
  apply WP.spec_mono (ed25519_public_key_new_ifma h hheld hi key)
  rintro r hr pk rfl msg sig
  split_ifs at hr
  simp at hr
  exact .of_spec (hr msg sig)

/-- As `ed25519_verify_panic_free`, on CPUs whose AVX-IFMA verifies. -/
theorem ed25519_verify_avx_ifma_panic_free (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (hi : NoCurveIfma) {t : low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma} (ha : AvxIfma (some t))
    (key : Slice U8) :
    high.signature.ed25519.PublicKey.new key ⦃ r =>
      ∀ pk, r = .Ok pk → ∀ msg sig : Slice U8,
        PanicFree (high.signature.ed25519.PublicKey.verify pk msg sig) ⦄ := by
  apply WP.spec_mono (ed25519_public_key_new_avx_ifma h hheld hi ha key)
  rintro r hr pk rfl msg sig
  split_ifs at hr
  simp at hr
  exact .of_spec (hr msg sig)

-- END x86_64

/-! ## Key agreement with an untrusted peer key -/

theorem x25519_agree_panic_free {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma} (h : Runs) (hi : CurveIfmaLadder o) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.agreement.X25519Curve mid.x25519.PrivateKey) (hk : key.«private» = .X25519 k)
    (peer : Slice U8) :
    PanicFree (high.agreement.PrivateKey.agree key peer) :=
  .of_spec (x25519_agree h hi key k hk peer)

theorem p256_agree_panic_free (h : Runs) (hvg : RunsP256) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.curve.P256 mid.p256.PrivateKey) (hk : key.«private» = .P256 k)
    (hd : wordsNat k.key.scalar.val < n256) (peer : Slice U8) :
    PanicFree (high.agreement.PrivateKey.agree key peer) :=
  .of_spec (p256_agree h hvg key k hk hd peer)

theorem p384_agree_panic_free (h : Runs) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.curve.P384 mid.p384.PrivateKey) (hk : key.«private» = .P384 k)
    (peer : Slice U8) :
    PanicFree (high.agreement.PrivateKey.agree key peer) :=
  .of_spec (p384_agree h key k hk peer)

theorem p521_agree_panic_free (h : Runs) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.curve.P521 mid.p521.PrivateKey) (hk : key.«private» = .P521 k)
    (peer : Slice U8) :
    PanicFree (high.agreement.PrivateKey.agree key peer) :=
  .of_spec (p521_agree h key k hk peer)

-- BEGIN x86_64
/-! ## RSA keys and verification -/

theorem rsa_signature_new_panic_free (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (der : Slice U8) : PanicFree (high.signature.rsa.PublicKey.new der) :=
  .of_spec (rsa_signature_new_load_spec h hheld der)

theorem rsa_signature_from_spki_panic_free (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (der : Slice U8) : PanicFree (high.signature.rsa.PublicKey.from_spki der) :=
  .of_spec (rsa_signature_from_spki_load_spec h hheld der)

theorem rsa_key_pair_from_pkcs8_panic_free (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (hifma : IfmaCheckReturns)
    (hlinux : ∀ o, low.x86_64.cpu.HaveBmi2Adx.check = ok o → o.isSome → LinuxBuild) (der : Slice U8) :
    PanicFree (high.signature.rsa.KeyPair.from_pkcs8 der) :=
  .of_spec (rsa_key_pair_from_pkcs8_spec h hheld hifma hlinux der)

theorem rsa_key_pair_from_pkcs1_panic_free (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (hifma : IfmaCheckReturns)
    (hlinux : ∀ o, low.x86_64.cpu.HaveBmi2Adx.check = ok o → o.isSome → LinuxBuild) (der : Slice U8) :
    PanicFree (high.signature.rsa.KeyPair.from_pkcs1 der) :=
  .of_spec (rsa_key_pair_from_pkcs1_spec h hheld hifma hlinux der)

/-- PKCS#1 v1.5 and PSS verification with SHA-256 never panic on a loaded
key, of any size `KeyLoaded` allows, whatever the signature. -/
theorem rsa_sha256_verify_panic_free (h : Runs) (hb : Sha256Blocks) (o : Option low.x86_64.cpu.HaveBmi2Adx)
    (hcheck : low.x86_64.cpu.HaveBmi2Adx.check = ok o) (hlinux : o.isSome → LinuxBuild) (hifma : IfmaCheckReturns)
    (pk : high.signature.rsa.PublicKey) (N E : Nat) (hk : KeyLoaded pk.key N E)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) :
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA256 message signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA256 message signature) :=
  ⟨.of_spec (rsa_pkcs1_sha256_verify_spec h hb pk N E hk (mont_products o hcheck hlinux) hifma message
      signature hm),
    .of_spec (rsa_pss_sha256_verify_spec h hb pk N E hk (mont_products o hcheck hlinux) hifma message
      signature hm)⟩

/-- `PublicKey::from_spki` never panics, and neither does SHA-256 verification
with any key it returns. -/
theorem rsa_spki_verify_panic_free (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (hb : Sha256Blocks) (o : Option low.x86_64.cpu.HaveBmi2Adx)
    (hcheck : low.x86_64.cpu.HaveBmi2Adx.check = ok o) (hlinux : o.isSome → LinuxBuild) (hifma : IfmaCheckReturns)
    (der : Slice U8) :
    high.signature.rsa.PublicKey.from_spki der ⦃ r =>
      ∀ pk, r = .Ok pk → ∀ message signature : Slice U8, message.length ≤ maxInput →
        PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA256 message
          signature) ∧
        PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA256 message
          signature) ⦄ := by
  apply WP.spec_mono (rsa_signature_from_spki_load_spec h hheld der)
  rintro r hr pk rfl message signature hm
  unfold rsaLoadDer at hr
  split at hr
  · simp at hr
  · exact rsa_sha256_verify_panic_free h hb o hcheck hlinux hifma pk _ _ hr.1 message signature hm

/-- As `rsa_spki_verify_panic_free`, for `PublicKey::new`'s PKCS#1 DER. -/
theorem rsa_pkcs1_verify_panic_free (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (hb : Sha256Blocks) (o : Option low.x86_64.cpu.HaveBmi2Adx)
    (hcheck : low.x86_64.cpu.HaveBmi2Adx.check = ok o) (hlinux : o.isSome → LinuxBuild) (hifma : IfmaCheckReturns)
    (der : Slice U8) :
    high.signature.rsa.PublicKey.new der ⦃ r =>
      ∀ pk, r = .Ok pk → ∀ message signature : Slice U8, message.length ≤ maxInput →
        PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA256 message
          signature) ∧
        PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA256 message
          signature) ⦄ := by
  apply WP.spec_mono (rsa_signature_new_load_spec h hheld der)
  rintro r hr pk rfl message signature hm
  unfold rsaLoadDer at hr
  split at hr
  · simp at hr
  · exact rsa_sha256_verify_panic_free h hb o hcheck hlinux hifma pk _ _ hr.1 message signature hm

-- END x86_64

/-! ## AEAD opening and key unwrapping -/

section
open rind.vale

theorem aes_gcm_open_panic_free (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) (alg : Algorithm)
    (key : List (BitVec 8)) (k : aead.Key) (hk : KeyReady alg key k) (nonce : aead.Nonce)
    (aad in_out : Slice U8) :
    PanicFree (k.open_in_place nonce aad in_out) :=
  .of_spec (aes_gcm_open he hheld alg key k hk nonce aad in_out)

theorem aes_gcm_open_separate_tag_panic_free (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) (alg : Algorithm)
    (key : List (BitVec 8)) (k : aead.Key) (hk : KeyReady alg key k) (nonce : aead.Nonce) (aad : Slice U8)
    (tag : aead.Tag) (in_out : Slice U8) :
    PanicFree (k.open_in_place_separate_tag nonce aad tag in_out) :=
  .of_spec (aes_gcm_open_separate_tag he hheld alg key k hk nonce aad tag in_out)

theorem gcm_key_open_panic_free (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) (alg : Algorithm)
    (key : List (BitVec 8)) (k : aead.gcm.Key) (hk : KeyReady alg key k.key)
    (iv : aead.gcm.Iv) (hiv : 0 < iv.bytes.length ∧ iv.bytes.length < 2 ^ 61)
    (aad in_out : Slice U8) :
    PanicFree (k.open_in_place iv aad in_out) :=
  .of_spec (gcm_key_open he hheld alg key k hk iv hiv aad in_out)

theorem gcm_key_open_separate_tag_panic_free (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) (alg : Algorithm)
    (key : List (BitVec 8)) (k : aead.gcm.Key) (hk : KeyReady alg key k.key)
    (iv : aead.gcm.Iv) (hiv : 0 < iv.bytes.length ∧ iv.bytes.length < 2 ^ 61)
    (aad tag in_out : Slice U8) :
    PanicFree (k.open_in_place_separate_tag iv aad tag in_out) :=
  .of_spec (gcm_key_open_separate_tag he hheld alg key k hk iv hiv aad tag in_out)

theorem chacha20_poly1305_open_panic_free (key : List (BitVec 8)) (k : aead.Key)
    (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce) (aad in_out : Slice U8)
    (h : Opens (in_out.length - 16)) :
    PanicFree (k.open_in_place nonce aad in_out) :=
  .of_spec (chacha20_poly1305_open key k hk nonce aad in_out h)

theorem chacha20_poly1305_open_separate_tag_panic_free (key : List (BitVec 8))
    (k : aead.Key) (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce) (aad : Slice U8) (tag : aead.Tag)
    (in_out : Slice U8) (h : Opens in_out.length) :
    PanicFree (k.open_in_place_separate_tag nonce aad tag in_out) :=
  .of_spec (chacha20_poly1305_open_separate_tag key k hk nonce aad tag in_out h)

theorem randomized_nonce_key_open_panic_free (k : aead.RandomizedNonceKey)
    (nonce : aead.RandomNonce) (aad in_out : Slice U8) (h : Opens (in_out.length - 16)) :
    PanicFree (k.open_in_place nonce aad in_out) :=
  .of_spec (randomized_nonce_key_open k nonce aad in_out h)

theorem kek_unwrap_panic_free (h : RunsAesHw) (hheld : low.entry.Entry.assert_held = ok ())
    {alg : Algorithm} {kek : List (BitVec 8)} {self : mid.aes_kw.AesKek} (hk : KekIs alg kek self)
    (mode : mid.aes_kw.Mode) (wrapped key : Slice U8) :
    PanicFree (mid.aes_kw.AesKek.unwrap self wrapped key) ∧
    PanicFree (mid.aes_kw.AesKek.unwrap_padded self wrapped key) ∧
    PanicFree (mid.aes_kw.AesKek.unwrap_key self mode wrapped key) :=
  ⟨.of_spec (kek_unwrap_spec h hheld hk wrapped key),
    .of_spec (kek_unwrap_padded_spec h hheld hk wrapped key),
    .of_spec (kek_unwrap_key_spec h hheld hk mode wrapped key)⟩

end

/-! ## ML-KEM keys, ciphertexts, and decapsulation -/

section
open Spec Spec.MLKEM rind.spec.mlkem rind.x86_64.mlkem
open MlKemApi MlKemCoding MlKemLayout MlKemPoly MlKemPke MlKemSample MlKemKeygen MlKemKem MlKemDecapKey
open scoped Spec.Notations

theorem mlkem_ciphertext_new_panic_free (ps : ParameterSet) (bytes : Slice U8) :
    PanicFree (high.kem.Ciphertext.new (alg ps) bytes) :=
  .of_spec (ciphertext_new_spec ps bytes)

/-- `EncapsulationKey::new` never panics: it returns, or diverges only where
FIPS 203's `SampleNTT` would. -/
theorem mlkem_encapsulation_key_new_panic_free (h : Runs) (hs : Simd) (h3 : RunsSha3) (ps : ParameterSet)
    (h8x : Probes8x (k ps)) (hv : VgEncapsChecks ps) (bytes : Slice U8) :
    PanicFree (high.kem.EncapsulationKey.new (alg ps) bytes) := by
  obtain ⟨h1, h2⟩ := encapsulation_key_new_fips h hs h3 ps h8x hv bytes
  refine Classical.byContradiction fun hpf => hpf (.of_spec (h1 ?_))
  intro hvg hl hkc
  by_contra hH
  exact hpf (.of_dspec (h2 hvg hl hkc hH))

/-- `DecapsulationKey::new` never panics: it returns, or diverges only where
FIPS 203's `SampleNTT` would. A key it returns meets `KeyHolds` and has a
decoded public key, so `mlkem_decapsulate_panic_free` needs nothing more of it. -/
theorem mlkem_decapsulation_key_new_panic_free (h : Runs) (hs : Simd) (h3 : RunsSha3) (ps : ParameterSet)
    (h8x : Probes8x (k ps)) (hv : VgEncapsChecks ps) (bytes : Slice U8) :
    PanicFree (high.kem.DecapsulationKey.new (params ps) bytes) := by
  obtain ⟨h1, h2⟩ := new_fips h hs h3 ps h8x hv bytes
  refine Classical.byContradiction fun hpf => hpf (.of_spec (h1 ?_))
  intro hl hacc
  by_contra hH
  exact hpf (.of_dspec (h2 hl hacc hH))

/-- Decapsulating any ciphertext never panics, with a key that holds `D`. A
key `DecapsulationKey::new` returns has its public key decoded, so needs
nothing else. One that caches neither decoded public key, as VG's AVX-512
key generation leaves it, takes the CPU checks decapsulation runs: past
them it returns, or diverges only where FIPS 203's `SampleNTT` would. -/
theorem mlkem_decapsulate_panic_free (h : Runs) (hs : Simd) (h3 : RunsSha3) (ps : ParameterSet)
    (sk : high.kem.DecapsulationKey (alg ps)) (D : 𝔹 (768 * k ps + 96)) (hk : KeyHolds ps sk D)
    (hund : sk.key.ek_pke.decoded = none → sk.public.key.decoded = none →
      VgKeyPairChecks ps
      -- BEGIN x86_64
      ∧ Probes8x (k ps)
      -- END x86_64
      )
    (c : high.kem.Ciphertext (alg ps)) :
    PanicFree (high.kem.DecapsulationKey.decapsulate (alg ps) sk c) := by
  by_cases hn : sk.key.ek_pke.decoded = none ∧ sk.public.key.decoded = none
  · obtain ⟨hn1, hn2⟩ := hn
    -- BEGIN x86_64
    obtain ⟨hkc, h8x⟩ := hund hn1 hn2
    -- END x86_64
    -- aarch64: have hkc := hund hn1 hn2
    have hd := decapsulate_fips h hs h3 ps sk (fun _ _ => hkc)
      -- BEGIN x86_64
      (fun _ _ => h8x)
      -- END x86_64
      D hk c
    by_cases hH : ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (Vector.append (Vector.append (slice (dkEk ps D) (384 * k ps) 32) #v[(i : Byte)])
            #v[(j : Byte)]).toList
    · exact .of_spec (hd.1 fun _ _ => hH)
    · exact .of_dspec (hd.2 hn1 hn2 hH)
  · have none_none : sk.key.ek_pke.decoded = none → sk.public.key.decoded = none → False :=
      fun h1 h2 => hn ⟨h1, h2⟩
    exact .of_spec ((decapsulate_fips h hs h3 ps sk (fun h1 h2 => (none_none h1 h2).elim)
      -- BEGIN x86_64
      (fun h1 h2 => (none_none h1 h2).elim)
      -- END x86_64
      D hk c).1 (fun h1 h2 => (none_none h1 h2).elim))

end

/-! ## X-Wing -/

section
open Spec Spec.MLKEM rind.spec.xwing rind.x86_64.mlkem XWing
open scoped Spec.Notations

theorem xwing_ciphertext_new_panic_free (M : mid.xwing.MlKem768) (s : Slice U8) :
    PanicFree (high.kem.Ciphertext.new (high.kem.xwing M) s) :=
  .of_spec (ciphertext_new M s)

/-- `EncapsulationKey::new` never panics, given the ML-KEM-768 model's
`from_bytes` returns. -/
theorem xwing_encapsulation_key_new_panic_free (M : mid.xwing.MlKem768) (h : Runs)
    (EkHolds : M.EncapKey → 𝔹 1184 → Prop) (input : Slice U8)
    (hfb : ∀ (_ : input.length = 1216) (b : Std.Array U8 1184#usize),
      b.val = input.val.take 1184 → FromBytesHolds M EkHolds b) :
    PanicFree (high.kem.EncapsulationKey.new (high.kem.xwing M) input) :=
  .of_spec (encapsulation_key_new (M := M) (EkHolds := EkHolds) (h := h) (input := input) (hfb := hfb))

/-- Decapsulating any ciphertext never panics, with a key its seed expands to. -/
theorem xwing_decapsulate_panic_free {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma}
    (M : mid.xwing.MlKem768) (h : Runs) (h3 : RunsSha3) (hi : CurveIfmaLadder o)
    (DkHolds : M.DecapKey → 𝔹 1184 → 𝔹 2400 → Prop) (CtHolds : M.Ciphertext → 𝔹 1088 → Prop)
    (hc : CiphertextHolds M CtHolds) (hd : DecapsHolds M DkHolds CtHolds) (key : mid.xwing.DecapKey M)
    (sk : 𝔹 32) (hk : Expands M (cpuX25519Base o) DkHolds key sk) (c : mid.xwing.Ciphertext) :
    PanicFree (high.kem.XWing.decapsulate M key c) :=
  .of_spec (xwing_decapsulate M h h3 hi DkHolds CtHolds hc hd key sk hk c)

end

/-! ## ML-DSA -/

section
open VG.Spec.MlDsa rind.spec.mldsa MlKemCoding MlDsaVerify MlDsaVerifyFips MlDsaApi

theorem mldsa_public_key_new_panic_free (h : RunsSha3) (hent : ∃ e, low.entry.Entry.new_public = ok e)
    {X SK Sig : Type} {n : Usize} (P : high.signature.ml_dsa.ParameterSet X (Std.Array U8 n) SK Sig)
    (hB : IsBytes P.midmldsaParamsInst.utilByteArrayPublicKeyInst) (bytes : Slice U8) :
    PanicFree (high.signature.ml_dsa.PublicKey.new P bytes) :=
  .of_spec (MlDsaApi.new_spec h hent P hB bytes)

theorem mldsa_public_key_from_spki_panic_free (h : RunsSha3) (hent : ∃ e, low.entry.Entry.new_public = ok e)
    {X : Type} {n m s : Usize}
    (P : high.signature.ml_dsa.ParameterSet X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s))
    (hB : IsBytes P.midmldsaParamsInst.utilByteArrayPublicKeyInst)
    (oid : rind.der.high.asn1.ObjectId) (ho : MlDsaPkcs8.HasOid P (ok oid)) (der : Slice U8) :
    PanicFree (high.signature.ml_dsa.PublicKey.from_spki P der) :=
  .of_spec (MlDsaSpki.from_spki_spec h hent P hB oid ho der)

theorem mldsa44_verify_panic_free (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hent : ∃ e, low.entry.Entry.new_public = ok e)
    {X SK Sig : Type} (P : high.signature.ml_dsa.ParameterSet X (Std.Array U8 1312#usize) SK Sig)
    (hP : Is44 P.midmldsaParamsInst) (hI : IsImpl P.midmldsaParamsInst)
    (key : mid.mldsa.PublicKey X (Std.Array U8 1312#usize) SK Sig)
    (htr : bv key.key.tr.val = pkTr (bv key.bytes.val))
    (hown : Owned P.midmldsaParamsInst key.key.expanded key.bytes.to_slice) (ctx msg sig : Slice U8) :
    PanicFree (high.signature.ml_dsa.PublicKey.verify P key ctx msg sig) :=
  .of_dspec (verify_44_returns havx h hmcdt hent P hP hI key htr hown ctx msg sig)

theorem mldsa65_verify_panic_free (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hent : ∃ e, low.entry.Entry.new_public = ok e)
    {X SK Sig : Type} (P : high.signature.ml_dsa.ParameterSet X (Std.Array U8 1952#usize) SK Sig)
    (hP : Is65 P.midmldsaParamsInst) (hI : IsImpl P.midmldsaParamsInst)
    (key : mid.mldsa.PublicKey X (Std.Array U8 1952#usize) SK Sig)
    (htr : bv key.key.tr.val = pkTr (bv key.bytes.val))
    (hown : Owned P.midmldsaParamsInst key.key.expanded key.bytes.to_slice) (ctx msg sig : Slice U8) :
    PanicFree (high.signature.ml_dsa.PublicKey.verify P key ctx msg sig) :=
  .of_dspec (verify_65_returns havx h hmcdt hent P hP hI key htr hown ctx msg sig)

theorem mldsa87_verify_panic_free (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hent : ∃ e, low.entry.Entry.new_public = ok e)
    {X SK Sig : Type} (P : high.signature.ml_dsa.ParameterSet X (Std.Array U8 2592#usize) SK Sig)
    (hP : Is87 P.midmldsaParamsInst) (hI : IsImpl P.midmldsaParamsInst)
    (key : mid.mldsa.PublicKey X (Std.Array U8 2592#usize) SK Sig)
    (htr : bv key.key.tr.val = pkTr (bv key.bytes.val))
    (hown : Owned P.midmldsaParamsInst key.key.expanded key.bytes.to_slice) (ctx msg sig : Slice U8) :
    PanicFree (high.signature.ml_dsa.PublicKey.verify P key ctx msg sig) :=
  .of_dspec (verify_87_returns havx h hmcdt hent P hP hI key htr hown ctx msg sig)

end

section
open VG.Spec.MlDsa rind.spec.mldsa MlDsaLoad MlDsaKeyPair MlDsaApi MlDsaKeygen MlDsaVerifyFips

theorem mldsa44_from_secret_key_panic_free (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    {X Sig : Type} (P : mid.mldsa.Params X (Std.Array U8 1312#usize) (Std.Array U8 2560#usize) Sig)
    (hP : Is44 P) (hpk : IsBytes P.utilByteArrayPublicKeyInst) (hI : IsKeygen P) (hL : IsLoad P)
    (sk : Slice U8) :
    PanicFree (mid.mldsa.KeyPair.from_secret_key P sk) :=
  .of_dspec (from_secret_key_44_returns havx h hmcdt hent P hP hpk hI hL sk)

theorem mldsa65_from_secret_key_panic_free (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    {X Sig : Type} (P : mid.mldsa.Params X (Std.Array U8 1952#usize) (Std.Array U8 4032#usize) Sig)
    (hP : Is65 P) (hpk : IsBytes P.utilByteArrayPublicKeyInst) (hI : IsKeygen P) (hL : IsLoad P)
    (sk : Slice U8) :
    PanicFree (mid.mldsa.KeyPair.from_secret_key P sk) :=
  .of_dspec (from_secret_key_65_returns havx h hmcdt hent P hP hpk hI hL sk)

theorem mldsa87_from_secret_key_panic_free (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    {X Sig : Type} (P : mid.mldsa.Params X (Std.Array U8 2592#usize) (Std.Array U8 4896#usize) Sig)
    (hP : Is87 P) (hpk : IsBytes P.utilByteArrayPublicKeyInst) (hI : IsKeygen P) (hL : IsLoad P)
    (sk : Slice U8) :
    PanicFree (mid.mldsa.KeyPair.from_secret_key P sk) :=
  .of_dspec (from_secret_key_87_returns havx h hmcdt hent P hP hpk hI hL sk)

end

/-! ## SLH-DSA -/

section
open rind.spec.slhdsa mid.slhdsa SlhDsaAddress SlhDsaHash SlhDsaVerify SlhDsaChains SlhDsaHt SlhDsaMessage
  SlhDsaGlue SlhDsaApi

/-- Verification never panics for any public key bytes and signature, with
the message within the hash's input bound less the prefix SLH-DSA hashes. -/
theorem slhdsa_verify_panic_free (hb : Sha256Blocks) (h512 : RunsSha512) (h3 : RunsSha3)
    (hent : ∃ e, low.entry.Entry.new_public = ok e)
    {X SK : Type} {mp : Usize} (inst : high.signature.slh_dsa.ParameterSet X (Std.Array U8 mp) SK)
    (P : Params) (hP : P ∈ all) (hc : Consts inst.midslhdsaParamsInst P) (hg : Glue)
    (hpk : IsBytes inst.midslhdsaParamsInst.utilByteArrayPublicKeyInst)
    (pk : Std.Array U8 mp) (message signature : Slice U8) (hmsg : message.length ≤ maxInput - 98) :
    PanicFree (high.signature.slh_dsa.PublicKey.verify inst pk message signature) :=
  .of_spec (api_verify_spec hb h512 h3 hent inst P hP hc hg hpk pk message signature hmsg)

end

end rind.x86_64
