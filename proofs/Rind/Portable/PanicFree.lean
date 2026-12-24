module
public import Rind.PanicFree
public import Rind.Portable.SlhDsaApi
public import Rind.Portable.RsaDispatch
public import Rind.Portable.X25519Agreement
public import Rind.Portable.XWing
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa rind.portable.mlkem

/-!
# Hostile-input entry points never panic on the portable backend

As `Rind/X86_64/PanicFree.lean` states x86_64's: RSA public-key loading for
every DER input, and verification with any key it loads, of any signature and
any message within `maxInput`. The loaders' bound of 8192 bits
is what `mont_products` needs of the modulus.
-/

namespace rind.portable

theorem x25519_agree_panic_free (h : Runs) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.agreement.X25519Curve mid.x25519.PrivateKey) (hk : key.«private» = .X25519 k)
    (peer : Slice U8) :
    PanicFree (high.agreement.PrivateKey.agree key peer) :=
  .of_spec (x25519_agree h key k hk peer)

theorem xwing_ciphertext_new_panic_free (M : mid.xwing.MlKem768) (s : Slice U8) :
    PanicFree (high.kem.Ciphertext.new (high.kem.xwing M).inst s) :=
  .of_spec (XWing.ciphertext_new M s)

theorem rsa_signature_from_pkcs1_panic_free (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (der : Slice U8) : PanicFree (high.signature.rsa.PublicKey.from_pkcs1 der) :=
  .of_spec (rsa_signature_from_pkcs1_load_spec h hheld der)

theorem rsa_signature_from_spki_panic_free (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (der : Slice U8) : PanicFree (high.signature.rsa.PublicKey.from_spki der) :=
  .of_spec (rsa_signature_from_spki_load_spec h hheld der)

/-- PKCS#1 v1.5 and PSS verification with SHA-256 never panic on a loaded key
of at most 8192 bits, whatever the signature. -/
theorem rsa_sha256_verify_panic_free (h : Runs) (hb : Sha256Blocks) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (hN : N.size ≤ 8192) (message signature : Slice U8)
    (hm : message.length ≤ maxInput) :
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA256 message signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA256 message signature) :=
  have hP : MontProducts ((N.size + 63) / 64) := mont_products (by omega)
  ⟨.of_spec (rsa_pkcs1_sha256_verify_spec h hb pk N E hk hP message signature hm),
    .of_spec (rsa_pss_sha256_verify_spec h hb pk N E hk hP message signature hm)⟩

/-- As `rsa_sha256_verify_panic_free`, for PSS with a salt of any length and
for PKCS#1 v1.5 down to 1024 bits. -/
theorem rsa_sha256_any_salt_1024_verify_panic_free (h : Runs) (hb : Sha256Blocks)
    (pk : high.signature.rsa.PublicKey) (N E : Nat) (hk : KeyLoaded pk.key N E) (hN : N.size ≤ 8192)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) :
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA256_ANY_SALT message
      signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.legacy.PKCS1_1024_SHA256 message
      signature) :=
  have hP : MontProducts ((N.size + 63) / 64) := mont_products (by omega)
  ⟨.of_spec (rsa_pss_sha256_any_salt_verify_spec h hb pk N E hk hP message signature hm),
    .of_spec (rsa_pkcs1_1024_sha256_verify_spec h hb pk N E hk hP message signature hm)⟩

/-- PKCS#1 v1.5 verification with SHA-1 never panics on a loaded key of at
most 8192 bits, whatever the signature. -/
theorem rsa_sha1_verify_panic_free (h : Runs) (hb : Sha1Blocks)
    (pk : high.signature.rsa.PublicKey) (N E : Nat) (hk : KeyLoaded pk.key N E) (hN : N.size ≤ 8192)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) :
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.legacy.PKCS1_SHA1 message
      signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.legacy.PKCS1_1024_SHA1 message
      signature) :=
  have hP : MontProducts ((N.size + 63) / 64) := mont_products (by omega)
  ⟨.of_spec (rsa_pkcs1_sha1_verify_spec h hb 2048#usize pk N E hk hP message signature hm),
    .of_spec (rsa_pkcs1_sha1_verify_spec h hb 1024#usize pk N E hk hP message signature hm)⟩

/-- SHA-384 and SHA-512 verification, including any-salt PSS and the legacy
minimum modulus sizes for PKCS#1 v1.5, never
panic on a loaded key of at most 8192 bits, whatever the signature. -/
theorem rsa_sha512_verify_panic_free (h : Runs) (hs : RunsSha512)
    (pk : high.signature.rsa.PublicKey) (N E : Nat) (hk : KeyLoaded pk.key N E) (hN : N.size ≤ 8192)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) :
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA384_ANY_SALT message
      signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA512_ANY_SALT message
      signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.legacy.PKCS1_1024_SHA512 message
      signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.legacy.PKCS1_3072_SHA384 message
      signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA384 message signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA384 message signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA512 message signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA512 message signature) :=
  have hP : MontProducts ((N.size + 63) / 64) := mont_products (by omega)
  ⟨.of_spec (rsa_pss_sha384_any_salt_verify_spec h hs pk N E hk hP message signature hm),
    .of_spec (rsa_pss_sha512_any_salt_verify_spec h hs pk N E hk hP message signature hm),
    .of_spec (rsa_pkcs1_1024_sha512_verify_spec h hs pk N E hk hP message signature hm),
    .of_spec (rsa_pkcs1_3072_sha384_verify_spec h hs pk N E hk hP message signature hm),
    .of_spec (rsa_pkcs1_sha384_verify_spec h hs pk N E hk hP message signature hm),
    .of_spec (rsa_pss_sha384_verify_spec h hs pk N E hk hP message signature hm),
    .of_spec (rsa_pkcs1_sha512_verify_spec h hs pk N E hk hP message signature hm),
    .of_spec (rsa_pss_sha512_verify_spec h hs pk N E hk hP message signature hm)⟩

/-- `PublicKey::from_spki` never panics, and neither does SHA-256 verification
with any key it returns. -/
theorem rsa_spki_verify_panic_free (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (hb : Sha256Blocks) (der : Slice U8) :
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
  · exact rsa_sha256_verify_panic_free h hb pk _ _ hr.1 hr.2.2.1 message signature hm

/-- As `rsa_spki_verify_panic_free`, for `PublicKey::from_pkcs1`'s PKCS#1 DER. -/
theorem rsa_pkcs1_verify_panic_free (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (hb : Sha256Blocks) (der : Slice U8) :
    high.signature.rsa.PublicKey.from_pkcs1 der ⦃ r =>
      ∀ pk, r = .Ok pk → ∀ message signature : Slice U8, message.length ≤ maxInput →
        PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA256 message
          signature) ∧
        PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA256 message
          signature) ⦄ := by
  apply WP.spec_mono (rsa_signature_from_pkcs1_load_spec h hheld der)
  rintro r hr pk rfl message signature hm
  unfold rsaLoadDer at hr
  split at hr
  · simp at hr
  · exact rsa_sha256_verify_panic_free h hb pk _ _ hr.1 hr.2.2.1 message signature hm

/-! ## SLH-DSA -/

section
open rind.portable.slhdsa rind.spec.slhdsa mid.slhdsa SlhDsaAddress SlhDsaHash SlhDsaVerify SlhDsaChains SlhDsaHt SlhDsaMessage
  SlhDsaGlue SlhDsaApi

/-- Verification never panics for any public key bytes and signature, with
the prefixed message within the hash's input bound for accepted contexts. -/
theorem slhdsa_verify_panic_free (hb : Sha256Blocks) (h512 : RunsSha512) (h3 : RunsSha3)
    (hent : ∃ e, low.entry.Entry.new_public = ok e)
    {X SK : Type} {mp : Usize} (inst : high.signature.slh_dsa.ParameterSet X (Std.Array U8 mp) SK)
    (P : Params) (hP : P ∈ all) (hc : Consts inst.midslhdsaParamsInst P) (hg : Glue)
    (hpk : IsBytes inst.midslhdsaParamsInst.utilByteArrayPublicKeyInst)
    (pk : Std.Array U8 mp) (ctx message signature : Slice U8)
    (hmsg : ctx.length ≤ 255 → 2 + ctx.length + message.length ≤ maxInput - 96) :
    PanicFree (high.signature.slh_dsa.PublicKey.verify inst pk ctx message signature) :=
  .of_spec (api_verify_spec hb h512 h3 hent inst P hP hc hg hpk pk ctx message signature hmsg)

end

end rind.portable
