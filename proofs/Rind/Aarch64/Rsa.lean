module
public import Rind.PanicFree
public import Rind.Aarch64.RsaLoad
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa rind.aarch64.rsa

/-!
# RSA verification, loading and signing on aarch64

The signature API's RSA verification, key-pair loading and SHA-2 signing, which
`admin/prove` writes from x86_64's proofs: `posint` over aws-lc's
`bn_mul_mont`, whose Montgomery products `mont_products` proves at every
width from the Lean dispatch proof, with `R² mod n` from
pyca/verified-garbage's `vg_rsa_public_precompute`, which every aarch64 CPU
runs, by `Rind.Aarch64.VgRsa`'s generated bridge.
-/

namespace rind.aarch64

/-- The signature API with PKCS#1 v1.5 and SHA-256. -/
theorem pkcs1_sha256_verify (h : Runs) (hb : Sha256Blocks) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (message signature : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA256 message signature ⦃ r =>
      if N.size < 2048 then r = .Err (.KeyRejected .RsaModulus)
      else (r = .Ok () ↔ rsassaPkcs1v15Verify N E sha256.hash digestInfoSha256 (bv message.val)
        (bv signature.val)) ⦄ :=
  rsa_pkcs1_sha256_verify_spec h hb pk N E hk (mont_products _) message signature hm

/-- The signature API with PSS, SHA-256, MGF1-SHA256 and a 32-byte salt. -/
theorem pss_sha256_verify (h : Runs) (hb : Sha256Blocks) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (message signature : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA256 message signature ⦃ r =>
      if N.size < 2048 then r = .Err (.KeyRejected .RsaModulus)
      else (r = .Ok () ↔ RsassaPss N E sha256.hash 32 (bv message.val) (bv signature.val) (some 32)) ⦄ :=
  rsa_pss_sha256_verify_spec h hb pk N E hk (mont_products _) message signature hm

/-! ## RSA-2048 signing -/

/-- A 2048-bit modulus whose factors have at most 1024 bits has factors of
16 words, a width the private operation is proven at. -/
private theorem rsa2048_factor_words {kp : high.signature.rsa.KeyPair} {N E D P Q DP DQ QINV : Nat}
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV) (hN : N.size = 2048) (hP : P.size ≤ 1024) (hQ : Q.size ≤ 1024) :
    kp.key.p.used.val = 16 ∨ kp.key.p.used.val = 32 := by
  have hw := (rsa2048_widths N P Q hkp.crt.1 hN hP hQ).2
  obtain ⟨-, -, -, -, -, -, -, -, -, hpw, -⟩ := hkp
  exact .inl (hpw.trans hw)

/-- RSA-2048 signing with `sign::PKCS1_SHA256`. -/
theorem rsa2048_pkcs1_sha256_sign_spec (h : Runs) (hb : Sha256Blocks)
    (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hN : N.size = 2048) (hP : P.size ≤ 1024) (hQ : Q.size ≤ 1024)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PKCS1_SHA256 message ⦃ r =>
      Pkcs1SignedValid .sha256 N D message r ⦄ :=
  rsa_pkcs1_sha256_sign_spec h hb kp N E D P Q DP DQ QINV hkp hPp hQp
    (rsa2048_factor_words hkp hN hP hQ) message hm

/-- RSA-2048 signing with `sign::PSS_SHA256`. -/
theorem rsa2048_pss_sha256_sign_spec (h : Runs) (hb : Sha256Blocks) (hfill : getrandom.Returns 32#usize)
    (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hN : N.size = 2048) (hP : P.size ≤ 1024) (hQ : Q.size ≤ 1024)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PSS_SHA256 message ⦃ r =>
      PssSignedValid .sha256 N E D message r ⦄ :=
  rsa_pss_sha256_sign_spec h hb hfill kp N E D P Q DP DQ QINV hkp hPp hQp
    (rsa2048_factor_words hkp hN hP hQ) message hm

/-! ## RSA key loading and verification never panic -/

theorem rsa_signature_from_pkcs1_panic_free (h : Runs) (hheld : RsaLoadChecks)
    (der : Slice U8) : PanicFree (high.signature.rsa.PublicKey.from_pkcs1 der) :=
  .of_spec (rsa_signature_from_pkcs1_load_spec h hheld der)

theorem rsa_signature_from_spki_panic_free (h : Runs) (hheld : RsaLoadChecks)
    (der : Slice U8) : PanicFree (high.signature.rsa.PublicKey.from_spki der) :=
  .of_spec (rsa_signature_from_spki_load_spec h hheld der)

theorem rsa_sha256_verify_panic_free (h : Runs) (hb : Sha256Blocks)
    (pk : high.signature.rsa.PublicKey) (N E : Nat) (hk : KeyLoaded pk.key N E)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) :
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA256 message signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA256 message signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA256_ANY_SALT message
      signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.legacy.PKCS1_1024_SHA256 message
      signature) :=
  ⟨.of_spec (pkcs1_sha256_verify h hb pk N E hk message signature hm),
    .of_spec (pss_sha256_verify h hb pk N E hk message signature hm),
    .of_spec (rsa_pss_sha256_any_salt_verify_spec h hb pk N E hk (mont_products _) message signature hm),
    .of_spec (rsa_pkcs1_1024_sha256_verify_spec h hb pk N E hk (mont_products _) message signature hm)⟩

theorem rsa_sha1_verify_panic_free (h : Runs) (hb : Sha1Blocks)
    (pk : high.signature.rsa.PublicKey) (N E : Nat) (hk : KeyLoaded pk.key N E)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) :
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.legacy.PKCS1_SHA1 message
      signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.legacy.PKCS1_1024_SHA1 message
      signature) :=
  ⟨.of_spec (rsa_pkcs1_sha1_verify_spec h hb 2048#usize pk N E hk (mont_products _) message signature hm),
    .of_spec (rsa_pkcs1_sha1_verify_spec h hb 1024#usize pk N E hk (mont_products _) message signature hm)⟩

theorem rsa_sha512_verify_panic_free (h : Runs) (hs : RunsSha512)
    (pk : high.signature.rsa.PublicKey) (N E : Nat) (hk : KeyLoaded pk.key N E)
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
  have hP := mont_products ((N.size + 63) / 64)
  ⟨.of_spec (rsa_pss_sha384_any_salt_verify_spec h hs pk N E hk hP message signature hm),
    .of_spec (rsa_pss_sha512_any_salt_verify_spec h hs pk N E hk hP message signature hm),
    .of_spec (rsa_pkcs1_1024_sha512_verify_spec h hs pk N E hk hP message signature hm),
    .of_spec (rsa_pkcs1_3072_sha384_verify_spec h hs pk N E hk hP message signature hm),
    .of_spec (rsa_pkcs1_sha384_verify_spec h hs pk N E hk hP message signature hm),
    .of_spec (rsa_pss_sha384_verify_spec h hs pk N E hk hP message signature hm),
    .of_spec (rsa_pkcs1_sha512_verify_spec h hs pk N E hk hP message signature hm),
    .of_spec (rsa_pss_sha512_verify_spec h hs pk N E hk hP message signature hm)⟩

/-- RSA component loading and public-key dispatch do not panic. -/
theorem rsa_key_pair_from_components_panic_free (h : Runs) (hheld : RsaLoadChecks)
    (n e d p q dp dq qi : Slice U8) :
    PanicFree (high.signature.rsa.KeyPair.from_components n e d p q dp dq qi) :=
  .of_spec (rsa_key_pair_from_components_spec h hheld n e d p q dp dq qi)

/-- RSA PKCS#8 key loading and public-key dispatch do not panic. -/
theorem rsa_key_pair_from_pkcs8_panic_free (h : Runs) (hheld : RsaLoadChecks)
    (der : Slice U8) :
    PanicFree (high.signature.rsa.KeyPair.from_pkcs8 der) :=
  .of_spec (rsa_key_pair_from_pkcs8_spec h hheld der)

/-- RSA PKCS#1 key loading and public-key dispatch do not panic. -/
theorem rsa_key_pair_from_pkcs1_panic_free (h : Runs) (hheld : RsaLoadChecks)
    (der : Slice U8) :
    PanicFree (high.signature.rsa.KeyPair.from_pkcs1 der) :=
  .of_spec (rsa_key_pair_from_pkcs1_spec h hheld der)

/-- Each static RSA signer is panic-free for an accepted key and bounded message. -/
theorem rsa_pkcs1_sha256_sign_panic_free (h : Runs) (hb : Sha256Blocks)
    (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hcrt : kp.key.p.used.val = 16 ∨ kp.key.p.used.val = 32)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    PanicFree (high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PKCS1_SHA256 message) :=
  .of_spec (rsa_pkcs1_sign_spec h .sha256 (RsaHash.pkcs1Spec256 hb) kp N E D P Q DP DQ QINV hkp hcrt message hm)

theorem rsa_pkcs1_sha384_sign_panic_free (h : Runs) (hb : RunsSha512)
    (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hcrt : kp.key.p.used.val = 16 ∨ kp.key.p.used.val = 32)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    PanicFree (high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PKCS1_SHA384 message) :=
  .of_spec (rsa_pkcs1_sign_spec h .sha384 (RsaHash.pkcs1Spec384 hb) kp N E D P Q DP DQ QINV hkp hcrt message hm)

theorem rsa_pkcs1_sha512_sign_panic_free (h : Runs) (hb : RunsSha512)
    (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hcrt : kp.key.p.used.val = 16 ∨ kp.key.p.used.val = 32)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    PanicFree (high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PKCS1_SHA512 message) :=
  .of_spec (rsa_pkcs1_sign_spec h .sha512 (RsaHash.pkcs1Spec512 hb) kp N E D P Q DP DQ QINV hkp hcrt message hm)

theorem rsa_pss_sha256_sign_panic_free (h : Runs) (hb : Sha256Blocks) (hfill : getrandom.Returns 32#usize)
    (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hcrt : kp.key.p.used.val = 16 ∨ kp.key.p.used.val = 32)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    PanicFree (high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PSS_SHA256 message) :=
  .of_spec (rsa_pss_sign_spec h .sha256 (RsaHash.pssSpec256 hb) hfill kp N E D P Q DP DQ QINV hkp hcrt message hm)

theorem rsa_pss_sha384_sign_panic_free (h : Runs) (hb : RunsSha512) (hfill : getrandom.Returns 48#usize)
    (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hcrt : kp.key.p.used.val = 16 ∨ kp.key.p.used.val = 32)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    PanicFree (high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PSS_SHA384 message) :=
  .of_spec (rsa_pss_sign_spec h .sha384 (RsaHash.pssSpec384 hb) hfill kp N E D P Q DP DQ QINV hkp hcrt message hm)

theorem rsa_pss_sha512_sign_panic_free (h : Runs) (hb : RunsSha512) (hfill : getrandom.Returns 64#usize)
    (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hcrt : kp.key.p.used.val = 16 ∨ kp.key.p.used.val = 32)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    PanicFree (high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PSS_SHA512 message) :=
  .of_spec (rsa_pss_sign_spec h .sha512 (RsaHash.pssSpec512 hb) hfill kp N E D P Q DP DQ QINV hkp hcrt message hm)

end rind.aarch64
