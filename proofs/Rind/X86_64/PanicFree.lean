module
public import Rind.X86_64.Curves.Funs
public import Rind.PanicFree
public import Rind.Der.PanicFree
public import Rind.X86_64.KeyLoad
public import Rind.X86_64.P521Signature
public import Rind.X86_64.EcdsaPanicFree
-- BEGIN x86_64
public import Rind.X86_64.RsaLoad
-- END x86_64
public import Rind.X86_64.Ed25519Verify
-- BEGIN x86_64
public import Rind.X86_64.Ed25519Ifma
public import Rind.X86_64.Ed25519AvxIfma
-- END x86_64
public import Rind.X86_64.X25519Agreement
public import Rind.X86_64.P256Agreement
public import Rind.X86_64.P384Agreement
public import Rind.X86_64.P521Agreement
public import Rind.X86_64.AesGcmApi
public import Rind.X86_64.GcmKey
public import Rind.X86_64.ChaCha20Poly1305Api
public import Rind.X86_64.MlKemApi
public import Rind.X86_64.XWing
public import Rind.X86_64.MlDsaPanicFree
public import Rind.X86_64.SlhDsaApi
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.aes rind.x86_64.chacha20 rind.x86_64.symmetric rind.x86_64.slhdsa rind.x86_64.curve25519 rind.x86_64.nist rind.x86_64.curves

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
verifies any message and signature without panicking. `EcdsaPanicFree.lean`
states the NIST key loaders, agreements and ECDSA verifiers, and `AesKw.lean`
key unwrap.
-/

namespace rind.x86_64

/-! ## Ed25519 public keys and verification -/

/-- `PublicKey::new` for Ed25519 never panics, and neither does `verify` with
any key it returns, on CPUs without AVX-512 IFMA. -/
theorem ed25519_verify_panic_free (h : Runs) (hs : RunsSha512) (hi : NoCurveIfma)
    (ha : NoAvxIfma) (key : Slice U8) :
    high.signature.ed25519.PublicKey.new key ⦃ r =>
      ∀ pk, r = .Ok pk → ∀ msg sig : Slice U8, msg.length + 64 < 2 ^ 64 →
        PanicFree (high.signature.ed25519.PublicKey.verify pk msg sig) ⦄ := by
  apply WP.spec_mono (ed25519_public_key_new h hs hi ha key)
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

-- BEGIN x86_64
/-! ## RSA keys and verification -/

theorem rsa_signature_from_pkcs1_panic_free (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (der : Slice U8) : PanicFree (high.signature.rsa.PublicKey.from_pkcs1 der) :=
  .of_spec (rsa_signature_from_pkcs1_load_spec h hheld der)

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

/-- As `rsa_sha256_verify_panic_free`, for PSS with a salt of any length and
for PKCS#1 v1.5 down to 1024 bits. -/
theorem rsa_sha256_any_salt_1024_verify_panic_free (h : Runs) (hb : Sha256Blocks)
    (o : Option low.x86_64.cpu.HaveBmi2Adx) (hcheck : low.x86_64.cpu.HaveBmi2Adx.check = ok o)
    (hlinux : o.isSome → LinuxBuild) (hifma : IfmaCheckReturns)
    (pk : high.signature.rsa.PublicKey) (N E : Nat) (hk : KeyLoaded pk.key N E)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) :
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA256_ANY_SALT message
      signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.legacy.PKCS1_1024_SHA256 message
      signature) :=
  have hP := mont_products o hcheck hlinux
  ⟨.of_spec (rsa_pss_sha256_any_salt_verify_spec h hb pk N E hk hP hifma message signature hm),
    .of_spec (rsa_pkcs1_1024_sha256_verify_spec h hb pk N E hk hP hifma message signature hm)⟩

/-- PKCS#1 v1.5 verification with SHA-1 never panics on a loaded key,
whatever the signature. -/
theorem rsa_sha1_verify_panic_free (h : Runs) (hb : Sha1Blocks)
    (o : Option low.x86_64.cpu.HaveBmi2Adx) (hcheck : low.x86_64.cpu.HaveBmi2Adx.check = ok o)
    (hlinux : o.isSome → LinuxBuild) (hifma : IfmaCheckReturns)
    (pk : high.signature.rsa.PublicKey) (N E : Nat) (hk : KeyLoaded pk.key N E)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) :
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.legacy.PKCS1_SHA1 message
      signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.legacy.PKCS1_1024_SHA1 message
      signature) :=
  have hP := mont_products o hcheck hlinux
  ⟨.of_spec (rsa_pkcs1_sha1_verify_spec h hb 2048#usize pk N E hk hP hifma message signature hm),
    .of_spec (rsa_pkcs1_sha1_verify_spec h hb 1024#usize pk N E hk hP hifma message signature hm)⟩

/-- SHA-384 and SHA-512 verification, including any-salt PSS and the legacy
minimum modulus sizes for PKCS#1 v1.5, never
panic on a loaded key, whatever the signature. -/
theorem rsa_sha512_verify_panic_free (h : Runs) (hs : RunsSha512)
    (o : Option low.x86_64.cpu.HaveBmi2Adx) (hcheck : low.x86_64.cpu.HaveBmi2Adx.check = ok o)
    (hlinux : o.isSome → LinuxBuild) (hifma : IfmaCheckReturns)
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
  have hP := mont_products o hcheck hlinux
  ⟨.of_spec (rsa_pss_sha384_any_salt_verify_spec h hs pk N E hk hP hifma message signature hm),
    .of_spec (rsa_pss_sha512_any_salt_verify_spec h hs pk N E hk hP hifma message signature hm),
    .of_spec (rsa_pkcs1_1024_sha512_verify_spec h hs pk N E hk hP hifma message signature hm),
    .of_spec (rsa_pkcs1_3072_sha384_verify_spec h hs pk N E hk hP hifma message signature hm),
    .of_spec (rsa_pkcs1_sha384_verify_spec h hs pk N E hk hP hifma message signature hm),
    .of_spec (rsa_pss_sha384_verify_spec h hs pk N E hk hP hifma message signature hm),
    .of_spec (rsa_pkcs1_sha512_verify_spec h hs pk N E hk hP hifma message signature hm),
    .of_spec (rsa_pss_sha512_verify_spec h hs pk N E hk hP hifma message signature hm)⟩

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

/-- As `rsa_spki_verify_panic_free`, for `PublicKey::from_pkcs1`'s PKCS#1 DER. -/
theorem rsa_pkcs1_verify_panic_free (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (hb : Sha256Blocks) (o : Option low.x86_64.cpu.HaveBmi2Adx)
    (hcheck : low.x86_64.cpu.HaveBmi2Adx.check = ok o) (hlinux : o.isSome → LinuxBuild) (hifma : IfmaCheckReturns)
    (der : Slice U8) :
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
    (h : Opens aad (in_out.length - 16)) (had : aad.length < 2 ^ 63) :
    PanicFree (k.open_in_place nonce aad in_out) :=
  .of_spec (chacha20_poly1305_open key k hk nonce aad in_out h had)

theorem chacha20_poly1305_open_separate_tag_panic_free (key : List (BitVec 8))
    (k : aead.Key) (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce) (aad : Slice U8) (tag : aead.Tag)
    (in_out : Slice U8) (h : Opens aad in_out.length) (had : aad.length < 2 ^ 63) :
    PanicFree (k.open_in_place_separate_tag nonce aad tag in_out) :=
  .of_spec (chacha20_poly1305_open_separate_tag key k hk nonce aad tag in_out h had)

theorem randomized_nonce_key_open_panic_free (k : aead.RandomizedNonceKey)
    (nonce : aead.RandomNonce) (aad in_out : Slice U8) (h : Opens aad (in_out.length - 16))
    (had : aad.length < 2 ^ 63) :
    PanicFree (k.open_in_place nonce aad in_out) :=
  .of_spec (randomized_nonce_key_open k nonce aad in_out h had)

end

/-! ## ML-KEM keys, ciphertexts, and decapsulation -/

section
open Spec Spec.MLKEM rind.spec.mlkem rind.x86_64.mlkem
open MlKemApi MlKemCoding MlKemLayout MlKemPoly MlKemPke MlKemSample MlKemKeygen MlKemKem MlKemDecapKey
open scoped Spec.Notations

theorem mlkem_ciphertext_new_panic_free (ps : ParameterSet) (bytes : Slice U8) :
    PanicFree (high.kem.Ciphertext.new (alg ps).inst bytes) :=
  .of_spec (ciphertext_new_spec ps bytes)

/-- `EncapsulationKey::new` never panics: it returns, or diverges only where
FIPS 203's `SampleNTT` would. -/
theorem mlkem_encapsulation_key_new_panic_free (h : Runs) (hs : Simd) (h3 : RunsSha3) (ps : ParameterSet)
    (h8x : Probes8x (k ps)) (hv : VgEncapsChecks ps) (bytes : Slice U8) :
    PanicFree (high.kem.EncapsulationKey.new (alg ps).inst bytes) := by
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
    PanicFree (high.kem.DecapsulationKey.new (high.kem.mlkemSet (params ps)) bytes) := by
  obtain ⟨h1, h2⟩ := new_fips h hs h3 ps h8x hv bytes
  exact Classical.byContradiction fun hpf => hpf (.of_dspec (h2 fun hH => hpf (.of_spec (h1 hH))))

/-- Decapsulating any ciphertext never panics, with a key that holds `D`. A
key `DecapsulationKey::new` returns has its public key decoded, so needs
nothing else. One that caches neither decoded public key, as VG's AVX-512
key generation leaves it, takes the CPU checks decapsulation runs: past
them it returns, or diverges only where FIPS 203's `SampleNTT` would. -/
theorem mlkem_decapsulate_panic_free (h : Runs) (hs : Simd) (h3 : RunsSha3) (ps : ParameterSet)
    (sk : high.kem.Impl.DecapsulationKey (alg ps)) (D : 𝔹 (768 * k ps + 96)) (hk : KeyHolds ps sk D)
    (hund : sk.key.ek_pke.decoded = none → sk.public.key.decoded = none →
      VgKeyPairChecks ps
      -- BEGIN x86_64
      ∧ Probes8x (k ps)
      -- END x86_64
      )
    (c : (alg ps).Ciphertext) :
    PanicFree (high.kem.DecapsulationKey.decapsulate (alg ps).inst sk c) := by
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
    PanicFree (high.kem.Ciphertext.new (high.kem.xwing M).inst s) :=
  .of_spec (ciphertext_new M s)

/-- `EncapsulationKey::new` never panics, given the ML-KEM-768 model's
`from_bytes` returns. -/
theorem xwing_encapsulation_key_new_panic_free (M : mid.xwing.MlKem768) (h : Runs)
    (EkHolds : M.EncapKey → 𝔹 1184 → Prop) (input : Slice U8)
    (hfb : ∀ (_ : input.length = 1216) (b : Std.Array U8 1184#usize),
      b.val = input.val.take 1184 → FromBytesHolds M EkHolds b) :
    PanicFree (high.kem.EncapsulationKey.new (high.kem.xwing M).inst input) :=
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

/-! ## SLH-DSA -/

section
open rind.spec.slhdsa mid.slhdsa SlhDsaAddress SlhDsaHash SlhDsaVerify SlhDsaChains SlhDsaHt SlhDsaMessage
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

end rind.x86_64
