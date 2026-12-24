module
public import Rind.HypothesisWitness
public import Rind.RsaPrimes
public import Rind.X86_64.PanicFree
-- BEGIN x86_64
public import Rind.X86_64.RsaGenerate
public import Rind.X86_64.Sha256Witnesses
public import Rind.X86_64.RsaPrivKey
public import Rind.X86_64.RsaPrivate
-- END x86_64
-- portable: public import Rind.X86_64.Rsa
-- portable: public import Rind.X86_64.Sha256Witnesses
-- aarch64: public import Rind.X86_64.Sha256Witnesses
-- aarch64: public import Rind.X86_64.RsaOaepLoad
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec

namespace rind.x86_64.witness
open rind.x86_64.rsa

-- A 1017-bit odd modulus has a positive DER INTEGER encoding without padding.
private def nBytes := (Array.make 128#usize
  ([1#u8] ++ List.replicate 126 0#u8 ++ [1#u8]) (by decide)).to_slice
private def eBytes := (Array.repeat 1#usize 3#u8).to_slice
private def pkcs1 := (Array.make 137#usize
  ([48#u8, 129#u8, 134#u8, 2#u8, 129#u8, 128#u8] ++ nBytes.val ++ [2#u8, 1#u8, 3#u8])
  (by decide)).to_slice
private def spki := (Array.make 159#usize
  ([48#u8, 129#u8, 156#u8, 48#u8, 13#u8, 6#u8, 9#u8, 42#u8, 134#u8, 72#u8,
    134#u8, 247#u8, 13#u8, 1#u8, 1#u8, 1#u8, 5#u8, 0#u8, 3#u8, 129#u8, 138#u8, 0#u8] ++ pkcs1.val)
  (by decide)).to_slice

private theorem valid : KeyOk (beNat nBytes.val) (beNat eBytes.val) := by
  unfold KeyOk
  decide +kernel

private theorem accepted {decode : List U8 → Option (List U8 × List U8)} {der : Slice U8}
    {load : Slice U8 → Result (core.result.Result high.signature.rsa.PublicKey error.Error)}
    (hd : decode der.val = some (nBytes.val, eBytes.val))
    (hs : load der ⦃ r => rsaLoadDer decode der.val r ⦄) :
    ∃ pk, load der = ok (.Ok pk) := by
  obtain ⟨r, hr, hp⟩ := spec_eq_ok hs
  unfold rsaLoadDer at hp
  rw [hd] at hp
  cases r with
  | Ok pk => exact ⟨pk, hr⟩
  | Err _ => exact absurd ⟨by decide, valid⟩ hp

private theorem decodePkcs1 : rind.der.pkcs1Components pkcs1.val = some (nBytes.val, eBytes.val) := by
  decide +kernel

private theorem decodeSpki : rind.der.spkiComponents spki.val = some (nBytes.val, eBytes.val) := by
  have read : rind.der.readSpki spki.val = some ((rind.der.rsaEncryptionOid, some .null), pkcs1.val) := by
    rfl
  simp [rind.der.spkiComponents, read, decodePkcs1]

theorem rsaFromPkcs1 (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% rsa_signature_from_pkcs1_spec := by
  obtain ⟨pk, hp⟩ := accepted (load := high.signature.rsa.PublicKey.from_pkcs1)
    decodePkcs1
    (rsa_signature_from_pkcs1_load_spec h held pkcs1)
  exact ⟨h, held, pkcs1, pk, hp, trivial⟩

theorem rsaSpki (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% rsa_signature_from_spki_spec := by
  obtain ⟨pk, hp⟩ := accepted (load := high.signature.rsa.PublicKey.from_spki)
    decodeSpki
    (rsa_signature_from_spki_load_spec h held spki)
  exact ⟨h, held, spki, pk, hp, trivial⟩

theorem rsaComponentsSafe (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% rsa_signature_from_components_panic_free :=
  ⟨h, held, nBytes, eBytes, trivial⟩

theorem rsaComponents (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% rsa_signature_from_components_spec := by
  obtain ⟨r, hr, hp⟩ := spec_eq_ok (from_components_spec h held nBytes eBytes)
  cases r with
  | Ok k =>
    -- mcu: obtain ⟨w, hw, ⟨b, hb⟩⟩ := spec_eq_ok (pkcs1_der_encodes h hp.1 hp.2.2.2.2.2.2.2)
    exact ⟨h, held, nBytes, eBytes, ⟨k⟩, by
      simp [high.signature.rsa.PublicKey.from_components, hr, high.signature.rsa.PublicKey.from_key
        /- mcu: , hw, hb -/], trivial⟩
  | Err _ => exact absurd ⟨by decide, by decide, valid⟩ hp

theorem rsaLoad (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% rsa_signature_from_pkcs1_load_spec := ⟨h, held, pkcs1, trivial⟩

-- BEGIN signing keys
private abbrev p : Nat := rind.spec.rsa.prime1024P
private abbrev q : Nat := rind.spec.rsa.prime1024Q
private abbrev modulus := p * q

private def limbs (capacity used : Usize) (value : Nat) : low.posint.PosInt capacity :=
  ⟨Array.make capacity (List.ofFn fun i : Fin capacity.val =>
    U64.ofNatCore ((value / 2 ^ (64 * i.val)) % 2 ^ 64) (Nat.mod_lt _ (by decide))) (by simp), used⟩

private def words (n value : Nat) : List U64 :=
  List.ofFn fun i : Fin n => U64.ofNatCore ((value / 2 ^ (64 * i.val)) % 2 ^ 64) (Nat.mod_lt _ (by decide))

/-- The block holds the modulus's 32 words, then `R² mod n`'s. -/
private def publicKey : mid.rsa_pub.RsaPublicKey :=
  ⟨Array.make 256#usize (words 32 modulus ++ words 32 (2 ^ 4096 % modulus) ++ List.replicate 192 0#u64)
    (by simp only [words, List.length_append, List.length_ofFn, List.length_replicate]; rfl), 2048#usize, 5#u64, 18446744073709551615#u64⟩

private theorem loaded : KeyLoaded publicKey modulus 5 := by
  unfold KeyLoaded PubKeyInv
  decide +kernel

private def signatureKey : high.signature.rsa.PublicKey :=
  ⟨publicKey⟩

private abbrev emptyBytes := (Array.repeat 0#usize 0#u8).to_slice

private theorem emptyBound : emptyBytes.length ≤ maxInput := by
  unfold maxInput
  scalar_tac

-- BEGIN padding
private abbrev oaepBuffer := (Array.repeat 256#usize 0#u8).to_slice

private theorem sha256Output :
    high.hash.Sha256.Insts.RindHighHashHashSha256ContextSha256State.zeroed_output
      ⦃ d => outLen d.algorithm = 32 ⦄ := by
  simp [high.hash.Sha256.Insts.RindHighHashHashSha256ContextSha256State.ALGORITHM,
    high.digest.SHA256, high.digest.Digest.zeroed, outLen]

theorem oaepEncode (h : Sha256Checks) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% encode_oaep_spec := by
  refine ⟨_, _, _, _, _, _, _, _, _, _, sha256_hashSpec (sha256Blocks h), sha256_ctx_new_spec,
    sha256Output, by decide, maxInput_ge, _, mid.rng.SystemRandom.Insts.RindMidRngRandomSource, (),
    oaepBuffer, by decide +kernel, emptyBytes, emptyBytes, emptyBound, ?_, trivial⟩
  intro src hsrc _
  exact oaep_seed_draw hf src (by rw [hsrc]; decide +kernel)

theorem oaepDecode (h : Sha256Checks) : hypotheses_of% decode_oaep_spec :=
  ⟨_, _, _, _, _, _, _, _, _, _, sha256_hashSpec (sha256Blocks h), sha256_ctx_new_spec,
    sha256Output, by decide, maxInput_ge, h.2.1, oaepBuffer, emptyBytes, oaepBuffer,
    by decide +kernel, emptyBound, by decide +kernel, trivial⟩

theorem pssEncode (h : Sha256Checks) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% encode_pss_sig_spec := by
  have hs := sha256_hashSpec (sha256Blocks h)
  obtain ⟨d, _, hd⟩ := WP.spec_exists (hs.hash_spec emptyBytes emptyBound)
  obtain ⟨sh, _, hsh⟩ := WP.spec_exists (digest_as_ref_spec d)
  exact ⟨_, _, _, _, _, _, _, _, _, _, hs, sha256_ctx_new_spec, by decide, maxInput_ge,
    _, _, _, system_draws_at hf, (), oaepBuffer, 2047#usize, by decide +kernel, by decide +kernel,
    sh, bv emptyBytes.val, hsh.trans hd, 32#usize, by decide, by decide +kernel, rfl, trivial⟩
-- END padding

-- BEGIN x86_64
theorem mont (hl : LinuxBuild) (h : ∃ o, low.x86_64.cpu.HaveBmi2Adx.check = ok o) :
    hypotheses_of% mont_products := by
  obtain ⟨o, ho⟩ := h
  exact ⟨32, o, ho, fun _ => hl, trivial⟩

theorem rsa2048Mont (h : ∃ o, low.x86_64.cpu.HaveBmi2Adx.check = ok o) :
    hypotheses_of% rsa2048_mont_products := by
  obtain ⟨o, ho⟩ := h
  exact ⟨o, ho, modulus, by decide +kernel, trivial⟩

def SignatureChecks : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧
  (∃ e, low.entry.Entry.new_public = ok e) ∧
  (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = ok (some t)) ∧
  (∃ t, low.x86_64.cpu.HaveAvx2.check = ok t) ∧
  low.entry.Entry.assert_held = ok () ∧
  ∃ t, low.x86_64.sha256_mux.path = ok (.Shaext t)

theorem rsaPkcs1 (hc : SignatureChecks) (hi : IfmaCheckReturns) :
    hypotheses_of% rsa_pkcs1_sha256_verify_spec := by
  obtain ⟨secret, pub, ⟨adx, hadx⟩, avx2, held, ⟨sha, hsha⟩⟩ := hc
  have runs : Runs := ⟨secret, pub, ⟨some adx, hadx⟩, avx2⟩
  have blocks : Sha256Blocks := ⟨secret, held, .Shaext sha, hsha⟩
  exact ⟨runs, blocks, signatureKey, modulus, 5, loaded,
    karatsuba_products _ hadx rfl (Or.inr (by decide +kernel)), hi, emptyBytes, emptyBytes, emptyBound, trivial⟩

theorem rsaVerifySafe (hc : SignatureChecks) (hi : IfmaCheckReturns) (hl : LinuxBuild) :
    hypotheses_of% rsa_sha256_verify_panic_free := by
  obtain ⟨secret, pub, ⟨adx, hadx⟩, avx2, held, ⟨sha, hsha⟩⟩ := hc
  exact ⟨⟨secret, pub, ⟨some adx, hadx⟩, avx2⟩, ⟨secret, held, .Shaext sha, hsha⟩,
    some adx, hadx, fun _ => hl, hi, signatureKey, modulus, 5, loaded, emptyBytes, emptyBytes, emptyBound, trivial⟩

theorem rsaSha1VerifySafe (h : Runs) (hs : Sha1Checks) (hi : IfmaCheckReturns) (hl : LinuxBuild) :
    hypotheses_of% rsa_sha1_verify_panic_free := by
  obtain ⟨o, ho⟩ := h.2.2.1
  exact ⟨h, sha1Blocks hs, o, ho, fun _ => hl, hi, signatureKey, modulus, 5, loaded,
    emptyBytes, emptyBytes, emptyBound, trivial⟩

theorem rsaSha512VerifySafe (h : Runs) (hs : RunsSha512) (hi : IfmaCheckReturns) (hl : LinuxBuild) :
    hypotheses_of% rsa_sha512_verify_panic_free := by
  obtain ⟨o, ho⟩ := h.2.2.1
  exact ⟨h, hs, o, ho, fun _ => hl, hi, signatureKey, modulus, 5, loaded,
    emptyBytes, emptyBytes, emptyBound, trivial⟩

theorem rsaLoadVerifySafe (hc : SignatureChecks) (hi : IfmaCheckReturns) (hl : LinuxBuild) :
    hypotheses_of% rsa_spki_verify_panic_free := by
  obtain ⟨secret, pub, ⟨adx, hadx⟩, avx2, held, ⟨sha, hsha⟩⟩ := hc
  exact ⟨⟨secret, pub, ⟨some adx, hadx⟩, avx2⟩, held, ⟨secret, held, .Shaext sha, hsha⟩,
    some adx, hadx, fun _ => hl, hi, spki, trivial⟩

theorem rsaPss (hc : SignatureChecks) (hi : IfmaCheckReturns) :
    hypotheses_of% rsa_pss_sha256_verify_spec := rsaPkcs1 hc hi

theorem verify2048 (h : Runs) (hc : Sha256Checks) (hi : IfmaCheckReturns) :
    hypotheses_of% rsa2048_pkcs1_sha256_verify_spec :=
  ⟨h, sha256Blocks hc, hi, signatureKey, modulus, 5, loaded, by decide +kernel, emptyBytes, emptyBytes,
    emptyBound, trivial⟩

theorem verifyPss2048 (h : Runs) (hc : Sha256Checks) (hi : IfmaCheckReturns) :
    hypotheses_of% rsa2048_pss_sha256_verify_spec := verify2048 h hc hi

-- END x86_64
-- BEGIN rsa_vg

-- Five is invertible modulo both p-1 and q-1, so the fixture is a valid key:
-- it meets the CRT relations rind checks, and its factors are prime.
private abbrev d := (3 * (p - 1) * (q - 1) + 1) / 5
private abbrev dp := d % (p - 1)
private abbrev dq := d % (q - 1)
/-- For p = a·2ⁱ + 1 and q = b·2ⁱ + 1, q⁻¹ mod p is a / (a - b). -/
private abbrev iqmp := 32429 * ((151 * p + 1) / (32429 - 32213)) % p

private def fixture (pub : mid.rsa_pub.RsaPublicKey) (len wide bits : Usize) (p q d iqmp : Nat)
    (p0 q0 : U64) : mid.rsa_priv.RsaPrivateKey :=
  { «public» := pub
    p := limbs 64#usize len p
    q := limbs 64#usize len q
    d := limbs 128#usize wide d
    dp := limbs 64#usize len (d % (p - 1))
    dq := limbs 64#usize len (d % (q - 1))
    iqmp := limbs 64#usize len iqmp
    iqmp_mont := limbs 64#usize len (iqmp * 2 ^ bits.val % p)
    p_montifier := limbs 64#usize len (2 ^ (2 * bits.val) % p)
    q_montifier := limbs 64#usize len (2 ^ (2 * bits.val) % q)
    p0 := p0
    q0 := q0
    p_bits := bits
    q_bits := bits
-- BEGIN x86_64
    ifma := ⟨0#usize, Array.repeat 192#usize 0#u64,
      Array.repeat 32#usize 0#u64, Array.repeat 32#usize 0#u64⟩
-- END x86_64
  }

private def privateKey := fixture publicKey 16#usize 32#usize 1024#usize p q d iqmp
  18446744073709551615#u64 18446744073709551615#u64

-- aarch64: theorem signingComponents (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
-- aarch64:     hypotheses_of% signing_key_from_components_spec :=
-- aarch64:   ⟨h, held, ⟨nBytes, eBytes, eBytes, nBytes, nBytes, eBytes, eBytes, eBytes⟩, trivial⟩
-- aarch64: theorem signingPublic (h : Runs) : hypotheses_of% signing_public_key_spec :=
-- aarch64:   ⟨h, privateKey, trivial⟩
-- aarch64: theorem signingWidth (h : Runs) : hypotheses_of% signing_modulus_len_bytes_spec :=
-- aarch64:   ⟨h, privateKey, loaded.1, trivial⟩

private theorem privateKeyInv : PrivKeyInv privateKey := by
  unfold PrivKeyInv
-- BEGIN x86_64
  unfold ExponentFits
-- END x86_64
-- aarch64:   refine ⟨loaded.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
-- BEGIN x86_64
  refine ⟨loaded.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inl ⟨rfl, fun h => by contradiction⟩⟩ <;>
-- END x86_64
    decide +kernel

-- aarch64: theorem rsaPrivate : hypotheses_of% private_op_spec :=
-- aarch64:   ⟨privateKey, privateKeyInv, Or.inl rfl, limbs 128#usize 0#usize 0, by decide, trivial⟩

-- aarch64: theorem rsaSign (h : Runs) (hc : Sha256Checks) : hypotheses_of% sign_pkcs1_sha2_spec :=
-- aarch64:   ⟨h, .sha256, RsaHash.pkcs1Spec256 (sha256Blocks hc), privateKey, privateKeyInv, Or.inl rfl,
-- aarch64:     oaepBuffer, emptyBytes, emptyBound, by decide +kernel, trivial⟩

-- aarch64: theorem rsaSignPss (h : Runs) (hc : Sha256Checks) (hf : getrandom.Returns 32#usize) :
-- aarch64:     hypotheses_of% sign_pss_sha2_spec :=
-- aarch64:   ⟨h, .sha256, RsaHash.pssSpec256 (sha256Blocks hc), 32#usize, hf, privateKey, privateKeyInv,
-- aarch64:     Or.inl rfl, .Hash, oaepBuffer, emptyBytes, emptyBound, by decide +kernel, rfl, trivial⟩

private abbrev pair : high.signature.rsa.KeyPair := ⟨privateKey, signatureKey⟩

private theorem pairOf : RsaKeyPairOf pair modulus 5 d p q dp dq iqmp := by
  refine ⟨privateKeyInv, rfl, loaded, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | unfold rind.spec.rsa.CrtRelations; decide +kernel

-- aarch64: private def oaepKey : high.oaep.EncryptingKey :=
-- aarch64:   ⟨publicKey, high.oaep.OAEP_SHA256, ⟨Array.repeat 1088#usize 0#u8, 0#usize⟩⟩

-- aarch64: theorem oaepEncrypt (h : Runs) (hc : Sha256Checks) (hf : getrandom.Returns 32#usize) :
-- aarch64:     hypotheses_of% rsa_oaep_encrypt_spec :=
-- aarch64:   ⟨_, _, _, _, _, _, _, _, _, h, 32#usize, sha256_hashSpec (sha256Blocks hc), sha256_ctx_new_spec,
-- aarch64:     sha256Output, by decide, maxInput_ge, hf, oaepKey, rfl, modulus, 5, loaded,
-- aarch64:     emptyBytes, emptyBytes, emptyBound, trivial⟩

-- aarch64: theorem oaepDecrypt (h : Runs) (hc : Sha256Checks) : hypotheses_of% rsa_oaep_decrypt_spec :=
-- aarch64:   ⟨_, _, _, _, _, _, _, _, _, h, 32, sha256_hashSpec (sha256Blocks hc), sha256_ctx_new_spec,
-- aarch64:     sha256Output, by decide, maxInput_ge, hc.2.1, ⟨privateKey, oaepKey⟩, rfl,
-- aarch64:     _, _, _, _, _, _, _, _, pairOf, Or.inl rfl, oaepBuffer, emptyBytes, emptyBound, trivial⟩

-- aarch64: theorem oaepDecryptValid (h : Runs) (hc : Sha256Checks) : hypotheses_of% rsa_oaep_decrypt_valid_spec :=
-- aarch64:   ⟨_, _, _, _, _, _, _, _, _, h, 32, sha256_hashSpec (sha256Blocks hc), sha256_ctx_new_spec,
-- aarch64:     sha256Output, by decide, maxInput_ge, hc.2.1, ⟨privateKey, oaepKey⟩, rfl,
-- aarch64:     _, _, _, _, _, _, _, _, pairOf, rind.spec.rsa.prime1024P_prime, rind.spec.rsa.prime1024Q_prime,
-- aarch64:     Or.inl rfl, oaepBuffer, emptyBytes, emptyBound, trivial⟩

-- aarch64: theorem rsaSignApi (h : Runs) (hc : Sha256Checks) : hypotheses_of% rsa_pkcs1_sha256_sign_spec :=
-- aarch64:   ⟨h, sha256Blocks hc, pair, _, _, _, _, _, _, _, _, pairOf, rind.spec.rsa.prime1024P_prime, rind.spec.rsa.prime1024Q_prime,
-- aarch64:     Or.inl rfl, emptyBytes, emptyBound, trivial⟩

-- aarch64: theorem rsaSignSafe (h : Runs) (hc : Sha256Checks) : hypotheses_of% rsa_pkcs1_sha256_sign_panic_free :=
-- aarch64:   ⟨h, sha256Blocks hc, pair, _, _, _, _, _, _, _, _, pairOf, Or.inl rfl, emptyBytes, emptyBound, trivial⟩

-- aarch64: theorem rsaSignApiPss (h : Runs) (hc : Sha256Checks) (hf : getrandom.Returns 32#usize) :
-- aarch64:     hypotheses_of% rsa_pss_sha256_sign_spec := by
-- aarch64:   obtain ⟨_, hb, rest⟩ := rsaSignApi h hc
-- aarch64:   exact ⟨h, hb, hf, rest⟩

-- aarch64: theorem sign2048 (h : Runs) (hc : Sha256Checks) : hypotheses_of% rsa2048_pkcs1_sha256_sign_spec :=
-- aarch64:   ⟨h, sha256Blocks hc, pair, _, _, _, _, _, _, _, _, pairOf, rind.spec.rsa.prime1024P_prime, rind.spec.rsa.prime1024Q_prime,
-- aarch64:     by decide +kernel, by decide +kernel, by decide +kernel, emptyBytes, emptyBound, trivial⟩

-- aarch64: theorem signPss2048 (h : Runs) (hc : Sha256Checks) (hf : getrandom.Returns 32#usize) :
-- aarch64:     hypotheses_of% rsa2048_pss_sha256_sign_spec := by
-- aarch64:   obtain ⟨_, hb, rest⟩ := sign2048 h hc
-- aarch64:   exact ⟨h, hb, hf, rest⟩

-- aarch64: theorem rsaSignLong (h : Runs) (hs : RunsSha512) : hypotheses_of% rsa_pkcs1_sha384_sign_spec :=
-- aarch64:   ⟨h, hs, pair, _, _, _, _, _, _, _, _, pairOf, rind.spec.rsa.prime1024P_prime, rind.spec.rsa.prime1024Q_prime,
-- aarch64:     Or.inl rfl, emptyBytes, emptyBound, trivial⟩

-- aarch64: theorem rsaSignSafePss (h : Runs) (hc : Sha256Checks) (hf : getrandom.Returns 32#usize) :
-- aarch64:     hypotheses_of% rsa_pss_sha256_sign_panic_free := by
-- aarch64:   obtain ⟨_, hb, rest⟩ := rsaSignSafe h hc
-- aarch64:   exact ⟨h, hb, hf, rest⟩

-- aarch64: theorem rsaSignLongSafe (h : Runs) (hs : RunsSha512) :
-- aarch64:     hypotheses_of% rsa_pkcs1_sha384_sign_panic_free :=
-- aarch64:   ⟨h, hs, pair, _, _, _, _, _, _, _, _, pairOf, Or.inl rfl, emptyBytes, emptyBound, trivial⟩

-- aarch64: theorem rsaLoadComponents (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
-- aarch64:     hypotheses_of% rsa_key_pair_from_components_spec :=
-- aarch64:   ⟨h, held, nBytes, eBytes, eBytes, nBytes, nBytes, eBytes, eBytes, eBytes, trivial⟩

-- BEGIN x86_64
theorem sign2048 (hc : SignatureChecks) (hi : IfmaCheckReturns) :
    hypotheses_of% rsa2048_pkcs1_sha256_sign_spec := by
  obtain ⟨secret, pub, ⟨adx, hadx⟩, avx2, held, ⟨sha, hsha⟩⟩ := hc
  exact ⟨⟨secret, pub, ⟨some adx, hadx⟩, avx2⟩, ⟨secret, held, .Shaext sha, hsha⟩,
    adx, hadx, hi, pair, _, _, _, _, _, _, _, _, pairOf, rind.spec.rsa.prime1024P_prime, rind.spec.rsa.prime1024Q_prime,
    by decide +kernel, by decide +kernel, by decide +kernel, emptyBytes, emptyBound, trivial⟩

theorem rsaSign (hc : SignatureChecks) (hi : IfmaCheckReturns) :
    hypotheses_of% rsa_pkcs1_sha256_sign_spec := by
  obtain ⟨h, hb, t, ht, hi, kp, N, E, D, P, Q, DP, DQ, IQ, hk, hPp, hQp, hn, hp, hq, m, hm, _⟩ := sign2048 hc hi
  obtain ⟨h32, h16⟩ := rsa2048_widths N P Q hk.crt.1 hn hp hq
  exact ⟨h, hb, some t, ht, hi, kp, N, E, D, P, Q, DP, DQ, IQ, hk, hPp, hQp,
    karatsuba_products _ ht rfl (Or.inr h32),
    fun _ => karatsuba_crt t ht (Or.inl h16), m, hm, trivial⟩

theorem oaepEncrypt (hc : SignatureChecks) (hi : IfmaCheckReturns) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% rsa_oaep_encrypt_spec := by
  obtain ⟨h, hb, pk, N, E, hk, hp, hi, m, _, hm, _⟩ := rsaPkcs1 hc hi
  exact ⟨_, _, _, _, _, _, _, _, _, h, 32#usize, sha256_hashSpec hb, sha256_ctx_new_spec,
    sha256Output, by decide, maxInput_ge, hf, ⟨pk.key, high.oaep.OAEP_SHA256, ⟨Array.repeat 1088#usize 0#u8, 0#usize⟩⟩, rfl,
    N, E, hk, hp, hi, m, m, hm, trivial⟩

theorem oaepDecryptValid (hc : SignatureChecks) (hi : IfmaCheckReturns) :
    hypotheses_of% rsa_oaep_decrypt_valid_spec := by
  obtain ⟨h, hb, t, ht, hi, kp, N, E, D, P, Q, DP, DQ, IQ, hk, hPp, hQp, hn, hcrt, m, hm, _⟩ := rsaSign hc hi
  exact ⟨_, _, _, _, _, _, _, _, _, h, 32, sha256_hashSpec hb, sha256_ctx_new_spec,
    sha256Output, by decide, maxInput_ge, hc.2.2.2.2.1, t, ht, hi,
    ⟨kp.key, ⟨kp.public.key, high.oaep.OAEP_SHA256, ⟨Array.repeat 1088#usize 0#u8, 0#usize⟩⟩⟩, rfl,
    N, E, D, P, Q, DP, DQ, IQ, hk, hPp, hQp, hn, hcrt, oaepBuffer, m, hm, trivial⟩

theorem oaepDecrypt (hc : SignatureChecks) (hi : IfmaCheckReturns) :
    hypotheses_of% rsa_oaep_decrypt_spec := by
  obtain ⟨S, C, St, inst, H, B, max, Abs, CAbs, h, L, hs, hnew, hz, hL, hmax, held, t, ht, hi, dk, ha,
    N, E, D, P, Q, DP, DQ, QI, hk, _, _, rest⟩ := oaepDecryptValid hc hi
  exact ⟨S, C, St, inst, H, B, max, Abs, CAbs, h, L, hs, hnew, hz, hL, hmax, held, t, ht, hi, dk, ha,
    N, E, D, P, Q, DP, DQ, QI, hk, rest⟩

theorem signPss2048 (hc : SignatureChecks) (hi : IfmaCheckReturns) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% rsa2048_pss_sha256_sign_spec := by
  obtain ⟨h, hb, t, ht, hi, kp, N, E, D, P, Q, DP, DQ, IQ, hk, hPp, hQp, hn, hp, hq, m, hm, _⟩ := sign2048 hc hi
  exact ⟨h, hb, hf, t, ht, hi, kp, N, E, D, P, Q, DP, DQ, IQ, hk, hPp, hQp, hn, hp, hq, m, hm, trivial⟩

theorem rsaSignPss (hc : SignatureChecks) (hi : IfmaCheckReturns)
    (hf : getrandom.Returns 32#usize) : hypotheses_of% rsa_pss_sha256_sign_spec := by
  obtain ⟨h, hb, t, ht, hi, kp, N, E, D, P, Q, DP, DQ, IQ, hk, hPp, hQp, hn, hc, m, hm, _⟩ := rsaSign hc hi
  exact ⟨h, hb, hf, t, ht, hi, kp, N, E, D, P, Q, DP, DQ, IQ, hk, hPp, hQp, hn, hc, m, hm, trivial⟩

theorem signGeneric (hc : SignatureChecks) (hi : IfmaCheckReturns) :
    hypotheses_of% rsa_pkcs1_sign_spec := by
  obtain ⟨h, hb, t, ht, hi, kp, N, E, D, P, Q, DP, DQ, IQ, hk, _, _, rest⟩ := rsaSign hc hi
  exact ⟨h, .sha256, RsaHash.pkcs1Spec256 hb, t, ht, hi, kp, N, E, D, P, Q, DP, DQ, IQ, hk, rest⟩

theorem signGenericPss (hc : SignatureChecks) (hi : IfmaCheckReturns) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% rsa_pss_sign_spec := by
  obtain ⟨h, hb, t, ht, hi, kp, N, E, D, P, Q, DP, DQ, IQ, hk, _, _, rest⟩ := rsaSign hc hi
  exact ⟨h, .sha256, RsaHash.pssSpec256 hb, hf, t, ht, hi, kp, N, E, D, P, Q, DP, DQ, IQ, hk, rest⟩

theorem rsaLoadPrivate (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (hi : IfmaCheckReturns)
    (hl : LinuxBuild) : hypotheses_of% rsa_key_pair_from_pkcs1_spec :=
  ⟨h, held, hi, fun _ _ _ => hl, emptyBytes, trivial⟩

theorem rsaLoadComponents (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (hi : IfmaCheckReturns)
    (hd : ∃ t, low.x86_64.cpu.HaveBmi2Adx.check = ok (some t)) :
    hypotheses_of% rsa_key_pair_from_components_spec := by
  obtain ⟨t, ht⟩ := hd
  exact ⟨h, held, hi, nBytes, eBytes, eBytes, nBytes, nBytes, eBytes, eBytes, eBytes,
    karatsuba_products _ ht rfl (Or.inl (by decide +kernel)), trivial⟩

theorem rsaLoad2048 (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (hi : IfmaCheckReturns)
    (hd : ∃ t, low.x86_64.cpu.HaveBmi2Adx.check = ok (some t)) :
    hypotheses_of% rsa2048_key_pair_from_pkcs1_spec := by
  obtain ⟨t, ht⟩ := hd
  refine ⟨h, held, t, ht, hi, emptyBytes, ?_, trivial⟩
  intro k hk
  cases hk

theorem rsaLoad2048Pkcs8 (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (hi : IfmaCheckReturns)
    (hd : ∃ t, low.x86_64.cpu.HaveBmi2Adx.check = ok (some t)) :
    hypotheses_of% rsa2048_key_pair_from_pkcs8_spec := by
  obtain ⟨t, ht⟩ := hd
  refine ⟨h, held, t, ht, hi, emptyBytes, ?_, trivial⟩
  intro k hk
  cases hk

theorem rsaPrivateRsaz (ha : ∃ t, low.x86_64.cpu.HaveAvx2.check = ok (some t))
    (hd : low.x86_64.cpu.HaveBmi2Adx.check = ok none) (hm : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hi : IfmaCheckReturns) : hypotheses_of% private_op_rsaz_spec := by
  obtain ⟨t, ht⟩ := ha
  exact ⟨t, ht, hd, hm, hi, privateKey, privateKeyInv, rfl, limbs 128#usize 0#usize 0,
    by decide, by decide +kernel, trivial⟩

theorem rsa2048Private (ha : ∃ o, low.x86_64.cpu.HaveAvx2.check = ok o)
    (hd : ∃ t, low.x86_64.cpu.HaveBmi2Adx.check = ok (some t)) (hi : IfmaCheckReturns) :
    hypotheses_of% private_op_rsa2048_spec := by
  obtain ⟨t, ht⟩ := hd
  exact ⟨ha, t, ht, hi, privateKey, privateKeyInv, rfl, by decide +kernel, limbs 128#usize 0#usize 0,
    by decide, by decide +kernel, trivial⟩

-- END x86_64
set_option exponentiation.threshold 4096 in
set_option maxRecDepth 4096 in
-- BEGIN x86_64
theorem rsaPrivateNew (hd : ∃ t, low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (h : Runs) (held : low.entry.Entry.assert_held = ok ())
    (hn : low.x86_64.cpu.HaveAvx512ForRsa.check = ok none) : hypotheses_of% rsa_private_key_new_spec := by
  obtain ⟨t, ht⟩ := hd
  refine ⟨h, held, ⟨none, hn⟩, privateKey.p, privateKey.q, privateKey.dp, privateKey.dq,
-- END x86_64
-- aarch64: theorem rsaPrivateNew (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
-- aarch64:     hypotheses_of% rsa_private_key_new_spec := by
-- aarch64:   refine ⟨h, held, privateKey.p, privateKey.q, privateKey.dp, privateKey.dq,
    privateKey.iqmp, privateKey.d, limbs 128#usize 32#usize modulus, 5#u64, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_,
-- BEGIN x86_64
    karatsuba_products _ ht rfl (Or.inl (by decide +kernel)), trivial⟩
-- END x86_64
-- aarch64:     trivial⟩
  · unfold PrivKey.Clean; decide +kernel
  · unfold PrivKey.Clean; decide +kernel
  · unfold PrivKey.Clean; decide +kernel
  · unfold PrivKey.Clean; decide +kernel
  · unfold PrivKey.Clean; decide +kernel

theorem oaepLoadPublic (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% rsa_oaep_encrypting_from_pkcs1_spec :=
  ⟨h, held, high.oaep.OAEP_SHA256, pkcs1, trivial⟩

-- aarch64: theorem oaepLoadPrivate (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
-- aarch64:     hypotheses_of% rsa_oaep_decrypting_from_pkcs1_spec :=
-- aarch64:   ⟨h, held, high.oaep.OAEP_SHA512, emptyBytes, trivial⟩

theorem oaepLoadComponents (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% rsa_oaep_encrypting_from_components_spec :=
  ⟨h, held, high.oaep.OAEP_SHA384, nBytes, eBytes, trivial⟩

-- END rsa_vg
-- BEGIN x86_64
-- Full-width factors differing by two have the same low-word inverses
-- at every width. Keep IFMA unconfigured to exercise both window loops.
private def windowKey (k wide bits total : Usize) (hw : 2 * wide.val ≤ 256) :
    mid.rsa_priv.RsaPrivateKey :=
  let a := 2 ^ bits.val - 1
  let b := 2 ^ bits.val - 3
  let n := a * b
  let pub : mid.rsa_pub.RsaPublicKey :=
    ⟨Array.make 256#usize (words wide.val n ++ words wide.val (2 ^ (2 * total.val) % n) ++
      List.replicate (256 - 2 * wide.val) 0#u64) (by
        simp only [words, List.length_append, List.length_ofFn, List.length_replicate]
        change _ = 256
        omega), total, 5#u64, 6148914691236517205#u64⟩
  fixture pub k wide bits a b ((3 * (a - 1) * (b - 1) + 1) / 5) ((a - 1) / 2)
    1#u64 12297829382473034411#u64

private def key3072 := windowKey 24#usize 48#usize 1536#usize 3072#usize (by decide)
private def key2176 := windowKey 17#usize 34#usize 1088#usize 2176#usize (by decide)

private theorem inv3072 : PrivKeyInv key3072 := by
  unfold PrivKeyInv ExponentFits PubKeyInv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inl ⟨rfl, fun h => by contradiction⟩⟩ <;> decide +kernel

private theorem inv2176 : PrivKeyInv key2176 := by
  unfold PrivKeyInv ExponentFits PubKeyInv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inl ⟨rfl, fun h => by contradiction⟩⟩ <;> decide +kernel

theorem rsa3072Private (ha : ∃ o, low.x86_64.cpu.HaveAvx2.check = ok o)
    (hd : ∃ t, low.x86_64.cpu.HaveBmi2Adx.check = ok (some t)) (hl : LinuxBuild)
    (hb : ∃ o, low.x86_64.cpu.HaveBmi1Bmi2Adx.check = ok o) (hi : IfmaCheckReturns) :
    hypotheses_of% private_op_rsa3072_spec := by
  obtain ⟨t, ht⟩ := hd
  exact ⟨ha, t, ht, hl, hb, hi, key3072, inv3072, rfl, by decide +kernel, rfl,
    limbs 128#usize 1#usize 2, by decide, by decide +kernel, trivial⟩

theorem rsaFallback (ha : ∃ o, low.x86_64.cpu.HaveAvx2.check = ok o)
    (hd : low.x86_64.cpu.HaveBmi2Adx.check = ok none)
    (hb : ∃ o, low.x86_64.cpu.HaveBmi1Bmi2Adx.check = ok o) (hi : IfmaCheckReturns) :
    hypotheses_of% private_op_fallback_spec :=
  ⟨ha, hd, hb, hi, key3072, inv3072, rfl, by decide +kernel, rfl,
    limbs 128#usize 1#usize 2, by decide, by decide +kernel, trivial⟩

theorem rsaPadded (ha : ∃ o, low.x86_64.cpu.HaveAvx2.check = ok o)
    (hd : low.x86_64.cpu.HaveBmi2Adx.check = ok none) (hi : IfmaCheckReturns) :
    hypotheses_of% private_op_padded_spec :=
  ⟨ha, hd, hi, key2176, inv2176, rfl, by decide +kernel, rfl,
    limbs 128#usize 1#usize 2, by decide, by decide +kernel, trivial⟩

private abbrev pWide : Nat := rind.spec.rsa.prime2048P
private abbrev qWide : Nat := rind.spec.rsa.prime2048Q
private abbrev nWide := pWide * qWide
private abbrev dWide := (4 * (pWide - 1) * (qWide - 1) + 1) / 5
private abbrev iqmpWide := 116009 * ((1135 * pWide + 1) / (116009 - 112061)) % pWide

private def widePublic : mid.rsa_pub.RsaPublicKey :=
  ⟨Array.make 256#usize (words 64 nWide ++ words 64 (2 ^ 8192 % nWide) ++ List.replicate 128 0#u64)
    (by simp only [words, List.length_append, List.length_ofFn, List.length_replicate]; rfl),
    4096#usize, 5#u64, 18446744073709551615#u64⟩

private def wideKey := fixture widePublic 32#usize 64#usize 2048#usize pWide qWide dWide iqmpWide
  18446744073709551615#u64 18446744073709551615#u64

private theorem wideLoaded : KeyLoaded widePublic nWide 5 := by
  unfold KeyLoaded PubKeyInv
  decide +kernel

private theorem wideInv (hn : low.x86_64.cpu.HaveAvx512ForRsa.check = ok none) : PrivKeyInv wideKey := by
  unfold PrivKeyInv ExponentFits
  refine ⟨wideLoaded.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inl ⟨rfl, fun _ _ => hn⟩⟩ <;> decide +kernel

private theorem widePair (hn : low.x86_64.cpu.HaveAvx512ForRsa.check = ok none) :
    RsaKeyPairOf ⟨wideKey, ⟨widePublic⟩⟩ nWide 5 dWide pWide qWide (dWide % (pWide - 1))
      (dWide % (qWide - 1)) iqmpWide := by
  refine ⟨wideInv hn, rfl, wideLoaded, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | unfold rind.spec.rsa.CrtRelations; decide +kernel

theorem rsa4096Private (ha : ∃ o, low.x86_64.cpu.HaveAvx2.check = ok o)
    (hd : ∃ t, low.x86_64.cpu.HaveBmi2Adx.check = ok (some t)) (hl : LinuxBuild)
    (hn : low.x86_64.cpu.HaveAvx512ForRsa.check = ok none) :
    hypotheses_of% private_op_rsa4096_spec := by
  obtain ⟨t, ht⟩ := hd
  exact ⟨ha, t, ht, hl, ⟨none, hn⟩, wideKey, wideInv hn, rfl, by decide +kernel, limbs 128#usize 0#usize 0,
    by decide, by decide +kernel, trivial⟩

theorem sign4096 (hc : SignatureChecks) (hl : LinuxBuild)
    (hn : low.x86_64.cpu.HaveAvx512ForRsa.check = ok none) :
    hypotheses_of% rsa4096_pkcs1_sha256_sign_spec := by
  obtain ⟨secret, pub, ⟨adx, hadx⟩, avx2, held, ⟨sha, hsha⟩⟩ := hc
  exact ⟨⟨secret, pub, ⟨some adx, hadx⟩, avx2⟩, ⟨secret, held, .Shaext sha, hsha⟩, adx, hadx, hl, ⟨none, hn⟩,
    _, _, _, _, _, _, _, _, _, widePair hn, rind.spec.rsa.prime2048P_prime, rind.spec.rsa.prime2048Q_prime,
    by decide +kernel, by decide +kernel, by decide +kernel, emptyBytes, emptyBound, trivial⟩

theorem signLong4096 (hc : SignatureChecks) (hl : LinuxBuild)
    (hn : low.x86_64.cpu.HaveAvx512ForRsa.check = ok none) (hb : RunsSha512) :
    hypotheses_of% rsa4096_pkcs1_sha512_sign_spec := by
  obtain ⟨h, _, rest⟩ := sign4096 hc hl hn
  exact ⟨h, hb, rest⟩

theorem signPss4096Sha256 (hc : SignatureChecks) (hl : LinuxBuild)
    (hn : low.x86_64.cpu.HaveAvx512ForRsa.check = ok none)
    (hf : getrandom.Returns 32#usize) : hypotheses_of% rsa4096_pss_sha256_sign_spec := by
  obtain ⟨h, hb, rest⟩ := sign4096 hc hl hn
  exact ⟨h, hb, hf, rest⟩

theorem signPss4096Sha384 (hc : SignatureChecks) (hl : LinuxBuild)
    (hn : low.x86_64.cpu.HaveAvx512ForRsa.check = ok none) (hb : RunsSha512)
    (hf : getrandom.Returns 48#usize) : hypotheses_of% rsa4096_pss_sha384_sign_spec := by
  obtain ⟨h, _, rest⟩ := signLong4096 hc hl hn hb
  exact ⟨h, hb, hf, rest⟩

theorem signPss4096Sha512 (hc : SignatureChecks) (hl : LinuxBuild)
    (hn : low.x86_64.cpu.HaveAvx512ForRsa.check = ok none) (hb : RunsSha512)
    (hf : getrandom.Returns 64#usize) : hypotheses_of% rsa4096_pss_sha512_sign_spec := by
  obtain ⟨h, _, rest⟩ := signLong4096 hc hl hn hb
  exact ⟨h, hb, hf, rest⟩

theorem rsaVerifyLong (hc : SignatureChecks) (hi : IfmaCheckReturns) (hb : RunsSha512) :
    hypotheses_of% rsa_pkcs1_sha384_verify_spec := by
  obtain ⟨h, _, pk, n, e, hk, hp, hi, m, sig, hm, _⟩ := rsaPkcs1 hc hi
  exact ⟨h, hb, pk, n, e, hk, hp, hi, m, sig, hm, trivial⟩

theorem signLong (hc : SignatureChecks) (hi : IfmaCheckReturns) (hb : RunsSha512) :
    hypotheses_of% rsa_pkcs1_sha512_sign_spec := by
  obtain ⟨h, _, rest⟩ := rsaSign hc hi
  exact ⟨h, hb, rest⟩

theorem signPssSha384 (hc : SignatureChecks) (hi : IfmaCheckReturns) (hb : RunsSha512)
    (hf : getrandom.Returns 48#usize) : hypotheses_of% rsa_pss_sha384_sign_spec := by
  obtain ⟨h, _, rest⟩ := signLong hc hi hb
  exact ⟨h, hb, hf, rest⟩

theorem signPssSha512 (hc : SignatureChecks) (hi : IfmaCheckReturns) (hb : RunsSha512)
    (hf : getrandom.Returns 64#usize) : hypotheses_of% rsa_pss_sha512_sign_spec := by
  obtain ⟨h, _, rest⟩ := signLong hc hi hb
  exact ⟨h, hb, hf, rest⟩

theorem signLong2048 (hc : SignatureChecks) (hi : IfmaCheckReturns) (hb : RunsSha512) :
    hypotheses_of% rsa2048_pkcs1_sha384_sign_spec := by
  obtain ⟨h, _, rest⟩ := sign2048 hc hi
  exact ⟨h, hb, rest⟩

theorem signPss2048Sha384 (hc : SignatureChecks) (hi : IfmaCheckReturns) (hb : RunsSha512)
    (hf : getrandom.Returns 48#usize) : hypotheses_of% rsa2048_pss_sha384_sign_spec := by
  obtain ⟨h, _, rest⟩ := signLong2048 hc hi hb
  exact ⟨h, hb, hf, rest⟩

theorem signPss2048Sha512 (hc : SignatureChecks) (hi : IfmaCheckReturns) (hb : RunsSha512)
    (hf : getrandom.Returns 64#usize) : hypotheses_of% rsa2048_pss_sha512_sign_spec := by
  obtain ⟨h, _, rest⟩ := signLong2048 hc hi hb
  exact ⟨h, hb, hf, rest⟩

theorem oaepLoadPrivate (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (hi : IfmaCheckReturns)
    (hl : LinuxBuild) : hypotheses_of% rsa_oaep_decrypting_from_pkcs1_spec :=
  ⟨h, held, hi, fun _ _ _ => hl, high.oaep.OAEP_SHA512, emptyBytes, trivial⟩

theorem rsaGenerate (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (hi : IfmaCheckReturns)
    (hl : LinuxBuild) : hypotheses_of% rsa_generate_spec :=
  ⟨h, held, hi, fun _ _ _ => hl, .rsa2048, ⟨Array.repeat _ 0#u8, Array.repeat _ 1#u8⟩, trivial⟩

theorem oaepGenerate (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (hi : IfmaCheckReturns)
    (hl : LinuxBuild) : hypotheses_of% rsa_oaep_generate_spec :=
  ⟨h, held, hi, fun _ _ _ => hl, high.oaep.OAEP_SHA256, .rsa2048, ⟨Array.repeat _ 0#u8, Array.repeat _ 1#u8⟩, trivial⟩
-- END x86_64

-- portable: theorem rsa2048Mont : hypotheses_of% rsa2048_mont_products :=
-- portable:   ⟨modulus, by decide +kernel, trivial⟩

-- portable: theorem rsaPkcs1 (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
-- portable:     hypotheses_of% rsa_pkcs1_sha256_verify_spec :=
-- portable:   ⟨h, ⟨h.1, held⟩, signatureKey, modulus, 5, loaded,
-- portable:     rsa2048_mont_products modulus (by decide +kernel), emptyBytes, emptyBytes, emptyBound, trivial⟩

-- portable: theorem rsaPss (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
-- portable:     hypotheses_of% rsa_pss_sha256_verify_spec := rsaPkcs1 h held

-- portable: theorem rsaVerify (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
-- portable:     hypotheses_of% pkcs1_sha256_verify :=
-- portable:   ⟨h, ⟨h.1, held⟩, signatureKey, modulus, 5, loaded, emptyBytes, emptyBytes, emptyBound, trivial⟩

-- portable: theorem rsaVerifyPss (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
-- portable:     hypotheses_of% pss_sha256_verify := rsaVerify h held

-- portable: theorem rsaVerifyLong (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
-- portable:     hypotheses_of% rsa_pkcs1_sha384_verify_spec :=
-- portable:   ⟨h, ⟨h.1, held⟩, signatureKey, modulus, 5, loaded,
-- portable:     rsa2048_mont_products modulus (by decide +kernel), emptyBytes, emptyBytes, emptyBound, trivial⟩

-- portable: theorem rsaVerifySafe (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
-- portable:     hypotheses_of% rsa_sha256_verify_panic_free :=
-- portable:   ⟨h, ⟨h.1, held⟩, signatureKey, modulus, 5, loaded,
-- portable:     by decide +kernel, emptyBytes, emptyBytes, emptyBound, trivial⟩

-- portable: theorem rsaSha1VerifySafe (h : Runs) (hs : Sha1Checks) :
-- portable:     hypotheses_of% rsa_sha1_verify_panic_free :=
-- portable:   ⟨h, sha1Blocks hs, signatureKey, modulus, 5, loaded,
-- portable:     by decide +kernel, emptyBytes, emptyBytes, emptyBound, trivial⟩

-- portable: theorem rsaSha512VerifySafe (h : Runs) (hs : RunsSha512) :
-- portable:     hypotheses_of% rsa_sha512_verify_panic_free :=
-- portable:   ⟨h, hs, signatureKey, modulus, 5, loaded,
-- portable:     by decide +kernel, emptyBytes, emptyBytes, emptyBound, trivial⟩

-- portable: theorem rsaLoadVerifySafe (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
-- portable:     hypotheses_of% rsa_spki_verify_panic_free :=
-- portable:   ⟨h, held, ⟨h.1, held⟩, spki, trivial⟩


-- aarch64: theorem rsaVerify (h : Runs) (hc : Sha256Checks) : hypotheses_of% pkcs1_sha256_verify :=
-- aarch64:   ⟨h, sha256Blocks hc, signatureKey, modulus, 5, loaded, emptyBytes, emptyBytes, emptyBound, trivial⟩

-- aarch64: theorem rsaPss (h : Runs) (hc : Sha256Checks) : hypotheses_of% pss_sha256_verify := rsaVerify h hc

-- aarch64: theorem rsaVerifySafe (h : Runs) (hc : Sha256Checks) :
-- aarch64:     hypotheses_of% rsa_sha256_verify_panic_free := rsaVerify h hc

-- aarch64: theorem rsaSha1VerifySafe (h : Runs) (hc : Sha1Checks) :
-- aarch64:     hypotheses_of% rsa_sha1_verify_panic_free :=
-- aarch64:   ⟨h, sha1Blocks hc, signatureKey, modulus, 5, loaded, emptyBytes, emptyBytes, emptyBound, trivial⟩

-- aarch64: theorem rsaSha512VerifySafe (h : Runs) (hs : RunsSha512) :
-- aarch64:     hypotheses_of% rsa_sha512_verify_panic_free :=
-- aarch64:   ⟨h, hs, signatureKey, modulus, 5, loaded, emptyBytes, emptyBytes, emptyBound, trivial⟩

-- END signing keys
end rind.x86_64.witness
