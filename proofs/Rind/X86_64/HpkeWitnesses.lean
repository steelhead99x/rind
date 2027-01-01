module
public import Rind.X86_64.HashWitnesses
public import Rind.X86_64.HpkeHacl
public import Rind.X86_64.HpkePanicFree
public import Rind.X86_64.AgreementWitnesses
public import Rind.X86_64.ChaChaApiWitnesses
public import Rind.X86_64.Sha256Witnesses
public import Rind.X86_64.XWingWitnesses
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.x86_64.witness
open rind.x86_64.kdf rind.x86_64.aes rind.x86_64.chacha20 rind.x86_64.symmetric

private abbrev dhKem : high.hpke.Kem :=
  ⟨0x12#u16, toStr "DHKEM(P-521, HKDF-SHA512)", .Dh constructors.p521, 66#usize⟩
private abbrev mlKem : high.hpke.Kem := ⟨0x41#u16, toStr "ML-KEM-768", .MlKem768, 64#usize⟩
private abbrev sha512Kdf : high.hpke.Kdf := ⟨3#u16, .HMAC_SHA512⟩
private abbrev suite : high.hpke.Suite := ⟨sha512Kdf, ⟨3#u16, .ChaCha20Poly1305⟩⟩
private abbrev chachaHolds (key : List Byte) (k : high.hpke.AeadKey) : Prop :=
  ∃ g, k = .ChaCha20Poly1305 g ∧ ChaChaKeyHolds key g
private abbrev secret := (Array.repeat 32#usize 0#u8).to_slice

theorem hpkeDh (h : RunsHmac512) : hypotheses_of% kdf.shared_secret_dh_spec :=
  ⟨.HMAC_SHA512, hmac512 h, dhKem, emptyBytes, emptyBytes, emptyBytes,
    by decide, by decide, by decide, trivial⟩

theorem hpkeKem : hypotheses_of% kdf.shared_secret_kem_spec :=
  ⟨mlKem, secret, by decide, trivial⟩

theorem hpkeExport (h : RunsHmac512) : hypotheses_of% kdf.exporter_export_spec := by
  obtain ⟨k, hk⟩ := key h
  let sid := Array.repeat 10#usize 0#u8
  exact ⟨.HMAC_SHA512, hmac512 h, bv sid.val, [], ⟨k, sid⟩, ⟨by decide, rfl, hk⟩,
    emptyBytes, secret, by decide, trivial⟩

theorem hpkeExporterSchedule (h : RunsHmac512) : hypotheses_of% kdf.exporter_schedule_spec := by
  obtain ⟨sh, hs⟩ := WP.spec_exists (shared_secret_kem_spec mlKem secret (by decide))
  exact ⟨.HMAC_SHA512, hmac512 h, sha512Kdf, rfl, mlKem, _, sh, hs, emptyBytes, by decide, trivial⟩

theorem hpkeSchedule (h : RunsHmac512) : hypotheses_of% kdf.schedule_spec := by
  obtain ⟨sh, hs⟩ := WP.spec_exists (shared_secret_kem_spec mlKem secret (by decide))
  exact ⟨.HMAC_SHA512, hmac512 h, suite, rfl, mlKem, _, sh, hs, emptyBytes, by decide, _, .chacha, trivial⟩

namespace hpke
open rind.x86_64.setup rind.x86_64.curves rind.x86_64.nist

/-! The initial state comes from the real key schedule. Both first-message
witnesses use that state's key, nonce, sequence number and exporter. -/

private theorem ready (h : RunsHmac512) :
    ∃ s ex, setup.Ready suite mlKem (bv secret.val) (bv emptyBytes.val) chachaHolds s ex := by
  obtain ⟨sh, hs⟩ := WP.spec_exists (shared_secret_kem_spec mlKem secret (by decide))
  obtain ⟨⟨s, ex⟩, hr⟩ := WP.spec_exists
    (schedule_spec .HMAC_SHA512 (hmac512 h) suite rfl mlKem _ sh hs emptyBytes (by decide) .chacha)
  exact ⟨s, ex, hr⟩

private theorem room : 16 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> simp [h, U32.max_eq, U64.max_eq]

private abbrev buf : alloc.vec.Vec U8 := ⟨emptyBytes⟩
private abbrev tag := (Array.repeat 16#usize 0#u8).to_slice
private abbrev aeadTag : rind.x86_64.symmetric.aead.Tag := Array.repeat 16#usize 0#u8

theorem context_export_spec (h : RunsHmac512) : hypotheses_of% kdf.context_export_spec :=
  ⟨.HMAC_SHA512, hmac512 h, [], [], emptyBytes, secret, by decide, trivial⟩

theorem sealing_step_spec : hypotheses_of% kdf.sealing_step_spec :=
  ⟨⟨.ChaCha20Poly1305 (⟨Array.repeat 32#usize 0#u8⟩ : mid.chacha20poly1305.ChaCha20Poly1305), Array.repeat 12#usize 0#u8, 0#u64⟩, trivial⟩

theorem nonce_counter_new_spec : hypotheses_of% kdf.nonce_counter_new_spec :=
  ⟨Array.repeat 12#usize 0#u8, trivial⟩

theorem nonce_counter_next_spec : hypotheses_of% kdf.nonce_counter_next_spec :=
  ⟨⟨Array.repeat 12#usize 0#u8, .Some 0#u64⟩, trivial⟩

theorem labeled_derive_seed_spec (h : RunsSha3) : hypotheses_of% kdf.labeled_derive_seed_spec :=
  ⟨h, mlKem, emptyBytes, (Array.repeat 64#usize 0#u8).to_slice, by decide, trivial⟩

/-- What `ready` says of the context's key. -/
private theorem chachaCipher {key : List Byte} {k : high.hpke.AeadKey} {len : Nat} {op : Nat → Prop}
    (hk : chachaHolds key k) (h : op len) :
    kdf.Cipher key len op k (chacha20poly1305.seal key) (chacha20poly1305.open key) fun _ => 2^38 - 64 < len := by
  obtain ⟨g, rfl, hg⟩ := hk
  exact .chacha g hg h

theorem sender_seal_specOfEmpty (h : RunsHmac512) (hs : EmptySeal) : hypotheses_of% kdf.sender_seal_spec := by
  obtain ⟨s, ex, hr⟩ := ready h
  exact ⟨h.sha512.1, ⟨s, ex⟩, _, emptyBytes, buf, room, _, _, _, chachaCipher hr.1 ⟨by decide, hs⟩,
    inferInstance, trivial⟩

theorem sender_seal_separate_specOfEmpty (h : RunsHmac512) (hs : EmptySeal) :
    hypotheses_of% kdf.sender_seal_separate_spec := by
  obtain ⟨s, ex, hr⟩ := ready h
  exact ⟨h.sha512.1, ⟨s, ex⟩, _, emptyBytes, emptyBytes, _, _, _, chachaCipher hr.1 ⟨by decide, hs⟩,
    inferInstance, trivial⟩

theorem recipient_open_specOfEmpty (h : RunsHmac512) (hs : EmptyOpen) : hypotheses_of% kdf.recipient_open_spec := by
  obtain ⟨s, ex, hr⟩ := ready h
  exact ⟨h.sha512.1, h.sha512.2.1, ⟨s, ex⟩, _, emptyBytes, tag, _, _, _, chachaCipher hr.1 ⟨by decide, hs⟩, inferInstance, trivial⟩

theorem recipient_open_separate_specOfEmpty (h : RunsHmac512) (hs : EmptyOpen) :
    hypotheses_of% kdf.recipient_open_separate_spec := by
  obtain ⟨s, ex, hr⟩ := ready h
  exact ⟨h.sha512.1, h.sha512.2.1, ⟨s, ex⟩, _, emptyBytes, emptyBytes, aeadTag, _, _, _, chachaCipher hr.1 ⟨by decide, hs⟩,
    inferInstance, trivial⟩

theorem first_sealOfEmpty (h : RunsHmac512) (hs : EmptySeal) : hypotheses_of% setup.first_seal := by
  obtain ⟨s, ex, hr⟩ := ready h
  exact ⟨suite, mlKem, _, emptyBytes, chachaHolds, h.sha512.1, ⟨s, ex⟩, hr, emptyBytes, buf, room,
    chacha20poly1305.seal, chacha20poly1305.open, fun _ => 2^38 - 64 < 0,
    fun _ _ hk => chachaCipher hk ⟨by decide, hs⟩, inferInstance, trivial⟩

theorem first_openOfEmpty (h : RunsHmac512) (hs : EmptyOpen) : hypotheses_of% setup.first_open := by
  obtain ⟨s, ex, hr⟩ := ready h
  exact ⟨suite, mlKem, _, emptyBytes, chachaHolds, h.sha512.1, h.sha512.2.1, ⟨s, ex⟩, hr, emptyBytes, tag,
    chacha20poly1305.seal, chacha20poly1305.open, fun _ => 2^38 - 64 < 0,
    fun _ _ hk => chachaCipher hk ⟨by decide, hs⟩, inferInstance, trivial⟩

theorem export_context (h : RunsHmac512) : hypotheses_of% setup.export_context :=
  ⟨suite, mlKem, bv secret.val, emptyBytes, chachaHolds, hmac512 h, emptyBytes, secret, by decide, trivial⟩

theorem export_only (h : RunsHmac512) : hypotheses_of% setup.export_only := by
  obtain ⟨sh, hs⟩ := WP.spec_exists (shared_secret_kem_spec mlKem secret (by decide))
  obtain ⟨ex, he⟩ := WP.spec_exists
    (exporter_schedule_spec .HMAC_SHA512 (hmac512 h) sha512Kdf rfl mlKem _ sh hs emptyBytes (by decide))
  exact ⟨mlKem, _, emptyBytes, sha512Kdf, hmac512 h, ex, he, emptyBytes, secret, by decide, trivial⟩

/-! ## DHKEM -/

private abbrev x : high.hpke.Kem :=
  ⟨32#u16, toStr "DHKEM(X25519, HKDF-SHA256)", .Dh constructors.x25519, 32#usize⟩
private abbrev p256 : high.hpke.Kem :=
  ⟨16#u16, toStr "DHKEM(P-256, HKDF-SHA256)", .Dh constructors.p256, 32#usize⟩
private abbrev p384 : high.hpke.Kem :=
  ⟨17#u16, toStr "DHKEM(P-384, HKDF-SHA384)", .Dh constructors.p384, 48#usize⟩

private theorem x_kem : high.hpke.DHKEM_X25519_HKDF_SHA256 = ok x := by
  simp [high.hpke.DHKEM_X25519_HKDF_SHA256, high.hkdf.HKDF_SHA256, high.hmac.HMAC_SHA256]
private theorem p256_kem : high.hpke.DHKEM_P256_HKDF_SHA256 = ok p256 := by
  simp [high.hpke.DHKEM_P256_HKDF_SHA256, high.hkdf.HKDF_SHA256, high.hmac.HMAC_SHA256]
private theorem p384_kem : high.hpke.DHKEM_P384_HKDF_SHA384 = ok p384 := by
  simp [high.hpke.DHKEM_P384_HKDF_SHA384, high.hkdf.HKDF_SHA384, high.hmac.HMAC_SHA384]
private theorem p521_kem : high.hpke.DHKEM_P521_HKDF_SHA512 = ok dhKem := by
  simp [high.hpke.DHKEM_P521_HKDF_SHA512, high.hkdf.HKDF_SHA512, high.hmac.HMAC_SHA512]
private abbrev dhPub (key : high.agreement.PrivateKey) : high.hpke.PublicKey :=
  ⟨p384, .Dh key.public constructors.p384⟩

theorem x25519_parse (h : Runs) : hypotheses_of% setup.x25519_parse := ⟨h, secret, trivial⟩
theorem agreementSpki (h : Runs) (hh : Held) : hypotheses_of% setup.agreement_spki_panic_free :=
  ⟨h, hh, high.agreement.ECDH_P256, emptyBytes, trivial⟩

theorem p256_parse (h : Runs) (hh : Held) : hypotheses_of% setup.p256_parse := ⟨h, hh, emptyBytes, trivial⟩
theorem recipient_length : hypotheses_of% setup.recipient_length :=
  ⟨constructors.x25519, emptyBytes, by decide, trivial⟩

theorem recipient_hybrid : hypotheses_of% setup.recipient_hybrid :=
  ⟨constructors.p256, (Array.repeat 65#usize 6#u8).to_slice, by decide, rfl, .inl (by decide), trivial⟩

theorem dh_pair : hypotheses_of% setup.dh_pair := by
  obtain ⟨k, _, _, _⟩ := p384Public
  exact ⟨constructors.p384, k, p384, trivial⟩

theorem dh_derive_x25519 (h : Runs) (h2 : Sha256Checks) (hc : NoCurveIfma) :
    hypotheses_of% setup.dh_derive_x25519 :=
  ⟨x, none, constructors.x25519, ⟨h.1, sha256Blocks h2⟩, h, hc, rfl, rfl, rfl, rfl, rfl,
    emptyBytes, by decide, trivial⟩

theorem dh_derive_p256 (h : Runs) (hv : RunsP256) (h2 : Sha256Checks) :
    hypotheses_of% setup.dh_derive_p256 :=
  ⟨p256, constructors.p256, ⟨h.1, sha256Blocks h2⟩, h, hv, rfl, rfl, rfl, rfl, emptyBytes, by decide, trivial⟩

theorem dh_derive_p384 (h : Runs) (hv : RunsP384) (h5 : RunsHmac512) :
    hypotheses_of% setup.dh_derive_p384 :=
  ⟨p384, constructors.p384, ⟨h.1, h5⟩, h, hv, rfl, rfl, rfl, rfl, emptyBytes, by decide, trivial⟩

theorem dh_derive_p521 (h : Runs) (h5 : RunsHmac512) : hypotheses_of% setup.dh_derive_p521 :=
  ⟨dhKem, constructors.p521, ⟨h.1, h5⟩, h, rfl, rfl, rfl, rfl, emptyBytes, by decide, trivial⟩

theorem recipient_parse (h : Runs) : hypotheses_of% setup.recipient_parse :=
  ⟨constructors.x25519, secret, by decide, by simp, _, setup.x25519_parse h secret, trivial⟩

private theorem p384Decap (h : Runs) (h5 : RunsHmac512) : hypotheses_of% setup.dh_decap := by
  obtain ⟨k, sk, hk, hd, hp⟩ := p384One
  obtain ⟨wire, ho, hw, h4, hg⟩ := constructors.returned hp
  change p384G = some (p384Coords wire.val) at hg
  obtain ⟨_, hparse, parsed⟩ := constructors.returned (setup.p384_parse h wire)
  have first : ∃ rest, wire.val = 4#u8 :: rest := by
    cases e : wire.val <;> simp [e] at h4
    exact ⟨_, by rw [h4]⟩
  obtain ⟨rest, first⟩ := first
  simp only [P384.sec1Outcome, first, ↓reduceIte] at parsed
  simp only [← first, P384.x962Outcome, h4, hw, ← hg, p384OnCurve_G, ↓reduceIte] at parsed
  obtain ⟨peer, rfl, _, u, hn, hu, ht, hq⟩ := parsed
  obtain ⟨_, ha, ag⟩ := constructors.returned (p384_agree h k sk hk u)
  change some (p384Coords u.val) = p384G at hq
  change u.val.length = 97 at hu
  simp only [p384Agreement, ht, hd, hu, hq, p384OnCurve_G, ↓reduceIte] at ag
  obtain ⟨s, rfl, _⟩ := ag
  have bound : wire.length ≤ 2 ^ 56 := by rw [Slice.length, hw]; decide
  exact ⟨wire, constructors.p384, ⟨h.1, h5⟩, k, dhPub k, peer, u, _, wire, .P384 s,
    by change high.agreement.PublicKey.new high.agreement.ECDH_P384 wire ⦃ _ => _ ⦄; rw [hparse, WP.spec_ok],
    hn, by rw [ha, WP.spec_ok], (constructors.raw_spec _).1, by rw [ho, WP.spec_ok],
    (constructors.raw_spec _).2, bound, bound, trivial⟩

theorem dh_decap_result (h : Runs) (h5 : RunsHmac512) : hypotheses_of% setup.dh_decap_result := by
  obtain ⟨wire, d, hr, k, pub, _, _, _, _, _, _, _, _, _, _, _, hw, _⟩ := p384Decap h h5
  exact ⟨wire, d, hr, k, pub, hw, trivial⟩

private abbrev basePoint := ((Array.repeat 32#usize 0#u8).set 0#usize 9#u8).to_slice

theorem dh_encap_result (h : Sha256Checks) : hypotheses_of% setup.dh_encap_result := by
  obtain ⟨peer, _, hp⟩ := WP.spec_exists (from_encoding high.agreement.X25519 basePoint (by decide))
  exact ⟨x, constructors.x25519, ⟨h.1, sha256Blocks h⟩, peer, basePoint, hp, by decide, trivial⟩

private theorem scalar : ∃ k : high.agreement.PrivateKey, HpkeScalar k.private := by
  obtain ⟨k, _, ⟨_, hk, _, _⟩, _⟩ := p384Public
  exact ⟨k, by rw [hk]; trivial⟩

theorem scalar_bytes (he : Entry) (hh : low.entry.Entry.assert_secret_held = ok ()) :
    hypotheses_of% setup.scalar_bytes := by
  obtain ⟨k, hk⟩ := scalar
  exact ⟨he, hh, k, hk, trivial⟩

theorem dh_private (he : Entry) (hh : low.entry.Entry.assert_secret_held = ok ()) :
    hypotheses_of% setup.dh_private := by
  obtain ⟨k, hk⟩ := scalar
  exact ⟨he, hh, k, hk, constructors.p384, dhPub k, trivial⟩

theorem generate_result (he : Entry) : hypotheses_of% constructors.generate_result :=
  ⟨mlKem, he, trivial⟩

theorem parse : hypotheses_of% constructors.parse := by
  refine ⟨x, emptyBytes, fun r => r = .Err (.KeyRejected .WrongLength), ?_, trivial⟩
  change high.hpke.DhKem.parse constructors.x25519 emptyBytes ⦃ r => r = .Err (.KeyRejected .WrongLength) ⦄
  rw [setup.recipient_length _ _ (by decide), WP.spec_ok]

-- COPY-BEGIN x86_64
theorem from_bytes (h : Runs) : hypotheses_of% constructors.from_bytes := by
  refine ⟨dhKem, emptyBytes, h.1, fun r => r = .Err (.KeyRejected .WrongLength), ?_, trivial⟩
  change constructors.liftKey (high.hpke.DhKem.pair constructors.p521)
    (high.agreement.PrivateKey.from_scalar high.agreement.ECDH_P521 emptyBytes) ⦃ r => r = .Err (.KeyRejected .WrongLength) ⦄
  unfold constructors.liftKey
  apply WP.spec_bind (p521_from_scalar h emptyBytes)
  intro r hr
  rw [ite_eq_right (by decide)] at hr
  simp [hr]
-- COPY-END x86_64
/- COPY-BEGIN aarch64
theorem from_bytes (h : Runs) (hc : NoCurveIfma) : hypotheses_of% constructors.from_bytes := by
  refine ⟨x, emptyBytes, h.1, fun r => r = .Err (.KeyRejected .WrongLength), ?_, trivial⟩
  change constructors.liftKey (high.hpke.DhKem.pair constructors.x25519)
    (high.agreement.PrivateKey.from_scalar high.agreement.X25519 emptyBytes) ⦃ r => r = .Err (.KeyRejected .WrongLength) ⦄
  unfold constructors.liftKey
  apply WP.spec_bind (x25519_from_scalar h hc emptyBytes)
  intro r hr
  rw [ite_eq_right (by decide)] at hr
  simp [hr]
COPY-END aarch64 -/

theorem load_x25519 (h : Runs) (hc : NoCurveIfma) : hypotheses_of% constructors.load_x25519 :=
  ⟨x, secret, none, h, hc, x_kem, trivial⟩

-- COPY-BEGIN x86_64
theorem load_nist (h : Runs) : hypotheses_of% constructors.load_nist :=
  ⟨dhKem, emptyBytes, constructors.p521, h.1, rfl, n521, p521Key, p521_from_scalar h, trivial⟩
-- COPY-END x86_64
/- COPY-BEGIN aarch64
theorem load_nist (h : Runs) : hypotheses_of% constructors.load_nist :=
  ⟨p256, emptyBytes, constructors.p256, h.1, rfl, n256, p256Key, p256_from_scalar h, trivial⟩
COPY-END aarch64 -/

theorem derive_x25519 (h : Runs) (hc : NoCurveIfma) (h2 : Sha256Checks) :
    hypotheses_of% constructors.derive_x25519 :=
  ⟨x, emptyBytes, none, h.1, h, hc, ⟨h.1, sha256Blocks h2⟩, x_kem, by decide, trivial⟩

theorem derive_p256 (h : Runs) (hv : RunsP256) (h2 : Sha256Checks) :
    hypotheses_of% constructors.derive_p256 :=
  ⟨p256, emptyBytes, h.1, h, hv, ⟨h.1, sha256Blocks h2⟩, p256_kem, by decide, trivial⟩

theorem derive_p384 (h : Runs) (hv : RunsP384) (h5 : RunsHmac512) :
    hypotheses_of% constructors.derive_p384 :=
  ⟨p384, emptyBytes, h.1, h, hv, ⟨h.1, h5⟩, p384_kem, by decide, trivial⟩

theorem derive_p521 (h : Runs) (h5 : RunsHmac512) : hypotheses_of% constructors.derive_p521 :=
  ⟨dhKem, emptyBytes, h.1, h, ⟨h.1, h5⟩, p521_kem, by decide, trivial⟩

theorem encap_dh (h : Runs) (h2 : Sha256Checks) (hc : NoCurveIfma)
    -- COPY-BEGIN x86_64
    (ha : NoAvxIfma)
    -- COPY-END x86_64
    (hf : getrandom.Returns 32#usize) : hypotheses_of% constructors.encap_dh := by
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  -- COPY-BEGIN x86_64
  have hl : CurveIfmaLadder none := ⟨hc, fun _ => ⟨none, ha⟩⟩
  -- COPY-END x86_64
  /- COPY-BEGIN aarch64
  have hl : CurveIfmaLadder none := hc
  COPY-END aarch64 -/
  obtain ⟨peer, _, hp⟩ := WP.spec_exists (from_encoding high.agreement.X25519 basePoint (by decide))
  exact ⟨basePoint, constructors.x25519, _, x, h, ⟨h.1, sha256Blocks h2⟩,
    .x hl r out hr, peer, hp, by decide, trivial⟩

theorem parseEncapsulated (h : Runs) (hh : Held) :
    hypotheses_of% constructors.encapsulated_from_bytes_panic_free :=
  ⟨h, hh, dhKem, emptyBytes, trivial⟩

theorem parseDh (h : Runs) (hh : Held) : hypotheses_of% constructors.parse_dh_panic_free :=
  ⟨dhKem, emptyBytes, constructors.p521, h, hh, rfl, trivial⟩

theorem decapDh (h : Runs) (hh : Held) (h5 : RunsHmac512) : hypotheses_of% constructors.decap_dh_panic_free := by
  obtain ⟨k, n, hk, _⟩ := p384Public
  exact ⟨emptyBytes, constructors.p384, k, n, _, _, h, hh, ⟨h.1, h5⟩, .p384 hk, dhPub k, trivial⟩

theorem decap_dh (h : Runs) (hh : Held) (h5 : RunsHmac512) : hypotheses_of% constructors.decap_dh := by
  obtain ⟨k, n, hk, _⟩ := p384Public
  obtain ⟨wire, hw, _⟩ := WP.spec_exists (p384_public_key k n hk)
  exact ⟨wire, constructors.p384, k, n, _, _, h, hh, ⟨h.1, h5⟩, .p384 hk, dhPub k,
    by rw [Slice.length, hw]; decide, trivial⟩

/-! ## Setup in HACL*'s terms -/

theorem sender_x25519 (h : Runs) (h2 : Sha256Checks) (hc : NoCurveIfma)
    -- COPY-BEGIN x86_64
    (ha : NoAvxIfma)
    -- COPY-END x86_64
    (hf : getrandom.Returns 32#usize) : hypotheses_of% HpkeHacl.sender_x25519 := by
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  -- COPY-BEGIN x86_64
  have hl : CurveIfmaLadder none := ⟨hc, fun _ => ⟨none, ha⟩⟩
  -- COPY-END x86_64
  /- COPY-BEGIN aarch64
  have hl : CurveIfmaLadder none := hc
  COPY-END aarch64 -/
  obtain ⟨peer, _, hp⟩ := WP.spec_exists (from_encoding high.agreement.X25519 basePoint (by decide))
  exact ⟨.hkdfSha256, .chacha20Poly1305, _, _, none, rfl, x, rfl, h, ⟨h.1, sha256Blocks h2⟩,
    ⟨h.1, sha256Blocks h2⟩, .chacha, hl, r, out, hr, peer, basePoint, hp, by decide, emptyBytes, by decide, trivial⟩

theorem recipient_x25519 (h : Runs) (hh : Held) (h2 : Sha256Checks) (hc : NoCurveIfma)
    -- COPY-BEGIN x86_64
    (ha : NoAvxIfma)
    -- COPY-END x86_64
    : hypotheses_of% HpkeHacl.recipient_x25519 := by
  -- COPY-BEGIN x86_64
  have hl : CurveIfmaLadder none := ⟨hc, fun _ => ⟨none, ha⟩⟩
  -- COPY-END x86_64
  /- COPY-BEGIN aarch64
  have hl : CurveIfmaLadder none := hc
  COPY-END aarch64 -/
  obtain ⟨_, _, hk⟩ := constructors.returned (x25519_from_scalar h hc secret)
  rw [ite_eq_left (by decide)] at hk
  obtain ⟨k, _, hk⟩ := hk
  exact ⟨.hkdfSha256, .chacha20Poly1305, _, _, none, rfl, h, hh, ⟨h.1, sha256Blocks h2⟩,
    ⟨h.1, sha256Blocks h2⟩, .chacha, hl, k, secret.val, hk, ⟨x, .Dh k.public constructors.x25519⟩, rfl,
    basePoint, by decide, emptyBytes, by decide, trivial⟩

/-! ## Post-quantum KEMs

Use the checked ML-KEM-512 encoding and X-Wing's seed expansion for key
invariants. The draws, including their status, are the same arbitrary
returns as in the primitive witnesses. -/

open rind.x86_64.mlkem

private abbrev ml512 : high.hpke.Kem := ⟨64#u16, toStr "ML-KEM-512", .MlKem512, 64#usize⟩
private abbrev wing : high.hpke.Kem := ⟨0x647a#u16, toStr "MLKEM768-X25519", .XWing, 32#usize⟩
private abbrev mlPub (key : MlKemApi.DecapsulationKey .ML_KEM_512) : high.hpke.PublicKey :=
  ⟨ml512, .MlKem512 (some key.public)⟩
private abbrev ciphertext := (Array.repeat 768#usize 0#u8).to_slice

theorem pq_public : hypotheses_of% setup.pq_public := by
  obtain ⟨key, _⟩ := kem.key512
  exact ⟨ml512, _, _, _, _, _, _, _, key.public, _, .ml512 _, trivial⟩

theorem pq_ciphertext : hypotheses_of% setup.pq_ciphertext := ⟨ml512, secret, trivial⟩

theorem pq_decap_result : hypotheses_of% setup.pq_decap_result := by
  obtain ⟨key, _⟩ := kem.key512
  exact ⟨ciphertext, _, _, _, _, _, _, _, key, _, .ml512 _, mlPub key, trivial⟩

theorem mlkem_seed (h : Runs) (held : low.entry.Entry.assert_secret_held = ok ()) :
    hypotheses_of% setup.mlkem_seed := by
  obtain ⟨key, _⟩ := kem.key512
  let kept : MlKemApi.DecapsulationKey .ML_KEM_512 := {key with seed := ⟨Array.repeat 64#usize 0#u8, 1#u64⟩}
  exact ⟨_, h, held, .ML_KEM_512, kept, .ml512 _, mlPub kept, by change 1#u64 ≠ 0#u64; decide, trivial⟩

theorem mlkem_bad_length : hypotheses_of% setup.mlkem_bad_length := by
  obtain ⟨key, _⟩ := kem.key512
  exact ⟨emptyBytes, _, .ML_KEM_512, key, .ml512 _, mlPub key, by decide, trivial⟩

theorem load_pq_result (he : Entry) : hypotheses_of% constructors.load_pq_result :=
  ⟨ml512, (Array.repeat 64#usize 0#u8).to_slice, _, _, _, _, _, _, MlKemApi.inst .ML_KEM_512,
    (.MlKem512 <| some ·), (.MlKem512 <| some ·), he, rfl, trivial⟩

theorem parse_pq_result : hypotheses_of% constructors.parse_pq_result :=
  ⟨ml512, (Array.repeat 800#usize 0#u8).to_slice, _, _, _, _, _, _, MlKemApi.inst .ML_KEM_512,
    (.MlKem512 <| some ·), (.MlKem512 <| some ·), rfl, trivial⟩

theorem derive_mlkem_result (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) : hypotheses_of% constructors.derive_mlkem_result :=
  ⟨ml512, emptyBytes, h, kem.simd h3, h3, hm, .ML_KEM_512,
    kem.hvgKey, (.MlKem512 <| some ·), (.MlKem512 <| some ·), rfl, rfl, trivial⟩

theorem mlkem_encap_result (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% constructors.mlkem_encap_result := by
  obtain ⟨key, _, hd, _⟩ := kem.key512
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨_, ml512, h, kem.simd h3, h3, hm, .ML_KEM_512,
    kem.hvgProbe, key.public, .ml512 _, _, hd.key.ek, r, out, getrandom.fill_length hr, hr, trivial⟩

private theorem zeros_length (n : Usize) : (Array.repeat n 0#u8).to_slice.length = n.val := by
  simp [Slice.length]

theorem mlkemKeys (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) : hypotheses_of% constructors.mlkem_keys_panic_free :=
  ⟨ml512, emptyBytes, h, kem.simd h3, h3, hm, .ML_KEM_512,
    kem.hvgKey, kem.hvgProbe, (.MlKem512 <| some ·), (.MlKem512 <| some ·), rfl, trivial⟩

theorem mlkem_decap_result (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) : hypotheses_of% constructors.mlkem_decap_result := by
  obtain ⟨key, d, hd, _⟩ := kem.key512
  exact ⟨ciphertext, _, h, kem.simd h3, h3, hm, .ML_KEM_512,
    kem.hvgKey, key, .ml512 _, mlPub key, d, hd, zeros_length 768#usize, trivial⟩

theorem mlkem_decap_panic_free (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) : hypotheses_of% constructors.mlkem_decap_panic_free := by
  obtain ⟨b, r, _, hs, _, _, ps, hvgKey, sk, handle, pub, d, hk, _⟩ := mlkem_decap_result h h3 hm
  exact ⟨b, r, h, hs, h3, hm, ps,
    hvgKey, sk, handle, pub, d, hk, trivial⟩

/-! Recover the shared setup inputs from the original operation's premises.
Decapsulation succeeds for this key and wire. For encapsulation we can prove
the sampler terminates, but the outside draw can still report an error. -/

theorem recipient_result (h : Runs)
    -- COPY-BEGIN x86_64
    (h3 : RunsSha3) (hm : kem.Mcdt)
    -- COPY-END x86_64
    (h5 : RunsHmac512) :
    hypotheses_of% setup.recipient_result := by
  suffices hypotheses_of% setup.export_recipient by
    obtain ⟨_, _, info, sk, enc, k, ⟨hr, hi, hkem, hk, _⟩⟩ := this
    exact ⟨h.1, k, sk, enc, info, hkem, trivial⟩
  suffices hypotheses_of% setup.recipient_new by
    obtain ⟨s, kem, ss, info, _, sk, enc, hr, _, hi, ⟨hkem, hk, _⟩⟩ := this
    exact ⟨kem, ss, info, sk, enc, s.kdf, hr, hi, hkem, hk, trivial⟩
  -- COPY-BEGIN x86_64
  obtain ⟨key, d, hd, halts⟩ := kem.key512
  obtain ⟨_, hk, sh, ss, rfl, _, hs⟩ := constructors.returned
    (constructors.mlkem_decap (b := ciphertext) h (kem.simd h3) h3 hm .ML_KEM_512
      kem.hvgKey key (.ml512 _) (mlPub key) d hd (zeros_length 768#usize) (fun _ => halts))
  refine ⟨suite, ml512, ss.toList, emptyBytes, chachaHolds, ⟨.MlKem512 (some key), mlPub key⟩,
    ⟨ml512, ciphertext⟩, ⟨h.1, h5⟩, .chacha, by decide, rfl, ?_, trivial⟩
  change high.hpke.PrivateKey.decapsulate _ ciphertext ⦃ _ => _ ⦄
  rw [hk, WP.spec_ok]
  exact ⟨sh, rfl, hs⟩

  -- COPY-END x86_64
  /- COPY-BEGIN aarch64
  obtain ⟨wire, d, hr, k, pub, peer, _, _, _, _, hp, hn, ha, hs, ho, hraw, hw, hown, _⟩ := p384Decap h h5
  exact ⟨suite, pub.kem, _, emptyBytes, chachaHolds, ⟨.Dh k d, pub⟩,
    ⟨pub.kem, wire⟩, ⟨h.1, h5⟩, .chacha, by decide, rfl,
    setup.dh_decap d hr k pub _ _ _ _ _ hp hn ha hs ho hraw hw hown, trivial⟩
  COPY-END aarch64 -/

theorem recipient_panic_free (h : Runs) :
    hypotheses_of% setup.recipient_panic_free := by
  obtain ⟨key, _⟩ := kem.key512
  exact ⟨h.1, suite.kdf, ⟨.MlKem512 (some key), mlPub key⟩, ciphertext, emptyBytes, trivial⟩

theorem recipientMismatch (h : Runs) : hypotheses_of% setup.recipient_mismatch := by
  obtain ⟨key, _⟩ := kem.key512
  exact ⟨h.1, suite, ⟨.MlKem512 (some key), mlPub key⟩, ⟨mlKem, emptyBytes⟩, emptyBytes,
    by change ml512.id ≠ mlKem.id; decide, trivial⟩

theorem sender_result (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) (h5 : RunsHmac512) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% setup.sender_result := by
  suffices (hypotheses_of% setup.export_sender) ∨ (hypotheses_of% setup.sender_error) by
    rcases this with ⟨_, _, info, pk, _, k, hr, _⟩ | ⟨s, info, pk, he, _⟩
    · exact ⟨hr.1, k, pk, info, trivial⟩
    · exact ⟨he, s.kdf, pk, info, trivial⟩
  suffices (hypotheses_of% setup.sender_new) ∨ (hypotheses_of% setup.sender_error) by
    rcases this with ⟨s, kem, ss, info, _, pk, enc, hr, _, hi, hk, _⟩ | err
    · exact .inl ⟨kem, ss, info, pk, enc, s.kdf, hr, hi, hk, trivial⟩
    · exact .inr err
  obtain ⟨key, _, hd, halts⟩ := kem.key512
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  have hp := constructors.mlkem_encap_result ml512 h (kem.simd h3) h3 hm .ML_KEM_512
    kem.hvgProbe key.public (.ml512 _) _ hd.key.ek r out (getrandom.fill_length hr) hr
  cases r with
  | Ok =>
    obtain ⟨_, hk, ct, sh, rfl, _, hs⟩ := constructors.returned (hp.1 rfl (fun _ => halts))
    obtain ⟨ss, hss⟩ : ∃ ss, SharedSecretOf ml512 ss sh := ⟨_, hs⟩
    refine .inl ⟨suite, ml512, ss, emptyBytes, chachaHolds, mlPub key, ⟨ml512, ct⟩,
      ⟨h.1, h5⟩, .chacha, by decide, ?_, trivial⟩
    unfold mlPub
    rw [hk, WP.spec_ok]
    exact ⟨sh, rfl, hss⟩
  | Err e =>
    obtain ⟨_, hk, rfl⟩ := constructors.returned (hp.2.2 e rfl)
    exact .inr ⟨suite, emptyBytes, mlPub key, h.1, .RngFailed, hk, trivial⟩

theorem xwingKeys (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) (hc : ∃ o, CurveIfma o)
    -- COPY-BEGIN x86_64
    (hk : xwingApi.KeyProbe) (he : xwingApi.EncapsProbe)
    -- COPY-END x86_64
    : hypotheses_of% constructors.xwing_keys_panic_free := by
  obtain ⟨o, _, _, _, hvgKey, hi, _, _⟩ := xwingApi.fromSeed h h3 hm hc
    -- COPY-BEGIN x86_64
    hk
    -- COPY-END x86_64
  -- COPY-BEGIN x86_64
  have hvgProbe := xwingApi.encapsChecks he
  -- COPY-END x86_64
  exact ⟨wing, emptyBytes, o, h, h3, hm, hi, hvgKey, hvgProbe, rfl, trivial⟩

theorem derive_xwing_result (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) (hc : ∃ o, CurveIfma o)
    -- COPY-BEGIN x86_64
    (hk : xwingApi.KeyProbe)
    -- COPY-END x86_64
    : hypotheses_of% constructors.derive_xwing_result := by
  obtain ⟨o, _, _, _, hvgKey, hi, _, _⟩ := xwingApi.fromSeed h h3 hm hc
    -- COPY-BEGIN x86_64
    hk
    -- COPY-END x86_64
  exact ⟨wing, emptyBytes, o, h, h3, hm, hi, hvgKey, rfl, rfl, trivial⟩

theorem xwing_encap_result (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) (hc : NoCurveIfma)
    -- COPY-BEGIN x86_64
    (ha : NoAvxIfma) (hk : xwingApi.KeyProbe) (he : xwingApi.EncapsProbe)
    -- COPY-END x86_64
    (hf : getrandom.Returns 64#usize) : hypotheses_of% constructors.xwing_encap_result := by
  obtain ⟨o, _, _, _, hl, hvgProbe, ek, pk, hpk, r, out, hout, hr, _⟩ := xwingApi.encapsulate h h3 hm hc
    -- COPY-BEGIN x86_64
    ha hk he
    -- COPY-END x86_64
    hf
  exact ⟨o, wing, h, h3, hm, hl, hvgProbe, ek, pk, ⟨hpk.1, hpk.2.1, hpk.2.2.1⟩, r, out, hout, hr, trivial⟩

theorem xwing_decap (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) (hc : NoCurveIfma)
    -- COPY-BEGIN x86_64
    (ha : NoAvxIfma) (hk : xwingApi.KeyProbe)
    -- COPY-END x86_64
    : hypotheses_of% constructors.xwing_decap := by
  obtain ⟨o, _, _, _, hvgKey, hl, key, seed, hd, _, _⟩ := xwingApi.decapsulate h h3 hm hc
    -- COPY-BEGIN x86_64
    ha hk
    -- COPY-END x86_64
  exact ⟨(Array.repeat 1120#usize 0#u8).to_slice, o, h, h3, hm, hl, hvgKey, key,
    ⟨wing, .XWing (some key.public)⟩, seed, hd, zeros_length 1120#usize, trivial⟩

theorem xwing_decap_panic_free (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) (hc : NoCurveIfma)
    -- COPY-BEGIN x86_64
    (ha : NoAvxIfma) (hk : xwingApi.KeyProbe)
    -- COPY-END x86_64
    : hypotheses_of% constructors.xwing_decap_panic_free := by
  obtain ⟨b, o, _, _, _, hl, hvgKey, sk, pub, seed, hk, _⟩ := xwing_decap h h3 hm hc
    -- COPY-BEGIN x86_64
    ha hk
    -- COPY-END x86_64
  exact ⟨b, o, h, h3, hm, hl, hvgKey, sk, pub, seed, hk, trivial⟩

-- These two wrappers inspect only the retained seed or the ciphertext length.
private abbrev wingKey : XWing.DecapsulationKey :=
  let zero := Array.repeat 32#usize 0#u8
  let ek : XWing.MlEncapKey := ⟨Array.repeat 1184#usize 0#u8, zero, false, none⟩
  let dk : XWing.MlDecapKey := ⟨Array.repeat 3#usize (Array.repeat 384#usize 0#u8), zero⟩
  ⟨⟨Array.repeat 4#usize 0#u64, dk⟩, ⟨⟨Array.repeat 1216#usize 0#u8, zero, ek⟩⟩, ⟨zero, 1#u64⟩⟩

theorem xwing_seed (h : Runs) (held : low.entry.Entry.assert_secret_held = ok ()) :
    hypotheses_of% setup.xwing_seed :=
  ⟨h, held, wingKey, ⟨wing, .XWing (some wingKey.public)⟩, by decide, trivial⟩

theorem xwing_bad_length : hypotheses_of% setup.xwing_bad_length :=
  ⟨emptyBytes, wingKey, ⟨wing, .XWing (some wingKey.public)⟩, by decide, trivial⟩

end hpke
end rind.x86_64.witness
