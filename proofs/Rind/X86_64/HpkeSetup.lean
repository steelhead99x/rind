module
public import Rind.Iter
public import Rind.Bytes
public import Rind.X86_64.Hpke
public import Rind.X86_64.X25519Agreement
public import Rind.X86_64.P256Agreement
public import Rind.X86_64.P384Agreement
public import Rind.X86_64.P521Agreement
public import Rind.X86_64.Setup.Funs
public import Rind.X86_64.EcdsaPublicKey
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.hpke
open rind.x86_64.curves rind.x86_64.kdf rind.x86_64.nist rind.x86_64.mlkem

/-!
# HPKE base mode over the agreement and KEM APIs

`Ready` connects sender and recipient setup to their first operation.
`ExportOnly` is the corresponding invariant for the export-only suite.
The KEM lemmas take the underlying primitive's result as a hypothesis.
`PublicHandle` and `PrivateHandle` identify the boxed keys whose dispatch
`Setup/FunsExternal` models. The descriptors and matching keys are inputs.
`HpkeConstructors` translates the public constructors above this family
and supplies the agreement and KEM results.
-/

namespace rind.x86_64.setup

/-- Base mode binds both contexts to the same suite ID and KEM transcript. -/
def Ready (suite : high.hpke.Suite) (kem : high.hpke.Kem) (ss info : List Byte)
    (holds : List Byte → aead.Key → Prop) (s : high.hpke.Sealing) (ex : high.hpke.Exporter) : Prop :=
  let a := suite.kdf.hkdf
  let sid := hpkeSuiteId kem.id.val suite.kdf.id.val suite.aead.id.val
  holds (scheduleKey (hmacOf a) (tagLen a) sid ss info
    (symmetric.aead.Algorithm.key_len suite.aead.algorithm).val) s.key ∧
  bv s.base_nonce.val = scheduleBaseNonce (hmacOf a) (tagLen a) sid ss info 12 ∧
  s.seq = 0#u64 ∧
  ExporterOf a sid (scheduleExporterSecret (hmacOf a) (tagLen a) sid ss info) ex

/-- Export-only setup uses the reserved AEAD identifier. -/
def ExportOnly (k : high.hpke.Kdf) (kem : high.hpke.Kem) (ss info : List Byte)
    (ex : high.hpke.Exporter) : Prop :=
  let sid := hpkeSuiteId kem.id.val k.id.val 0xffff
  ExporterOf k.hkdf sid (scheduleExporterSecret (hmacOf k.hkdf) (tagLen k.hkdf) sid ss info) ex

variable {suite : high.hpke.Suite} {kem : high.hpke.Kem} {ss : List Byte}
  {info : Slice U8} {holds : List Byte → aead.Key → Prop}
  {pk : high.hpke.PublicKey} {sk : high.hpke.PrivateKey}
  {enc : high.hpke.Enc} {wire : Slice U8}

theorem divergent {α : Type} {m : Result α} (h : m ⦃ _ => False ⦄div) : m = .div := by
  cases m with
  | ret x => exact ((WP.dspec_ok x).mp h).elim
  | vis e k => exact ((WP.dspec_vis e k).mp h).elim
  | div => rfl

/-- Base and export-only setup share the KEM invocation. Keep each outcome
conditional so a witness needs neither a successful nor a divergent KEM. -/
theorem sender_result (he : ∃ e, low.entry.Entry.new_secret = ok e) (k : high.hpke.Kdf)
    (pk : high.hpke.PublicKey) (info : Slice U8) :
    (∀ (aead : high.hpke.Aead) {kem : high.hpke.Kem} {ss : List Byte} {enc : high.hpke.Enc}
        {holds : List Byte → kdf.aead.Key → Prop},
      RunsHmac k.hkdf →
      HpkeAead aead.algorithm holds →
      info.length ≤ 2 ^ 56 →
      high.hpke.PublicKey.encapsulate pk ⦃ r =>
        ∃ sh, r = .Ok (enc, sh) ∧ SharedSecretOf kem ss sh ⦄ →
      high.hpke.Sender.new ⟨k, aead⟩ pk info ⦃ r =>
        ∃ s, r = .Ok (enc, s) ∧ Ready ⟨k, aead⟩ kem ss (bv info.val) holds s.sealing s.exporter ⦄) ∧
    (∀ {kem : high.hpke.Kem} {ss : List Byte} {enc : high.hpke.Enc},
      RunsHmac k.hkdf →
      info.length ≤ 2 ^ 56 →
      high.hpke.PublicKey.encapsulate pk ⦃ r =>
        ∃ sh, r = .Ok (enc, sh) ∧ SharedSecretOf kem ss sh ⦄ →
      high.hpke.Exporter.sender k pk info ⦃ r =>
        ∃ ex, r = .Ok (enc, ex) ∧ ExportOnly k kem ss (bv info.val) ex ⦄) ∧
    (∀ (aead : high.hpke.Aead) (e : error.Error),
      high.hpke.PublicKey.encapsulate pk = ok (.Err e) →
      high.hpke.Sender.new ⟨k, aead⟩ pk info = ok (.Err e) ∧
      high.hpke.Exporter.sender k pk info = ok (.Err e)) ∧
    (∀ (aead : high.hpke.Aead),
      high.hpke.PublicKey.encapsulate pk ⦃ _ => False ⦄div →
      high.hpke.Sender.new ⟨k, aead⟩ pk info ⦃ _ => False ⦄div ∧
      high.hpke.Exporter.sender k pk info ⦃ _ => False ⦄div) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro aead kem ss enc holds hr ha hi hk
    obtain ⟨e, he⟩ := hr.1
    unfold high.hpke.Sender.new
    simp only [he, bind_ok]
    apply WP.spec_bind hk
    rintro _ ⟨sh, rfl, hs⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, high.hpke.Sender.schedule,
      Std.bind_assoc]
    apply WP.spec_bind (schedule_spec _ hr ⟨k, aead⟩ rfl kem ss sh hs info hi ha)
    rintro ⟨s, ex⟩ h
    apply WP.spec_bind (Pₘ := fun sender : high.hpke.Sender => sender = ⟨s, ex⟩)
    · exact (WP.spec_ok _).mpr rfl
    rintro _ rfl
    exact (WP.spec_ok _).mpr ⟨_, rfl, h⟩
  · intro kem ss enc hr hi hk
    obtain ⟨e, he⟩ := hr.1
    unfold high.hpke.Exporter.sender
    simp only [he, bind_ok]
    apply WP.spec_bind hk
    rintro _ ⟨sh, rfl, hs⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind (exporter_schedule_spec _ hr k rfl kem ss sh hs info hi)
    exact fun ex h => (WP.spec_ok _).mpr ⟨ex, rfl, h⟩
  · intro aead e hk
    obtain ⟨_, he⟩ := he
    simp [high.hpke.Sender.new, high.hpke.Exporter.sender, he, hk,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · intro aead hd
    obtain ⟨_, he⟩ := he
    simp [high.hpke.Sender.new, high.hpke.Exporter.sender, he, divergent hd, WP.dspec_div]

theorem sender_new (hr : RunsHmac suite.kdf.hkdf)
    (ha : HpkeAead suite.aead.algorithm holds) (hi : info.length ≤ 2 ^ 56)
    (hk : high.hpke.PublicKey.encapsulate pk ⦃ r =>
      ∃ sh, r = .Ok (enc, sh) ∧ SharedSecretOf kem ss sh ⦄) :
    high.hpke.Sender.new suite pk info ⦃ r =>
      ∃ s, r = .Ok (enc, s) ∧ Ready suite kem ss (bv info.val) holds s.sealing s.exporter ⦄ :=
  (sender_result hr.1 suite.kdf pk info).1 suite.aead hr ha hi hk

/-- Both recipient paths propagate rejection and divergence before scheduling. -/
theorem recipient_result (he : ∃ e, low.entry.Entry.new_secret = ok e) (k : high.hpke.Kdf)
    (sk : high.hpke.PrivateKey) (wire : Slice U8) (info : Slice U8) :
    (∀ (aead : high.hpke.Aead) {kem : high.hpke.Kem} {ss : List Byte}
        {holds : List Byte → kdf.aead.Key → Prop},
      RunsHmac k.hkdf →
      HpkeAead aead.algorithm holds →
      info.length ≤ 2 ^ 56 →
      high.hpke.PrivateKey.decapsulate sk wire ⦃ r =>
        ∃ sh, r = .Ok sh ∧ SharedSecretOf kem ss sh ⦄ →
      high.hpke.Recipient.new ⟨k, aead⟩ sk wire info ⦃ r =>
        ∃ s, r = .Ok s ∧ Ready ⟨k, aead⟩ kem ss (bv info.val) holds s.sealing s.exporter ⦄) ∧
    (∀ {kem : high.hpke.Kem} {ss : List Byte},
      RunsHmac k.hkdf →
      info.length ≤ 2 ^ 56 →
      high.hpke.PrivateKey.decapsulate sk wire ⦃ r =>
        ∃ sh, r = .Ok sh ∧ SharedSecretOf kem ss sh ⦄ →
      high.hpke.Exporter.recipient k sk wire info ⦃ r =>
        ∃ ex, r = .Ok ex ∧ ExportOnly k kem ss (bv info.val) ex ⦄) ∧
    (∀ (aead : high.hpke.Aead) (e : error.Error),
      high.hpke.PrivateKey.decapsulate sk wire = ok (.Err e) →
      high.hpke.Recipient.new ⟨k, aead⟩ sk wire info = ok (.Err e) ∧
      high.hpke.Exporter.recipient k sk wire info = ok (.Err e)) ∧
    (∀ (aead : high.hpke.Aead),
      high.hpke.PrivateKey.decapsulate sk wire ⦃ _ => False ⦄div →
      high.hpke.Recipient.new ⟨k, aead⟩ sk wire info ⦃ _ => False ⦄div ∧
      high.hpke.Exporter.recipient k sk wire info ⦃ _ => False ⦄div) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro aead kem ss holds hr ha hi hk
    obtain ⟨e, he⟩ := hr.1
    unfold high.hpke.Recipient.new
    simp only [he, bind_ok]
    apply WP.spec_bind hk
    rintro _ ⟨sh, rfl, hs⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind (schedule_spec _ hr ⟨k, aead⟩ rfl kem ss sh hs info hi ha)
    rintro ⟨s, ex⟩ h
    exact (WP.spec_ok _).mpr ⟨_, rfl, h⟩
  · intro kem ss hr hi hk
    obtain ⟨e, he⟩ := hr.1
    unfold high.hpke.Exporter.recipient
    simp only [he, bind_ok]
    apply WP.spec_bind hk
    rintro _ ⟨sh, rfl, hs⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind (exporter_schedule_spec _ hr k rfl kem ss sh hs info hi)
    exact fun ex h => (WP.spec_ok _).mpr ⟨ex, rfl, h⟩
  · intro aead e hk
    obtain ⟨_, he⟩ := he
    simp [high.hpke.Recipient.new, high.hpke.Exporter.recipient, he, hk,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · intro aead hd
    obtain ⟨_, he⟩ := he
    simp [high.hpke.Recipient.new, high.hpke.Exporter.recipient, he, divergent hd, WP.dspec_div]

theorem recipient_new (hr : RunsHmac suite.kdf.hkdf)
    (ha : HpkeAead suite.aead.algorithm holds) (hi : info.length ≤ 2 ^ 56)
    (hk : high.hpke.PrivateKey.decapsulate sk wire ⦃ r =>
      ∃ sh, r = .Ok sh ∧ SharedSecretOf kem ss sh ⦄) :
    high.hpke.Recipient.new suite sk wire info ⦃ r =>
      ∃ s, r = .Ok s ∧ Ready suite kem ss (bv info.val) holds s.sealing s.exporter ⦄ :=
  (recipient_result hr.1 suite.kdf sk wire info).1 suite.aead hr ha hi hk

/-- Export-only sender setup preserves the KEM output and derives only an exporter. -/
theorem export_sender (k : high.hpke.Kdf) (hr : RunsHmac k.hkdf) (hi : info.length ≤ 2 ^ 56)
    (hk : high.hpke.PublicKey.encapsulate pk ⦃ r =>
      ∃ sh, r = .Ok (enc, sh) ∧ SharedSecretOf kem ss sh ⦄) :
    high.hpke.Exporter.sender k pk info ⦃ r =>
      ∃ ex, r = .Ok (enc, ex) ∧ ExportOnly k kem ss (bv info.val) ex ⦄ :=
  (sender_result hr.1 k pk info).2.1 hr hi hk

/-- Export-only recipient setup binds the exporter to the decapsulated secret. -/
theorem export_recipient (k : high.hpke.Kdf) (hr : RunsHmac k.hkdf) (hi : info.length ≤ 2 ^ 56)
    (hk : high.hpke.PrivateKey.decapsulate sk wire ⦃ r =>
      ∃ sh, r = .Ok sh ∧ SharedSecretOf kem ss sh ⦄) :
    high.hpke.Exporter.recipient k sk wire info ⦃ r =>
      ∃ ex, r = .Ok ex ∧ ExportOnly k kem ss (bv info.val) ex ⦄ :=
  (recipient_result hr.1 k sk wire info).2.1 hr hi hk

/-- Errors during encapsulation reach both sender entry points unchanged. -/
theorem sender_error (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (e : error.Error) (hk : high.hpke.PublicKey.encapsulate pk = ok (.Err e)) :
    high.hpke.Sender.new suite pk info = ok (.Err e) ∧
    high.hpke.Exporter.sender suite.kdf pk info = ok (.Err e) :=
  (sender_result he suite.kdf pk info).2.2.1 suite.aead e hk

/-- Rejected wire inputs never reach either recipient key schedule. -/
theorem recipient_error (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (e : error.Error) (hk : high.hpke.PrivateKey.decapsulate sk wire = ok (.Err e)) :
    high.hpke.Recipient.new suite sk wire info = ok (.Err e) ∧
    high.hpke.Exporter.recipient suite.kdf sk wire info = ok (.Err e) :=
  (recipient_result he suite.kdf sk wire info).2.2.1 suite.aead e hk

/-! ## Agreement public keys -/

theorem from_encoding (a : high.agreement.Algorithm) (b : Slice U8) (hb : b.length ≤ 133) :
    high.agreement.PublicKey.from_encoding a b ⦃ pk =>
      pk.algorithm = a ∧ high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ out => out = b ⦄ ⦄ := by
  unfold high.agreement.PublicKey.from_encoding low.generic.zeroise.ZeroableRef.new
  simp only [bind_ok]
  apply WP.spec_bind (Array.index_mut_SliceIndexRangeToUsizeSlice (Array.repeat 133#usize 0#u8)
    { «end» := b.len } (by scalar_tac))
  rintro ⟨s, back⟩ ⟨_, hs, hback⟩
  apply WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s b
    (by simp [Slice.length] at hs ⊢; omega))
  rintro _ rfl
  refine (WP.spec_ok _).mpr ⟨rfl, ?_⟩
  unfold high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref
  step as ⟨out, hout, _⟩
  apply Slice.ext
  rw [hout, Array.val_to_slice, hback, List.slice]
  rw [setSlice!_eq _ _ _ (by simpa [Slice.length] using hb)]
  simp

theorem x25519_parse (h : Runs) (b : Slice U8) :
    high.agreement.PublicKey.new .X25519 b ⦃ r =>
      if b.length = 32 then ∃ pk, r = .Ok pk ∧ pk.algorithm = .X25519 ∧
        high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ out => out = b ⦄
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.agreement.PublicKey.new high.agreement.x25519_public_key
  apply WP.spec_bind (try_from_slice_spec h b)
  intro r hr
  split at hr
  · obtain ⟨_, rfl, _⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, ite_eq_left (show b.length = 32 by assumption)]
    apply WP.spec_bind (from_encoding .X25519 b (by omega))
    exact fun pk hp => (WP.spec_ok _).mpr ⟨pk, rfl, hp⟩
  · subst r
    simp [*, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- The normalized encoding is what the agreement operation will read. -/
def Normalized (a : high.agreement.Algorithm) (n : Nat)
    (coords : List U8 → nist.Point) (q : nist.Point) (pk : high.agreement.PublicKey) : Prop :=
  pk.algorithm = a ∧ ∃ u, high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ out => out = u ⦄ ∧
    u.length = n ∧ u.val.head? = some 4#u8 ∧ coords u.val = q

theorem p256_parse (h : Runs) (held : Held) (b : Slice U8) :
    high.agreement.PublicKey.new .ECDH_P256 b ⦃ r =>
      P256.sec1Outcome b.val (Normalized .ECDH_P256 65 (fun u => some (x962Coords u))) r ⦄ := by
  simp only [high.agreement.PublicKey.new, parseNist]
  refine P256.parse_sec1 h held 65#usize (by decide)
    (good := Normalized .ECDH_P256 65 (fun u => some (x962Coords u)))
    (parsePoint .ECDH_P256 mid.p256.PublicKey.from_x962_uncompressed) ?_ b
  intro u
  unfold parsePoint
  apply WP.spec_bind (P256.public_from_x962_spec h u)
  intro r hr
  unfold P256.x962Outcome
  simp only [Slice.length] at hr
  split at hr <;> simp only [*]
  · subst r; simp
  split at hr <;> simp only [*, ↓reduceIte]
  · split at hr <;> simp only [*, ↓reduceIte]
    · split at hr <;> simp only [*, ↓reduceIte]
      · obtain ⟨_, rfl, _⟩ := hr
        apply WP.spec_bind (from_encoding _ u (by simp only [Slice.length]; omega))
        rintro pk ⟨ha, hu⟩
        exact (WP.spec_ok _).mpr ⟨pk, rfl, ha, u, hu, by assumption, by simp_all, rfl⟩
      · subst r; simp
    · subst r; simp
  · subst r; simp

theorem p384_parse (h : Runs) (b : Slice U8) :
    high.agreement.PublicKey.new .ECDH_P384 b ⦃ r =>
      P384.sec1Outcome b.val (Normalized .ECDH_P384 97 (fun u => some (p384Coords u))) r ⦄ := by
  simp only [high.agreement.PublicKey.new, parseNist]
  refine P384.parse_sec1 h 97#usize (by decide)
    (good := Normalized .ECDH_P384 97 (fun u => some (p384Coords u)))
    (parsePoint .ECDH_P384 mid.p384.PublicKey.from_x962_uncompressed) ?_ b
  intro u
  unfold parsePoint
  apply WP.spec_bind (P384.public_from_x962_spec h u)
  intro r hr
  unfold P384.x962Outcome
  simp only [Slice.length] at hr
  split at hr <;> simp only [*]
  · subst r; simp
  split at hr <;> simp only [*, ↓reduceIte]
  · split at hr <;> simp only [*, ↓reduceIte]
    · split at hr <;> simp only [*, ↓reduceIte]
      · obtain ⟨_, rfl, _⟩ := hr
        apply WP.spec_bind (from_encoding _ u (by simp only [Slice.length]; omega))
        rintro pk ⟨ha, hu⟩
        exact (WP.spec_ok _).mpr ⟨pk, rfl, ha, u, hu, by assumption, by simp_all, rfl⟩
      · subst r; simp
    · subst r; simp
  · subst r; simp

theorem p521_parse (h : Runs) (b : Slice U8) :
    high.agreement.PublicKey.new .ECDH_P521 b ⦃ r =>
      P521.sec1Outcome b.val (Normalized .ECDH_P521 133 (fun u => some (p521Coords u))) r ⦄ := by
  simp only [high.agreement.PublicKey.new, parseNist]
  refine P521.parse_sec1 h 133#usize (by decide)
    (good := Normalized .ECDH_P521 133 (fun u => some (p521Coords u)))
    (parsePoint .ECDH_P521 mid.p521.PublicKey.from_x962_uncompressed) ?_ b
  intro u
  unfold parsePoint
  apply WP.spec_bind (P521.public_from_x962_spec h u)
  intro r hr
  unfold P521.x962Outcome
  simp only [Slice.length] at hr
  split at hr <;> simp only [*]
  · subst r; simp
  split at hr <;> simp only [*, ↓reduceIte]
  · split at hr <;> simp only [*, ↓reduceIte]
    · split at hr <;> simp only [*, ↓reduceIte]
      · obtain ⟨_, rfl, _⟩ := hr
        apply WP.spec_bind (from_encoding _ u (by simp only [Slice.length]; omega))
        rintro pk ⟨ha, hu⟩
        exact (WP.spec_ok _).mpr ⟨pk, rfl, ha, u, hu, by assumption, by simp_all, rfl⟩
      · subst r; simp
    · subst r; simp
  · subst r; simp

/-! ## DHKEM -/

/-- The recipient key loader requires the canonical length, even when the
agreement parser alone would accept the point. -/
theorem recipient_length (d : high.hpke.DhKem) (b : Slice U8) (hn : b.len ≠ d.public_len) :
    high.hpke.DhKem.parse d b = ok (.Err (.KeyRejected .WrongLength)) := by
  simp [high.hpke.DhKem.parse, hn, core.convert.IntoFrom.into,
    error.Error.Insts.CoreConvertFromKeyFormatError.from]

theorem recipient_hybrid (d : high.hpke.DhKem) (b : Slice U8) (hn : b.len = d.public_len)
    (hm : d.candidate_mask.isSome) (ht : b.val.head? = some 6#u8 ∨ b.val.head? = some 7#u8) :
    high.hpke.DhKem.parse d b = ok (.Err (.KeyRejected .PointEncoding)) := by
  rcases ht with ht | ht <;>
    simp [high.hpke.DhKem.parse, hn, core.option.Option.is_some, hm, core.slice.Slice.first,
      ht, core.convert.IntoFrom.into, error.Error.Insts.CoreConvertFromKeyFormatError.from] <;> rfl

/-- Pairing a DH private key preserves its cached public key, the algorithm
descriptor and the public encoding returned by the agreement layer. -/
theorem dh_pair (d : high.hpke.DhKem) (k : high.agreement.PrivateKey) (kem : high.hpke.Kem) :
    (do
      let pair ← high.hpke.DhKem.pair d k
      high.hpke.PrivateKey.new kem pair) ⦃ sk =>
        sk.key = .Dh k d ∧ sk.public = ⟨kem, .Dh k.public d⟩ ∧
        high.hpke.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref sk.public =
          high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref k.public ⦄ := by
  simp [high.hpke.DhKem.pair, high.agreement.PrivateKey.public_key,
    high.agreement.PublicKey.Insts.CoreCloneClone.clone, low.generic.zeroise.ZeroableRef.new,
    high.hpke.PrivateKey.new, high.hpke.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref]

/-- A canonical recipient key is accepted exactly when agreement accepts it. -/
theorem recipient_parse (d : high.hpke.DhKem) (b : Slice U8) (hn : b.len = d.public_len)
    (canonical : d.candidate_mask.isSome → b.val.head? = some 4#u8)
    (p : core.result.Result high.agreement.PublicKey error.Error → Prop)
    (hp : high.agreement.PublicKey.new d.agreement b ⦃ r => p r ⦄) :
    high.hpke.DhKem.parse d b ⦃ r => ∃ x, p x ∧
      r = match x with
        | .Ok pk => .Ok (.Dh pk d)
        | .Err e => .Err e ⦄ := by
  have go : (do
      let r ← high.agreement.PublicKey.new d.agreement b
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue val =>
        let zr ← low.generic.zeroise.ZeroableRef.new d
        ok (core.result.Result.Ok (high.hpke.Encap.Dh val zr))
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          high.hpke.Encap (core.convert.FromSame error.Error) residual) ⦃ r => ∃ x, p x ∧
      r = match x with
        | .Ok pk => .Ok (.Dh pk d)
        | .Err e => .Err e ⦄ := by
    apply WP.spec_bind hp
    intro x hx
    cases x <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      low.generic.zeroise.ZeroableRef.new, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok] <;> exact ⟨_, hx, rfl⟩
  by_cases hm : d.candidate_mask.isSome
  · simp only [high.hpke.DhKem.parse, hn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      core.option.Option.is_some, hm, core.slice.Slice.first, canonical hm, bind_ok]
    exact go
  · simp [high.hpke.DhKem.parse, hn, core.option.Option.is_some, hm]
    exact go

/-- Decapsulation runs agreement on the normalized encoding. The transcript
uses the original bytes, including the prefix and original coordinate count. -/
theorem dh_decap_result (d : high.hpke.DhKem) (hr : RunsHmac d.kdf)
    (k : high.agreement.PrivateKey) (pub : high.hpke.PublicKey) (hw : wire.length ≤ 2 ^ 56) :
    (∀ (peer : high.agreement.PublicKey) (normalized raw own : Slice U8)
        (secret : high.agreement.SharedSecret),
      high.agreement.PublicKey.new d.agreement wire ⦃ r => r = .Ok peer ⦄ →
      high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref peer ⦃ b => b = normalized ⦄ →
      high.agreement.PrivateKey.agree k normalized ⦃ r => r = .Ok secret ⦄ →
      high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref secret ⦃ b => b = raw ⦄ →
      high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref k.public ⦃ b => b = own ⦄ →
      raw.length ≤ 2 ^ 56 →
      own.length ≤ 2 ^ 56 →
      high.hpke.PrivateKey.decapsulate ⟨.Dh k d, pub⟩ wire ⦃ r =>
        ∃ sh, r = .Ok sh ∧ SharedSecretOf pub.kem
          (extractAndExpand (hmacOf d.kdf) (tagLen d.kdf) pub.kem.id.val (bv raw.val)
            (bv wire.val ++ bv own.val)) sh ⦄) ∧
    (∀ e, high.agreement.PublicKey.new d.agreement wire = ok (.Err e) →
      high.hpke.PrivateKey.decapsulate ⟨.Dh k d, pub⟩ wire = ok (.Err e)) := by
  constructor
  · intro peer normalized raw own secret hp hn ha hs ho hraw hown
    simp only [high.hpke.PrivateKey.decapsulate, high.hpke.PrivateKey.kem, high.hpke.PublicKey.impl.kem,
      low.generic.zeroise.ZeroableRef.get, bind_ok]
    apply WP.spec_bind hp
    rintro _ rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind hn
    rintro _ rfl
    apply WP.spec_bind ha
    rintro _ rfl
    simp only [bind_ok, high.agreement.PrivateKey.public_key]
    apply WP.spec_bind hs
    rintro _ rfl
    apply WP.spec_bind ho
    rintro _ rfl
    apply WP.spec_bind (shared_secret_dh_spec _ hr _ _ _ _ hraw hw hown)
    exact fun sh h => (WP.spec_ok _).mpr ⟨sh, rfl, h⟩
  · intro e hp
    simp [high.hpke.PrivateKey.decapsulate, high.hpke.PrivateKey.kem, high.hpke.PublicKey.impl.kem,
      low.generic.zeroise.ZeroableRef.get, hp, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem dh_decap (d : high.hpke.DhKem) (hr : RunsHmac d.kdf)
    (k : high.agreement.PrivateKey) (pub : high.hpke.PublicKey)
    (peer : high.agreement.PublicKey) (normalized raw own : Slice U8)
    (secret : high.agreement.SharedSecret)
    (hp : high.agreement.PublicKey.new d.agreement wire ⦃ r => r = .Ok peer ⦄)
    (hn : high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref peer ⦃ b => b = normalized ⦄)
    (ha : high.agreement.PrivateKey.agree k normalized ⦃ r => r = .Ok secret ⦄)
    (hs : high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref secret ⦃ b => b = raw ⦄)
    (ho : high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref k.public ⦃ b => b = own ⦄)
    (hraw : raw.length ≤ 2 ^ 56) (hw : wire.length ≤ 2 ^ 56) (hown : own.length ≤ 2 ^ 56) :
    high.hpke.PrivateKey.decapsulate ⟨.Dh k d, pub⟩ wire ⦃ r =>
      ∃ sh, r = .Ok sh ∧ SharedSecretOf pub.kem
        (extractAndExpand (hmacOf d.kdf) (tagLen d.kdf) pub.kem.id.val (bv raw.val)
          (bv wire.val ++ bv own.val)) sh ⦄ :=
  (dh_decap_result (wire := wire) d hr k pub hw).1 peer normalized raw own secret hp hn ha hs ho hraw hown

theorem dh_encap_result (d : high.hpke.DhKem) (hr : RunsHmac d.kdf)
    (peer : high.agreement.PublicKey) (remote : Slice U8)
    (hp : high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref peer ⦃ b => b = remote ⦄)
    (hrm : remote.length ≤ 2 ^ 56) :
    (∀ (k : high.agreement.PrivateKey) (own raw : Slice U8) (secret : high.agreement.SharedSecret),
      high.agreement.PrivateKey.generate d.agreement ⦃ r => r = .Ok k ⦄ →
      high.agreement.PrivateKey.agree k remote ⦃ r => r = .Ok secret ⦄ →
      high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref secret ⦃ b => b = raw ⦄ →
      high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref k.public ⦃ b => b = own ⦄ →
      raw.length ≤ 2 ^ 56 →
      own.length ≤ 2 ^ 56 →
      high.hpke.PublicKey.encapsulate ⟨kem, .Dh peer d⟩ ⦃ r =>
        ∃ sh, r = .Ok (.Dh k.public, sh) ∧ SharedSecretOf kem
          (extractAndExpand (hmacOf d.kdf) (tagLen d.kdf) kem.id.val (bv raw.val)
            (bv own.val ++ bv remote.val)) sh ⦄) ∧
    (∀ e, high.agreement.PrivateKey.generate d.agreement = ok (.Err e) →
      high.hpke.PublicKey.encapsulate ⟨kem, .Dh peer d⟩ = ok (.Err e)) := by
  constructor
  · intro k own raw secret hg ha hs ho hraw hown
    simp only [high.hpke.PublicKey.encapsulate, high.hpke.PublicKey.impl.kem,
      low.generic.zeroise.ZeroableRef.get, bind_ok]
    apply WP.spec_bind hg
    rintro _ rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, high.hpke.PublicKey.encapsulate_dh,
      high.hpke.PublicKey.impl.kem, low.generic.zeroise.ZeroableRef.get]
    apply WP.spec_bind hp
    rintro _ rfl
    apply WP.spec_bind ha
    rintro _ rfl
    simp only [bind_ok, high.agreement.PrivateKey.public_key]
    apply WP.spec_bind hs
    rintro _ rfl
    apply WP.spec_bind ho
    rintro _ rfl
    apply WP.spec_bind (shared_secret_dh_spec _ hr _ _ _ _ hraw hown hrm)
    intro sh h
    simp only [high.agreement.PublicKey.Insts.CoreCloneClone.clone, bind_ok, WP.spec_ok]
    exact ⟨sh, rfl, h⟩
  · intro e hg
    simp [high.hpke.PublicKey.encapsulate, high.hpke.PublicKey.impl.kem,
      low.generic.zeroise.ZeroableRef.get, hg, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem dh_encap (d : high.hpke.DhKem) (hr : RunsHmac d.kdf)
    (k : high.agreement.PrivateKey) (peer : high.agreement.PublicKey)
    (own raw remote : Slice U8) (secret : high.agreement.SharedSecret)
    (hg : high.agreement.PrivateKey.generate d.agreement ⦃ r => r = .Ok k ⦄)
    (hp : high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref peer ⦃ b => b = remote ⦄)
    (ha : high.agreement.PrivateKey.agree k remote ⦃ r => r = .Ok secret ⦄)
    (hs : high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref secret ⦃ b => b = raw ⦄)
    (ho : high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref k.public ⦃ b => b = own ⦄)
    (hraw : raw.length ≤ 2 ^ 56) (hown : own.length ≤ 2 ^ 56) (hrm : remote.length ≤ 2 ^ 56) :
    high.hpke.PublicKey.encapsulate ⟨kem, .Dh peer d⟩ ⦃ r =>
      ∃ sh, r = .Ok (.Dh k.public, sh) ∧ SharedSecretOf kem
        (extractAndExpand (hmacOf d.kdf) (tagLen d.kdf) kem.id.val (bv raw.val)
          (bv own.val ++ bv remote.val)) sh ⦄ :=
  (dh_encap_result (kem := kem) d hr peer remote hp hrm).1 k own raw secret hg ha hs ho hraw hown

/-! ## Concrete post-quantum dispatch -/

/-- The model keeps a live key of the precise KEM inside each handle.
The Rust wrapper match supplies the link to the translated HPKE code. -/
inductive PublicHandle : (A : high.kem.Impl) → high.kem.Impl.EncapsulationKey A → high.hpke.Encap → Prop where
  | ml512 k : PublicHandle (MlKemApi.alg .ML_KEM_512) k (.MlKem512 k)
  | ml768 k : PublicHandle (MlKemApi.alg .ML_KEM_768) k (.MlKem768 k)
  | ml1024 k : PublicHandle (MlKemApi.alg .ML_KEM_1024) k (.MlKem1024 k)
  | xwing k : PublicHandle XWingApi.xwing k (.XWing k)

inductive PrivateHandle : (A : high.kem.Impl) → high.kem.Impl.DecapsulationKey A → high.hpke.Decap → Prop where
  | ml512 k : PrivateHandle (MlKemApi.alg .ML_KEM_512) k (.MlKem512 k)
  | ml768 k : PrivateHandle (MlKemApi.alg .ML_KEM_768) k (.MlKem768 k)
  | ml1024 k : PrivateHandle (MlKemApi.alg .ML_KEM_1024) k (.MlKem1024 k)
  | xwing k : PrivateHandle XWingApi.xwing k (.XWing k)

variable {A : high.kem.Impl} {ek : high.kem.Impl.EncapsulationKey A}
  {dk : high.kem.Impl.DecapsulationKey A} {sender : high.hpke.Encap} {recipient : high.hpke.Decap}

theorem pq_public (h : PublicHandle A ek sender) :
    high.hpke.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref ⟨kem, sender⟩ =
      high.kem.EncapsulationKey.Insts.CoreConvertAsRefSliceU8.as_ref A.inst ek := by cases h <;> rfl

theorem pq_ciphertext (b : Slice U8) :
    high.hpke.Enc.kem b = ok (.Kem b) ∧
    high.hpke.EncapsulatedKey.Insts.CoreConvertAsRefSliceU8.as_ref (.Kem b) = ok b :=
  by
    simp [high.hpke.Enc.kem, core.convert.IntoFrom.into, BoxSlice.Insts.CoreConvertFromShared0Slice.from,
      high.hpke.EncapsulatedKey.Insts.CoreConvertAsRefSliceU8.as_ref]

theorem pq_encap_result (h : PublicHandle A ek sender) :
    (∀ (ct raw : Slice U8),
      raw.length ≤ 64 →
      high.kem.EncapsulationKey.encapsulate A.inst ek ⦃ r =>
        ∃ c s, r = .Ok (c, s) ∧ high.kem.Ciphertext.Insts.CoreConvertAsRefSliceU8.as_ref A.inst c ⦃ b => b = ct ⦄ ∧
          high.kem.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref A.inst s ⦃ b => b = raw ⦄ ⦄ →
      high.hpke.PublicKey.encapsulate ⟨kem, sender⟩ ⦃ r =>
        ∃ sh, r = .Ok (.Kem ct, sh) ∧ SharedSecretOf kem (bv raw.val) sh ⦄) ∧
    (high.kem.EncapsulationKey.encapsulate A.inst ek ⦃ _ => False ⦄div →
      high.hpke.PublicKey.encapsulate ⟨kem, sender⟩ ⦃ _ => False ⦄div) ∧
    (∀ e, high.kem.EncapsulationKey.encapsulate A.inst ek ⦃ r => r = .Err e ⦄ →
      high.hpke.PublicKey.encapsulate ⟨kem, sender⟩ ⦃ r => r = .Err e ⦄) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ct raw hr hk
    have hp : encap A ek kem ⦃ r =>
        ∃ sh, r = .Ok (.Kem ct, sh) ∧ SharedSecretOf kem (bv raw.val) sh ⦄ := by
      unfold encap
      apply WP.spec_bind hk
      rintro _ ⟨c, s, rfl, hc, hs⟩
      apply WP.spec_bind hc
      rintro _ rfl
      apply WP.spec_bind hs
      rintro _ rfl
      apply WP.spec_bind (shared_secret_kem_spec kem _ hr)
      exact fun sh hsh => (WP.spec_ok _).mpr ⟨sh, rfl, hsh⟩
    cases h <;>
      simp only [high.hpke.PublicKey.encapsulate, high.hpke.PublicKey.impl.kem,
        low.generic.zeroise.ZeroableRef.get, bind_ok] <;>
      apply WP.spec_bind hp <;>
      rintro _ ⟨sh, rfl, hsh⟩ <;>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] <;>
      exact (WP.spec_ok _).mpr ⟨sh, rfl, hsh⟩
  · intro hd
    have hp : setup.encap A ek kem ⦃ _ => False ⦄div := WP.dspec_bind hd (fun _ hf => hf.elim)
    cases h <;> simp only [high.hpke.PublicKey.encapsulate, high.hpke.PublicKey.impl.kem,
      low.generic.zeroise.ZeroableRef.get, bind_ok, divergent hp, bind_div, WP.dspec_div]
  · intro e he
    have hp : encap A ek kem ⦃ r => r = .Err e ⦄ := by
      unfold encap
      apply WP.spec_bind he
      rintro _ rfl
      exact (WP.spec_ok _).mpr rfl
    cases h <;>
      simp only [high.hpke.PublicKey.encapsulate, high.hpke.PublicKey.impl.kem,
        low.generic.zeroise.ZeroableRef.get, bind_ok] <;>
      apply WP.spec_bind hp <;>
      rintro _ rfl <;>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem pq_encap (h : PublicHandle A ek sender) (ct raw : Slice U8) (hr : raw.length ≤ 64)
    (hk : high.kem.EncapsulationKey.encapsulate A.inst ek ⦃ r =>
      ∃ c s, r = .Ok (c, s) ∧ high.kem.Ciphertext.Insts.CoreConvertAsRefSliceU8.as_ref A.inst c ⦃ b => b = ct ⦄ ∧
        high.kem.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref A.inst s ⦃ b => b = raw ⦄ ⦄) :
    high.hpke.PublicKey.encapsulate ⟨kem, sender⟩ ⦃ r =>
      ∃ sh, r = .Ok (.Kem ct, sh) ∧ SharedSecretOf kem (bv raw.val) sh ⦄ :=
  (pq_encap_result (kem := kem) h).1 ct raw hr hk

theorem pq_decap_result (h : PrivateHandle A dk recipient) (pub : high.hpke.PublicKey) :
    (∀ (raw : Slice U8),
      raw.length ≤ 64 →
      high.kem.Ciphertext.new A.inst wire ⦃ r =>
        ∃ c, r = .Ok c ∧ high.kem.DecapsulationKey.decapsulate A.inst dk c ⦃ s =>
          high.kem.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref A.inst s ⦃ b => b = raw ⦄ ⦄ ⦄ →
      high.hpke.PrivateKey.decapsulate ⟨recipient, pub⟩ wire ⦃ r =>
        ∃ sh, r = .Ok sh ∧ SharedSecretOf pub.kem (bv raw.val) sh ⦄) ∧
    (high.kem.Ciphertext.new A.inst wire ⦃ r => r = .Err .WrongLength ⦄ →
      high.hpke.PrivateKey.decapsulate ⟨recipient, pub⟩ wire ⦃ r =>
        r = .Err (.KeyRejected .WrongLength) ⦄) := by
  constructor
  · intro raw hr hk
    simp only [high.hpke.PrivateKey.decapsulate, high.hpke.PrivateKey.kem, high.hpke.PublicKey.impl.kem,
      low.generic.zeroise.ZeroableRef.get, bind_ok]
    suffices decap A dk pub.kem wire ⦃ r =>
        ∃ sh, r = .Ok sh ∧ SharedSecretOf pub.kem (bv raw.val) sh ⦄ by cases h <;> exact this
    unfold decap
    apply WP.spec_bind hk
    rintro _ ⟨c, rfl, hc⟩
    apply WP.spec_bind hc
    intro s hs
    apply WP.spec_bind hs
    rintro _ rfl
    apply WP.spec_bind (shared_secret_kem_spec pub.kem _ hr)
    exact fun sh hsh => (WP.spec_ok _).mpr ⟨sh, rfl, hsh⟩
  · intro hk
    simp only [high.hpke.PrivateKey.decapsulate, high.hpke.PrivateKey.kem, high.hpke.PublicKey.impl.kem,
      low.generic.zeroise.ZeroableRef.get, bind_ok]
    suffices decap A dk pub.kem wire ⦃ r => r = .Err (.KeyRejected .WrongLength) ⦄ by
      cases h <;> exact this
    unfold decap
    apply WP.spec_bind hk
    rintro _ rfl
    exact (WP.spec_ok _).mpr rfl

theorem pq_decap (h : PrivateHandle A dk recipient) (pub : high.hpke.PublicKey)
    (raw : Slice U8) (hr : raw.length ≤ 64)
    (hk : high.kem.Ciphertext.new A.inst wire ⦃ r =>
      ∃ c, r = .Ok c ∧ high.kem.DecapsulationKey.decapsulate A.inst dk c ⦃ s =>
        high.kem.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref A.inst s ⦃ b => b = raw ⦄ ⦄ ⦄) :
    high.hpke.PrivateKey.decapsulate ⟨recipient, pub⟩ wire ⦃ r =>
      ∃ sh, r = .Ok sh ∧ SharedSecretOf pub.kem (bv raw.val) sh ⦄ :=
  (pq_decap_result (wire := wire) h pub).1 raw hr hk

theorem pq_bad_length (h : PrivateHandle A dk recipient) (pub : high.hpke.PublicKey)
    (hk : high.kem.Ciphertext.new A.inst wire ⦃ r => r = .Err .WrongLength ⦄) :
    high.hpke.PrivateKey.decapsulate ⟨recipient, pub⟩ wire ⦃ r =>
      r = .Err (.KeyRejected .WrongLength) ⦄ :=
  (pq_decap_result (wire := wire) h pub).2 hk

/-! ## Private key serialization -/

def Encodes (p : List U8 → Prop) (b : high.hpke.PrivateKeyBytes) : Prop :=
  high.hpke.PrivateKeyBytes.Insts.CoreConvertAsRefSliceU8.as_ref b ⦃ out => p out.val ⦄

theorem private_bytes (b : Slice U8) (hb : b.length ≤ 66) :
    high.signature.Buffer.from_slice 66#usize b ⦃ out => Encodes (· = b.val) out ⦄ := by
  unfold high.signature.Buffer.from_slice high.signature.Buffer.new
  simp only [bind_ok]
  apply WP.spec_bind (Array.index_mut_SliceIndexRangeToUsizeSlice (Array.repeat 66#usize 0#u8)
    { «end» := b.len } (by scalar_tac))
  rintro ⟨s, back⟩ ⟨_, hs, hback⟩
  apply WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s b
    (by simp [Slice.length] at hs ⊢; omega))
  rintro _ rfl
  simp only [WP.spec_ok, Encodes, high.hpke.PrivateKeyBytes.Insts.CoreConvertAsRefSliceU8.as_ref]
  apply WP.spec_mono (buffer_as_ref_spec _ (by simpa using hb))
  intro out hout
  rw [hout, hback, setSlice!_eq _ _ _ (by simpa [Slice.length] using hb)]
  simp

theorem pq_seed (he : ∃ e, low.entry.Entry.new_secret = ok e) (h : PrivateHandle A dk recipient)
    (pub : high.hpke.PublicKey) (b : Slice U8) (hb : b.length ≤ 66)
    (hk : high.kem.DecapsulationKey.to_seed A.inst dk ⦃ r =>
      ∃ seed, r = some seed ∧ high.kem.Seed.Insts.CoreConvertAsRefSliceU8.as_ref A.inst seed ⦃ out => out = b ⦄ ⦄) :
    high.hpke.PrivateKey.to_bytes ⟨recipient, pub⟩ ⦃ out => Encodes (· = b.val) out ⦄ := by
  obtain ⟨_, he⟩ := he
  simp only [high.hpke.PrivateKey.to_bytes, he, bind_ok]
  suffices serialize A dk ⦃ out => Encodes (· = b.val) out ⦄ by cases h <;> exact this
  unfold serialize
  apply WP.spec_bind hk
  rintro _ ⟨seed, rfl, hs⟩
  simp only [bind_ok]
  apply WP.spec_bind hs
  rintro _ rfl
  exact private_bytes _ hb

/-- ML-KEM HPKE serializes the 64-byte seed retained by `from_seed` and
`generate`, never the expanded decapsulation key. -/
theorem mlkem_seed (h : Runs) (held : low.entry.Entry.assert_secret_held = ok ()) (ps : Spec.MLKEM.ParameterSet)
    (key : high.kem.Impl.DecapsulationKey (MlKemApi.alg ps))
    (hh : PrivateHandle (MlKemApi.alg ps) key recipient) (pub : high.hpke.PublicKey)
    (kept : key.seed.held ≠ 0#u64) :
    high.hpke.PrivateKey.to_bytes ⟨recipient, pub⟩ ⦃ out => Encodes (· = key.seed.bytes.val) out ⦄ := by
  rw [← Array.val_to_slice key.seed.bytes]
  apply pq_seed h.1 hh pub key.seed.bytes.to_slice (by simp)
  apply WP.spec_mono (MlKemApi.to_seed_spec h held ps key)
  intro opt ho
  rw [ite_eq_right kept] at ho
  exact ⟨key.seed.bytes, ho, (WP.spec_ok _).mpr rfl⟩

/-- X-Wing retains the 32-byte input to its expansion. -/
theorem xwing_seed (h : Runs) (held : low.entry.Entry.assert_secret_held = ok ())
    (key : high.kem.Impl.DecapsulationKey XWingApi.xwing)
    (pub : high.hpke.PublicKey) (kept : key.seed.held ≠ 0#u64) :
    high.hpke.PrivateKey.to_bytes ⟨.XWing key, pub⟩ ⦃ out => Encodes (· = key.seed.bytes.val) out ⦄ := by
  rw [← Array.val_to_slice key.seed.bytes]
  apply pq_seed h.1 (.xwing key) pub key.seed.bytes.to_slice (by simp)
  unfold high.kem.DecapsulationKey.to_seed
  rw [ite_eq_right kept]
  step with new_secret_spec h
  simp only [held, mid.mlkem.FixedArray.array, bind_ok]
  exact (WP.spec_ok _).mpr ⟨key.seed.bytes, rfl, (WP.spec_ok _).mpr rfl⟩

/-- The concrete ciphertext parsers, including the exact wire lengths, feed
the same HPKE error path. -/
theorem mlkem_bad_length (ps : Spec.MLKEM.ParameterSet)
    (key : high.kem.Impl.DecapsulationKey (MlKemApi.alg ps))
    (hh : PrivateHandle (MlKemApi.alg ps) key recipient) (pub : high.hpke.PublicKey)
    (hn : wire.length ≠ 32 * (Spec.MLKEM.dᵤ ps * Spec.MLKEM.k ps + Spec.MLKEM.dᵥ ps)) :
    high.hpke.PrivateKey.decapsulate ⟨recipient, pub⟩ wire ⦃ r =>
      r = .Err (.KeyRejected .WrongLength) ⦄ := by
  apply pq_bad_length hh
  simpa only [ite_eq_right hn] using MlKemApi.ciphertext_new_spec ps wire

theorem xwing_bad_length (key : high.kem.Impl.DecapsulationKey XWingApi.xwing)
    (pub : high.hpke.PublicKey) (hn : wire.length ≠ 1120) :
    high.hpke.PrivateKey.decapsulate ⟨.XWing key, pub⟩ wire ⦃ r =>
      r = .Err (.KeyRejected .WrongLength) ⦄ := by
  apply pq_bad_length (.xwing key)
  simpa only [ite_eq_right hn] using XWing.ciphertext_new XWingApi.mlkem wire

/-- The serialized scalar is little-endian on X25519 and big-endian on NIST curves. -/
def ScalarOf (k : high.agreement.Private) (b : List U8) : Prop :=
  match k with
  | .X25519 x => b.length = 32 ∧ leNat b = wordsNat x.key.val
  | .P256 x => b.length = 32 ∧ beNat b = wordsNat x.key.scalar.val
  | .P384 x => b.length = 48 ∧ beNat b = wordsNat x.key.scalar.val
  | .P521 x => b.length = 66 ∧ beNat b = P521.scNat x.key.scalar

def HpkeScalar (k : high.agreement.Private) : Prop :=
  match k with
  | .P521 x => P521.scNat x.key.scalar < n521
  | _ => True

private theorem copy_scalar {n : Usize} (hn : n.val ≤ 66)
    (src : Result (Std.Array U8 n)) (p : List U8 → Prop) (h : src ⦃ a => p a.val ⦄) :
    (do
      let (o, back) ← core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        (Array.repeat 66#usize 0#u8).to_slice ⟨n⟩
      match o with
      | none => ok (core.result.Result.Err error.Error.WrongLength, back none)
      | some s =>
        let a ← src
        let b ← lift a.to_slice
        let v ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s b
        ok (core.result.Result.Ok v, back (some v))) ⦃ r =>
          ∃ b, r.1 = .Ok b ∧ b.length ≤ 66 ∧ r.2.length = 66 ∧
            r.2.val.take b.length = b.val ∧ p b.val ⦄ := by
  have bound : n.val ≤ (Array.repeat 66#usize 0#u8).to_slice.length := by simpa using hn
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeToUsizeSlice.get_mut,
    bound, ↓reduceIte, bind_ok, lift]
  apply WP.spec_bind h
  intro a ha
  step as ⟨s, hs⟩
  subst s
  refine ⟨_, rfl, by simpa using hn, ?_, ?_, by simpa using ha⟩
  · simp [Slice.length]
  · have ht := take_setSlice! (Array.repeat 66#usize 0#u8).val a.val 0 (by simpa using hn)
    simpa [Slice.length] using ht

theorem scalar_bytes (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (held : low.entry.Entry.assert_secret_held = ok ()) (k : high.agreement.PrivateKey)
    (hk : HpkeScalar k.private) :
    high.agreement.PrivateKey.to_scalar k ⦃ s =>
      high.agreement.Scalar.Insts.CoreConvertAsRefSliceU8.as_ref s ⦃ b =>
        b.length ≤ 66 ∧ ScalarOf k.private b.val ⦄ ⦄ := by
  obtain ⟨_, he⟩ := he
  simp only [high.agreement.PrivateKey.to_scalar, he, held, bind_ok, high.signature.Buffer.write,
    high.signature.Buffer.new, lift, Array.to_slice_mut]
  have hw : (match k.private with
    | .X25519 x => high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.encode_scalar x.key
    | .P256 x => high.curve.P256.Insts.RindHighAgreementAgreePrivateKey.encode_scalar x.key
    | .P384 x => high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.encode_scalar x.key
    | .P521 x => high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.encode_scalar x.key) (Array.repeat 66#usize 0#u8).to_slice ⦃ r =>
      ∃ b, r.1 = .Ok b ∧ b.length ≤ 66 ∧ r.2.length = 66 ∧
        r.2.val.take b.length = b.val ∧ ScalarOf k.private b.val ⦄ := by
    cases hkey : k.private <;> rw [hkey] at hk
    · rename_i x
      exact copy_scalar (n := 32#usize) (by decide) _ _ (WP.spec_mono (u64x4_to_le_spec x.key)
        fun a ha => ⟨a.property, ha⟩)
    · rename_i x
      simp only [high.curve.P256.Insts.RindHighAgreementAgreePrivateKey.encode_scalar, mid.p256.Scalar.BYTES]
      exact copy_scalar (n := 32#usize) (by decide) _ (ScalarOf (.P256 x)) (WP.spec_mono (P256.u64x4_to_be_spec x.key.scalar)
        fun a ha => ⟨a.property, ha⟩)
    · rename_i x
      simp only [high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.encode_scalar, mid.p384.Scalar.BYTES]
      exact copy_scalar (n := 48#usize) (by decide) _ (ScalarOf (.P384 x)) (WP.spec_mono (P384.u64x6_to_be_spec x.key.scalar)
        fun a ha => ⟨a.property, ha⟩)
    · rename_i x
      simp only [high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.encode_scalar, mid.p521.Scalar.BYTES]
      exact copy_scalar (n := 66#usize) (by decide) _ (ScalarOf (.P521 x)) (WP.spec_mono (P521.scalar_as_bytes_spec x.key.scalar hk)
        fun a ha => ⟨a.property, ha⟩)
  apply WP.spec_bind (Pₘ := fun r : core.result.Result (high.signature.Buffer 66#usize) error.Error =>
    ∃ buf, r = .Ok buf ∧ buf.len.val ≤ 66 ∧ ScalarOf k.private (buf.bytes.val.take buf.len.val))
  · cases hkey : k.private <;> rw [hkey] at hw <;>
      apply WP.spec_bind hw <;> rintro ⟨r, out⟩ ⟨b, hb, hlen, hout, hval, hp⟩ <;>
      simp only at hb hout hval <;> subst r <;>
      refine (WP.spec_ok _).mpr ⟨_, rfl, hlen, ?_⟩ <;>
      simpa only [Array.from_slice, hout, show (66#usize).val = 66 by rfl, ↓reduceDIte, Array.from_val, Slice.len_val, hval] using hp
  rintro _ ⟨buf, rfl, hlen, hp⟩
  apply (WP.spec_ok _).mpr
  apply WP.spec_mono (buffer_as_ref_spec buf hlen)
  intro b hb
  rw [hb]
  exact ⟨by simp [Slice.length, hb], hp⟩

theorem dh_private (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (held : low.entry.Entry.assert_secret_held = ok ()) (k : high.agreement.PrivateKey)
    (hk : HpkeScalar k.private) (d : high.hpke.DhKem) (pub : high.hpke.PublicKey) :
    high.hpke.PrivateKey.to_bytes ⟨.Dh k d, pub⟩ ⦃ out => Encodes (ScalarOf k.private) out ⦄ := by
  obtain ⟨e, hentry⟩ := he
  simp only [high.hpke.PrivateKey.to_bytes, hentry, bind_ok, high.hpke.PrivateKeyBytes.new]
  apply WP.spec_bind (scalar_bytes ⟨e, hentry⟩ held k hk)
  intro s hs
  apply WP.spec_bind hs
  rintro b ⟨hb, hp⟩
  apply WP.spec_bind (private_bytes b hb)
  intro out hout
  exact (WP.spec_ok _).mpr (WP.spec_mono hout fun _ h => h ▸ hp)

/-! ## The first message and export -/

def suiteId (s : high.hpke.Suite) (k : high.hpke.Kem) :=
  hpkeSuiteId k.id.val s.kdf.id.val s.aead.id.val

def firstKey (s : high.hpke.Suite) (k : high.hpke.Kem) (ss info : List Byte) :=
  scheduleKey (hmacOf s.kdf.hkdf) (tagLen s.kdf.hkdf) (suiteId s k) ss info
    (symmetric.aead.Algorithm.key_len s.aead.algorithm).val

def firstNonce (s : high.hpke.Suite) (k : high.hpke.Kem) (ss info : List Byte) :=
  computeNonce (scheduleBaseNonce (hmacOf s.kdf.hkdf) (tagLen s.kdf.hkdf) (suiteId s k) ss info 12)
    (U64.bv 0#u64)

theorem first_seal (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (s : high.hpke.Sender) (h : Ready suite kem ss (bv info.val) holds s.sealing s.exporter)
    (aad : Slice U8) (buf : alloc.vec.Vec U8) (room : buf.length + 16 ≤ Usize.max)
    {encrypt : List Byte → List Byte → List Byte → List Byte → List Byte × List Byte}
    {decrypt : List Byte → List Byte → List Byte → List Byte → List Byte → List Byte × Bool}
    {limit : Nat → Prop}
    (hc : ∀ key k, holds key k → Cipher key k buf.length (fun len => aad.length < 2 ^ 63 ∧ Seals aad len)
      (encrypt key) (decrypt key) limit)
    [Decidable (limit aad.length)] :
    high.hpke.Sender.seal_in_place_append_tag VecAsMut VecExtend s aad buf ⦃ r =>
      if limit aad.length then r = (.Err .WrongLength, s, buf)
      else ∃ next : U64, next.val = 1 ∧ r.1 = .Ok () ∧
        r.2.1 = {s with sealing := {s.sealing with seq := next}} ∧
        r.2.2.length = buf.length + 16 ∧
        (bv (r.2.2.val.take buf.length), bv (r.2.2.val.drop buf.length)) =
          encrypt (firstKey suite kem ss (bv info.val)) (firstNonce suite kem ss (bv info.val))
            (bv aad.val) (bv buf.val) ⦄ := by
  obtain ⟨hk, hn, hz, _⟩ := h
  have hzero : (0#u64).val = 0 := rfl
  simpa only [hz, hn, hzero, show 0 < 2^64 - 1 by decide, ↓reduceIte, Nat.zero_add, firstKey, firstNonce, suiteId]
    using sender_seal_spec he s _ aad buf room (hc _ _ hk)

theorem first_open (he : ∃ e, low.entry.Entry.new_secret = ok e) (held : Held)
    (s : high.hpke.Recipient) (h : Ready suite kem ss (bv info.val) holds s.sealing s.exporter)
    (aad buf : Slice U8) {encrypt : List Byte → List Byte → List Byte → List Byte → List Byte × List Byte}
    {decrypt : List Byte → List Byte → List Byte → List Byte → List Byte → List Byte × Bool}
    {limit : Nat → Prop}
    (hc : ∀ key k, holds key k → Cipher key k (buf.length - 16) (fun len => aad.length < 2 ^ 63 ∧ Opens aad len)
      (encrypt key) (decrypt key) limit)
    [Decidable (limit aad.length)] :
    high.hpke.Recipient.open_in_place s aad buf ⦃ r =>
      if buf.length < 16 then r.1 = .Err .DecryptFailed ∧ r.2.2 = s else
      if limit aad.length then r.1 = .Err .WrongLength ∧ r.2.2 = s else
      let out := decrypt (firstKey suite kem ss (bv info.val)) (firstNonce suite kem ss (bv info.val))
        (bv aad.val) (bv (buf.val.take (buf.length - 16))) (bv (buf.val.drop (buf.length - 16)))
      if out.2 then ∃ pt next, r.1 = .Ok pt ∧ bv pt.val = out.1 ∧
        r.2.2 = {s with sealing := {s.sealing with seq := next}} ∧ next.val = 1
      else r.1 = .Err .DecryptFailed ∧ r.2.2 = s ⦄ := by
  obtain ⟨hk, hn, hz, _⟩ := h
  have hzero : (0#u64).val = 0 := rfl
  have hop := recipient_open_spec he held s _ aad buf (hc _ _ hk)
  simp only [hz, hn, hzero, show 0 < 2^64 - 1 by decide, ↓reduceIte, Nat.zero_add] at hop
  exact hop

def Exported (k : high.hpke.Kdf) (sid ss info : List Byte) (ctx out : Slice U8)
    (r : core.result.Result Unit kdf.error.Error × Slice U8) : Prop :=
  let a := k.hkdf
  if out.length ≤ 255 * tagLen a then
    r.1 = .Ok () ∧ r.2.length = out.length ∧
      bv r.2.val = secretExport (hmacOf a) (tagLen a) sid
        (scheduleExporterSecret (hmacOf a) (tagLen a) sid ss info) (bv ctx.val) out.length
  else r = (.Err .WrongLength, out)

theorem export_context (hr : RunsHmac suite.kdf.hkdf) (ctx out : Slice U8) (hc : ctx.length ≤ 2 ^ 56) :
    (∀ s : high.hpke.Sender, Ready suite kem ss (bv info.val) holds s.sealing s.exporter →
      high.hpke.Sender.export s ctx out ⦃ r =>
        Exported suite.kdf (suiteId suite kem) ss (bv info.val) ctx out r ⦄) ∧
    (∀ s : high.hpke.Recipient, Ready suite kem ss (bv info.val) holds s.sealing s.exporter →
      high.hpke.Recipient.export s ctx out ⦃ r =>
        Exported suite.kdf (suiteId suite kem) ss (bv info.val) ctx out r ⦄) := by
  constructor <;> intro s h
  · exact (context_export_spec _ hr _ _ ctx out hc).1 s h.2.2.2
  · exact (context_export_spec _ hr _ _ ctx out hc).2 s h.2.2.2

theorem export_only (k : high.hpke.Kdf) (hr : RunsHmac k.hkdf)
    (ex : high.hpke.Exporter) (h : ExportOnly k kem ss (bv info.val) ex)
    (ctx out : Slice U8) (hc : ctx.length ≤ 2 ^ 56) :
    high.hpke.Exporter.export ex ctx out ⦃ r =>
      Exported k (hpkeSuiteId kem.id.val k.id.val 0xffff) ss (bv info.val) ctx out r ⦄ :=
  exporter_export_spec _ hr _ _ _ h ctx out hc

private theorem scalarValue_bv (l : List U8) : scalarValue (bv l) = beNat l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    simp only [bv, List.map_append, List.map_cons, List.map_nil] at ih ⊢
    rw [scalarValue, List.foldl_append, ← scalarValue, ih, beNat_append]
    simp [beNat, leNat, Nat.mul_comm]

private theorem full_mask (xs : List Byte) : xs.modify 0 (· &&& 255) = xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    change (x &&& 255) :: xs = x :: xs
    congr 1
    bv_decide

/-- The scalar loader accepts exactly the nonzero integers below the group order. -/
def LoadsScalar (alg : high.agreement.Algorithm) (n order : Nat)
    (holds : Nat → high.agreement.PrivateKey → Prop) : Prop :=
  ∀ b : Slice U8, high.agreement.PrivateKey.from_scalar alg b ⦃ key =>
    if b.length = n then
      if 0 < beNat b.val ∧ beNat b.val < order then
        ∃ k, key = .Ok k ∧ holds (beNat b.val) k
      else key = .Err (.KeyRejected .ScalarOutOfRange)
    else key = .Err (.KeyRejected .WrongLength) ⦄

private theorem candidate_spec (a : high.hmac.Algorithm) (hr : RunsHmac a)
    (id order : Nat) (l : high.hpke.Labels) (hl : LabelsOf a (kemSuiteId id) l)
    (prk : List Byte) (k : high.hmac.Key) (hk : KeyOf a prk k)
    (n : Usize) (hn : n.val ≤ 66) (mask : U8) (hm : mask = if id == 18 then 1#u8 else 255#u8)
    (alg : high.agreement.Algorithm) (holds : Nat → high.agreement.PrivateKey → Prop)
    (load : LoadsScalar alg n.val order holds) (i : U8) :
    high.hpke.derive_nist.closure.Insts.CoreOpsFunctionFnMutTupleU8OptionPrivateKey.call_mut
      (l, k, n, mask, alg) i ⦃ r => r.2 = (l, k, n, mask, alg) ∧
        Option.Rel (fun sk key => holds (scalarValue sk) key)
          (candidate (hmacOf a) (tagLen a) id n.val order prk i.val) r.1 ⦄ := by
  unfold high.hpke.derive_nist.closure.Insts.CoreOpsFunctionFnMutTupleU8OptionPrivateKey.call_mut
  simp only [lift, bind_ok, low.generic.zeroise.ZeroableRef.get]
  apply WP.spec_bind (labels_expand_scalar_spec a hr _ l hl _ k hk _ _ n mask
    (by simp [Slice.length]) (by simp [Slice.length]) hn)
  intro bytes hv
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec as ⟨s, hs, hlen⟩
  apply WP.spec_bind (load s)
  intro r h
  rw [ite_eq_left hlen] at h
  have he : bv s.val = bv (bytes.val.take n.val) := by
    rw [hs]; simp [List.slice, Array.val_to_slice]
  have hi : BitVec.ofNat 8 i.val = i.bv := by change BitVec.ofNat 8 i.bv.toNat = i.bv; simp
  unfold candidate
  simp only [hi]
  have hsk : bv s.val =
      (let raw := labeledExpand (hmacOf a) (tagLen a) (kemSuiteId id) prk
        (ascii ['c','a','n','d','i','d','a','t','e']) [i.bv] n.val
       if id == 18 then raw.modify 0 (· &&& 1) else raw) := by
    rw [he, hv, hm]
    split
    · rfl
    · exact full_mask _
  rw [← hsk, scalarValue_bv]
  split at h
  · rename_i hvalid
    obtain ⟨key, rfl, hkey⟩ := h
    simp only [ite_eq_left hvalid, core.result.Result.ok, bind_ok, WP.spec_ok]
    exact ⟨rfl, Option.Rel.some (by rwa [scalarValue_bv])⟩
  · rename_i hinvalid
    subst r
    simp only [ite_eq_right hinvalid, core.result.Result.ok, bind_ok, WP.spec_ok]
    exact ⟨rfl, Option.Rel.none⟩

/-- The translated iterator stops at the first valid scalar, including counter 255. -/
theorem derive_nist_spec (a : high.hmac.Algorithm) (hr : RunsHmac a)
    (id order : Nat) (l : high.hpke.Labels) (hl : LabelsOf a (kemSuiteId id) l)
    (prk : List Byte) (k : high.hmac.Key) (hk : KeyOf a prk k)
    (n : Usize) (hn : n.val ≤ 66) (mask : U8) (hm : mask = if id == 18 then 1#u8 else 255#u8)
    (alg : high.agreement.Algorithm) (holds : Nat → high.agreement.PrivateKey → Prop)
    (load : LoadsScalar alg n.val order holds) :
    high.hpke.derive_nist alg l k n mask ⦃ r =>
      match (List.range 256).findSome? (candidate (hmacOf a) (tagLen a) id n.val order prk) with
      | some sk => ∃ key, r = .Ok key ∧ holds (scalarValue sk) key
      | none => r = .Err (.KeyRejected .ScalarOutOfRange) ⦄ := by
  unfold high.hpke.derive_nist
  simp only [low.generic.zeroise.ZeroableRef.new, bind_ok]
  step with core.ops.range.RangeInclusive.new_spec as ⟨r, hs, he, hx⟩
  step with find_map_u8_spec
    high.hpke.derive_nist.closure.Insts.CoreOpsFunctionFnMutTupleU8OptionPrivateKey
    (l, k, n, mask, alg) _ _ (candidate_spec a hr id order l hl prk k hk n hn mask hm alg holds load) r
    as ⟨o, it, ho⟩
  rw [hx, hs, he] at ho
  have h : Option.Rel (fun sk key => holds (scalarValue sk) key)
      ((List.range 256).findSome? (candidate (hmacOf a) (tagLen a) id n.val order prk)) o := by
    simpa [List.range_eq_range', core.num.U8.MAX, U8.rMax] using ho
  generalize (List.range 256).findSome? _ = result at h ⊢
  simp only [error.Error.Insts.CoreConvertFromKeyFormatError.from,
    bind_ok]
  cases h with
  | none => simp [core.option.Option.ok_or]
  | some hkey => simp [core.option.Option.ok_or, hkey]

/-- DeriveKeyPair returns the matching agreement keys or exhausts all 256 counters. -/
def Derived (d : high.hpke.DhKem) (holds : Nat → high.agreement.PrivateKey → Prop)
    (expected : Option (List Byte)) (r : core.result.Result (high.hpke.Decap × high.hpke.Encap)
      error.Error) : Prop :=
  match expected with
  | none => r = .Err (.KeyRejected .ScalarOutOfRange)
  | some sk => ∃ key, r = .Ok (.Dh key d, .Dh key.public d) ∧ holds (scalarValue sk) key

/-- RFC 9180 §7.1.3 for the NIST DHKEMs, including rejection and exhaustion. -/
theorem dh_derive_nist (d : high.hpke.DhKem) (hr : RunsHmac d.kdf)
    (hn : d.scalar_len.val ≤ 66)
    (hm : d.candidate_mask = some (if kem.id.val == 18 then 1#u8 else 255#u8))
    (order : Nat) (holds : Nat → high.agreement.PrivateKey → Prop)
    (load : LoadsScalar d.agreement d.scalar_len.val order holds)
    (ikm : Slice U8) (hi : ikm.length ≤ 2 ^ 56) :
    high.hpke.DhKem.derive_dh d kem ikm ⦃ r =>
      Derived d holds (deriveNist (hmacOf d.kdf) (tagLen d.kdf) kem.id.val d.scalar_len.val
        order (bv ikm.val)) r ⦄ := by
  unfold high.hpke.DhKem.derive_dh
  apply WP.spec_bind (labels_kem_spec kem d.kdf)
  intro l hl
  simp only [lift, bind_ok]
  apply WP.spec_bind (labels_extract_prk_spec _ hr _ l hl _ _ ikm (by simp [Slice.length])
    (by simp [Slice.length]) hi)
  intro k hk
  rw [hm]
  apply WP.spec_bind (derive_nist_spec _ hr kem.id.val order l hl _ k hk _ hn _ rfl _ _ load)
  intro r h
  change (match deriveNist (hmacOf d.kdf) (tagLen d.kdf) kem.id.val d.scalar_len.val order
      (bv ikm.val) with
    | some sk => ∃ key, r = .Ok key ∧ holds (scalarValue sk) key
    | none => r = .Err (.KeyRejected .ScalarOutOfRange)) at h
  unfold Derived
  split at h
  · rename_i sk he
    obtain ⟨key, rfl, hkey⟩ := h
    rw [he]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, high.hpke.DhKem.pair,
      low.generic.zeroise.ZeroableRef.new, high.agreement.PrivateKey.public_key,
      high.agreement.PublicKey.Insts.CoreCloneClone.clone, Std.uncurry_apply_pair, WP.spec_ok]
    exact ⟨key, rfl, hkey⟩
  · rename_i he
    subst r
    rw [he]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- DHKEM(P-256) derives the RFC scalar and its matching public key. -/
theorem dh_derive_p256 (d : high.hpke.DhKem) (hr : RunsHmac d.kdf)
    (h : Runs) (hvg : RunsP256) (ha : d.agreement = high.agreement.ECDH_P256)
    (hn : d.scalar_len.val = 32) (hm : d.candidate_mask = some 255#u8)
    (hid : kem.id.val = 16) (ikm : Slice U8) (hi : ikm.length ≤ 2 ^ 56) :
    high.hpke.DhKem.derive_dh d kem ikm ⦃ r =>
      Derived d p256Key (deriveNist (hmacOf d.kdf) (tagLen d.kdf) 16 32 n256 (bv ikm.val)) r ⦄ := by
  have load : LoadsScalar d.agreement d.scalar_len.val n256 p256Key := by
    rw [ha, hn]
    exact p256_from_scalar h hvg
  simpa only [hid, hn] using dh_derive_nist (kem := kem) d hr (by omega)
    (by rw [hid, hm]; rfl) n256 p256Key load ikm hi

/-- DHKEM(P-384) derives the RFC scalar and its matching public key. -/
theorem dh_derive_p384 (d : high.hpke.DhKem) (hr : RunsHmac d.kdf)
    (h : Runs) (hvg : RunsP384) (ha : d.agreement = high.agreement.ECDH_P384)
    (hn : d.scalar_len.val = 48) (hm : d.candidate_mask = some 255#u8)
    (hid : kem.id.val = 17) (ikm : Slice U8) (hi : ikm.length ≤ 2 ^ 56) :
    high.hpke.DhKem.derive_dh d kem ikm ⦃ r =>
      Derived d p384Key (deriveNist (hmacOf d.kdf) (tagLen d.kdf) 17 48 n384 (bv ikm.val)) r ⦄ := by
  have load : LoadsScalar d.agreement d.scalar_len.val n384 p384Key := by
    rw [ha, hn]
    exact p384_from_scalar h hvg
  simpa only [hid, hn] using dh_derive_nist (kem := kem) d hr (by omega)
    (by rw [hid, hm]; rfl) n384 p384Key load ikm hi

/-- DHKEM(P-521) derives the RFC scalar and its matching public key. -/
theorem dh_derive_p521 (d : high.hpke.DhKem) (hr : RunsHmac d.kdf)
    (h : Runs) (ha : d.agreement = high.agreement.ECDH_P521)
    (hn : d.scalar_len.val = 66) (hm : d.candidate_mask = some 1#u8)
    (hid : kem.id.val = 18) (ikm : Slice U8) (hi : ikm.length ≤ 2 ^ 56) :
    high.hpke.DhKem.derive_dh d kem ikm ⦃ r =>
      Derived d p521Key (deriveNist (hmacOf d.kdf) (tagLen d.kdf) 18 66 n521 (bv ikm.val)) r ⦄ := by
  have load : LoadsScalar d.agreement d.scalar_len.val n521 p521Key := by
    rw [ha, hn]
    exact p521_from_scalar h
  simpa only [hid, hn] using dh_derive_nist (kem := kem) d hr (by omega)
    (by rw [hid, hm]; rfl) n521 p521Key load ikm hi

/-- Montgomery curves load the expanded bytes directly, without a rejection loop. -/
private theorem derive_montgomery (d : high.hpke.DhKem) (hr : RunsHmac d.kdf)
    (hn : d.scalar_len.val ≤ 66) (hm : d.candidate_mask = none)
    (holds : Nat → high.agreement.PrivateKey → Prop)
    (load : ∀ b : Slice U8, high.agreement.PrivateKey.from_scalar d.agreement b ⦃ r =>
      if b.length = d.scalar_len.val then ∃ k, r = .Ok k ∧ holds (leNat b.val) k
      else r = .Err (.KeyRejected .WrongLength) ⦄)
    (ikm : Slice U8) (hlen : ikm.length ≤ 2 ^ 56) :
    high.hpke.DhKem.derive_dh d kem ikm ⦃ r =>
      ∃ key, r = .Ok (.Dh key d, .Dh key.public d) ∧
        holds (leNat (ofBv (labeledExpand (hmacOf d.kdf) (tagLen d.kdf) (kemSuiteId kem.id.val)
          (labeledExtract (hmacOf d.kdf) (kemSuiteId kem.id.val) [] (ascii ['d','k','p','_','p','r','k']) (bv ikm.val))
          (ascii ['s','k']) [] d.scalar_len.val))) key ⦄ := by
  unfold high.hpke.DhKem.derive_dh
  apply WP.spec_bind (labels_kem_spec kem d.kdf)
  intro l hl
  simp only [lift, bind_ok]
  apply WP.spec_bind (labels_extract_prk_spec _ hr _ l hl _ _ ikm (by simp [Slice.length])
    (by simp [Slice.length]) hlen)
  intro k hk
  simp only [hm]
  apply WP.spec_bind (labels_expand_scalar_spec _ hr _ l hl _ k hk _ _ d.scalar_len 255#u8
    (by simp [Slice.length]) (by simp [Slice.length]) (by omega))
  intro bytes hv
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec as ⟨s, hs, hsl⟩
  apply WP.spec_bind (load s)
  intro r hr'
  rw [ite_eq_left (by omega)] at hr'
  obtain ⟨key, rfl, hkey⟩ := hr'
  have he : bv s.val = bv (bytes.val.take d.scalar_len.val) := by
    rw [hs]; simp [List.slice, Array.val_to_slice]
  have heq : bv s.val = labeledExpand (hmacOf d.kdf) (tagLen d.kdf) (kemSuiteId kem.id.val)
      (labeledExtract (hmacOf d.kdf) (kemSuiteId kem.id.val) [] (ascii ['d','k','p','_','p','r','k']) (bv ikm.val))
      (ascii ['s','k']) [] d.scalar_len.val := by
    rw [he, hv]
    exact full_mask _
  rw [← heq, ofBv_bv]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, high.hpke.DhKem.pair,
    low.generic.zeroise.ZeroableRef.new, high.agreement.PrivateKey.public_key,
    high.agreement.PublicKey.Insts.CoreCloneClone.clone, Std.uncurry_apply_pair, WP.spec_ok]
  exact ⟨key, rfl, hkey⟩

/-- RFC 9180 §7.1.3 for X25519 loads all 32 expanded bytes without rejection. -/
theorem dh_derive_x25519 {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma}
    (d : high.hpke.DhKem) (hr : RunsHmac d.kdf) (h : Runs) (hi : CurveIfma o)
    (ha : d.agreement = high.agreement.X25519)
    (hn : d.scalar_len.val = 32) (hm : d.candidate_mask = none)
    (hid : kem.id.val = 32) (ht : tagLen d.kdf = 32)
    (ikm : Slice U8) (hlen : ikm.length ≤ 2 ^ 56) :
    high.hpke.DhKem.derive_dh d kem ikm ⦃ r =>
      ∃ key, r = .Ok (.Dh key d, .Dh key.public d) ∧
        x25519Key o (leNat (ofBv (deriveX25519 (hmacOf d.kdf) (bv ikm.val)))) key ⦄ := by
  simpa only [hid, ht, hn, deriveX25519] using
    derive_montgomery (kem := kem) d hr (by omega) hm (x25519Key o)
      (by rw [ha, hn]; exact x25519_from_scalar h hi) ikm hlen

/-- `agreement::PublicKey::from_spki`, from the algorithm dispatch quoted
in `Setup/FunsExternal`. NIST accepts both RFC 5480 algorithm identifiers. -/
def high.agreement.PublicKey.from_spki (a : high.agreement.Algorithm) (der : Slice U8) :=
  let ec := (Array.make 2#usize [rind.der.ecPublicKeyOid, rind.der.ecDHOid]).to_slice
  let parse := high.agreement.PublicKey.new a
  match a with
  | .X25519 => spkiThen (Array.make 1#usize [rind.der.x25519Oid]).to_slice none parse der
  | .ECDH_P256 => spkiThen ec (some (.ObjectId rind.der.prime256v1Oid)) parse der
  | .ECDH_P384 => spkiThen ec (some (.ObjectId rind.der.secp384r1Oid)) parse der
  | .ECDH_P521 => spkiThen ec (some (.ObjectId rind.der.secp521r1Oid)) parse der

theorem agreement_spki_panic_free (h : Runs) (held : Held) (a : high.agreement.Algorithm) (der : Slice U8) :
    PanicFree (high.agreement.PublicKey.from_spki a der) := by
  cases a <;> unfold high.agreement.PublicKey.from_spki <;> apply spkiThen_safe <;> intro b
  · exact .of_spec (x25519_parse h b)
  · exact .of_spec (p256_parse h held b)
  · exact .of_spec (p384_parse h b)
  · exact .of_spec (p521_parse h b)

end rind.x86_64.setup
