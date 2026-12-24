module
public import Rind.PanicFree
public import Rind.X86_64.HpkeConstructors
@[expose] public section

/-!
# HPKE hostile inputs

The two parsers lift the selected KEM's contract. Decapsulation takes the
key invariant, but no ciphertext-length or sampler-termination hypothesis.
Recipient setup propagates rejection and divergence as well as success.
-/

open Aeneas Aeneas.Std Result rind.spec rind.spec.hpke rind.vale
open rind.x86_64.setup rind.x86_64.kdf rind.x86_64.curves rind.x86_64.mlkem

namespace rind.x86_64.setup

theorem recipient_panic_free (he : ∃ e, low.entry.Entry.new_secret = ok e) (k : high.hpke.Kdf)
    (sk : high.hpke.PrivateKey) (wire info : Slice U8) :
    (∀ (aead : high.hpke.Aead) {kem : high.hpke.Kem} {ss : List Byte}
        {holds : List Byte → kdf.aead.Key → Prop},
      RunsHmac k.hkdf → HpkeAead aead.algorithm holds → info.length ≤ 2 ^ 56 →
      high.hpke.PrivateKey.decapsulate sk wire ⦃ r =>
        ∃ sh, r = .Ok sh ∧ SharedSecretOf kem ss sh ⦄ →
      PanicFree (high.hpke.Recipient.new ⟨k, aead⟩ sk wire info) ∧
      PanicFree (high.hpke.Exporter.recipient k sk wire info)) ∧
    (∀ (aead : high.hpke.Aead) (e : error.Error),
      high.hpke.PrivateKey.decapsulate sk wire = ok (.Err e) →
      PanicFree (high.hpke.Recipient.new ⟨k, aead⟩ sk wire info) ∧
      PanicFree (high.hpke.Exporter.recipient k sk wire info)) ∧
    (∀ (aead : high.hpke.Aead),
      high.hpke.PrivateKey.decapsulate sk wire ⦃ _ => False ⦄div →
      PanicFree (high.hpke.Recipient.new ⟨k, aead⟩ sk wire info) ∧
      PanicFree (high.hpke.Exporter.recipient k sk wire info)) := by
  obtain ⟨base, exportOnly, reject, diverge⟩ := recipient_result he k sk wire info
  refine ⟨fun a _ _ _ hr ha hi hk =>
    ⟨.of_spec (base a hr ha hi hk), .of_spec (exportOnly hr hi hk)⟩, ?_, ?_⟩
  · intro a e hk
    obtain ⟨hb, hx⟩ := reject a e hk
    rw [hb, hx]
    exact ⟨fun _ => by simp, fun _ => by simp⟩
  · intro a hk
    obtain ⟨hb, hx⟩ := diverge a hk
    exact ⟨.of_dspec hb, .of_dspec hx⟩

end rind.x86_64.setup

namespace rind.x86_64.constructors

variable {kem : high.hpke.Kem} {b : Slice U8}

/-- The input to the key schedule comes from a real decapsulation. Both
public setup calls are covered for every wire value, including failures to
parse it and divergent rejection sampling. -/
def RecipientSafe (sk : high.hpke.PrivateKey) (wire : Slice U8) : Prop :=
  PanicFree (high.hpke.PrivateKey.decapsulate sk wire) ∧
  ∀ (k : high.hpke.Kdf) (a : high.hpke.Aead) (info : Slice U8) {holds : List Byte → kdf.aead.Key → Prop},
    RunsHmac k.hkdf → HpkeAead a.algorithm holds → info.length ≤ 2 ^ 56 →
    PanicFree (high.hpke.Recipient.new ⟨k, a⟩ sk wire info) ∧
    PanicFree (high.hpke.Exporter.recipient k sk wire info)

private theorem setup_ok {sk : high.hpke.PrivateKey} {sh : high.hpke.SharedSecret} {ss : List Byte}
    (h : Runs) (hr : high.hpke.PrivateKey.decapsulate sk b = ok (.Ok sh)) (hs : SharedSecretOf kem ss sh) :
    RecipientSafe sk b := by
  refine ⟨by rw [hr]; intro e; simp, ?_⟩
  intro k a info holds hk ha hi
  exact (recipient_panic_free h.1 k sk b info).1 a (kem := kem) (ss := ss) hk ha hi
    (by rw [hr, WP.spec_ok]; exact ⟨sh, rfl, hs⟩)

private theorem setup_err {sk : high.hpke.PrivateKey} {e : error.Error} (h : Runs)
    (hr : high.hpke.PrivateKey.decapsulate sk b = ok (.Err e)) : RecipientSafe sk b := by
  refine ⟨by rw [hr]; intro e; simp, ?_⟩
  intro k a info _ _ _ _
  exact (recipient_panic_free h.1 k sk b info).2.1 a e hr

private theorem setup_div {sk : high.hpke.PrivateKey} (h : Runs)
    (hd : high.hpke.PrivateKey.decapsulate sk b ⦃ _ => False ⦄div) : RecipientSafe sk b := by
  refine ⟨.of_dspec hd, ?_⟩
  intro k a info _ _ _ _
  exact (recipient_panic_free h.1 k sk b info).2.2 a hd

section Agreement

variable {d : high.hpke.DhKem} {k : DhKey} {n : Nat} {pub : List U8 → Prop}
  {ag : List U8 → DhResult → Prop}

theorem parse_dh_panic_free (h : Runs) (held : Held) (ht : table kem.id.val = dh d) :
    PanicFree (high.hpke.PublicKey.new kem b) := by
  have hp : high.agreement.PublicKey.new d.agreement b ⦃ _ => True ⦄ := by
    cases d.agreement
    · exact WP.spec_mono (x25519_parse h b) fun _ _ => trivial
    · exact WP.spec_mono (p256_parse h held b) fun _ _ => trivial
    · exact WP.spec_mono (p384_parse h b) fun _ _ => trivial
    · exact WP.spec_mono (p521_parse h b) fun _ _ => trivial
  obtain ⟨r, hr, _⟩ := returned hp
  apply PanicFree.of_spec (parse (kem := kem) (P := fun _ => True) ?_)
  rw [ht]
  change high.hpke.DhKem.parse d b ⦃ _ => True ⦄
  cases r <;> simp only [high.hpke.DhKem.parse, core.slice.Slice.first, hr, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, low.generic.zeroise.ZeroableRef.new,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
    core.convert.IntoFrom.into, error.Error.Insts.CoreConvertFromKeyFormatError.from, bind_tc_ok]
  all_goals repeat' split
  all_goals simp

theorem load_x25519_panic_free {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma}
    (h : Runs) (hc : CurveIfma o) (hid : kem.id.val = 32) :
    PanicFree (high.hpke.PrivateKey.from_bytes kem b) :=
  .of_spec (load_x25519 h hc hid)

theorem load_nist_panic_free (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (ht : table kem.id.val = dh d) (order : Nat) (holds : Nat → DhKey → Prop)
    (load : LoadsScalar d.agreement d.scalar_len.val order holds) :
    PanicFree (high.hpke.PrivateKey.from_bytes kem b) :=
  .of_spec (load_nist he ht order holds load)

private theorem parsed_bound {peer : DhPublic} (hp : Parsed d b (.Ok peer)) : b.length ≤ 2 ^ 56 := by
  by_contra hn
  simp only [Slice.length] at hn ⊢
  unfold Parsed at hp
  cases he : b.val with
  | nil => simp [he] at hn
  | cons t xs =>
    rw [he, List.length_cons] at hn
    have long : 133 < xs.length := by omega
    simp only [he, Slice.length] at hp
    cases ha : d.agreement <;> simp [ha, P256.sec1Outcome, P384.sec1Outcome, P521.sec1Outcome,
      P256.x962Outcome, P384.x962Outcome, P521.x962Outcome, P256Decompress.decompress,
      P384Decompress.decompress, P521.decompress, show xs.length ≠ 32 by omega,
      show xs.length ≠ 48 by omega, show xs.length ≠ 66 by omega,
      show xs.length ≠ 64 by omega, show xs.length ≠ 96 by omega, show xs.length ≠ 132 by omega,
      show xs.length ≠ 31 by omega, show xs.length ≠ 55 by omega] at hp

theorem decap_dh_panic_free (h : Runs) (held : Held) (hr : RunsHmac d.kdf)
    (key : Key d k n pub ag) (pk : high.hpke.PublicKey) :
    RecipientSafe ⟨.Dh k d, pk⟩ b := by
  by_cases hl : b.length ≤ 2 ^ 56
  · obtain ⟨r, he, p, _, hp⟩ := returned (decap_dh h held hr key pk hl)
    rcases p with peer | e
    · obtain ⟨u, own, _, _, _, a, _, ha⟩ := hp
      rcases a with s | e
      · obtain ⟨sh, rfl, hs⟩ := ha
        exact setup_ok h he hs
      · subst r; exact setup_err h he
    · subst r; exact setup_err h he
  obtain ⟨p, hp, hv, _⟩ := returned (key.parse h held b)
  rcases p with peer | e
  · exact (hl (parsed_bound hv)).elim
  · apply setup_err (e := e) h
    simp only [high.hpke.PrivateKey.decapsulate, high.hpke.PrivateKey.kem, high.hpke.PublicKey.impl.kem,
      setup.low.generic.zeroise.ZeroableRef.get, bind_ok, hp, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]

end Agreement

open Spec Spec.MLKEM rind.spec.mlkem rind.x86_64.mlkem
open MlKemCoding MlKemLayout MlKemSample MlKemKem MlKemDecapKey MlKemApi
open scoped Spec.Notations

variable {recipient : high.hpke.Decap}

theorem mlkem_keys_panic_free (h : Runs) (hs : Simd) (h3 : RunsSha3)
    (ps : ParameterSet) (h8x : Probes8x (k ps)) (hkc : VgKeyPairChecks ps) (hv : VgEncapsChecks ps)
    {sk : high.kem.Impl.DecapsulationKey (alg ps) → high.hpke.Decap}
    {pk : high.kem.Impl.EncapsulationKey (alg ps) → high.hpke.Encap}
    (ht : table kem.id.val = pq (alg ps) sk pk) :
    PanicFree (high.hpke.PublicKey.new kem b) ∧ PanicFree (high.hpke.PrivateKey.from_bytes kem b) := by
  constructor
  · obtain ⟨ret, diverge⟩ := encapsulation_key_new_fips h hs h3 ps h8x hv b
    refine Classical.byContradiction fun hp => hp (.of_spec (parse_pq ht (ret ?_)))
    intro vg hl key
    by_contra hn
    exact hp (.of_dspec (parse_pq_div ht (diverge vg hl key hn)))
  · obtain ⟨ret, diverge⟩ := from_seed_fips h hs h3 ps h8x hkc hv b
    refine Classical.byContradiction fun hp => hp (.of_spec (load_pq h.1 ht (ret ?_)))
    intro seed he
    by_contra hn
    exact hp (.of_dspec (load_pq_div h.1 ht (diverge seed he hn)))

theorem mlkem_decap_panic_free (h : Runs) (hs : Simd) (h3 : RunsSha3)
    (ps : ParameterSet) (h8x : Probes8x (k ps)) (hkc : VgKeyPairChecks ps)
    (sk : high.kem.Impl.DecapsulationKey (alg ps)) (handle : PrivateHandle (alg ps) sk recipient)
    (pub : high.hpke.PublicKey) (D : 𝔹 (768 * k ps + 96)) (hk : KeyHolds ps sk D) :
    RecipientSafe ⟨recipient, pub⟩ b := by
  by_cases hl : b.length = 32 * (dᵤ ps * k ps + dᵥ ps)
  · obtain ⟨ret, diverge⟩ := mlkem_decap_result (b := b) h hs h3 ps h8x hkc sk handle pub D hk hl
    by_contra hp
    have halts := ret (by
      intro hd hu
      by_contra hn
      exact hp (setup_div h (diverge hd hu hn)))
    obtain ⟨_, he, sh, ss, rfl, _, hs⟩ := returned halts
    exact hp (setup_ok h he hs)
  · obtain ⟨_, he, rfl⟩ := returned (mlkem_bad_length ps sk handle pub hl)
    exact setup_err h he

open XWingApi rind.spec.xwing
open XWing (KeyAs)

variable {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma}

theorem xwing_keys_panic_free (h : Runs) (h3 : RunsSha3) (hc : CurveIfma o)
    (hkc : VgKeyPairChecks .ML_KEM_768) (hv : VgEncapsChecks .ML_KEM_768)
    (ht : table kem.id.val = pq xwing .XWing .XWing) :
    PanicFree (high.hpke.PublicKey.new kem b) ∧ PanicFree (high.hpke.PrivateKey.from_bytes kem b) := by
  constructor
  · obtain ⟨ret, diverge⟩ := XWingApi.parse_encapsulation_key h h3 hv b
    refine Classical.byContradiction fun hp => hp (.of_spec (parse_pq ht (ret ?_)))
    intro vg hl key
    by_contra hn
    exact hp (.of_dspec (parse_pq_div ht (diverge vg hl key hn)))
  · obtain ⟨ret, diverge⟩ := XWingApi.from_seed h h3 hkc hv hc b
    refine Classical.byContradiction fun hp => hp (.of_spec (load_pq h.1 ht (ret ?_)))
    intro hl
    by_contra hn
    exact hp (.of_dspec (load_pq_div h.1 ht (diverge hl hn)))

theorem xwing_decap_panic_free (h : Runs) (h3 : RunsSha3) (hc : CurveIfmaLadder o)
    (hkc : VgKeyPairChecks .ML_KEM_768) (sk : high.kem.Impl.DecapsulationKey xwing)
    (pub : high.hpke.PublicKey) (seed : Std.Array U8 32#usize)
    (hk : KeyAs mlkem DecapAs EkAs (cpuX25519Base o) sk seed) :
    RecipientSafe ⟨.XWing sk, pub⟩ b := by
  by_cases hl : b.length = 1120
  · obtain ⟨_, he, sh, rfl, hs⟩ := returned (xwing_decap h h3 hc hkc sk pub seed hk hl)
    exact setup_ok h he hs
  · obtain ⟨_, he, rfl⟩ := returned (xwing_bad_length sk pub hl)
    exact setup_err h he

end rind.x86_64.constructors

namespace rind.x86_64.kdf

theorem recipient_open_panic_free (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (held : low.entry.Entry.assert_held = ok ())
    (s : high.hpke.Recipient) (key : List Byte) (aad buf : Slice U8) {enc dec limit}
    (hc : Cipher key s.sealing.key (buf.length - 16) (fun len => aad.length < 2 ^ 63 ∧ Opens aad len) enc dec limit)
    [Decidable (limit aad.length)] :
    PanicFree (high.hpke.Recipient.open_in_place s aad buf) :=
  .of_spec (recipient_open_spec he held s key aad buf hc)

end rind.x86_64.kdf
