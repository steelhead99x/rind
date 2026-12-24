module
public import Rind.X86_64.Constructors.Funs
public import Rind.X86_64.HpkeSetup
public import Rind.X86_64.P256Agree
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.hpke
open rind.x86_64.setup rind.x86_64.kdf rind.x86_64.curves rind.x86_64.mlkem

namespace rind.x86_64.constructors

variable {kem : high.hpke.Kem} {b : Slice U8}

def wrap (k : high.hpke.Kem) : core.result.Result Pair error.Error →
    core.result.Result high.hpke.PrivateKey error.Error
  | .Err e => .Err e
  | .Ok (sk, pk) => .Ok ⟨sk, ⟨k, pk⟩⟩

private theorem finish (kem : high.hpke.Kem) {m : Fallible Pair}
    {P : core.result.Result Pair error.Error → Prop} (h : m ⦃ r => P r ⦄) :
    (do
      let r ← m
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue val =>
        let pk ← high.hpke.PrivateKey.new kem val
        ok (core.result.Result.Ok pk)
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          high.hpke.PrivateKey (core.convert.FromSame error.Error) residual) ⦃ r =>
      ∃ x, P x ∧ r = wrap kem x ⦄ := by
  apply WP.spec_bind h
  intro x hx
  cases x with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    exact ⟨_, hx, rfl⟩
  | Ok p =>
    rcases p with ⟨sk, pk⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, high.hpke.PrivateKey.new,
      low.generic.zeroise.ZeroableRef.new, Std.uncurry_apply_pair, WP.spec_ok]
    exact ⟨_, hx, rfl⟩

theorem derive (he : ∃ e, low.entry.Entry.new_secret = ok e)
    {P : core.result.Result Pair error.Error → Prop}
    (h : (table kem.id.val).derive kem b ⦃ r => P r ⦄) :
    high.hpke.PrivateKey.derive kem b ⦃ r => ∃ x, P x ∧ r = wrap kem x ⦄ := by
  obtain ⟨e, he⟩ := he
  simp only [high.hpke.PrivateKey.derive, he, bind_ok, high.hpke.Kem.derive_pair]
  exact finish kem h

theorem from_bytes (he : ∃ e, low.entry.Entry.new_secret = ok e)
    {P : core.result.Result Pair error.Error → Prop}
    (h : (table kem.id.val).load b ⦃ r => P r ⦄) :
    high.hpke.PrivateKey.from_bytes kem b ⦃ r => ∃ x, P x ∧ r = wrap kem x ⦄ := by
  obtain ⟨e, he⟩ := he
  simp only [high.hpke.PrivateKey.from_bytes, he, bind_ok, high.hpke.Kem.load]
  exact finish kem h

/-- Generation wraps returned keys and propagates a divergent KEM call. -/
theorem generate_result (he : ∃ e, low.entry.Entry.new_secret = ok e) :
    (∀ {P : core.result.Result Pair error.Error → Prop},
      (table kem.id.val).generate ⦃ r => P r ⦄ →
      high.hpke.PrivateKey.generate kem ⦃ r => ∃ x, P x ∧ r = wrap kem x ⦄) ∧
    (∀ {A : high.kem.Impl} {sk : high.kem.Impl.DecapsulationKey A → high.hpke.Decap}
        {pk : high.kem.Impl.EncapsulationKey A → high.hpke.Encap},
      table kem.id.val = pq A sk pk →
      high.kem.DecapsulationKey.generate A.inst ⦃ _ => False ⦄div →
      high.hpke.PrivateKey.generate kem ⦃ _ => False ⦄div) := by
  constructor
  · intro P h
    obtain ⟨e, he⟩ := he
    simp only [high.hpke.PrivateKey.generate, he, bind_ok, high.hpke.Kem.generate_pair]
    exact finish kem h
  · intro A sk pk ht hd
    obtain ⟨_, he⟩ := he
    simp only [high.hpke.PrivateKey.generate, he, bind_ok, high.hpke.Kem.generate_pair,
      ht, pq, liftKey, divergent hd, bind_div, WP.dspec_div]

theorem generate (he : ∃ e, low.entry.Entry.new_secret = ok e)
    {P : core.result.Result Pair error.Error → Prop}
    (h : (table kem.id.val).generate ⦃ r => P r ⦄) :
    high.hpke.PrivateKey.generate kem ⦃ r => ∃ x, P x ∧ r = wrap kem x ⦄ :=
  (generate_result (kem := kem) he).1 h

theorem parse {P : core.result.Result high.hpke.Encap error.Error → Prop}
    (h : (table kem.id.val).parse b ⦃ r => P r ⦄) :
    high.hpke.PublicKey.new kem b ⦃ r => ∃ x, P x ∧ r = match x with
      | .Ok pk => .Ok ⟨kem, pk⟩
      | .Err e => .Err e ⦄ := by
  unfold high.hpke.PublicKey.new high.hpke.Kem.parse
  apply WP.spec_bind h
  intro x hx
  cases x <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    low.generic.zeroise.ZeroableRef.new, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok, WP.spec_ok] <;> exact ⟨_, hx, rfl⟩

abbrev p256 : high.hpke.DhKem := ⟨.ECDH_P256, .HMAC_SHA256, 65#usize, 32#usize, some 255#u8⟩

theorem derive_p256 (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (h : Runs) (hvg : RunsP256) (hr : RunsHmac p256.kdf)
    (hid : kem.id.val = 16) (hi : b.length ≤ 2 ^ 56) :
    high.hpke.PrivateKey.derive kem b ⦃ r => ∃ x,
      Derived p256 p256Key (deriveNist (hmacOf p256.kdf) (tagLen p256.kdf)
        16 32 n256 (bv b.val)) x ∧ r = wrap kem x ⦄ := by
  apply derive he
  rw [hid]
  exact dh_derive_p256 p256 hr h hvg rfl rfl rfl hid b hi

abbrev p384 : high.hpke.DhKem := ⟨.ECDH_P384, .HMAC_SHA384, 97#usize, 48#usize, some 255#u8⟩

theorem derive_p384 (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (h : Runs) (hvg : RunsP384) (hr : RunsHmac p384.kdf)
    (hid : kem.id.val = 17) (hi : b.length ≤ 2 ^ 56) :
    high.hpke.PrivateKey.derive kem b ⦃ r => ∃ x,
      Derived p384 p384Key (deriveNist (hmacOf p384.kdf) (tagLen p384.kdf)
        17 48 n384 (bv b.val)) x ∧ r = wrap kem x ⦄ := by
  apply derive he
  rw [hid]
  exact dh_derive_p384 p384 hr h hvg rfl rfl rfl hid b hi

abbrev p521 : high.hpke.DhKem := ⟨.ECDH_P521, .HMAC_SHA512, 133#usize, 66#usize, some 1#u8⟩

theorem derive_p521 (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (h : Runs) (hr : RunsHmac p521.kdf)
    (hid : kem.id.val = 18) (hi : b.length ≤ 2 ^ 56) :
    high.hpke.PrivateKey.derive kem b ⦃ r => ∃ x,
      Derived p521 p521Key (deriveNist (hmacOf p521.kdf) (tagLen p521.kdf)
        18 66 n521 (bv b.val)) x ∧ r = wrap kem x ⦄ := by
  apply derive he
  rw [hid]
  exact dh_derive_p521 p521 hr h rfl rfl rfl hid b hi

abbrev x25519 : high.hpke.DhKem := ⟨.X25519, .HMAC_SHA256, 32#usize, 32#usize, none⟩

theorem derive_x25519 {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma}
    (he : ∃ e, low.entry.Entry.new_secret = ok e) (h : Runs) (hi : CurveIfma o)
    (hr : RunsHmac x25519.kdf) (hid : kem.id.val = 32) (hlen : b.length ≤ 2 ^ 56) :
    high.hpke.PrivateKey.derive kem b ⦃ r => ∃ key,
      r = .Ok ⟨.Dh key x25519, ⟨kem, .Dh key.public x25519⟩⟩ ∧
      x25519Key o (leNat (ofBv (deriveX25519 (hmacOf x25519.kdf) (bv b.val)))) key ⦄ := by
  have hd := dh_derive_x25519 x25519 hr h hi rfl rfl rfl hid rfl b hlen
  apply WP.spec_mono (derive (kem := kem) (b := b) he (P := fun x => ∃ key,
    x = .Ok (.Dh key x25519, .Dh key.public x25519) ∧
    x25519Key o (leNat (ofBv (deriveX25519 (hmacOf x25519.kdf) (bv b.val)))) key)
    (by rw [hid]; exact hd))
  rintro _ ⟨_, ⟨k, rfl, hk⟩, rfl⟩
  exact ⟨k, rfl, hk⟩

/-- Recover a concrete return and its postcondition from a terminating call. -/
theorem returned {α : Type} {m : Result α} {P : α → Prop}
    (h : WP.spec m P) : ∃ x, m = ok x ∧ P x := by
  cases m with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis e k => exact absurd h (by simp [WP.spec_vis])
  | div => exact absurd h (by simp [WP.spec_div])

/-- The PQ callback feeds exactly the labeled SHAKE output to the seed loader.
The loader's postcondition can depend on the derived bytes. -/
theorem derive_pq (he : ∃ e, low.entry.Entry.new_secret = ok e) (h3 : RunsSha3)
    (A : high.kem.Impl) (sk : high.kem.Impl.DecapsulationKey A → high.hpke.Decap)
    (pk : high.kem.Impl.EncapsulationKey A → high.hpke.Encap)
    (ht : table kem.id.val = pq A sk pk) (hl : kem.private_len.val ≤ 66)
    (P : Slice U8 → core.result.Result (high.kem.Impl.DecapsulationKey A) error.Error → Prop)
    (load : ∀ seed : Slice U8, seed.length = kem.private_len.val →
      bv seed.val = shake256 (deriveSeedInput kem.id.val (bv b.val) seed.length) seed.length →
      high.kem.DecapsulationKey.from_seed A.inst seed ⦃ r => P seed r ⦄) :
    high.hpke.PrivateKey.derive kem b ⦃ r => ∃ seed : Slice U8, seed.length = kem.private_len.val ∧
      bv seed.val = shake256 (deriveSeedInput kem.id.val (bv b.val) seed.length) seed.length ∧
      ∃ x, P seed x ∧ r = match x with
        | .Ok k => .Ok ⟨sk k, ⟨kem, pk k.public⟩⟩
        | .Err e => .Err e ⦄ := by
  obtain ⟨e, he⟩ := he
  let out := (Array.repeat kem.private_len 0#u8).to_slice
  have ho : out.length = kem.private_len.val := by simp [out, Slice.length]
  obtain ⟨⟨_, seed⟩, hs, h⟩ := returned (labeled_derive_seed_spec h3 kem b out (by omega))
  simp only at h
  obtain ⟨rfl, hlen, hv⟩ := h
  rw [← hlen] at hv
  obtain ⟨x, hx, hp⟩ := returned (load seed (hlen.trans ho) hv)
  simp only [high.hpke.PrivateKey.derive, he, bind_ok, high.hpke.Kem.derive_pair, ht, pq,
    ite_eq_right (not_lt.mpr hl), show (Array.repeat kem.private_len 0#u8).to_slice = out from rfl, hs,
    liftKey]
  cases x <;> simp only [hx, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, high.hpke.PrivateKey.new,
    Std.uncurry_apply_pair, low.generic.zeroise.ZeroableRef.new,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok, WP.spec_ok] <;> exact ⟨seed, hlen.trans ho, hv, _, hp, rfl⟩

open Spec Spec.MLKEM rind.spec.mlkem rind.x86_64.mlkem
open MlKemCoding MlKemLayout MlKemSample MlKemKem MlKemDecapKey MlKemApi
open scoped Spec.Notations

variable {sender : high.hpke.Encap} {recipient : high.hpke.Decap}

/-- The draw's status and the public key's sampler determine the outcome. -/
theorem mlkem_encap_result (kem : high.hpke.Kem) (h : Runs) (hs : Simd) (h3 : RunsSha3)
    (ps : ParameterSet) (h8x : Probes8x (k ps)) (hv : VgEncapsChecks ps)
    (ek : high.kem.Impl.EncapsulationKey (alg ps)) (handle : PublicHandle (alg ps) ek sender)
    (E : 𝔹 (384 * k ps + 32)) (he : EkHas ps ek.key E)
    (rng : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 32)
    (hf : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (rng, out)) :
    (rng = .Ok () →
      (ek.key.decoded = none → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
      Halts (Vector.append (Vector.append (slice E (384 * k ps) 32) #v[(i : Byte)]) #v[(j : Byte)]).toList) →
      high.hpke.PublicKey.encapsulate ⟨kem, sender⟩ ⦃ r => ∃ ct sh,
        r = .Ok (.Kem ct, sh) ∧
        bv ct.val = (Encaps_internal ps E (toVec 32 out.val hout)).2.toList ∧
        SharedSecretOf kem (Encaps_internal ps E (toVec 32 out.val hout)).1.toList sh ⦄) ∧
    (rng = .Ok () → ek.key.decoded = none →
      ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
      Halts (Vector.append (Vector.append (slice E (384 * k ps) 32) #v[(i : Byte)]) #v[(j : Byte)]).toList) →
      high.hpke.PublicKey.encapsulate ⟨kem, sender⟩ ⦃ _ => False ⦄div) ∧
    (∀ e, rng = .Err e →
      high.hpke.PublicKey.encapsulate ⟨kem, sender⟩ ⦃ r => r = .Err .RngFailed ⦄) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl halts
    obtain ⟨_, hk, c, s, rfl, hss, hc⟩ := returned
      ((encapsulate_fips h hs h3 ps h8x hv ek E he (.Ok ()) out hout hf).1 (fun _ => halts))
    obtain ⟨ct, hct, hv⟩ := returned (ciphertext_as_ref_spec ps c)
    apply WP.spec_mono (pq_encap (kem := kem) handle ct s.to_slice (by simp [Slice.length]) (by
      rw [hk, WP.spec_ok]
      exact ⟨c, s, rfl, by rw [hct, WP.spec_ok], by rw [MlKemApi.shared_secret_as_ref_spec, WP.spec_ok]⟩))
    rintro _ ⟨sh, rfl, hsh⟩
    exact ⟨ct, sh, rfl, by rw [hv, ← hc, MlKemCbd.toVec_toList],
      by rw [← hss, MlKemCbd.toVec_toList]; simpa using hsh⟩
  · rintro rfl hd hn
    exact (pq_encap_result (kem := kem) handle).2.1
      ((encapsulate_fips h hs h3 ps h8x hv ek E he (.Ok ()) out hout hf).2 rfl hd hn)
  · rintro e rfl
    apply (pq_encap_result (kem := kem) handle).2.2
    exact (encapsulate_fips h hs h3 ps h8x hv ek E he (.Err e) out hout hf).1 (by simp)

theorem mlkem_encap (kem : high.hpke.Kem) (h : Runs) (hs : Simd) (h3 : RunsSha3)
    (ps : ParameterSet) (h8x : Probes8x (k ps)) (hv : VgEncapsChecks ps)
    (ek : high.kem.Impl.EncapsulationKey (alg ps)) (handle : PublicHandle (alg ps) ek sender)
    (E : 𝔹 (384 * k ps + 32)) (he : EkHas ps ek.key E)
    (out : Slice U8) (hout : out.length = 32)
    (hf : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (.Ok (), out))
    (halts : ek.key.decoded = none → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
      Halts (Vector.append (Vector.append (slice E (384 * k ps) 32) #v[(i : Byte)]) #v[(j : Byte)]).toList) :
    high.hpke.PublicKey.encapsulate ⟨kem, sender⟩ ⦃ r => ∃ ct sh,
      r = .Ok (.Kem ct, sh) ∧
      bv ct.val = (Encaps_internal ps E (toVec 32 out.val hout)).2.toList ∧
      SharedSecretOf kem (Encaps_internal ps E (toVec 32 out.val hout)).1.toList sh ⦄ :=
  (mlkem_encap_result kem h hs h3 ps h8x hv ek handle E he (.Ok ()) out hout hf).1 rfl halts

theorem mlkem_encap_div (kem : high.hpke.Kem) (h : Runs) (hs : Simd) (h3 : RunsSha3)
    (ps : ParameterSet) (h8x : Probes8x (k ps)) (hv : VgEncapsChecks ps)
    (ek : high.kem.Impl.EncapsulationKey (alg ps)) (handle : PublicHandle (alg ps) ek sender)
    (E : 𝔹 (384 * k ps + 32)) (he : EkHas ps ek.key E)
    (out : Slice U8) (hout : out.length = 32)
    (hf : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (.Ok (), out))
    (hd : ek.key.decoded = none)
    (hn : ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
      Halts (Vector.append (Vector.append (slice E (384 * k ps) 32) #v[(i : Byte)]) #v[(j : Byte)]).toList)) :
    high.hpke.PublicKey.encapsulate ⟨kem, sender⟩ ⦃ _ => False ⦄div :=
  (mlkem_encap_result kem h hs h3 ps h8x hv ek handle E he (.Ok ()) out hout hf).2.1 rfl hd hn

private theorem pq_decap_div {A : high.kem.Impl} {dk : high.kem.Impl.DecapsulationKey A} {pub : high.hpke.PublicKey}
    (handle : PrivateHandle A dk recipient) (hd : setup.decap A dk pub.kem b ⦃ _ => False ⦄div) :
    high.hpke.PrivateKey.decapsulate ⟨recipient, pub⟩ b ⦃ _ => False ⦄div := by
  simp only [high.hpke.PrivateKey.decapsulate, high.hpke.PrivateKey.kem, high.hpke.PublicKey.impl.kem,
    setup.low.generic.zeroise.ZeroableRef.get, bind_ok]
  cases handle <;> exact hd

theorem mlkem_decap_result (h : Runs) (hs : Simd) (h3 : RunsSha3)
    (ps : ParameterSet) (h8x : Probes8x (k ps)) (hkc : VgKeyPairChecks ps)
    (sk : high.kem.Impl.DecapsulationKey (alg ps)) (handle : PrivateHandle (alg ps) sk recipient)
    (pub : high.hpke.PublicKey) (D : 𝔹 (768 * k ps + 96)) (hk : KeyHolds ps sk D)
    (hl : b.length = 32 * (dᵤ ps * k ps + dᵥ ps)) :
    ((sk.key.ek_pke.decoded = none → sk.public.key.decoded = none →
        ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
          Halts (Vector.append (Vector.append (slice (dkEk ps D) (384 * k ps) 32) #v[(i : Byte)]) #v[(j : Byte)]).toList) →
      high.hpke.PrivateKey.decapsulate ⟨recipient, pub⟩ b ⦃ r => ∃ sh ss,
        r = .Ok sh ∧ Decaps ps D (toVec _ b.val hl) = some ss ∧ SharedSecretOf pub.kem ss.toList sh ⦄) ∧
    (sk.key.ek_pke.decoded = none →
      sk.public.key.decoded = none →
      ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (Vector.append (Vector.append (slice (dkEk ps D) (384 * k ps) 32) #v[(i : Byte)]) #v[(j : Byte)]).toList) →
      high.hpke.PrivateKey.decapsulate ⟨recipient, pub⟩ b ⦃ _ => False ⦄div) := by
  constructor
  · intro halts
    obtain ⟨_, hc, hp⟩ := returned (ciphertext_new_spec ps b)
    rw [ite_eq_left hl] at hp
    obtain ⟨c, rfl, hv⟩ := hp
    obtain ⟨s, hdec, hss⟩ := returned ((decapsulate_fips h hs h3 ps sk
      (fun _ _ => hkc)
      -- BEGIN x86_64
      (fun _ _ => h8x)
      -- END x86_64
      D hk c).1 halts)
    apply WP.spec_mono (pq_decap (wire := b) handle pub s.to_slice (by simp [Slice.length]) (by
      rw [hc, WP.spec_ok]
      refine ⟨c, rfl, ?_⟩
      rw [hdec, WP.spec_ok, MlKemApi.shared_secret_as_ref_spec, WP.spec_ok]))
    rintro _ ⟨sh, rfl, hsh⟩
    rw [MlKemSample.toVec_congr _ _ _ _ hl hv] at hss
    exact ⟨sh, _, rfl, hss, by rw [MlKemCbd.toVec_toList]; simpa using hsh⟩
  · intro hd hp hn
    obtain ⟨_, hc, hx⟩ := returned (ciphertext_new_spec ps b)
    rw [ite_eq_left hl] at hx
    obtain ⟨c, rfl, _⟩ := hx
    have hdec := (decapsulate_fips h hs h3 ps sk (fun _ _ => hkc)
      -- BEGIN x86_64
      (fun _ _ => h8x)
      -- END x86_64
      D hk c).2 hd hp hn
    apply pq_decap_div handle
    simp only [setup.decap, hc, bind_ok, divergent hdec, bind_div, WP.dspec_div]

theorem mlkem_decap (h : Runs) (hs : Simd) (h3 : RunsSha3)
    (ps : ParameterSet) (h8x : Probes8x (k ps)) (hkc : VgKeyPairChecks ps)
    (sk : high.kem.Impl.DecapsulationKey (alg ps)) (handle : PrivateHandle (alg ps) sk recipient)
    (pub : high.hpke.PublicKey) (D : 𝔹 (768 * k ps + 96)) (hk : KeyHolds ps sk D)
    (hl : b.length = 32 * (dᵤ ps * k ps + dᵥ ps))
    (halts : sk.key.ek_pke.decoded = none → sk.public.key.decoded = none →
      ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (Vector.append (Vector.append (slice (dkEk ps D) (384 * k ps) 32) #v[(i : Byte)]) #v[(j : Byte)]).toList) :
    high.hpke.PrivateKey.decapsulate ⟨recipient, pub⟩ b ⦃ r => ∃ sh ss,
      r = .Ok sh ∧ Decaps ps D (toVec _ b.val hl) = some ss ∧ SharedSecretOf pub.kem ss.toList sh ⦄ :=
  (mlkem_decap_result (b := b) h hs h3 ps h8x hkc sk handle pub D hk hl).1 halts

theorem mlkem_decap_div (h : Runs) (hs : Simd) (h3 : RunsSha3)
    (ps : ParameterSet) (h8x : Probes8x (k ps)) (hkc : VgKeyPairChecks ps)
    (sk : high.kem.Impl.DecapsulationKey (alg ps)) (handle : PrivateHandle (alg ps) sk recipient)
    (pub : high.hpke.PublicKey) (D : 𝔹 (768 * k ps + 96)) (hk : KeyHolds ps sk D)
    (hl : b.length = 32 * (dᵤ ps * k ps + dᵥ ps))
    (hd : sk.key.ek_pke.decoded = none) (hp : sk.public.key.decoded = none)
    (hn : ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
      Halts (Vector.append (Vector.append (slice (dkEk ps D) (384 * k ps) 32) #v[(i : Byte)]) #v[(j : Byte)]).toList)) :
    high.hpke.PrivateKey.decapsulate ⟨recipient, pub⟩ b ⦃ _ => False ⦄div :=
  (mlkem_decap_result (b := b) h hs h3 ps h8x hkc sk handle pub D hk hl).2 hd hp hn

open XWingApi rind.spec.xwing
open XWing (arr arr_toList KeyAs EncapsAs)

variable {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma}

theorem xwing_encap_result (kem : high.hpke.Kem) (h : Runs) (h3 : RunsSha3)
    (hc : CurveIfmaLadder o) (hv : VgEncapsChecks .ML_KEM_768)
    (ek : high.kem.Impl.EncapsulationKey xwing) (pk : 𝔹 1216) (hk : EncapsAs mlkem (EkHas .ML_KEM_768) ek.key pk)
    (rng : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 64)
    (hf : getrandom.fill (Std.Array.repeat 64#usize 0#u8).to_slice = ok (rng, out)) :
    (rng = .Ok () → (ek.key.mlkem.decoded = none → ParseHalts (slice pk 0 1184)) →
      high.hpke.PublicKey.encapsulate ⟨kem, .XWing ek⟩ ⦃ r => ∃ ct sh,
        r = .Ok (.Kem ct, sh) ∧
        let pair := encapsulateChecked (cpuX25519 o) (cpuX25519Base o) pk (toVec 64 out.val hout)
        bv ct.val = pair.2.toList ∧ SharedSecretOf kem pair.1.toList sh ⦄) ∧
    (rng = .Ok () → ek.key.mlkem.decoded = none → ¬ ParseHalts (slice pk 0 1184) →
      high.hpke.PublicKey.encapsulate ⟨kem, .XWing ek⟩ ⦃ _ => False ⦄div) ∧
    (∀ e, rng = .Err e →
      high.hpke.PublicKey.encapsulate ⟨kem, .XWing ek⟩ ⦃ r => r = .Err .RngFailed ⦄) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl halts
    have hb : CurveIfma o := by unfold CurveIfmaLadder at hc; tauto
    obtain ⟨_, he, c, s, rfl, hp⟩ := returned
      (XWing.encapsulate_api mlkem CanEncap h h3 hb hc ek pk ⟨hk.1, hk.2.1, hk.2.2, halts⟩ (.Ok ()) out hout hf
        (fun m _ => encaps_holds h3 hv _ m))
    apply WP.spec_mono (pq_encap (kem := kem) (.xwing ek) c.bytes.to_slice s.to_slice
      (by simp [Slice.length]) (by
        rw [he, WP.spec_ok]
        exact ⟨c, s, rfl, (WP.spec_ok _).mpr rfl, by simp [high.kem.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref]⟩))
    rintro _ ⟨sh, rfl, hsh⟩
    refine ⟨_, sh, rfl, ?_⟩
    rw [← hp]
    simpa only [arr_toList, Array.val_to_slice, true_and] using And.intro (rfl : bv c.bytes.val = _) hsh
  · rintro rfl hd hn
    have hb : CurveIfma o := by unfold CurveIfmaLadder at hc; tauto
    exact (pq_encap_result (kem := kem) (.xwing ek)).2.1 (XWing.encapsulate_api_div mlkem h hb hc ek out hf
      (encaps_div h3 hv _ _ hk.2.2 hd hn))
  · rintro e rfl
    apply (pq_encap_result (kem := kem) (.xwing ek)).2.2
    unfold high.kem.EncapsulationKey.encapsulate
    have failed : mid.xwing.EncapKey.encaps mlkem ek.key ⦃ res => res = .Err .RngFailed ⦄ := by
      obtain ⟨_, he⟩ := h.1
      unfold mid.xwing.EncapKey.encaps
      rw [he, bind_ok]
      step with Std.Array.to_slice_mut_spec (Std.Array.repeat 64#usize 0#u8) as ⟨sl, back, hsl, _⟩
      have hs : sl = (Std.Array.repeat 64#usize 0#u8).to_slice := by
        rw [Slice.eq_iff, hsl, Std.Array.val_to_slice]
      unfold mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
      rw [hs, hf, bind_ok]
      simp [core.result.Result.map_err,
        mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]
    apply WP.spec_bind failed
    rintro _ rfl
    run_try
    exact (WP.spec_ok _).mpr rfl

theorem xwing_encap (kem : high.hpke.Kem) (h : Runs) (h3 : RunsSha3)
    (hc : CurveIfmaLadder o) (hv : VgEncapsChecks .ML_KEM_768)
    (ek : high.kem.Impl.EncapsulationKey xwing) (pk : 𝔹 1216) (hk : EncapsAs mlkem (EkHas .ML_KEM_768) ek.key pk)
    (halts : ek.key.mlkem.decoded = none → ParseHalts (slice pk 0 1184))
    (out : Slice U8) (hout : out.length = 64)
    (hf : getrandom.fill (Std.Array.repeat 64#usize 0#u8).to_slice = ok (.Ok (), out)) :
    high.hpke.PublicKey.encapsulate ⟨kem, .XWing ek⟩ ⦃ r => ∃ ct sh,
      r = .Ok (.Kem ct, sh) ∧
      let pair := encapsulateChecked (cpuX25519 o) (cpuX25519Base o) pk (toVec 64 out.val hout)
      bv ct.val = pair.2.toList ∧ SharedSecretOf kem pair.1.toList sh ⦄ :=
  (xwing_encap_result kem h h3 hc hv ek pk hk (.Ok ()) out hout hf).1 rfl halts

theorem xwing_encap_div (kem : high.hpke.Kem) (h : Runs) (h3 : RunsSha3)
    (hc : CurveIfmaLadder o) (hv : VgEncapsChecks .ML_KEM_768)
    (ek : high.kem.Impl.EncapsulationKey xwing) (pk : 𝔹 1216)
    (hk : EncapsAs mlkem (EkHas .ML_KEM_768) ek.key pk)
    (out : Slice U8) (hf : getrandom.fill (Std.Array.repeat 64#usize 0#u8).to_slice = ok (.Ok (), out))
    (hd : ek.key.mlkem.decoded = none) (hn : ¬ ParseHalts (slice pk 0 1184)) :
    high.hpke.PublicKey.encapsulate ⟨kem, .XWing ek⟩ ⦃ _ => False ⦄div :=
  (xwing_encap_result kem h h3 hc hv ek pk hk (.Ok ()) out (getrandom.fill_length hf) hf).2.1 rfl hd hn

theorem xwing_decap (h : Runs) (h3 : RunsSha3) (hc : CurveIfmaLadder o)
    (hkc : VgKeyPairChecks .ML_KEM_768) (sk : high.kem.Impl.DecapsulationKey xwing)
    (pub : high.hpke.PublicKey) (seed : Std.Array U8 32#usize)
    (hk : KeyAs mlkem DecapAs EkAs (cpuX25519Base o) sk seed) (hl : b.length = 1120) :
    high.hpke.PrivateKey.decapsulate ⟨.XWing sk, pub⟩ b ⦃ r => ∃ sh, r = .Ok sh ∧
      SharedSecretOf pub.kem (rind.spec.xwing.decapsulate (cpuX25519 o) (cpuX25519Base o)
        (toVec 1120 b.val hl) (arr seed)).toList sh ⦄ := by
  obtain ⟨_, hp, hr⟩ := returned (XWing.ciphertext_new mlkem b)
  rw [ite_eq_left hl] at hr
  obtain ⟨c, rfl, hv⟩ := hr
  obtain ⟨s, hd, hs⟩ := returned (XWing.xwing_decapsulate mlkem h h3 hc DecapAs _ ciphertext_holds
    (decaps_holds h h3 hkc) sk.key (arr seed) hk.expanded c)
  have eq : arr c.bytes = toVec 1120 b.val hl := by
    apply XWing.vec_eq
    rw [arr_toList, hv]
    exact (MlKemCbd.toVec_toList 1120 b.val hl).symm
  rw [eq] at hs
  rw [← hs, arr_toList]
  rw [← Array.val_to_slice s]
  apply pq_decap (wire := b) (.xwing sk) pub s.to_slice (by simp [Slice.length])
  rw [hp, WP.spec_ok]
  refine ⟨c, rfl, ?_⟩
  unfold high.kem.DecapsulationKey.decapsulate
  refine WP.spec_bind (show high.kem.XWing.decapsulate mlkem sk.key c ⦃ r => r = s ⦄ from
    by rw [hd, WP.spec_ok]) ?_
  rintro _ rfl
  exact (WP.spec_ok _).2 (by simp [high.kem.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref])

/-! ## Agreement, from the random draw or recipient scalar to the KEM transcript -/

abbrev DhKey := high.agreement.PrivateKey
abbrev DhPublic := high.agreement.PublicKey
abbrev DhResult := core.result.Result high.agreement.Secret error.Error
abbrev publicBytes := high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref

def xAgreement (o : Option low.x86_64.curve25519_ifma.Curve25519Ifma)
    (d : Nat) (peer : List U8) (r : DhResult) : Prop :=
  if peer.length = 32 then
    if cpuX25519 o d (leNat peer) = 0 then r = .Err (.KeyRejected .SmallOrder)
    else ∃ s, r = .Ok (.X25519 s) ∧ leNat s.val = cpuX25519 o d (leNat peer)
  else r = .Err (.KeyRejected .WrongLength)

/-- The private scalar, public encoding and agreement result all use one curve. -/
inductive Key : high.hpke.DhKem → DhKey → Nat → (List U8 → Prop) →
    (List U8 → DhResult → Prop) → Prop where
  | x {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma} {k d} (hc : CurveIfmaLadder o) (hk : x25519Key o d k) :
      Key x25519 k d (fun b => b.length = 32 ∧ leNat b = cpuX25519Base o d) (xAgreement o d)
  | p256 {k d} (hv : RunsP256) (hd : d < n256) (hk : p256Key d k) :
      Key p256 k d (p256PublicKey d) (p256Agreement d)
  | p384 {k d} (hk : p384Key d k) : Key p384 k d (p384PublicKey d) (p384Agreement d)
  | p521 {k d} (hk : p521Key d k) : Key p521 k d (p521PublicKey d) (p521Agreement d)

section Agreement

variable {d : high.hpke.DhKem} {k : DhKey} {n : Nat} {pub : List U8 → Prop}
  {ag : List U8 → DhResult → Prop}

theorem Key.agree (h : Runs) (key : Key d k n pub ag) (peer : Slice U8) :
    high.agreement.PrivateKey.agree k peer ⦃ r => ag peer.val r ⦄ ∧
    publicBytes k.public ⦃ own => own.length ≤ 133 ∧ pub own.val ⦄ := by
  cases key with
  | x hc hk =>
    obtain ⟨x, hx, rfl, hp⟩ := hk
    exact ⟨x25519_agree h hc k x hx peer, WP.spec_mono hp fun _ h => ⟨by rw [h.1]; decide, h⟩⟩
  | p256 hv hd hk =>
    obtain ⟨x, hx, rfl, hp⟩ := hk
    exact ⟨p256_agree h hv k x hx hd peer, WP.spec_mono hp fun _ h => ⟨by rw [Slice.length, h.1]; decide, h⟩⟩
  | p384 hk =>
    obtain ⟨x, hx, rfl, hp⟩ := hk
    exact ⟨p384_agree h k x hx peer, WP.spec_mono hp fun _ h => ⟨by rw [Slice.length, h.1]; decide, h⟩⟩
  | p521 hk =>
    obtain ⟨x, hx, rfl, hp⟩ := hk
    exact ⟨p521_agree h k x hx peer, WP.spec_mono hp fun _ h => ⟨by rw [Slice.length, h.1], h⟩⟩

def Generated (d : high.hpke.DhKem) (r : core.result.Result DhKey error.Error) : Prop :=
  r = .Err .RngFailed ∨ ∃ k n pub ag, r = .Ok k ∧ Key d k n pub ag

def xGen (holds : Nat → DhKey → Prop)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8)
    (result : core.result.Result DhKey error.Error) : Prop :=
  match r with
  | .Err _ => result = .Err .RngFailed
  | .Ok _ => ∃ key, result = .Ok key ∧ holds (leNat out.val) key

/-- Keep the exact key-generation outcome in the encapsulation contract,
including which draw first produced a usable scalar. -/
inductive Random : high.hpke.DhKem → (core.result.Result DhKey error.Error → Prop) → Prop where
  | x {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma} (hc : CurveIfmaLadder o) (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8)
      (hf : getrandom.fill (Array.repeat 32#usize 0#u8).to_slice = ok (r, out)) :
      Random x25519 (xGen (x25519Key o) r out)
  | p256 (hv : RunsP256) (draws : Nat → P256.Draw)
      (hd : ∀ i, mid.p256.PrivateKey.draw i (Array.repeat 32#usize 0#u8).to_slice = ok (draws i)) :
      Random p256 (p256Keygen draws 0 64)
  | p384 (hv : RunsP384) (draws : Nat → P384.Draw)
      (hd : ∀ i, mid.p384.PrivateKey.draw i (Array.repeat 48#usize 0#u8).to_slice = ok (draws i)) :
      Random p384 (p384Keygen draws 0 64)
  | p521 (draws : Nat → P521.Draw)
      (hd : ∀ i, mid.p521.PrivateKey.draw i (Array.repeat 66#usize 0#u8).to_slice = ok (draws i)) :
      Random p521 (p521Keygen draws 0 64)

variable {G : core.result.Result DhKey error.Error → Prop}

theorem generate_dh (h : Runs) (rng : Random d G) :
    high.agreement.PrivateKey.generate d.agreement ⦃ r => G r ∧ Generated d r ⦄ := by
  cases rng with
  | x hc r out hf =>
    rename_i o
    apply WP.spec_mono (x25519_generate (o := o) h (by unfold CurveIfmaLadder at hc; tauto) r out hf)
    intro r' hr
    refine ⟨by cases r <;> exact hr, ?_⟩
    cases r with
    | Err _ => exact .inl hr
    | Ok _ =>
      obtain ⟨k, rfl, hk⟩ := hr
      exact .inr ⟨_, _, _, _, rfl, .x hc hk⟩
  | p256 hv draws hd =>
    apply WP.spec_mono (p256_generate h hv draws hd)
    intro r hr
    refine ⟨hr, ?_⟩
    suffices ∀ m i x, p256Keygen draws i m x → Generated p256 x from this 64 0 r hr
    clear hr r
    intro m
    induction m with
    | zero => exact fun _ _ hr => .inl hr
    | succ m ih =>
      intro i r hr
      rw [p256Keygen] at hr
      split at hr
      · exact .inl hr
      split at hr
      · rename_i hlt
        obtain ⟨k, rfl, hk⟩ := hr
        exact .inr ⟨_, _, _, _, rfl, .p256 hv hlt.2 hk⟩
      · exact ih _ _ hr
  | p384 hv draws hd =>
    apply WP.spec_mono (p384_generate h hv draws hd)
    intro r hr
    refine ⟨hr, ?_⟩
    suffices ∀ m i x, p384Keygen draws i m x → Generated p384 x from this 64 0 r hr
    clear hr r
    intro m
    induction m with
    | zero => exact fun _ _ hr => .inl hr
    | succ m ih =>
      intro i r hr
      rw [p384Keygen] at hr
      split at hr
      · exact .inl hr
      split at hr
      · obtain ⟨k, rfl, hk⟩ := hr
        exact .inr ⟨_, _, _, _, rfl, .p384 hk⟩
      · exact ih _ _ hr
  | p521 draws hd =>
    apply WP.spec_mono (p521_generate h draws hd)
    intro r hr
    refine ⟨hr, ?_⟩
    suffices ∀ m i x, p521Keygen draws i m x → Generated p521 x from this 64 0 r hr
    clear hr r
    intro m
    induction m with
    | zero => exact fun _ _ hr => .inl hr
    | succ m ih =>
      intro i r hr
      rw [p521Keygen] at hr
      split at hr
      · exact .inl hr
      split at hr
      · rename_i hlt
        obtain ⟨k, rfl, hk⟩ := hr
        exact .inr ⟨_, _, _, _, rfl, .p521 hk⟩
      · exact ih _ _ hr

def raw : high.agreement.Secret → Slice U8
  | .X25519 x => x.to_slice
  | .P256 x => x.to_slice
  | .P384 x => x.to_slice
  | .P521 x => x.to_slice

theorem raw_spec (s : high.agreement.Secret) :
    high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref s ⦃ b => b = raw s ⦄ ∧
    (raw s).length ≤ 2 ^ 56 := by
  cases s <;> simp [high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref, raw, Slice.length]

def transcript (kem : high.hpke.Kem) (d : high.hpke.DhKem)
    (s : high.agreement.Secret) (enc pk : Slice U8) :=
  extractAndExpand (hmacOf d.kdf) (tagLen d.kdf) kem.id.val (bv (raw s).val) (bv enc.val ++ bv pk.val)

theorem encap_dh (kem : high.hpke.Kem) (h : Runs) (hr : RunsHmac d.kdf) (rng : Random d G)
    (peer : DhPublic) (hp : publicBytes peer ⦃ p => p = b ⦄) (hl : b.length ≤ 133) :
    high.hpke.PublicKey.encapsulate ⟨kem, .Dh peer d⟩ ⦃ r =>
      (G (.Err .RngFailed) ∧ r = .Err .RngFailed) ∨
      ∃ k n pub ag, ∃ own : Slice U8, G (.Ok k) ∧ Key d k n pub ag ∧ pub own.val ∧
        publicBytes k.public = ok own ∧ ∃ a, ag b.val a ∧ match a with
        | .Err e => r = .Err e
        | .Ok s => ∃ sh, r = .Ok (.Dh k.public, sh) ∧ SharedSecretOf kem (transcript kem d s own b) sh ⦄ := by
  obtain ⟨_, hg, hgen, he | ⟨k, n, pub, ag, rfl, key⟩⟩ := returned (generate_dh h rng)
  · rw [he] at hg hgen
    simp [hgen, high.hpke.PublicKey.encapsulate, high.hpke.PublicKey.impl.kem,
      setup.low.generic.zeroise.ZeroableRef.get, hg, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  obtain ⟨ha, ho⟩ := Key.agree h key b
  obtain ⟨own, hown, hn, hv⟩ := returned ho
  obtain ⟨a, hag, hs⟩ := returned ha
  cases a with
  | Err e =>
    obtain ⟨_, hpeer, rfl⟩ := returned hp
    unfold publicBytes at hpeer
    simp only [high.hpke.PublicKey.encapsulate, high.hpke.PublicKey.encapsulate_dh,
      high.hpke.PublicKey.impl.kem, setup.low.generic.zeroise.ZeroableRef.get, hg, bind_ok,
      hpeer, hag, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    exact Or.inr ⟨_, _, _, _, _, hgen, key, hv, hown, _, hs, rfl⟩
  | Ok s =>
    apply WP.spec_mono (dh_encap (kem := kem) d hr k peer own (raw s) b s (by rw [hg, WP.spec_ok])
      hp (by rw [hag, WP.spec_ok]) (raw_spec s).1 (by unfold publicBytes at hown; rw [hown, WP.spec_ok])
      (raw_spec s).2 (by omega) (by omega))
    exact fun _ hx => .inr ⟨_, _, _, _, _, hgen, key, hv, hown, _, hs, hx⟩

def Parsed (d : high.hpke.DhKem) (b : Slice U8) (r : core.result.Result DhPublic error.Error) : Prop :=
  match d.agreement with
  | .X25519 => if b.length = 32 then ∃ pk, r = .Ok pk ∧ pk.algorithm = .X25519 ∧
      publicBytes pk ⦃ out => out = b ⦄ else r = .Err (.KeyRejected .WrongLength)
  | .ECDH_P256 => P256.sec1Outcome b.val (Normalized .ECDH_P256 65 (fun u => some (x962Coords u))) r
  | .ECDH_P384 => P384.sec1Outcome b.val (Normalized .ECDH_P384 97 (fun u => some (p384Coords u))) r
  | .ECDH_P521 => P521.sec1Outcome b.val (Normalized .ECDH_P521 133 (fun u => some (p521Coords u))) r

theorem Key.parse (h : Runs) (held : Held) (key : Key d k n pub ag) (b : Slice U8) :
    high.agreement.PublicKey.new d.agreement b ⦃ r => Parsed d b r ∧
      ∀ pk, r = .Ok pk → ∃ u, publicBytes pk ⦃ out => out = u ⦄ ⦄ := by
  cases key
  case' x => apply WP.spec_mono (x25519_parse h b)
  case x =>
    intro r hr
    refine ⟨hr, ?_⟩
    split at hr
    · obtain ⟨pk, rfl, _, hp⟩ := hr
      exact fun _ he => by cases he; exact ⟨_, hp⟩
    · intro pk he; simp [hr] at he
  case' p256 => apply WP.spec_mono (p256_parse h held b)
  case' p384 => apply WP.spec_mono (p384_parse h b)
  case' p521 => apply WP.spec_mono (p521_parse h b)
  all_goals
    intro r hr
    refine ⟨hr, ?_⟩
    intro pk he
    subst r
    simp only [P256.sec1Outcome, P384.sec1Outcome, P521.sec1Outcome,
      P256.x962Outcome, P384.x962Outcome, P521.x962Outcome] at hr
    repeat' split at hr
    all_goals
      first
      | contradiction
      | obtain ⟨_, h⟩ := hr; contradiction
      | obtain ⟨_, he, _, u, hp, _⟩ := hr; cases he; exact ⟨u, hp⟩

/-- Parse before agreement, preserving both rejection paths and hashing the
received encoding even when SEC 1 normalization changed it. -/
theorem decap_dh (h : Runs) (held : Held) (hr : RunsHmac d.kdf)
    (key : Key d k n pub ag) (pk : high.hpke.PublicKey) (hl : b.length ≤ 2 ^ 56) :
    high.hpke.PrivateKey.decapsulate ⟨.Dh k d, pk⟩ b ⦃ r =>
      ∃ p, Parsed d b p ∧ match p with
      | .Err e => r = .Err e
      | .Ok peer => ∃ u own, publicBytes peer = ok u ∧ publicBytes k.public = ok own ∧
        pub own.val ∧ ∃ a, ag u.val a ∧ match a with
        | .Err e => r = .Err e
        | .Ok s => ∃ sh, r = .Ok sh ∧ SharedSecretOf pk.kem (transcript pk.kem d s b own) sh ⦄ := by
  obtain ⟨p, hp, hv, hnorm⟩ := returned (Key.parse h held key b)
  cases p with
  | Err e =>
    simp only [high.hpke.PrivateKey.decapsulate, high.hpke.PrivateKey.kem, high.hpke.PublicKey.impl.kem,
      setup.low.generic.zeroise.ZeroableRef.get, bind_ok, hp, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    exact ⟨_, hv, rfl⟩
  | Ok peer =>
    obtain ⟨u, hu⟩ := hnorm peer rfl
    obtain ⟨u', hu', eq⟩ := returned hu
    subst u'
    obtain ⟨ha, ho⟩ := Key.agree h key u
    obtain ⟨own, hown, hn, hpub⟩ := returned ho
    obtain ⟨a, hag, hs⟩ := returned ha
    unfold publicBytes at hu' hown
    cases a with
    | Err e =>
      simp only [high.hpke.PrivateKey.decapsulate, high.hpke.PrivateKey.kem, high.hpke.PublicKey.impl.kem,
        setup.low.generic.zeroise.ZeroableRef.get, bind_ok, hp, hu', hag, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
      exact ⟨_, hv, u, own, hu', hown, hpub, _, hs, rfl⟩
    | Ok s =>
      apply WP.spec_mono (dh_decap d hr k pk peer u (raw s) own s (by rw [hp, WP.spec_ok]) hu
        (by rw [hag, WP.spec_ok]) (raw_spec s).1 (by rw [hown, WP.spec_ok]) (raw_spec s).2 hl (by omega))
      exact fun _ hx => ⟨_, hv, u, own, hu', hown, hpub, _, hs, hx⟩


/-! ## Loading keys through the public API -/

theorem load_dh (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (ht : table kem.id.val = dh d) {P : core.result.Result DhKey error.Error → Prop}
    (load : high.agreement.PrivateKey.from_scalar d.agreement b ⦃ r => P r ⦄) :
    high.hpke.PrivateKey.from_bytes kem b ⦃ r => ∃ x, P x ∧ r = match x with
      | .Ok k => .Ok ⟨.Dh k d, ⟨kem, .Dh k.public d⟩⟩
      | .Err e => .Err e ⦄ := by
  obtain ⟨x, hx, hp⟩ := returned load
  obtain ⟨e, he⟩ := he
  cases x <;> simp only [high.hpke.PrivateKey.from_bytes, he, bind_ok, high.hpke.Kem.load,
    ht, dh, liftKey, hx, high.hpke.DhKem.pair, high.agreement.PrivateKey.public_key,
    curves.high.agreement.PublicKey.Insts.CoreCloneClone.clone, Std.uncurry_apply_pair,
    high.hpke.PrivateKey.new, low.generic.zeroise.ZeroableRef.new,
    core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok, WP.spec_ok] <;> exact ⟨_, hp, rfl⟩

theorem load_x25519 (h : Runs) (hc : CurveIfma o) (hid : kem.id.val = 32) :
    high.hpke.PrivateKey.from_bytes kem b ⦃ r =>
      if b.length = 32 then ∃ k, r = .Ok ⟨.Dh k x25519, ⟨kem, .Dh k.public x25519⟩⟩ ∧
        x25519Key o (leNat b.val) k
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  apply WP.spec_mono (load_dh (kem := kem) (d := x25519) h.1 (by rw [hid]; rfl)
    (x25519_from_scalar h hc b))
  rintro _ ⟨x, hx, rfl⟩
  split at hx
  · obtain ⟨k, rfl, hk⟩ := hx
    rw [ite_eq_left (by assumption)]
    exact ⟨_, rfl, hk⟩
  · subst x; simp [*]

theorem load_nist (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (ht : table kem.id.val = dh d) (order : Nat) (holds : Nat → DhKey → Prop)
    (load : LoadsScalar d.agreement d.scalar_len.val order holds) :
    high.hpke.PrivateKey.from_bytes kem b ⦃ r =>
      if b.length = d.scalar_len.val then
        if 0 < beNat b.val ∧ beNat b.val < order then
          ∃ k, r = .Ok ⟨.Dh k d, ⟨kem, .Dh k.public d⟩⟩ ∧ holds (beNat b.val) k
        else r = .Err (.KeyRejected .ScalarOutOfRange)
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  apply WP.spec_mono (load_dh he ht (load b))
  rintro _ ⟨x, hx, rfl⟩
  split_ifs at hx ⊢
  · obtain ⟨k, rfl, hk⟩ := hx
    exact ⟨k, rfl, hk⟩
  · subst x; rfl
  · subst x; rfl

end Agreement

variable {A : high.kem.Impl} {sk : high.kem.Impl.DecapsulationKey A → high.hpke.Decap}
  {pk : high.kem.Impl.EncapsulationKey A → high.hpke.Encap}

theorem load_pq_result (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (ht : table kem.id.val = pq A sk pk) :
    (∀ {P : core.result.Result (high.kem.Impl.DecapsulationKey A) error.Error → Prop},
      high.kem.DecapsulationKey.from_seed A.inst b ⦃ r => P r ⦄ →
      high.hpke.PrivateKey.from_bytes kem b ⦃ r => ∃ x, P x ∧ r = match x with
        | .Ok k => .Ok ⟨sk k, ⟨kem, pk k.public⟩⟩
        | .Err e => .Err e ⦄) ∧
    (high.kem.DecapsulationKey.from_seed A.inst b ⦃ _ => False ⦄div →
      high.hpke.PrivateKey.from_bytes kem b ⦃ _ => False ⦄div) := by
  constructor
  · intro P load
    obtain ⟨x, hx, hp⟩ := returned load
    obtain ⟨e, he⟩ := he
    cases x <;> simp only [high.hpke.PrivateKey.from_bytes, he, bind_ok, high.hpke.Kem.load,
      ht, pq, liftKey, hx, Std.uncurry_apply_pair, high.hpke.PrivateKey.new, low.generic.zeroise.ZeroableRef.new,
      core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok] <;> exact ⟨_, hp, rfl⟩
  · intro hd
    obtain ⟨_, he⟩ := he
    simp only [high.hpke.PrivateKey.from_bytes, he, bind_ok, high.hpke.Kem.load,
      ht, pq, liftKey, divergent hd, bind_div, WP.dspec_div]

theorem load_pq (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (ht : table kem.id.val = pq A sk pk)
    {P : core.result.Result (high.kem.Impl.DecapsulationKey A) error.Error → Prop}
    (load : high.kem.DecapsulationKey.from_seed A.inst b ⦃ r => P r ⦄) :
    high.hpke.PrivateKey.from_bytes kem b ⦃ r => ∃ x, P x ∧ r = match x with
      | .Ok k => .Ok ⟨sk k, ⟨kem, pk k.public⟩⟩
      | .Err e => .Err e ⦄ :=
  (load_pq_result (b := b) he ht).1 load

theorem load_pq_div (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (ht : table kem.id.val = pq A sk pk)
    (hd : high.kem.DecapsulationKey.from_seed A.inst b ⦃ _ => False ⦄div) :
    high.hpke.PrivateKey.from_bytes kem b ⦃ _ => False ⦄div :=
  (load_pq_result (b := b) he ht).2 hd

theorem parse_pq_result (ht : table kem.id.val = pq A sk pk) :
    (∀ {P : core.result.Result (high.kem.Impl.EncapsulationKey A) error.Error → Prop},
      high.kem.EncapsulationKey.new A.inst b ⦃ r => P r ⦄ →
      high.hpke.PublicKey.new kem b ⦃ r => ∃ x, P x ∧ r = match x with
        | .Ok k => .Ok ⟨kem, pk k⟩
        | .Err e => .Err e ⦄) ∧
    (high.kem.EncapsulationKey.new A.inst b ⦃ _ => False ⦄div →
      high.hpke.PublicKey.new kem b ⦃ _ => False ⦄div) := by
  constructor
  · intro P load
    obtain ⟨x, hx, hp⟩ := returned load
    cases x <;> simp only [high.hpke.PublicKey.new, bind_ok, high.hpke.Kem.parse, ht, pq, liftKey, hx,
      low.generic.zeroise.ZeroableRef.new, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok] <;> exact ⟨_, hp, rfl⟩
  · intro hd
    simp only [high.hpke.PublicKey.new, high.hpke.Kem.parse, ht, pq, liftKey,
      divergent hd, bind_div, WP.dspec_div]

theorem parse_pq (ht : table kem.id.val = pq A sk pk)
    {P : core.result.Result (high.kem.Impl.EncapsulationKey A) error.Error → Prop}
    (load : high.kem.EncapsulationKey.new A.inst b ⦃ r => P r ⦄) :
    high.hpke.PublicKey.new kem b ⦃ r => ∃ x, P x ∧ r = match x with
      | .Ok k => .Ok ⟨kem, pk k⟩
      | .Err e => .Err e ⦄ :=
  (parse_pq_result (b := b) ht).1 load

theorem parse_pq_div (ht : table kem.id.val = pq A sk pk)
    (hd : high.kem.EncapsulationKey.new A.inst b ⦃ _ => False ⦄div) :
    high.hpke.PublicKey.new kem b ⦃ _ => False ⦄div :=
  (parse_pq_result (b := b) ht).2 hd

open MlKemKeygen (kgG)
open MlKemKem (seedD seedZ)

def seedBytes (kem : high.hpke.Kem) (b : Slice U8) (n : Nat) :=
  shake256 (deriveSeedInput kem.id.val (bv b.val) n) n

private theorem derive_pq_div (he : ∃ e, low.entry.Entry.new_secret = ok e) (h3 : RunsSha3)
    (ht : table kem.id.val = pq A sk pk) (hl : kem.private_len.val ≤ 66)
    (hd : ∀ seed : Slice U8, seed.length = kem.private_len.val →
      bv seed.val = seedBytes kem b seed.length →
      high.kem.DecapsulationKey.from_seed A.inst seed ⦃ _ => False ⦄div) :
    high.hpke.PrivateKey.derive kem b ⦃ _ => False ⦄div := by
  obtain ⟨_, he⟩ := he
  let out := (Array.repeat kem.private_len 0#u8).to_slice
  have ho : out.length = kem.private_len.val := by simp [out, Slice.length]
  obtain ⟨⟨_, seed⟩, hs, h⟩ := returned (labeled_derive_seed_spec h3 kem b out (by omega))
  simp only at h
  obtain ⟨rfl, hlen, hv⟩ := h
  rw [← hlen] at hv
  simp only [high.hpke.PrivateKey.derive, he, bind_ok, high.hpke.Kem.derive_pair, ht, pq,
    ite_eq_right (not_lt.mpr hl), show (Array.repeat kem.private_len 0#u8).to_slice = out from rfl, hs,
    liftKey]
  apply WP.dspec_bind (Pₘ := fun _ => False)
  · exact WP.dspec_bind (hd seed (hlen.trans ho) hv) (fun _ hf => hf.elim)
  exact fun _ hf => hf.elim

theorem derive_mlkem_result (h : Runs) (hs : Simd) (h3 : RunsSha3) (ps : ParameterSet) (h8x : Probes8x (k ps))
    (hkc : VgKeyPairChecks ps) (hv : VgEncapsChecks ps)
    (sk : high.kem.Impl.DecapsulationKey (alg ps) → high.hpke.Decap)
    (pk : high.kem.Impl.EncapsulationKey (alg ps) → high.hpke.Encap)
    (ht : table kem.id.val = pq (alg ps) sk pk) (hl : kem.private_len.val = 64) :
    ((∀ s : Std.Array U8 64#usize, bv s.val = seedBytes kem b 64 →
        ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (Vector.append (Vector.append (kgG ps (seedD s)).1 #v[(j : Byte)]) #v[(i : Byte)]).toList) →
      high.hpke.PrivateKey.derive kem b ⦃ r => ∃ key : high.kem.Impl.DecapsulationKey (alg ps),
        r = .Ok ⟨sk key, ⟨kem, pk key.public⟩⟩ ∧ bv key.seed.bytes.val = seedBytes kem b 64 ∧
        key.seed.held = 1#u64 ∧ KeyHolds ps key (KeyGen_internal ps (seedD key.seed.bytes) (seedZ key.seed.bytes)).2 ⦄) ∧
    (∀ (s : Std.Array U8 64#usize),
      bv s.val = seedBytes kem b 64 →
      ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (Vector.append (Vector.append (kgG ps (seedD s)).1 #v[(j : Byte)]) #v[(i : Byte)]).toList) →
      high.hpke.PrivateKey.derive kem b ⦃ _ => False ⦄div) := by
  constructor
  · intro halts
    let P := fun (seed : Slice U8) (x : core.result.Result (high.kem.Impl.DecapsulationKey (alg ps)) error.Error) =>
      ∃ key, x = .Ok key ∧ key.seed.bytes.val = seed.val ∧ key.seed.held = 1#u64 ∧
        KeyHolds ps key (KeyGen_internal ps (seedD key.seed.bytes) (seedZ key.seed.bytes)).2
    apply WP.spec_mono (derive_pq (b := b) h.1 h3 _ sk pk ht (by omega) P ?_)
    · rintro _ ⟨seed, hn, hv, _, ⟨key, rfl, he, hh, hk⟩, rfl⟩
      rw [hn, hl] at hv
      exact ⟨key, rfl, by rw [he]; exact hv, hh, hk⟩
    intro seed hn hv'
    rw [hl] at hn
    rw [hn] at hv'
    apply WP.spec_mono ((from_seed_fips h hs h3 ps h8x hkc hv seed).1 (fun s he =>
      halts s (by rw [he]; exact hv')))
    intro x hx
    rw [ite_eq_left hn] at hx
    obtain ⟨key, he, hb, hh, hk, _⟩ := hx
    exact ⟨key, he, hb, hh, hk⟩
  · intro s he hn
    apply derive_pq_div h.1 h3 ht (by omega)
    intro seed len hv'
    rw [len, hl, ← he] at hv'
    apply (from_seed_fips h hs h3 ps h8x hkc hv seed).2 s _ hn
    rw [← ofBv_bv s.val, ← hv', ofBv_bv]

theorem derive_mlkem (h : Runs) (hs : Simd) (h3 : RunsSha3) (ps : ParameterSet) (h8x : Probes8x (k ps))
    (hkc : VgKeyPairChecks ps) (hv : VgEncapsChecks ps)
    (sk : high.kem.Impl.DecapsulationKey (alg ps) → high.hpke.Decap)
    (pk : high.kem.Impl.EncapsulationKey (alg ps) → high.hpke.Encap)
    (ht : table kem.id.val = pq (alg ps) sk pk) (hl : kem.private_len.val = 64)
    (halts : ∀ s : Std.Array U8 64#usize, bv s.val = seedBytes kem b 64 →
      ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
      Halts (Vector.append (Vector.append (kgG ps (seedD s)).1 #v[(j : Byte)]) #v[(i : Byte)]).toList) :
    high.hpke.PrivateKey.derive kem b ⦃ r => ∃ key : high.kem.Impl.DecapsulationKey (alg ps),
      r = .Ok ⟨sk key, ⟨kem, pk key.public⟩⟩ ∧ bv key.seed.bytes.val = seedBytes kem b 64 ∧
      key.seed.held = 1#u64 ∧ KeyHolds ps key (KeyGen_internal ps (seedD key.seed.bytes) (seedZ key.seed.bytes)).2 ⦄ :=
  (derive_mlkem_result (b := b) h hs h3 ps h8x hkc hv sk pk ht hl).1 halts

theorem derive_mlkem_div (h : Runs) (hs : Simd) (h3 : RunsSha3) (ps : ParameterSet) (h8x : Probes8x (k ps))
    (hkc : VgKeyPairChecks ps) (hv : VgEncapsChecks ps)
    (sk : high.kem.Impl.DecapsulationKey (alg ps) → high.hpke.Decap)
    (pk : high.kem.Impl.EncapsulationKey (alg ps) → high.hpke.Encap)
    (ht : table kem.id.val = pq (alg ps) sk pk) (hl : kem.private_len.val = 64)
    (s : Std.Array U8 64#usize) (he : bv s.val = seedBytes kem b 64)
    (hn : ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
      Halts (Vector.append (Vector.append (kgG ps (seedD s)).1 #v[(j : Byte)]) #v[(i : Byte)]).toList)) :
    high.hpke.PrivateKey.derive kem b ⦃ _ => False ⦄div :=
  (derive_mlkem_result (b := b) h hs h3 ps h8x hkc hv sk pk ht hl).2 s he hn

theorem derive_xwing_result (h : Runs) (h3 : RunsSha3) (hc : CurveIfma o)
    (hkc : VgKeyPairChecks .ML_KEM_768) (hv : VgEncapsChecks .ML_KEM_768)
    (hid : kem.id.val = 0x647a) (hl : kem.private_len.val = 32) :
    ((∀ seed : 𝔹 32, seed.toList = seedBytes kem b 32 →
        KeygenHalts (slice (expanded seed) 0 32)) →
      high.hpke.PrivateKey.derive kem b ⦃ r => ∃ key : high.kem.Impl.DecapsulationKey xwing,
        r = .Ok ⟨.XWing key, ⟨kem, .XWing key.public⟩⟩ ∧ ∃ seed : Std.Array U8 32#usize,
          bv seed.val = seedBytes kem b 32 ∧ KeyAs mlkem DecapAs EkAs (cpuX25519Base o) key seed ⦄) ∧
    (∀ (s : 𝔹 32),
      s.toList = seedBytes kem b 32 →
      ¬ KeygenHalts (slice (expanded s) 0 32) →
      high.hpke.PrivateKey.derive kem b ⦃ _ => False ⦄div) := by
  constructor
  · intro halts
    let P := fun (seed : Slice U8) (x : core.result.Result (high.kem.Impl.DecapsulationKey xwing) error.Error) =>
      ∃ key s, x = .Ok key ∧ s.val = seed.val ∧ KeyAs mlkem DecapAs EkAs (cpuX25519Base o) key s
    apply WP.spec_mono (derive_pq (kem := kem) (b := b) h.1 h3 xwing .XWing .XWing
      (by rw [hid]; rfl) (by omega) P ?_)
    · rintro _ ⟨seed, hn, hv, _, ⟨key, s, rfl, he, hk⟩, rfl⟩
      rw [hn, hl] at hv
      exact ⟨key, rfl, s, by rw [he]; exact hv, hk⟩
    intro seed hn hv'
    rw [hl] at hn
    rw [hn] at hv'
    have hh := (XWingApi.from_seed h h3 hkc hv hc seed).1 (fun len =>
      halts _ (by rw [MlKemCbd.toVec_toList]; exact hv'))
    simpa only [hn, ↓reduceIte] using hh
  · intro s he hn
    apply derive_pq_div (A := xwing) (sk := .XWing) (pk := .XWing) h.1 h3 (by rw [hid]; rfl) (by omega)
    intro seed len hv'
    rw [hl] at len
    rw [len, ← he] at hv'
    apply (XWingApi.from_seed h h3 hkc hv hc seed).2 len
    have eq : toVec 32 seed.val len = s := by
      apply XWing.vec_eq
      rwa [MlKemCbd.toVec_toList]
    rwa [eq]

theorem derive_xwing (h : Runs) (h3 : RunsSha3) (hc : CurveIfma o)
    (hkc : VgKeyPairChecks .ML_KEM_768) (hv : VgEncapsChecks .ML_KEM_768)
    (hid : kem.id.val = 0x647a) (hl : kem.private_len.val = 32)
    (halts : ∀ seed : 𝔹 32, seed.toList = seedBytes kem b 32 →
      KeygenHalts (slice (expanded seed) 0 32)) :
    high.hpke.PrivateKey.derive kem b ⦃ r => ∃ key : high.kem.Impl.DecapsulationKey xwing,
      r = .Ok ⟨.XWing key, ⟨kem, .XWing key.public⟩⟩ ∧ ∃ seed : Std.Array U8 32#usize,
        bv seed.val = seedBytes kem b 32 ∧ KeyAs mlkem DecapAs EkAs (cpuX25519Base o) key seed ⦄ :=
  (derive_xwing_result (kem := kem) (b := b) h h3 hc hkc hv hid hl).1 halts

theorem derive_xwing_div (h : Runs) (h3 : RunsSha3) (hc : CurveIfma o)
    (hkc : VgKeyPairChecks .ML_KEM_768) (hv : VgEncapsChecks .ML_KEM_768)
    (hid : kem.id.val = 0x647a) (hl : kem.private_len.val = 32)
    (s : 𝔹 32) (he : s.toList = seedBytes kem b 32)
    (hn : ¬ KeygenHalts (slice (expanded s) 0 32)) :
    high.hpke.PrivateKey.derive kem b ⦃ _ => False ⦄div :=
  (derive_xwing_result (kem := kem) (b := b) h h3 hc hkc hv hid hl).2 s he hn

/-! ## Nonterminating SampleNTT

The primitive contracts distinguish divergence from a panic. No key wrapping,
key schedule or export follows a divergent operation. -/

theorem generate_pq_div (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (ht : table kem.id.val = pq A sk pk)
    (hd : high.kem.DecapsulationKey.generate A.inst ⦃ _ => False ⦄div) :
    high.hpke.PrivateKey.generate kem ⦃ _ => False ⦄div :=
  (generate_result (kem := kem) he).2 ht hd

theorem sender_div (he : ∃ e, low.entry.Entry.new_secret = ok e) (suite : high.hpke.Suite)
    (pk : high.hpke.PublicKey) (info : Slice U8) (hd : high.hpke.PublicKey.encapsulate pk ⦃ _ => False ⦄div) :
    high.hpke.Sender.new suite pk info ⦃ _ => False ⦄div ∧
    high.hpke.Exporter.sender suite.kdf pk info ⦃ _ => False ⦄div :=
  (sender_result he suite.kdf pk info).2.2.2 suite.aead hd

theorem recipient_div (he : ∃ e, low.entry.Entry.new_secret = ok e) (suite : high.hpke.Suite)
    (sk : high.hpke.PrivateKey) (wire info : Slice U8)
    (hd : high.hpke.PrivateKey.decapsulate sk wire ⦃ _ => False ⦄div) :
    high.hpke.Recipient.new suite sk wire info ⦃ _ => False ⦄div ∧
    high.hpke.Exporter.recipient suite.kdf sk wire info ⦃ _ => False ⦄div :=
  (recipient_result he suite.kdf sk wire info).2.2.2 suite.aead hd

end rind.x86_64.constructors
