module
public import Rind.X86_64.RsaOaep
public import Rind.X86_64.RsaLoad
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa

/-!
# RSAES-OAEP from the x86_64 API

Aeneas translates both operations from `high::rsa` down, and the returned
buffers' `AsRef`. As for signatures, we model the function pointers
above them. `admin/prove` checks this quote against the Rust:

```rust
pub(crate) struct ZeroableRef<T: 'static>(Option<&'static T>);

impl<T> ZeroableRef<T> {
    pub(crate) const fn new(value: &'static T) -> Self {
        Self(Some(value))
    }

    pub(crate) fn get(&self) -> &'static T {
        self.0.expect("wiped only on drop")
    }
}

type Encrypt =
    for<'a> fn(&rsa::VerifyingKey, &'a mut [u8], &[u8], &[u8]) -> Result<&'a [u8], Error>;

type Decrypt = for<'a> fn(&rsa::SigningKey, &'a mut [u8], &[u8], &[u8]) -> Result<&'a [u8], Error>;

pub struct OaepAlgorithm {
    hash: OaepHash,
    // The only paths to the hash's code, as the signature algorithms hold.
    encrypt: Encrypt,
    decrypt: Decrypt,
    max_message_len: fn(usize) -> usize,
}

enum OaepHash {
    Sha1,
    Sha256,
    Sha384,
    Sha512,
}

const fn oaep<H: Hash>(hash: OaepHash) -> OaepAlgorithm {
    OaepAlgorithm {
        hash,
        encrypt: rsa::VerifyingKey::encrypt_oaep::<H>,
        decrypt: rsa::SigningKey::decrypt_oaep::<H>,
        max_message_len: pkcs1::oaep_max_message_len::<H>,
    }
}

pub static OAEP_SHA256: OaepAlgorithm = oaep::<Sha256>(OaepHash::Sha256);

pub static OAEP_SHA384: OaepAlgorithm = oaep::<Sha384>(OaepHash::Sha384);

pub static OAEP_SHA512: OaepAlgorithm = oaep::<Sha512>(OaepHash::Sha512);

pub static OAEP_SHA1: OaepAlgorithm = oaep::<LegacySha1>(OaepHash::Sha1);

pub struct DecryptingKey {
    key: rsa::SigningKey,
    public: EncryptingKey,
}

    fn algorithm(&self) -> &'static OaepAlgorithm {
        self.public.algorithm()
    }

    pub fn decrypt(&self, ciphertext: &[u8], label: &[u8]) -> Result<Plaintext, Error> {
        let _entry = low::Entry::new_secret();
        let mut output = [0; MAX_PUBLIC_MODULUS_BYTES];
        let plaintext = (self.algorithm().decrypt)(&self.key, &mut output, ciphertext, label)?;
        Ok(Plaintext(Buffer::from_slice(plaintext)))
    }

pub struct EncryptingKey {
    key: rsa::VerifyingKey,
    algorithm: low::ZeroableRef<OaepAlgorithm>,
    // Aligned like the key's `u64` words, which is 4 bytes on i686 and 8 on
    // armv7, so any padding a `DecryptingKey` needs falls inside this value,
    // which its drop wipes whole.
    encoding: Buffer<{ rsa::MAX_PUBLIC_KEY_LEN }>,
    _align: [u64; 0],
}

    fn new_unchecked(algorithm: &'static OaepAlgorithm, key: rsa::VerifyingKey) -> Self {
        Self {
            encoding: Buffer::encoded(key.to_pkcs1_der(&mut [0; rsa::MAX_PUBLIC_KEY_LEN])),
            algorithm: low::ZeroableRef::new(algorithm),
            key,
            _align: [],
        }
    }

    fn algorithm(&self) -> &'static OaepAlgorithm {
        self.algorithm.get()
    }

    pub fn encrypt(&self, message: &[u8], label: &[u8]) -> Result<Ciphertext, Error> {
        let mut output = [0; MAX_PUBLIC_MODULUS_BYTES];
        let ciphertext = (self.algorithm().encrypt)(&self.key, &mut output, message, label)?;
        Ok(Ciphertext(Buffer::from_slice(ciphertext)))
    }

```

A live key's `ZeroableRef` holds the algorithm it was given. Its DER, alignment,
and the algorithm's debug name and length query are not read by either method.
Construction is proved in `RsaOaepLoad`. Drop is outside this model. The two
`map`s are identities because Aeneas represents each newtype by its buffer.
-/

namespace rind.x86_64
open rind.x86_64.rsa

namespace high.oaep

/-- The two operations bound by `oaep::<H>`. -/
structure OaepAlgorithm where
  encrypt : high.rsa.VerifyingKey → Slice U8 → Slice U8 → Slice U8 →
    Result (core.result.Result (Slice U8) error.Error × Slice U8)
  decrypt : high.rsa.SigningKey → Slice U8 → Slice U8 → Slice U8 →
    Result (core.result.Result (Slice U8) error.Error × Slice U8)

/-- Both operations use the same hash, including for MGF1. -/
def algorithmFor {Self C S : Type} (inst : high.hash.Hash Self C S) : OaepAlgorithm :=
  ⟨high.rsa.VerifyingKey.encrypt_oaep inst, high.rsa.SigningKey.decrypt_oaep inst⟩

def OAEP_SHA1 := algorithmFor high.hash.LegacySha1.Insts.RindHighHashHashSha1ContextSha1State
def OAEP_SHA256 := algorithmFor high.hash.Sha256.Insts.RindHighHashHashSha256ContextSha256State
def OAEP_SHA384 := algorithmFor high.hash.Sha384.Insts.RindHighHashHashSha384ContextSha384State
def OAEP_SHA512 := algorithmFor high.hash.Sha512.Insts.RindHighHashHashSha512ContextSha512State

/-- A public key bound to one algorithm. -/
structure EncryptingKey where
  key : high.rsa.VerifyingKey
  algorithm : OaepAlgorithm
  encoding : high.signature.Buffer 1088#usize

/-- A private key and its algorithm-bound public key. -/
structure DecryptingKey where
  key : high.rsa.SigningKey
  «public» : EncryptingKey

/-- `EncryptingKey::encrypt`. -/
def EncryptingKey.encrypt (self : EncryptingKey) (message label : Slice U8) :
    Result (core.result.Result rsa.high.oaep.Ciphertext error.Error) := do
  let (r, _) ← self.algorithm.encrypt self.key (Array.repeat 1024#usize 0#u8).to_slice message label
  match r with
  | .Err e => ok (.Err e)
  | .Ok output =>
    let buffer ← high.signature.Buffer.from_slice 1024#usize output
    ok (.Ok buffer)

/-- `DecryptingKey::decrypt` takes its algorithm from the public key. -/
def DecryptingKey.decrypt (self : DecryptingKey) (ciphertext label : Slice U8) :
    Result (core.result.Result rsa.high.oaep.Plaintext error.Error) := do
  let _ ← low.entry.Entry.new_secret
  let (r, _) ← self.public.algorithm.decrypt self.key (Array.repeat 1024#usize 0#u8).to_slice ciphertext label
  match r with
  | .Err e => ok (.Err e)
  | .Ok output =>
    let buffer ← high.signature.Buffer.from_slice 1024#usize output
    ok (.Ok buffer)

end high.oaep

/-- The caller sees exactly the returned span if the underlying operation
wrote it at the front of the buffer, or the same error. -/
private theorem oaep_write_spec
    (write : Slice U8 → Result (core.result.Result (Slice U8) error.Error × Slice U8))
    (P : core.result.Result (List Byte) error.Error → Prop)
    (hw : ∀ out : Slice U8, out.length = 1024 → write out ⦃ r out' =>
      match r with
      | .Ok s => P (.Ok (bv s.val)) ∧ out'.length = out.length ∧ out'.val.take s.length = s.val
      | .Err e => P (.Err e) ⦄) :
    (do
      let (r, _) ← write (Array.repeat 1024#usize 0#u8).to_slice
      match r with
      | .Err e => ok (core.result.Result.Err e)
      | .Ok output =>
        let buffer ← high.signature.Buffer.from_slice 1024#usize output
        ok (core.result.Result.Ok buffer)) ⦃ (r : core.result.Result (high.signature.Buffer 1024#usize) error.Error) =>
      match r with
      | .Ok b => high.signature.Buffer.Insts.CoreConvertAsRefSliceU8.as_ref b ⦃ s => P (.Ok (bv s.val)) ⦄
      | .Err e => P (.Err e) ⦄ := by
  have hz : (Array.repeat 1024#usize 0#u8).to_slice.length = 1024 := by
    simp only [Slice.length, Array.val_to_slice]; exact (Array.repeat 1024#usize 0#u8).property
  apply WP.spec_bind (hw _ hz)
  rintro ⟨r, out⟩ h
  cases r with
  | Err e => exact (WP.spec_ok _).mpr h
  | Ok s =>
    obtain ⟨hp, hl, ht⟩ := h
    rw [hz] at hl
    have hs : s.length ≤ 1024 := by
      have h := congrArg List.length ht
      rw [List.length_take] at h
      unfold Slice.length at *
      omega
    apply WP.spec_bind (buffer_from_slice_spec (N := 1024#usize) s hs)
    intro b hb
    simp only [WP.spec_ok]
    exact WP.spec_mono hb fun _ hb => hb ▸ hp

/-- The leading zero octet of a full-width OAEP block puts its representative
below the modulus, even when the top byte of the modulus is only one. -/
private theorem oaep_representative (H : List Byte → List Byte) (L : Nat)
    (hL : 0 < L) (hH : ∀ m, (H m).length = L) (N : Nat) (hn : 0 < N)
    (label message seed EM : List Byte) (hs : seed.length = L)
    (h : emeOaepEncode H L label message seed (octetLen N) = some EM) :
    EM.length = octetLen N ∧ os2ip EM < N := by
  unfold emeOaepEncode at h
  split at h
  · cases h
  · rename_i fits
    cases h
    rw [List.append_assoc]
    generalize ht : List.zipWith _ seed _ ++ _ = tail
    have hl : tail.length = octetLen N - 1 := by
      rw [← ht]
      simp only [List.length_append, List.length_zipWith, mgf1_length H L hL hH, hs, hH,
        List.length_replicate, List.length_singleton]
      omega
    refine ⟨by rw [List.length_append, List.length_singleton, hl]; omega, ?_⟩
    rw [os2ip_append, show os2ip [0x00] = 0 by rfl, zero_mul, zero_add]
    calc os2ip tail < 256 ^ tail.length := os2ip_lt _
      _ = 2 ^ (8 * (octetLen N - 1)) := by rw [hl, pow_mul]; norm_num
      _ ≤ 2 ^ (N.size - 1) := Nat.pow_le_pow_right (by norm_num) (by unfold octetLen; omega)
      _ ≤ N := two_pow_size_le N hn

/-- RSAES-OAEP-ENCRYPT with the actual system draw. Only a fitting message
needs a seed. A draw that fails returns `RngFailed`. -/
def OaepEncrypted (N E : Nat) (H : List Byte → List Byte) (L : Usize)
    (label message : List Byte) (r : core.result.Result (List Byte) error.Error) : Prop :=
  if octetLen N < 2 * L.val + 2 ∨ octetLen N - 2 * L.val - 2 < message.length then
    r = .Err .WrongLength
  else
    ∃ status seed, mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill ()
        (Array.repeat L 0#u8).to_slice = ok (status, (), seed) ∧ seed.length = L.val ∧
      match status with
      | .Ok () => ∃ c, r = .Ok c ∧ rsaesOaepEncrypt N E H L.val label message (bv seed.val) = some c
      | .Err _ => r = .Err .RngFailed

variable {Self C S : Type} {inst : high.hash.Hash Self C S} {H : List Byte → List Byte}
  {B max : Nat} {Abs : List U8 → S → Prop} {CAbs : List U8 → C → Prop}

set_option maxHeartbeats 2000000 in
/-- `EncryptingKey::encrypt` returns RFC 8017 section 7.1.1's ciphertext
for the seed drawn, or the length or randomness error. -/
theorem rsa_oaep_encrypt_spec (h : Runs) {L : Usize} (hs : HashSpec inst H B L.val max Abs CAbs)
    (hnew : inst.new ⦃ c => CAbs [] c ⦄) (hz : inst.zeroed_output ⦃ d => outLen d.id = L.val ⦄)
    (hL : 0 < L.val) (hmax : 2048 ≤ max) (hf : getrandom.Returns L)
    (pk : high.oaep.EncryptingKey) (ha : pk.algorithm = high.oaep.algorithmFor inst)
    (N E : Nat) (hk : KeyLoaded pk.key N E)
-- BEGIN x86_64
    (hp : MontProducts ((N.size + 63) / 64)) (hi : IfmaCheckReturns)
-- END x86_64
    (message label : Slice U8) (hl : label.length ≤ max) :
    pk.encrypt message label ⦃ r =>
      match r with
      | .Ok c => rsa.high.oaep.Ciphertext.Insts.CoreConvertAsRefSliceU8.as_ref c ⦃ s =>
          OaepEncrypted N E H L (bv label.val) (bv message.val) (.Ok (bv s.val)) ⦄
      | .Err e => OaepEncrypted N E H L (bv label.val) (bv message.val) (.Err e) ⦄ := by
  obtain ⟨hinv, hN, hE, hused⟩ := hk
  obtain ⟨-, hu, hodd, -, -, -, -, -, hsize, -⟩ := show PubKeyInv pk.key from hinv
  rw [hN] at hodd hsize
  have hn : 0 < N := by omega
  unfold high.oaep.EncryptingKey.encrypt
  rw [ha]
  apply oaep_write_spec
    (fun out => high.rsa.VerifyingKey.encrypt_oaep inst pk.key out message label) (OaepEncrypted N E H L (bv label.val) (bv message.val))
  intro out hout
  simp only [high.rsa.VerifyingKey.encrypt_oaep]
  step with new_secret_spec h
  step with modulus_len_bytes_spec pk.key hinv as ⟨k, hkv⟩
  rw [hN] at hkv
  have hk1024 : k.val ≤ 1024 := by rw [hkv, octetLen]; omega
  step with get_mut_prefix_spec out k (by omega) as ⟨o, back, buf, ho, hbuf, _, hback⟩
  subst o
  step as ⟨em, _, hem, heml, _⟩
  have hzeros (src : Slice U8) (hs : src.val = em.val.slice 1 (1 + L.val)) (hl : src.length = L.val) :
      src.val = List.replicate L.val 0#u8 := by
    rw [hs, hem]
    unfold Slice.length at hl
    rw [hs, hem] at hl
    simp only [List.slice, Array.repeat_val, List.drop_replicate, List.take_replicate,
      List.length_replicate] at hl ⊢
    rw [hl]
  step with encode_oaep_spec hs hnew hz hL hmax mid.rng.SystemRandom.Insts.RindMidRngRandomSource ()
    em (by omega) message label hl (fun src hv hlen => oaep_seed_draw hf src (hzeros src hv hlen))
    as ⟨r, em', hr⟩
  rw [heml, hkv] at hr
  unfold OaepEncrypted
  rw [bv_length]
  have hm : message.length = message.val.length := rfl
  rw [hm] at hr
  split at hr
  · rename_i bad
    rw [hr]
    simp [bad, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  · rename_i good
    obtain ⟨src, seed, hsrc, hfill, hlen, henc⟩ := hr
    have hsrc' : src = (Array.repeat L 0#u8).to_slice := by
      apply Slice.ext
      rw [Array.val_to_slice, Array.repeat_val]
      apply hzeros src hsrc
      rw [Slice.length, hsrc, List.slice, List.length_take, List.length_drop]
      change min _ (em.length - 1) = _
      omega
    subst src
    rcases r with ⟨⟩ | e
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      obtain ⟨heml', hlt⟩ := oaep_representative H L.val hL hs.out.2.2.2.2 N hn _ _ _ _
        (by rw [bv_length]; exact hlen) henc
      rw [bv_length] at heml'
      rw [os2ip_bv] at hlt
      step with from_secret_bytes_spec em' (by show em'.val.length ≤ 1024; omega)
        as ⟨rm, m, hrm, hmu, hmv⟩
      subst rm
      have hmu' : m.used.val ≤ (128#usize).val := by
        rw [hmu, Slice.length, heml']; change _ ≤ 128; omega
      have hc := clean_of_bytes m em'.val hmv hmu
      have hmz : wordsNat (m.words.val.drop m.used.val) = 0 := by
        rw [PrivKey.clean_drop hc hmu', wordsNat_replicate_zero]
      simp only [bind_ok]
-- BEGIN x86_64
      step with public_op_spec pk.key hinv (by rw [hused]; exact hp) hi m hmu' hmz as ⟨rc, hrc⟩
-- END x86_64
-- aarch64:       step with public_op_spec pk.key hinv (mont_products _) m hmu' hmz as ⟨rc, hrc⟩
      have hmval : wordsNat (lowWords m m.used) = beNat em'.val := hc.symm.trans hmv
      cases rc with
      | Err e =>
        simp only [hN, hmval] at hrc
        omega
      | Ok c =>
        obtain ⟨-, hcu, hcv⟩ := hrc
        rw [hmval, hE, hN] at hcv
        simp only [low.ct.into_public, bind_ok]
        step with i2osp_spec c buf (by rw [hcu]; exact hu) as ⟨rx, x, hx, _⟩
        obtain ⟨rfl, hxl, hxv⟩ := hx (by
          rw [hcu, hcv, hbuf, hkv]; exact lt_octetLen _ _ (Nat.mod_lt _ hn))
        rw [hcu, hcv] at hxv
        rw [hbuf] at hxl
        simp only [bind_ok, WP.spec_ok, good, ↓reduceIte]
        refine ⟨⟨.Ok (), seed, hfill, hlen, _, rfl, ?_⟩, ?_, ?_⟩
        · simp only [rsaesOaepEncrypt, henc, Option.bind_some, os2ip_bv, rsavp1, hlt, ↓reduceIte]
          rw [← hxv, ← hkv, ← hxl]; exact i2osp_beNat _
        · rw [Slice.length, hback x hxl, List.length_setSlice!]
        · rw [hback x hxl]
          exact take_setSlice_zero _ _ (show x.length ≤ out.length by omega)
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok, WP.spec_ok, good, ↓reduceIte]
      exact ⟨.Err e, seed, hfill, hlen, by rw [henc]⟩

/-- The extra fault check precedes decoding. A CRT result that does not
raise back to the input is a fault only for an in-range ciphertext of the
right length. All RFC decryption errors have the same public result. -/
def OaepDecrypted (N E P Q DP DQ QI : Nat) (H : List Byte → List Byte) (L : Nat)
    (label ciphertext : List Byte) (r : core.result.Result (List Byte) error.Error) : Prop :=
  let c := os2ip ciphertext
  if ciphertext.length = octetLen N ∧ c < N ∧ rsasp1Crt P Q DP DQ QI c ^ E % N ≠ c then
    r = .Err .Fault
  else
    r = match rsaesOaepDecrypt N P Q DP DQ QI H L label ciphertext with
      | some message => .Ok message
      | none => .Err .DecryptFailed

set_option maxHeartbeats 2000000 in
/-- `DecryptingKey::decrypt` implements RFC 8017 section 7.1.2 with RSADP
by the CRT, subject to the same fault check as signing. -/
theorem rsa_oaep_decrypt_spec (h : Runs) {L : Nat} (hs : HashSpec inst H B L max Abs CAbs)
    (hnew : inst.new ⦃ c => CAbs [] c ⦄) (hz : inst.zeroed_output ⦃ d => outLen d.id = L ⦄)
    (hL : 0 < L) (hmax : 2048 ≤ max) (held : low.entry.Entry.assert_held = ok ())
-- BEGIN x86_64
    (adx : Option low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok adx)
    (hi : IfmaCheckReturns)
-- END x86_64
    (dk : high.oaep.DecryptingKey) (ha : dk.public.algorithm = high.oaep.algorithmFor inst)
    (N E D P Q DP DQ QI : Nat) (hk : RsaKeyPairOf ⟨dk.key, ⟨dk.public.key⟩⟩ N E D P Q DP DQ QI)
-- BEGIN x86_64
    (hp : MontProducts ((N.size + 63) / 64))
    (hcrt : dk.key.ifma.w = 0#usize → CrtProducts adx (keyWords P Q))
-- END x86_64
-- aarch64:     (hcrt : dk.key.p.used.val = 16 ∨ dk.key.p.used.val = 32)
    (ciphertext label : Slice U8) (hl : label.length ≤ max) :
    dk.decrypt ciphertext label ⦃ r =>
      match r with
      | .Ok m => rsa.high.oaep.Plaintext.Insts.CoreConvertAsRefSliceU8.as_ref m ⦃ s =>
          OaepDecrypted N E P Q DP DQ QI H L (bv label.val) (bv ciphertext.val) (.Ok (bv s.val)) ⦄
      | .Err e => OaepDecrypted N E P Q DP DQ QI H L (bv label.val) (bv ciphertext.val) (.Err e) ⦄ := by
  obtain ⟨hinv, hpub, hkl, -, hP, hQ, hDP, hDQ, hQI, hw, -⟩ := hk
  simp only at hinv hpub hkl hP hQ hDP hDQ hQI hw
  rw [hpub] at hkl
  obtain ⟨-, hN, hE, hused⟩ := hkl
  obtain ⟨-, hu, -, -, -, -, -, -, hsize, -⟩ := hinv.1
  have hkey : ∀ c, keyRsasp1 dk.key c = rsasp1Crt P Q DP DQ QI c := by
    intro c; unfold keyRsasp1; rw [hP, hQ, hDP, hDQ, hQI]
  unfold high.oaep.DecryptingKey.decrypt
  step with new_secret_spec h
  rw [ha]
  apply oaep_write_spec
    (fun out => high.rsa.SigningKey.decrypt_oaep inst dk.key out ciphertext label) (OaepDecrypted N E P Q DP DQ QI H L (bv label.val) (bv ciphertext.val))
  intro out hout
  simp only [high.rsa.SigningKey.decrypt_oaep, mid.rsa_priv.RsaPrivateKey.modulus_len_bytes]
  step with new_secret_spec h
  step with modulus_len_bytes_spec dk.key.public hinv.1 as ⟨k, hkv⟩
  have hk1024 : k.val ≤ 1024 := by rw [hkv, octetLen]; omega
  rw [hN] at hkv
  split
  · rename_i hne
    have hbad : ciphertext.val.length ≠ octetLen N := by
      intro heq
      have : ciphertext.len = k := by rw [UScalar.eq_equiv, hkv, ← heq]; rfl
      simp [this] at hne
    simp [OaepDecrypted, rsaesOaepDecrypt, bv_length, hbad]
  · rename_i heq
    have hlen : ciphertext.val.length = k.val := by simpa [UScalar.eq_equiv] using heq
    step with posint_from_bytes_spec ciphertext (beNat_lt_8192 _ (by omega)) as ⟨rc, c, hrc, hcu, hcz, hcv, _⟩
    subst hrc
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
-- BEGIN x86_64
    step with private_op_spec h.2.2.2 adx hadx hi dk.key hinv (by rw [hused]; exact hp)
      (by rw [hw]; exact hcrt) c hcu hcz as ⟨rm, hr⟩
-- END x86_64
-- aarch64:     step with private_op_spec dk.key hinv hcrt c hcu as ⟨rm, hr⟩
    cases rm with
    | Err e =>
      simp only [PrivateOpResult, hcv, hkey, hE, hN] at hr
      rcases hr with ⟨rfl, hge⟩ | ⟨rfl, hlt, hne⟩
      · simp [high.rsa.SigningKey.decrypt_oaep.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
          OaepDecrypted, rsaesOaepDecrypt, os2ip_bv, Nat.not_lt.mpr hge]
      · simp [high.rsa.SigningKey.decrypt_oaep.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
          OaepDecrypted, bv_length, hlen, hkv, os2ip_bv, hlt, hne]
    | Ok m =>
      obtain ⟨hlt, hmu, hmv, hcheck⟩ := hr
      have hmlt : wordsNat (lowWords m m.used) < N := by
        rw [hmv, ← hN]; exact keyRsasp1_lt dk.key hinv _
      rw [hcv, hN] at hlt
      rw [hcv, hkey] at hmv
      rw [hcv, hkey, hE, hN] at hcheck
      simp only [bind_ok]
      step as ⟨em, _, _, heml, _⟩
      step with i2osp_spec m em (by rw [hmu]; exact hu) as ⟨r, em', hfit, _⟩
      obtain ⟨rfl, heml', hemv⟩ := hfit (by rw [heml, hkv]; exact lt_octetLen _ _ hmlt)
      have hi2 := i2osp_beNat em'.val
      rw [hemv, hmv, ← Slice.length, heml', heml, hkv] at hi2
      simp only [bind_ok]
      step with decode_oaep_spec hs hnew hz hL hmax held em' label out (by omega) hl (by omega)
        as ⟨r, out', _, hd⟩
      simp only [OaepDecrypted, rsaesOaepDecrypt, bv_length, hlen, hkv, os2ip_bv,
        hlt, hcheck, ne_eq, not_true_eq_false, and_false, and_self, ↓reduceIte, hi2, Option.bind_some]
      cases r with
      | Err e =>
        obtain ⟨rfl, hd⟩ := hd
        rw [hd]
      | Ok s =>
        obtain ⟨hd, ho⟩ := hd
        rw [hd]
        exact ⟨rfl, ho⟩

/-- Decryption with a valid key: RSAES-OAEP-DECRYPT, section 7.1.2, with
RSADP as `c^d mod n`, the first form RFC 8017 gives the private key. The
fault check never fails. -/
def OaepDecryptedValid (N D : Nat) (H : List Byte → List Byte) (L : Nat)
    (label ciphertext : List Byte) (r : core.result.Result (List Byte) error.Error) : Prop :=
  r = match (if ciphertext.length = octetLen N ∧ os2ip ciphertext < N then
      (i2osp (os2ip ciphertext ^ D % N) (octetLen N)).bind (emeOaepDecode H L label) else none) with
    | some message => .Ok message
    | none => .Err .DecryptFailed

/-- For prime factors the CRT relations turn RSADP by the CRT into `c^d mod n`
and rule the fault out. -/
theorem OaepDecrypted.valid {N E D P Q DP DQ QI L : Nat} {H : List Byte → List Byte}
    {label ciphertext : List Byte} {r : core.result.Result (List Byte) error.Error}
    (hrel : CrtRelations N P Q D DP DQ QI E) (hP : P.Prime) (hQ : Q.Prime)
    (h : OaepDecrypted N E P Q DP DQ QI H L label ciphertext r) :
    OaepDecryptedValid N D H L label ciphertext r := by
  unfold OaepDecrypted at h
  dsimp only at h
  rw [if_neg fun hf => hf.2.2 (hrel.rsasp1Crt_pow hP hQ hf.2.1)] at h
  rw [OaepDecryptedValid, h, rsaesOaepDecrypt, hrel.rsasp1Crt_eq hP hQ]
  split <;> rename_i heq <;> rw [heq]

/-- `DecryptingKey::decrypt` with a key whose factors are prime, from the CRT
relations its loader checked: RFC 8017 section 7.1.2 with `d`. -/
theorem rsa_oaep_decrypt_valid_spec (h : Runs) {L : Nat} (hs : HashSpec inst H B L max Abs CAbs)
    (hnew : inst.new ⦃ c => CAbs [] c ⦄) (hz : inst.zeroed_output ⦃ d => outLen d.id = L ⦄)
    (hL : 0 < L) (hmax : 2048 ≤ max) (held : low.entry.Entry.assert_held = ok ())
-- BEGIN x86_64
    (adx : Option low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok adx)
    (hi : IfmaCheckReturns)
-- END x86_64
    (dk : high.oaep.DecryptingKey) (ha : dk.public.algorithm = high.oaep.algorithmFor inst)
    (N E D P Q DP DQ QI : Nat) (hk : RsaKeyPairOf ⟨dk.key, ⟨dk.public.key⟩⟩ N E D P Q DP DQ QI)
    (hPp : P.Prime) (hQp : Q.Prime)
-- BEGIN x86_64
    (hp : MontProducts ((N.size + 63) / 64))
    (hcrt : dk.key.ifma.w = 0#usize → CrtProducts adx (keyWords P Q))
-- END x86_64
-- aarch64:     (hcrt : dk.key.p.used.val = 16 ∨ dk.key.p.used.val = 32)
    (ciphertext label : Slice U8) (hl : label.length ≤ max) :
    dk.decrypt ciphertext label ⦃ r =>
      match r with
      | .Ok m => rsa.high.oaep.Plaintext.Insts.CoreConvertAsRefSliceU8.as_ref m ⦃ s =>
          OaepDecryptedValid N D H L (bv label.val) (bv ciphertext.val) (.Ok (bv s.val)) ⦄
      | .Err e => OaepDecryptedValid N D H L (bv label.val) (bv ciphertext.val) (.Err e) ⦄ := by
-- BEGIN x86_64
  apply WP.spec_mono (rsa_oaep_decrypt_spec h hs hnew hz hL hmax held adx hadx hi dk ha N E D P Q DP
    DQ QI hk hp hcrt ciphertext label hl)
-- END x86_64
-- aarch64:   apply WP.spec_mono (rsa_oaep_decrypt_spec h hs hnew hz hL hmax held dk ha N E D P Q DP
-- aarch64:     DQ QI hk hcrt ciphertext label hl)
  rintro (m | e) hr
  · exact WP.spec_mono hr fun s hs => hs.valid hk.crt hPp hQp
  · exact hr.valid hk.crt hPp hQp

end rind.x86_64
