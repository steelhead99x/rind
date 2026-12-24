module
public import Rind.X86_64.VgHmacAudit
public import Rind.X86_64.KdfWitnesses
public section

open Aeneas Aeneas.Std Result rind.spec

/-!
# The digest, HMAC and HKDF APIs over SHA-2

`DigestApi`, `HmacApi` and `Hkdf` prove their theorems for every algorithm at
once, so on x86_64 they assume SHA-1's block functions (`Sha1Blocks`), which
nothing proves yet. These are the same theorems for SHA-2 alone, with VG's key
setup supplied by `hmacVg`. They assume only that the entry checks pass and that
each CPU dispatch picks a path. Once x86_64 proves `Sha1Blocks`, pin the general
theorems again, with `hmacVg` beside them, and delete this module.
-/

namespace rind.x86_64.sha2

/-! ## The digest API

`sha512_family_digest` and `sha512_family_context` cover SHA-384 and SHA-512. -/

theorem digest_spec (h : Sha256Blocks) (data : Slice U8) (hl : data.length ≤ maxInput) :
    high.digest.digest .SHA256 data ⦃ d =>
      outLen d.algorithm = 32 ∧ digestBytes d = sha256.hash (bv data.val) ⦄ :=
  x86_64.digest_spec .SHA256 ⟨.inr rfl, h.entry, h⟩ data hl

theorem digest_ctx_update_spec (h : Sha256Blocks) (p : List U8) (c : high.digest.Context)
    (hc : CtxOf .SHA256 p c) (data : Slice U8) (hl : p.length + data.length ≤ maxInput) :
    high.digest.Context.update c data ⦃ c' => CtxOf .SHA256 (p ++ data.val) c' ⦄ :=
  x86_64.digest_ctx_update_spec .SHA256 ⟨.inr rfl, h.entry, h⟩ p c hc data hl

theorem digest_ctx_finish_spec (h : Sha256Blocks) (p : List U8) (c : high.digest.Context)
    (hc : CtxOf .SHA256 p c) (hl : p.length ≤ maxInput) :
    high.digest.Context.finish c ⦃ d =>
      outLen d.algorithm = 32 ∧ digestBytes d = sha256.hash (bv p) ⦄ :=
  x86_64.digest_ctx_finish_spec .SHA256 ⟨.inr rfl, h.entry, h⟩ p c hc hl

/-! ## HMAC and HKDF -/

variable {a : high.hmac.Algorithm}
  (ha : a = .HMAC_SHA256 ∨ a = .HMAC_SHA384 ∨ a = .HMAC_SHA512)
  (h256 : Sha256Blocks) (h512 : RunsSha512)
include ha h256 h512

/-- HMAC over SHA-2 needs only the environment. -/
theorem runsHmac : RunsHmac a := by
  rcases ha with rfl | rfl | rfl
  · exact ⟨h256.entry, h256⟩
  all_goals exact ⟨h256.entry, runsHmac512 h512⟩

theorem key_new_spec (key : Slice U8) (hk : key.length ≤ maxInput) :
    high.hmac.Key.new a key ⦃ k => KeyOf a (bv key.val) k ⦄ :=
  x86_64.key_new_spec a (runsHmac ha h256 h512) key hk

theorem sign_spec (key : List Byte) (k : high.hmac.Key) (hk : KeyOf a key k) (m : Slice U8)
    (hm : hmacBlock a + m.length ≤ maxInput) :
    high.hmac.sign k m ⦃ d =>
      outLen d.algorithm = tagLen a ∧ digestBytes d = hmacOf a key (bv m.val) ⦄ :=
  x86_64.sign_spec a (runsHmac ha h256 h512) key k hk m hm

theorem verify_spec (key : List Byte) (k : high.hmac.Key) (hk : KeyOf a key k) (m t : Slice U8)
    (hm : hmacBlock a + m.length ≤ maxInput) :
    high.hmac.verify k m t ⦃ r =>
      r = if bv t.val = hmacOf a key (bv m.val) then .Ok () else .Err .BadSignature ⦄ :=
  x86_64.verify_spec a (runsHmac ha h256 h512) key k hk m t hm

theorem context_with_key_spec (key : List Byte) (k : high.hmac.Key) (hk : KeyOf a key k) :
    high.hmac.Context.with_key k ⦃ s => StreamOf a key [] s ⦄ :=
  x86_64.context_with_key_spec a (runsHmac ha h256 h512) key k hk

theorem context_update_spec (key : List Byte) (p : List U8) (s : high.hmac.Context)
    (hs : StreamOf a key p s) (b : Slice U8)
    (hm : hmacBlock a + p.length + b.length ≤ maxInput) :
    high.hmac.Context.update s b ⦃ s' => StreamOf a key (p ++ b.val) s' ⦄ :=
  x86_64.context_update_spec' a (runsHmac ha h256 h512) key p s hs b hm

theorem context_sign_spec (key : List Byte) (p : List U8) (s : high.hmac.Context)
    (hs : StreamOf a key p s) (hm : hmacBlock a + p.length ≤ maxInput) :
    high.hmac.Context.sign s ⦃ d =>
      outLen d.algorithm = tagLen a ∧ digestBytes d = hmacOf a key (bv p) ⦄ :=
  x86_64.context_sign_spec a (runsHmac ha h256 h512) key p s hs hm

theorem salt_extract_spec (salt : List Byte) (k : high.hmac.Key) (hk : KeyOf a salt k)
    (secret : Slice U8) (hm : hmacBlock a + secret.length ≤ maxInput) :
    kdf.high.hkdf.Salt.extract k secret ⦃ prk =>
      KeyOf a (hkdfExtract (hmacOf a) salt (bv secret.val)) prk ⦄ :=
  kdf.salt_extract_spec a (runsHmac ha h256 h512) salt k hk secret hm

theorem prk_fill_spec (prk : List Byte) (k : high.hmac.Key) (hk : KeyOf a prk k)
    (info : Slice (Slice U8))
    (hinfo : hmacBlock a + tagLen a + (kdf.infoBytes info).length + 1 ≤ maxInput) (out : Slice U8) :
    kdf.high.hkdf.Prk.fill k info out ⦃ r =>
      if out.length ≤ 255 * tagLen a then
        r.1 = .Ok () ∧ r.2.length = out.length ∧
          bv r.2.val = hkdfExpand (hmacOf a) (tagLen a) prk (bv (kdf.infoBytes info)) out.length
      else r = (.Err .WrongLength, out) ⦄ :=
  kdf.prk_fill_spec a (runsHmac ha h256 h512) prk k hk info hinfo out

theorem hkdf_fill (salt ikm : Slice U8) (info : Slice (Slice U8)) (out : Slice U8)
    (hs : salt.length ≤ maxInput) (hm : hmacBlock a + ikm.length ≤ maxInput)
    (hinfo : hmacBlock a + tagLen a + (kdf.infoBytes info).length + 1 ≤ maxInput)
    (hL : out.length ≤ 255 * tagLen a) :
    ((do
      let s ← kdf.high.hkdf.Salt.new a salt
      let prk ← kdf.high.hkdf.Salt.extract s ikm
      kdf.high.hkdf.Prk.fill prk info out) :
      Result ((core.result.Result Unit kdf.error.Error) × Slice U8)) ⦃ r =>
      r.1 = .Ok () ∧ bv r.2.val = hkdfExpand (hmacOf a) (tagLen a)
        (hkdfExtract (hmacOf a) (bv salt.val) (bv ikm.val)) (bv (kdf.infoBytes info)) out.length ⦄ :=
  kdf.hkdf_fill a (runsHmac ha h256 h512) salt ikm info out hs hm hinfo hL

end rind.x86_64.sha2

/-! ## Witnesses -/

namespace rind.x86_64.witness.sha2

private theorem inputBound : 193 ≤ maxInput := by unfold maxInput; scalar_tac

private theorem blockBound : 128 ≤ maxInput := Nat.le_trans (by decide) inputBound

private abbrev emptyInfo : Slice (Slice U8) := (Array.repeat 0#usize emptyBytes).to_slice

variable (h256 : Sha256Checks) (h512 : RunsSha512)
include h256

theorem digest : hypotheses_of% sha2.digest_spec :=
  ⟨sha256Blocks h256, emptyBytes, by decide, trivial⟩

theorem digestUpdate : hypotheses_of% sha2.digest_ctx_update_spec :=
  ⟨sha256Blocks h256, [], ⟨.SHA256, .Fresh⟩, ⟨rfl, rfl⟩, emptyBytes, by decide, trivial⟩

theorem digestFinish : hypotheses_of% sha2.digest_ctx_finish_spec :=
  ⟨sha256Blocks h256, [], ⟨.SHA256, .Fresh⟩, ⟨rfl, rfl⟩, by decide, trivial⟩

include h512

private theorem stream : ∃ s, StreamOf .HMAC_SHA512 [] [] s := by
  obtain ⟨k, hk⟩ := key (runsHmac512 h512)
  exact WP.spec_exists (sha2.context_with_key_spec (.inr (.inr rfl)) (sha256Blocks h256) h512 [] k hk)

theorem newKey : hypotheses_of% sha2.key_new_spec :=
  ⟨.HMAC_SHA512, .inr (.inr rfl), sha256Blocks h256, h512, emptyBytes, by decide, trivial⟩

theorem sign : hypotheses_of% sha2.sign_spec := by
  obtain ⟨k, hk⟩ := key (runsHmac512 h512)
  exact ⟨.HMAC_SHA512, .inr (.inr rfl), sha256Blocks h256, h512, [], k, hk, emptyBytes, blockBound, trivial⟩

theorem verify : hypotheses_of% sha2.verify_spec := by
  obtain ⟨k, hk⟩ := key (runsHmac512 h512)
  exact ⟨.HMAC_SHA512, .inr (.inr rfl), sha256Blocks h256, h512, [], k, hk, emptyBytes, emptyBytes, blockBound,
    trivial⟩

theorem withKey : hypotheses_of% sha2.context_with_key_spec := by
  obtain ⟨k, hk⟩ := key (runsHmac512 h512)
  exact ⟨.HMAC_SHA512, .inr (.inr rfl), sha256Blocks h256, h512, [], k, hk, trivial⟩

theorem update : hypotheses_of% sha2.context_update_spec := by
  obtain ⟨s, hs⟩ := stream h256 h512
  exact ⟨.HMAC_SHA512, .inr (.inr rfl), sha256Blocks h256, h512, [], [], s, hs, emptyBytes, blockBound, trivial⟩

theorem finish : hypotheses_of% sha2.context_sign_spec := by
  obtain ⟨s, hs⟩ := stream h256 h512
  exact ⟨.HMAC_SHA512, .inr (.inr rfl), sha256Blocks h256, h512, [], [], s, hs, blockBound, trivial⟩

theorem extract : hypotheses_of% sha2.salt_extract_spec := sign h256 h512

theorem fill : hypotheses_of% sha2.prk_fill_spec := by
  obtain ⟨k, hk⟩ := key (runsHmac512 h512)
  exact ⟨.HMAC_SHA512, .inr (.inr rfl), sha256Blocks h256, h512, [], k, hk, emptyInfo, inputBound, emptyBytes, trivial⟩

theorem hkdf : hypotheses_of% sha2.hkdf_fill :=
  ⟨.HMAC_SHA512, .inr (.inr rfl), sha256Blocks h256, h512, emptyBytes, emptyBytes, emptyInfo, emptyBytes,
    by decide, blockBound, inputBound, by decide, trivial⟩

end rind.x86_64.witness.sha2
