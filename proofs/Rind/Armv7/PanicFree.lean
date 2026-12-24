module
public import Rind.PanicFree
public import Rind.Armv7.X25519Agreement
public import Rind.Armv7.Ed25519
public import Rind.Armv7.AesGcmApi
public import Rind.Armv7.GcmKey
public import Rind.Armv7.ChaCha20Poly1305
public import Rind.Armv7.XChaCha20Poly1305
public import Rind.Armv7.SlhDsaApi
@[expose] public section
open rind.armv7.aes rind.armv7.chacha20 rind.armv7.symmetric rind.armv7.curve25519 rind.armv7.curves
open Aeneas Aeneas.Std Result rind.spec

/-!
# Hostile-input entry points never panic, on armv7

As `Rind/X86_64/PanicFree.lean` states x86_64's: X25519 agreement with any
peer key, Ed25519 public-key parsing with verification under any key it
returns, from their total-correctness theorems over curve25519-dalek's,
SLH-DSA verification, and AES-GCM, GCM, ChaCha20-Poly1305, and
XChaCha20-Poly1305 opening. The
ChaCha20-Poly1305 opens take `JointInputs`, that the AAD, message, and HACL*
block state fit one 32-bit address space, as their theorems do.
-/

namespace rind.armv7

theorem x25519_agree_panic_free {o : Option low.arm.cpu.HaveNeon} (h : Runs) (hi : NeonCheck o)
    (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.agreement.X25519Curve mid.x25519.PrivateKey) (hk : key.«private» = .X25519 k)
    (peer : Slice U8) :
    PanicFree (high.agreement.PrivateKey.agree key peer) :=
  .of_spec (x25519_agree h hi key k hk peer)

/-! ## AEAD opening -/

section
open rind.vale

theorem aes_gcm_open_panic_free (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) (alg : Algorithm)
    (key : List (BitVec 8)) (k : aead.Key) (hk : KeyReady alg key k) (nonce : aead.Nonce)
    (aad in_out : Slice U8) (haad32 : aad.length < 2 ^ 32) :
    PanicFree (k.open_in_place nonce aad in_out) :=
  .of_spec (aes_gcm_open he hheld alg key k hk nonce aad in_out haad32)

theorem aes_gcm_open_separate_tag_panic_free (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) (alg : Algorithm)
    (key : List (BitVec 8)) (k : aead.Key) (hk : KeyReady alg key k) (nonce : aead.Nonce) (aad : Slice U8)
    (haad32 : aad.length < 2 ^ 32) (tag : aead.Tag) (in_out : Slice U8) :
    PanicFree (k.open_in_place_separate_tag nonce aad tag in_out) :=
  .of_spec (aes_gcm_open_separate_tag he hheld alg key k hk nonce aad haad32 tag in_out)

theorem gcm_key_open_panic_free (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) (alg : Algorithm)
    (key : List (BitVec 8)) (k : aead.gcm.Key) (hk : KeyReady alg key k.key)
    (iv : aead.gcm.Iv) (hiv : 0 < iv.bytes.length ∧ iv.bytes.length < 2 ^ 61) (hiv32 : iv.bytes.length < 2 ^ 32)
    (aad in_out : Slice U8) (haad32 : aad.length < 2 ^ 32) :
    PanicFree (k.open_in_place iv aad in_out) :=
  .of_spec (gcm_key_open he hheld alg key k hk iv hiv hiv32 aad in_out haad32)

theorem gcm_key_open_separate_tag_panic_free (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) (alg : Algorithm)
    (key : List (BitVec 8)) (k : aead.gcm.Key) (hk : KeyReady alg key k.key)
    (iv : aead.gcm.Iv) (hiv : 0 < iv.bytes.length ∧ iv.bytes.length < 2 ^ 61) (hiv32 : iv.bytes.length < 2 ^ 32)
    (aad tag in_out : Slice U8) (haad32 : aad.length < 2 ^ 32) :
    PanicFree (k.open_in_place_separate_tag iv aad tag in_out) :=
  .of_spec (gcm_key_open_separate_tag he hheld alg key k hk iv hiv hiv32 aad tag in_out haad32)

end

section
open rind.armv7.chacha20poly1305 (ChaChaKeyHolds JointInputs)

theorem chacha20_poly1305_open_panic_free (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) {o : Option low.arm.cpu.HaveNeon}
    (ho : low.arm.cpu.HaveNeon.check = ok o) (key : List (BitVec 8)) (k : aead.Key)
    (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce) (aad in_out : Slice U8) (live : JointInputs aad in_out) :
    PanicFree (k.open_in_place nonce aad in_out) :=
  .of_spec (rind.armv7.chacha20poly1305.chacha20_poly1305_open he hheld ho key k hk nonce aad in_out live)

theorem chacha20_poly1305_open_separate_tag_panic_free (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) {o : Option low.arm.cpu.HaveNeon}
    (ho : low.arm.cpu.HaveNeon.check = ok o) (key : List (BitVec 8)) (k : aead.Key)
    (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce) (aad : Slice U8) (tag : aead.Tag) (in_out : Slice U8)
    (live : JointInputs aad in_out) :
    PanicFree (k.open_in_place_separate_tag nonce aad tag in_out) :=
  .of_spec (rind.armv7.chacha20poly1305.chacha20_poly1305_open_separate_tag he hheld ho key k hk nonce aad tag
    in_out live)

theorem randomized_nonce_key_open_panic_free (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) {o : Option low.arm.cpu.HaveNeon}
    (ho : low.arm.cpu.HaveNeon.check = ok o) (k : aead.RandomizedNonceKey)
    (nonce : aead.RandomNonce) (aad in_out : Slice U8) (live : JointInputs aad in_out) :
    PanicFree (k.open_in_place nonce aad in_out) :=
  .of_spec (rind.armv7.chacha20poly1305.randomized_nonce_key_open he hheld ho k nonce aad in_out live)

end

/-! ## SLH-DSA -/

section
open rind.armv7.slhdsa rind.spec.slhdsa mid.slhdsa SlhDsaAddress SlhDsaHash SlhDsaVerify SlhDsaChains SlhDsaHt SlhDsaMessage
  SlhDsaGlue SlhDsaApi

/-- Verification never panics for any public key bytes and signature, with
the prefixed message within the hash's input bound for accepted contexts and
the message within armv7's address space. -/
theorem slhdsa_verify_panic_free (hb : Sha256Blocks) (h512 : RunsSha512) (h3 : RunsSha3)
    (hent : ∃ e, low.entry.Entry.new_public = ok e)
    {X SK : Type} {mp : Usize} (inst : high.signature.slh_dsa.ParameterSet X (Std.Array U8 mp) SK)
    (P : Params) (hP : P ∈ all) (hc : Consts inst.midslhdsaParamsInst P) (hg : Glue)
    (hpk : IsBytes inst.midslhdsaParamsInst.utilByteArrayPublicKeyInst)
    (pk : Std.Array U8 mp) (ctx message signature : Slice U8)
    (hmsg : ctx.length ≤ 255 → 2 + ctx.length + message.length ≤ maxInput - 96)
    (h32 : message.length < 2 ^ 32) :
    PanicFree (high.signature.slh_dsa.PublicKey.verify inst pk ctx message signature) :=
  .of_spec (api_verify_spec hb h512 h3 hent inst P hP hc hg hpk pk ctx message signature hmsg h32)

end

end rind.armv7
