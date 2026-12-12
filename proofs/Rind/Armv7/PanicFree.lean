module
public import Rind.PanicFree
public import Rind.Armv7.X25519
public import Rind.Armv7.Ed25519
public import Rind.Armv7.AesGcmApi
public import Rind.Armv7.GcmKey
public import Rind.Armv7.ChaCha20Poly1305
public import Rind.Armv7.XChaCha20Poly1305
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# Hostile-input entry points never panic, on armv7

As `Rind/X86_64/PanicFree.lean` states x86_64's: X25519 agreement with any
peer key, Ed25519 public-key parsing with verification under any key it
returns, from their total-correctness theorems over curve25519-dalek's, and
AES-GCM, GCM, ChaCha20-Poly1305, and XChaCha20-Poly1305 opening. The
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

/-- `PublicKey::new` for Ed25519 never panics, and neither does `verify` with
any key it returns. -/
theorem ed25519_verify_panic_free (h : Runs) (hs : RunsSha512) (key : Slice U8) :
    high.signature.ed25519.PublicKey.new key ⦃ r =>
      ∀ pk, r = .Ok pk → ∀ msg sig : Slice U8, msg.length + 64 < 2 ^ 64 →
        PanicFree (high.signature.ed25519.PublicKey.verify pk msg sig) ⦄ := by
  apply WP.spec_mono (ed25519_public_key_new h hs key)
  rintro r hr pk rfl msg sig hm
  split_ifs at hr
  simp at hr
  exact .of_spec (hr msg sig hm)

/-! ## AEAD opening -/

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

end rind.armv7
