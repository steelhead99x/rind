module
public import Rind.PanicFree
public import Rind.Mcu.ChaCha20Poly1305Api
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# Panic freedom for AEAD opening on ESP32-S3

The split 26-bit Poly1305 path covers ChaCha20-Poly1305 with appended or
separate tags and XChaCha20-Poly1305 with appended tags. Each result follows
from `ChaCha20Poly1305Api.lean` under its entry checks and 32-bit slice bound.
-/

namespace rind.mcu

open rind.mcu.symmetric chacha20poly1305

theorem chacha20_poly1305_open_panic_free (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ())
    (key : List (BitVec 8)) (k : aead.Key) (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce)
    (aad in_out : Slice U8) (hfit : in_out.length < 2^32) :
    PanicFree (k.open_in_place nonce aad in_out) :=
  .of_spec (chacha20_poly1305_open he hheld key k hk nonce aad in_out hfit)

theorem chacha20_poly1305_open_separate_tag_panic_free (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ())
    (key : List (BitVec 8)) (k : aead.Key) (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce) (aad : Slice U8)
    (tag : aead.Tag) (in_out : Slice U8) (hfit : in_out.length < 2^32) :
    PanicFree (k.open_in_place_separate_tag nonce aad tag in_out) :=
  .of_spec (chacha20_poly1305_open_separate_tag he hheld key k hk nonce aad tag in_out hfit)

theorem randomized_nonce_key_open_panic_free (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) (k : aead.RandomizedNonceKey)
    (nonce : aead.RandomNonce) (aad in_out : Slice U8) (hfit : in_out.length < 2^32) :
    PanicFree (k.open_in_place nonce aad in_out) :=
  .of_spec (randomized_nonce_key_open he hheld k nonce aad in_out hfit)

end rind.mcu
