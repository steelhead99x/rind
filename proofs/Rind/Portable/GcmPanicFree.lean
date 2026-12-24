module
public import Rind.PanicFree
public import Rind.Portable.GcmKey
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale

/-!
# Opening AES-GCM never panics on the portable backend

As `Rind/X86_64/PanicFree.lean` states x86_64's: whatever the ciphertext, tag
and AAD, for `aead::Key` and the custom-IV key. `admin/prove` copies this module
for the MCUs.
-/

namespace rind.portable
open rind.portable.aes rind.portable.symmetric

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

end rind.portable
