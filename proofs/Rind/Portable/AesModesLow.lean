module
public import Rind.Portable.AesCipher
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd rind.modes

/-!
# `low::portable`'s AES-CTR and AES-CBC

`low::portable::aes_ctr` and `aes_cbc` over the bitsliced keys of `Rind.Portable.AesSchedule`, as
the theorems x86_64's `AesModesApi.lean` reads. `admin/prove` copies this module for the MCUs.
-/

namespace rind.portable.aes
open rind.portable.low.portable.aes_nohw

/-- `aes_ctr::apply` is SP 800-38A's CTR mode under the key, from the counter block of the nonce and
the big-endian `counter`, counting in its last 32 bits. -/
theorem aes_ctr_apply_spec (alg : Algorithm) (key : List (BitVec 8)) (k : low.portable.aes.AesKey)
    (hk : AesIs alg key k) (nonce : Std.Array U8 12#usize) (counter : U32) (inout : Slice U8) :
    low.portable.aes_ctr.apply k nonce counter inout ⦃ r =>
      bvs r.val = aesCtr alg key 32 (bvs nonce.val ++ be32 counter.val) (bvs inout.val) ⦄ :=
  portable_ctr_apply_spec hk nonce counter inout

/-- `aes_cbc::encrypt` is SP 800-38A's CBC encryption of the blocks under the key, from `iv`. -/
theorem aes_cbc_encrypt_spec (alg : Algorithm) (key : List (BitVec 8)) (k : low.portable.aes.AesKey)
    (hk : AesIs alg key k) (iv : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize)) :
    low.portable.aes_cbc.encrypt k iv blocks ⦃ r =>
      r.val.flatMap (fun b => bvs b.val) =
        cbcEncrypt alg key (bvs iv.val) (blocks.val.flatMap fun b => bvs b.val) ⦄ :=
  WP.spec_mono (aes_key_cbc_encrypt_spec hk iv blocks) fun _ h => h.2

/-- `aes_cbc::decrypt` is SP 800-38A's CBC decryption of the blocks under the key, from `iv`. -/
theorem aes_cbc_decrypt_spec (alg : Algorithm) (key : List (BitVec 8)) (k : low.portable.aes.AesDecKey)
    (hk : AesDecIs alg key k) (iv : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize)) :
    low.portable.aes_cbc.decrypt k iv blocks ⦃ r =>
      r.val.flatMap (fun b => bvs b.val) =
        cbcDecrypt alg key (bvs iv.val) (blocks.val.flatMap fun b => bvs b.val) ⦄ :=
  WP.spec_mono (aes_dec_key_cbc_decrypt_spec hk iv blocks) fun _ h => h.2

end rind.portable.aes
