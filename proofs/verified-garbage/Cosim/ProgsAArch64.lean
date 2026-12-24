module
public import Cosim.Progs
public import VerifiedGarbage.Impl.ChaCha20.AArch64.Stream
public import VerifiedGarbage.Impl.EcKey.P256.AArch64
public import VerifiedGarbage.Impl.EcKey.P384.AArch64
public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.Allocated
public import VerifiedGarbage.Impl.Ecdsa.Verify.P384.AArch64
public import VerifiedGarbage.Impl.MlKem.AArch64.Fn
public import VerifiedGarbage.Impl.P256.EcdhJac
public import VerifiedGarbage.Impl.Pbkdf2.Md.AnyKey.AArch64
public import VerifiedGarbage.Impl.Rsa.AArch64.Fn
public import VerifiedGarbage.Impl.Sha1.AArch64.Sha2
public import VerifiedGarbage.Impl.Sha1.AArch64.Stream
public import VerifiedGarbage.Impl.Sha256.AArch64.Sha2
public import VerifiedGarbage.Impl.Sha256.AArch64.Stream
public import VerifiedGarbage.Impl.Sha3.AArch64.Sha3.Vector
public import VerifiedGarbage.Impl.Sha512.AArch64.Sha3
public import VerifiedGarbage.Impl.Sha512.AArch64.Stream
@[expose] public section

/-! The AArch64 roots printed by vg-print. Rind.VgAudit checks each entry
against the registered code, including all callee programs. -/

namespace Cosim.Progs
open VG VG.Impl

/-- Hash functions used by PBKDF2. SHA-384 and SHA-512 share compression. -/
def pbkdf2 (hash family suffix : String) (p : MdStream.AArch64.Params)
    (d w : Nat) (init compress : Prog AArch64.isa) : Prog AArch64.isa :=
  let comp := "vg_" ++ family ++ "_compress" ++ suffix
  Pbkdf2.Md.AArch64.Fn.pbkdf2Shared hash {
    P := Pbkdf2.AArch64.ofMd p
    D := d
    W := w
    compN := comp
    compC := compress
    initN := "vg_" ++ hash ++ "_init"
    initC := init
    updN := "vg_" ++ family ++ "_update_scratch" ++ suffix
    updC := MdStream.AArch64.update p comp compress
    finN := "vg_" ++ family ++ "_finalize_scratch" ++ suffix
    finC := MdStream.AArch64.finalize p comp compress
    hmacInitN := "vg_hmac_" ++ hash ++ "_init_scratch" ++ suffix
    hmacFinN := "vg_hmac_" ++ hash ++ "_finalize_scratch" ++ suffix
    iterN := "vg_pbkdf2_hmac_" ++ hash ++ "_iterate" ++ suffix
    hmacInitAnyN := "vg_hmac_" ++ hash ++ "_init_any_scratch" ++ suffix }

def aarch64Routines : List (String × Prog AArch64.isa) :=
  [("vg_aes_gcm_seal_contiguous_prepared_aes", aesGcmSealPrepared),
   ("vg_aes_gcm_open_prepared_aes", aesGcmOpenPrepared),
   ("vg_aes_gcm_prepare_aes", aesGcmPrepare),
   ("vg_chacha20_init", ChaCha20.AArch64.Fn.init),
   ("vg_chacha20_apply_neon", ChaCha20.AArch64.Fn.apply .neon),
   ("vg_chacha20_apply_sve2", ChaCha20.AArch64.Fn.apply .sve2),
   ("vg_chacha20_poly1305_seal_sve2", chacha20Poly1305SealSve2),
   ("vg_chacha20_poly1305_open_sve2", chacha20Poly1305OpenSve2),
   ("vg_chacha20_poly1305_seal_neon", ChaCha20Poly1305.AArch64.Fn.sealWhole .neon true),
   ("vg_chacha20_poly1305_open_neon", ChaCha20Poly1305.AArch64.Fn.openZero .neon true),
   ("vg_ec_p256_public_key", EcKey.AArch64.Fn.publicKeyP256),
   ("vg_ec_p384_public_key", EcKey.AArch64.Fn.publicKeyP384),
   ("vg_ecdh_p256", Ecdh.AArch64.Fn.exchangeP256),
   ("vg_ecdsa_p256_verify", Ecdsa.Verify.AArch64.P256Allocated.Fn.verifyHash),
   ("vg_ecdsa_p384_verify", Ecdsa.Verify.AArch64.Fn.verifyHashP384),
   ("vg_mlkem768_check_ek", MlKem.AArch64.Fn.checkEk),
   ("vg_mlkem768_encaps_x2_sha3_keccak_sha3",
    MlKem.AArch64.Fn.encaps "_x2_sha3_keccak_sha3" true Sha3.AArch64.Sha3.Vector.callee),
   ("vg_mlkem768_encaps_h_x2_sha3_keccak_sha3",
    MlKem.AArch64.Fn.encapsH "_x2_sha3_keccak_sha3" true Sha3.AArch64.Sha3.Vector.callee),
   ("vg_pbkdf2_hmac_sha1_sha2", pbkdf2 "sha1" "sha1" "_sha2" Sha1.AArch64.Stream.params
    20 56 Sha1.AArch64.Stream.init Sha1.AArch64.Sha2.compress),
   ("vg_pbkdf2_hmac_sha256_sha2", pbkdf2 "sha256" "sha256" "_sha2" Sha256.AArch64.Stream.params
    32 104 Sha256.AArch64.Stream.init Sha256.AArch64.Sha2.compress),
   ("vg_pbkdf2_hmac_sha384_sha512", pbkdf2 "sha384" "sha512" "_sha512" Sha512.AArch64.Stream.params
    48 234 (Sha512.AArch64.Stream.init Spec.Sha512.H0_384) Sha512.AArch64.Sha3.compress),
   ("vg_pbkdf2_hmac_sha512_sha512", pbkdf2 "sha512" "sha512" "_sha512" Sha512.AArch64.Stream.params
    64 234 (Sha512.AArch64.Stream.init Spec.Sha512.H0_512) Sha512.AArch64.Sha3.compress),
   ("vg_rsa_public_precompute", Rsa.AArch64.Fn.publicPrecompute),
   ("vg_sha512_compress_sha512", Sha512.AArch64.Sha3.compress)]

end Cosim.Progs
