module
public import Cosim.ProgsX86_64
public import VerifiedGarbage.Impl.Bignum.X86_64.AdxTiledSquareDispatch
public import VerifiedGarbage.Impl.Bignum.X86_64.MontFnAdx
public import VerifiedGarbage.Impl.ChaCha20.X86_64.Fn
public import VerifiedGarbage.Impl.ChaCha20Poly1305.X86_64.Fn
public import VerifiedGarbage.Impl.EcKey.P256.X86_64
public import VerifiedGarbage.Impl.EcKey.P384.X86_64.Avx2
public import VerifiedGarbage.Impl.Ecdsa.Verify.P256.X86_64.Joint
public import VerifiedGarbage.Impl.Ecdsa.Verify.P256.X86_64.JointIfma
public import VerifiedGarbage.Impl.Ecdsa.Verify.P384.X86_64.Ifma
public import VerifiedGarbage.Impl.Ecdsa.X86_64.VerifyHash
public import VerifiedGarbage.Impl.Ed25519.X86_64.KeyPair
public import VerifiedGarbage.Impl.Ed25519.X86_64.ScalarBasePrecomputed
public import VerifiedGarbage.Impl.Ed25519.X86_64.SignCached
public import VerifiedGarbage.Impl.MdStream.X86_64.OneShot
public import VerifiedGarbage.Impl.Pbkdf2.Md.X86_64.Fn
public import VerifiedGarbage.Impl.Poly1305.X86_64.Fn
public import VerifiedGarbage.Impl.Rsa.X86_64.CrtIfma
public import VerifiedGarbage.Impl.Rsa.X86_64.Fn
public import VerifiedGarbage.Impl.Rsa.X86_64.PubIfma
public import VerifiedGarbage.Impl.Sha512.X86_64.Avx512
public import VerifiedGarbage.Impl.X25519.X86_64.Base
@[expose] public section

/-! The x86_64 roots printed by vg-print. Rind.VgAudit checks the programs
against the registered variants, including the callee choices below. -/

namespace Cosim.ProgsX86_64
open VG VG.Impl

open Sha512.X86_64.Stream in
def hmacInit (hash : String) (d : Nat) (iv : Spec.Sha512.HashValue) : Prog X86_64.isa :=
  let p := { params with so := Callee.avx2.so }
  Pbkdf2.Md.X86_64.Fn.hmacInit .avx 128 {
    P := p
    D := d
    W := Pbkdf2.Md.X86_64.Hash.wOf p
    compN := Callee.avx2.name
    compC := Callee.avx2.code
    initN := "vg_" ++ hash ++ "_init_core"
    initC := init iv
    updN := "vg_sha512_update_scratch_avx2"
    finN := "vg_sha512_finalize_scratch_avx2"
    hmacInitN := "vg_hmac_" ++ hash ++ "_init_scratch_avx512"
    hmacInitAnyN := "vg_hmac_" ++ hash ++ "_init_any_scratch_avx512"
    hmacFinN := "vg_hmac_" ++ hash ++ "_finalize_scratch_avx2"
    iterN := "vg_pbkdf2_hmac_" ++ hash ++ "_iterate_avx2"
    compBoth := Pbkdf2.Md.X86_64.compPair params.N "vg_sha512_compress2_avx512" Sha512.X86_64.Avx512.compress2 }

open Ed25519.X86_64 Sha512.X86_64.Stream in
def keyPair : Prog X86_64.isa :=
  KeyPair.Fn.keyPair .avx "vg_sha512_digest_avx2_core"
    (MdStream.X86_64.OneShot.digest { params with out := MdStream.X86_64.out64 8 }
      (init Spec.Sha512.H0_512) Callee.avx2.name Callee.avx2.code)
    "vg_ed25519_public_key_expanded_ifma" (publicKeyExpanded scalarBase_ifma "_ifma")

open Rsa.X86_64.CrtIfma Bignum.X86_64 in
def crt (layout : Lay) : Prog X86_64.isa :=
  codeP layout (MontFn.call "vg_rsa_mont_mul_adx" MontFn.mulAdx) wideCall twoCall restCall

open Ecdsa.X86_64.VerifyHash Ecdsa.Verify.X86_64 in
def x86_64Routines : List (String × Prog X86_64.isa) :=
  [("vg_aes_ctr_vaes", aesCtrVaes),
   ("vg_chacha20_init", ChaCha20.X86_64.Fn.init),
   ("vg_chacha20_apply_avx2", ChaCha20.X86_64.Fn.apply .avx .avx2),
   ("vg_chacha20_apply_avx512vl", ChaCha20.X86_64.Fn.apply .avx .avx512vl),
   ("vg_chacha20_poly1305_seal_ifma", ChaCha20Poly1305.X86_64.Fn.seal .avx .avx512 .ifma),
   ("vg_chacha20_poly1305_open_ifma", ChaCha20Poly1305.X86_64.Fn.open .avx .avx512 .ifma),
   ("vg_poly1305_update_avx2", Poly1305.X86_64.Fn.update .avx []
    (Poly1305.X86_64.Blocks.name .avx2) (Poly1305.X86_64.Blocks.code .avx2)),
   ("vg_poly1305_update_ifma", Poly1305.X86_64.Fn.update .avx []
    (Poly1305.X86_64.Blocks.name .ifma) (Poly1305.X86_64.Blocks.code .ifma)),
   ("vg_ec_p256_public_key_adx", EcKey.X86_64.Fn.publicKeyP256Adx),
   ("vg_ec_p384_public_key", EcKey.X86_64.Fn.publicKeyP384),
   ("vg_ec_p384_public_key_avx2", EcKey.X86_64.Fn.publicKeyP384Avx2),
   ("vg_ecdsa_p256_verify_adx", Fn.verifyHash 32 false jointVerifyP256Adx 112),
   ("vg_ecdsa_p256_verify_ifma", Fn.verifyHashEvex 32 false jointVerifyP256Ifma 112),
   ("vg_ecdsa_p384_verify_avx2", Fn.verifyHashAvx 48 false jointVerifyP384Avx2 120),
   ("vg_x25519_base_ifma", X25519.X86_64.Base.Fn.x25519BaseIfma),
   ("vg_x25519_exchange_ifma", exchangeIfma),
   ("vg_ed25519_key_pair_avx2_ifma", keyPair),
   ("vg_ed25519_sign_expanded_avx2_ifma", Ed25519.X86_64.SignCached.Fn.signExpanded .avx
    Ed25519.X86_64.scalarBase_ifma "_ifma" .avx2 "_avx2"),
   ("vg_ed25519_verify_avx2_ifma", verifyAvx2Ifma),
   ("vg_hmac_sha384_init_avx512", hmacInit "sha384" 48 Spec.Sha512.H0_384),
   ("vg_hmac_sha512_init_avx512", hmacInit "sha512" 64 Spec.Sha512.H0_512),
   ("vg_mlkem768_check_ek_avx2", MlKem.X86_64.Fn.checkEkAvx2),
   ("vg_mlkem768_keygen_avx512", keygenAvx512),
   ("vg_mlkem768_encaps_h_avx512", encapsHAvx512),
   ("vg_mlkem768_encaps_avx512", encapsAvx512),
   ("vg_mlkem768_decaps_avx512", decapsAvx512),
   ("vg_mlkem768_encaps_avx2", encapsAvx2),
   ("vg_rsa_public_precompute_adx", Rsa.X86_64.Fn.publicPrecomputeAdx),
   ("vg_rsa_public_precomputed_checked_ifma", Rsa.X86_64.PubIfma.checked
    Bignum.X86_64.AdxTiledSquare.dispatch Rsa.X86_64.PubIfma.ammCall Rsa.X86_64.PubIfma.to52Call
    (Rsa.X86_64.Folded.expCall Bignum.X86_64.AdxTiledSquare.dispatch)),
   ("vg_rsa_private_crt_precomputed_ifma", crt Rsa.X86_64.CrtIfma.lay2048),
   ("vg_rsa_private_crt_precomputed_ifma512", crt Rsa.X86_64.CrtIfma.lay2048z)]

end Cosim.ProgsX86_64
