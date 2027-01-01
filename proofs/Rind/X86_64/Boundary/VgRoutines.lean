module
-- These pins need VG's audits, so they are apart from the other boundaries,
-- which the weekly independent kernel still checks.
import all Rind.X86_64.Abi.VgAesCtr
import all Rind.X86_64.Abi.VgChaCha20
import all Rind.X86_64.Abi.VgChaCha20Poly1305
import all Rind.X86_64.Abi.VgCurve25519
import all Rind.X86_64.Abi.VgHmac
import all Rind.X86_64.Abi.VgMlKem
import all Rind.X86_64.Abi.VgP256
import all Rind.X86_64.Abi.VgP384
import all Rind.X86_64.Abi.VgPoly1305
import all Rind.X86_64.Abi.VgRsa
import Rind.X86_64.Boundary
import Rind.X86_64.SysVProof
import all Rind.X86_64.VgAesCtrCt
import all Rind.X86_64.VgChaCha20Ct
import all Rind.X86_64.VgChaCha20Poly1305Ct
import all Rind.X86_64.VgCurve25519Ct
import all Rind.X86_64.VgHmacCt
import all Rind.X86_64.VgMlKem768Ct
import all Rind.X86_64.VgP256Ct
import all Rind.X86_64.VgP384Ct
import all Rind.X86_64.VgPoly1305Ct
import all Rind.X86_64.VgRsaCt

namespace rind.x86_64
variable {α : Type} {c : abi.Call VG.X86_64.isa α}

private theorem possible (h : (∃ s, c.entry s) ∧ ∀ s u, ∃ r, c.output s u r) : abi.Possible c :=
  h.imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u

theorem vgaesctr_possible : VgAesCtrLinked c → abi.Possible c := by
  rintro ⟨⟩ <;> exact possible sysv.vg_possible
theorem vgchacha20_possible : VgChaCha20Linked c → abi.Possible c := by
  rintro ⟨⟩ <;> exact possible sysv.vg_possible
theorem vgchacha20poly1305_possible : VgChaCha20Poly1305Linked c → abi.Possible c := by
  rintro ⟨⟩ <;> exact possible sysv.vgPushed_possible
theorem vgcurve25519_possible : VgCurve25519Linked c → abi.Possible c := by
  rintro ⟨⟩ <;> exact possible sysv.vg_possible
theorem vghmac_possible : VgHmacLinked c → abi.Possible c := by
  rintro ⟨⟩ <;> exact possible sysv.vg_possible
theorem vgmlkem_possible : VgMlKemLinked c → abi.Possible c := by
  rintro ⟨⟩ <;> exact possible sysv.vg_possible
theorem vgp256_possible : VgP256Linked c → abi.Possible c := by
  rintro ⟨⟩ <;> exact possible sysv.vg_possible
theorem vgp384_possible : VgP384Linked c → abi.Possible c := by
  rintro ⟨⟩ <;> exact possible sysv.vg_possible
theorem vgpoly1305_possible : VgPoly1305Linked c → abi.Possible c := by
  rintro ⟨⟩ <;> exact possible sysv.vg_possible
theorem vgrsa_possible : VgRsaLinked c → abi.Possible c := by
  rintro ⟨⟩ <;> first | exact possible sysv.vgPushed_possible | exact possible sysv.vg_possible

-- The constant-time theorems, of the programs that the calls name.
namespace vgTiming
open VG rind.leakage

theorem aesCtr : ConstantTime X86_64.isa (aesContract X86_64.abi 8).pre
    (aesContract X86_64.abi 8).pub vg_aes_ctr_vaes_code := vg_aes_ctr_vaes_ct
theorem chacha20Init : ConstantTime X86_64.isa (chacha20InitContract X86_64.abi 0).pre
    (chacha20InitContract X86_64.abi 0).pub chacha20_init_code := vg_chacha20_init_ct
theorem chacha20ApplyAvx2 : ConstantTime X86_64.isa (chacha20ApplyContract X86_64.abi 24).pre
    (chacha20ApplyContract X86_64.abi 24).pub chacha20_apply_avx2_code := vg_chacha20_apply_avx2_ct
theorem chacha20ApplyAvx512 : ConstantTime X86_64.isa (chacha20ApplyContract X86_64.abi 24).pre
    (chacha20ApplyContract X86_64.abi 24).pub chacha20_apply_avx512vl_code := vg_chacha20_apply_avx512vl_ct
theorem sealIfma : ConstantTime X86_64.isa (sealContract X86_64.abi 1768).pre
    (sealContract X86_64.abi 1768).pub seal_ifma_code := vg_chacha20_poly1305_seal_ifma_ct
theorem openIfma : ConstantTime X86_64.isa (openZeroContract X86_64.abi 1784).pre
    (openZeroContract X86_64.abi 1784).pub open_ifma_code := vg_chacha20_poly1305_open_ifma_ct
theorem hmacSha384 : ConstantTime X86_64.isa hmacInitInputs.pre hmacInitInputs.pub
    vg_hmac_sha384_init_avx512_code := vg_hmac_sha384_init_avx512_ct
theorem hmacSha512 : ConstantTime X86_64.isa hmacInitInputs.pre hmacInitInputs.pub
    vg_hmac_sha512_init_avx512_code := vg_hmac_sha512_init_avx512_ct
theorem poly1305Ifma : ConstantTime X86_64.isa (poly1305UpdateContract X86_64.abi 160).pre
    (poly1305UpdateContract X86_64.abi 160).pub poly1305_update_ifma_code := vg_poly1305_update_ifma_ct
theorem poly1305Avx2 : ConstantTime X86_64.isa (poly1305UpdateContract X86_64.abi 160).pre
    (poly1305UpdateContract X86_64.abi 160).pub poly1305_update_avx2_code := vg_poly1305_update_avx2_ct
theorem mlkemCheckAvx2 : ConstantTime X86_64.isa (checkEkContract X86_64.abi).pre
    (checkEkContract X86_64.abi).pub vg_mlkem768_check_ek_avx2_code := vg_mlkem768_check_ek_avx2_ct
theorem mlkemEncapsAvx2 : ConstantTime X86_64.isa (encapsContract X86_64.abi 56).pre
    (encapsContract X86_64.abi 56).pub vg_mlkem768_encaps_avx2_code := vg_mlkem768_encaps_avx2_ct
theorem mlkemEncapsAvx512 : ConstantTime X86_64.isa (encapsContract X86_64.abi 56).pre
    (encapsContract X86_64.abi 56).pub vg_mlkem768_encaps_avx512_code := vg_mlkem768_encaps_avx512_ct
theorem mlkemEncapsH : ConstantTime X86_64.isa (encapsHContract X86_64.abi 56).pre
    (encapsHContract X86_64.abi 56).pub vg_mlkem768_encaps_h_avx512_code := vg_mlkem768_encaps_h_avx512_ct
theorem mlkemKeygen : ConstantTime X86_64.isa (keyGenContract X86_64.abi 56).pre
    (keyGenContract X86_64.abi 56).pub vg_mlkem768_keygen_avx512_code := vg_mlkem768_keygen_avx512_ct
theorem mlkemDecaps : ConstantTime X86_64.isa (decapsContract X86_64.abi 56).pre
    (decapsContract X86_64.abi 56).pub vg_mlkem768_decaps_avx512_code := vg_mlkem768_decaps_avx512_ct
theorem p256PublicKey : ConstantTime X86_64.isa (publicKeyContract 32 (X86_64.abi.withConsts vg_p256_comb_consts) 16).pre
    (publicKeyContract 32 (X86_64.abi.withConsts vg_p256_comb_consts) 16).pub vg_p256_public_key_code := vg_ec_p256_public_key_adx_ct
theorem p256VerifyAdx : ConstantTime X86_64.isa (verifyHashContract 32 (X86_64.abi.withConsts vg_p256v_comb_consts) 112).pre
    (verifyHashContract 32 (X86_64.abi.withConsts vg_p256v_comb_consts) 112).pub vg_p256_verify_adx_code := vg_ecdsa_p256_verify_adx_ct
theorem p256VerifyIfma : ConstantTime X86_64.isa (verifyHashContract 32 (X86_64.abi.withConsts vg_p256v_comb_consts) 112).pre
    (verifyHashContract 32 (X86_64.abi.withConsts vg_p256v_comb_consts) 112).pub vg_p256_verify_ifma_code := vg_ecdsa_p256_verify_ifma_ct
theorem p384PublicKey : ConstantTime X86_64.isa (publicKeyContract 48 (X86_64.abi.withConsts vg_p384_comb_consts) 16).pre
    (publicKeyContract 48 (X86_64.abi.withConsts vg_p384_comb_consts) 16).pub vg_p384_public_key_code := vg_ec_p384_public_key_ct
theorem p384PublicKeyAvx2 : ConstantTime X86_64.isa (publicKeyContract 48 (X86_64.abi.withConsts vg_p384_comb_consts) 16).pre
    (publicKeyContract 48 (X86_64.abi.withConsts vg_p384_comb_consts) 16).pub vg_p384_public_key_avx2_code := vg_ec_p384_public_key_avx2_ct
theorem p384Verify : ConstantTime X86_64.isa (verifyHashContract 48 (X86_64.abi.withConsts vg_p384v_comb_consts) 120).pre
    (verifyHashContract 48 (X86_64.abi.withConsts vg_p384v_comb_consts) 120).pub vg_p384_verify_code := vg_ecdsa_p384_verify_avx2_ct
theorem x25519Exchange : ConstantTime X86_64.isa xExchangeInputs.pre xExchangeInputs.pub
    vg_x25519_exchange_code := vg_x25519_exchange_ifma_ct
theorem x25519ExchangeVex : ConstantTime X86_64.isa (xExchangeInputs 120).pre (xExchangeInputs 120).pub
    avx_ifma_x25519_code := vex_x25519_exchange_ifma_ct
theorem x25519Base : ConstantTime X86_64.isa xBaseInputs.pre xBaseInputs.pub
    vg_x25519_base_code := vg_x25519_base_ifma_ct
theorem ed25519KeyPair : ConstantTime X86_64.isa edKeyInputs.pre edKeyInputs.pub
    vg_ed25519_key_pair_code := vg_ed25519_key_pair_avx2_ifma_ct
theorem ed25519Sign : ConstantTime X86_64.isa edSignInputs.pre edSignInputs.pub
    vg_ed25519_sign_code := vg_ed25519_sign_expanded_avx2_ifma_ct
theorem ed25519Verify : ConstantTime X86_64.isa edVerifyInputs.pre edVerifyInputs.pub
    vg_ed25519_verify_code := vg_ed25519_verify_avx2_ifma_ct
theorem rsaPublic : ConstantTime X86_64.isa rsaPublicPrecomputedInputs.pre rsaPublicPrecomputedInputs.pub
    rsa_ifma_public_code := vg_rsa_public_precomputed_checked_ifma_ct
theorem rsaCrt : ConstantTime X86_64.isa rsaCrtInputs.pre rsaCrtInputs.pub
    ifma_crt_code := vg_rsa_private_crt_precomputed_ifma_ct
theorem rsaCrt512 : ConstantTime X86_64.isa rsaCrtInputs.pre rsaCrtInputs.pub
    ifma_crt512_code := vg_rsa_private_crt_precomputed_ifma512_ct
theorem rsaPrecompute : ConstantTime X86_64.isa (rsaPublicPrecomputeInputs X86_64.abi 8).pre (rsaPublicPrecomputeInputs X86_64.abi 8).pub
    rsa_vg_precompute_code := vg_rsa_public_precompute_adx_ct
end vgTiming
end rind.x86_64

#check_spec_boundary rind.x86_64.sysv_x86_64_call.vgaesctr using rind.x86_64.vgaesctr_possible
  timed [rind.x86_64.vgTiming.aesCtr]
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vgchacha20 using rind.x86_64.vgchacha20_possible
  timed [rind.x86_64.vgTiming.chacha20Init, rind.x86_64.vgTiming.chacha20ApplyAvx2, rind.x86_64.vgTiming.chacha20ApplyAvx512]
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vgchacha20poly1305 using rind.x86_64.vgchacha20poly1305_possible
  timed [rind.x86_64.vgTiming.sealIfma, rind.x86_64.vgTiming.openIfma]
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vghmac using rind.x86_64.vghmac_possible
  timed [rind.x86_64.vgTiming.hmacSha384, rind.x86_64.vgTiming.hmacSha512]
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vgpoly1305 using rind.x86_64.vgpoly1305_possible
  timed [rind.x86_64.vgTiming.poly1305Ifma, rind.x86_64.vgTiming.poly1305Avx2]
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vgmlkem using rind.x86_64.vgmlkem_possible
  timed [rind.x86_64.vgTiming.mlkemCheckAvx2, rind.x86_64.vgTiming.mlkemEncapsAvx2, rind.x86_64.vgTiming.mlkemEncapsAvx512,
    rind.x86_64.vgTiming.mlkemEncapsH, rind.x86_64.vgTiming.mlkemKeygen, rind.x86_64.vgTiming.mlkemDecaps]
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vgp256 using rind.x86_64.vgp256_possible
  timed [rind.x86_64.vgTiming.p256PublicKey, rind.x86_64.vgTiming.p256VerifyAdx, rind.x86_64.vgTiming.p256VerifyIfma]
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vgp384 using rind.x86_64.vgp384_possible
  timed [rind.x86_64.vgTiming.p384PublicKey, rind.x86_64.vgTiming.p384PublicKeyAvx2, rind.x86_64.vgTiming.p384Verify]
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vgcurve25519 using rind.x86_64.vgcurve25519_possible
  timed [rind.x86_64.vgTiming.x25519Exchange, rind.x86_64.vgTiming.x25519ExchangeVex,
    rind.x86_64.vgTiming.x25519Base, rind.x86_64.vgTiming.ed25519KeyPair,
    rind.x86_64.vgTiming.ed25519Sign, rind.x86_64.vgTiming.ed25519Verify]
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vgrsa using rind.x86_64.vgrsa_possible
  timed [rind.x86_64.vgTiming.rsaPublic, rind.x86_64.vgTiming.rsaCrt, rind.x86_64.vgTiming.rsaCrt512,
    rind.x86_64.vgTiming.rsaPrecompute]
