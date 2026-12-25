module
public import RindIsa.AArch64.AesBlock
public import RindIsa.AArch64.AesGcm8x192
public import RindIsa.AArch64.Argon2
public import RindIsa.AArch64.BignumCmpLt
public import RindIsa.AArch64.BignumDemont
public import RindIsa.AArch64.BignumEq
public import RindIsa.AArch64.BignumModAdd
public import RindIsa.AArch64.BignumModSub
public import RindIsa.AArch64.BignumMontmul
public import RindIsa.AArch64.BignumModinv
public import RindIsa.AArch64.BignumMux
public import RindIsa.AArch64.BnMulMont
public import RindIsa.AArch64.ChaCha20Poly1305
public import RindIsa.AArch64.Compare
public import RindIsa.Drop
public import RindIsa.AArch64.GhashNeon
public import RindIsa.AArch64.GhashPmull
public import RindIsa.AArch64.AesGcmShort
public import RindIsa.AArch64.MixAdd
public import RindIsa.AArch64.MlDsa
public import RindIsa.AArch64.MlKemCompress
public import RindIsa.AArch64.PointSelect
public import RindIsa.AArch64.Sha256Hw
public import RindIsa.AArch64.Sha256x4
public import RindIsa.AArch64.Sha256Scalar
public import RindIsa.AArch64.Vpaes
public import RindIsa.AArch64.Zero
public import RindIsa.X86_64.Affine
public import RindIsa.X86_64.AesCbcVaes
public import RindIsa.X86_64.AesCtr
public import RindIsa.X86_64.AesHwCbc
public import RindIsa.X86_64.AesNi
public import RindIsa.X86_64.AesGcmAvx2
public import RindIsa.X86_64.AesGcmAvx512
public import RindIsa.X86_64.Argon2Avx512
public import RindIsa.X86_64.Argon2Ssse3
public import RindIsa.X86_64.ChaCha20Poly1305
public import RindIsa.X86_64.ChaCha20Ssse3
public import RindIsa.X86_64.Compare
public import RindIsa.X86_64.CopyRow
public import RindIsa.X86_64.MulP521
public import RindIsa.X86_64.MixAdd
public import RindIsa.X86_64.MlDsa
public import RindIsa.X86_64.MontNohw
public import RindIsa.X86_64.Mul4x
public import RindIsa.X86_64.GcmInitAvx2
public import RindIsa.X86_64.GcmInitAvx512
public import RindIsa.X86_64.GhashClmul
public import RindIsa.X86_64.GhashSsse3
public import RindIsa.X86_64.KeccakPermute
public import RindIsa.X86_64.KeccakLanes
public import RindIsa.X86_64.Sha1
public import RindIsa.X86_64.Sha256x8
public import RindIsa.X86_64.Vpaes
public import RindIsa.X86_64.MlKemCompress
public import RindIsa.X86_64.Mulx4x
public import RindIsa.X86_64.Post4x
public import RindIsa.X86_64.Postx4x
public import RindIsa.X86_64.Power5
public import RindIsa.X86_64.Powerx5
public import RindIsa.X86_64.RsazGather5
public import RindIsa.X86_64.RsazMul
public import RindIsa.X86_64.RsazNorm2Red
public import RindIsa.X86_64.RsazRed2Norm
public import RindIsa.X86_64.RsazScatter5
public import RindIsa.X86_64.RsazSqr
public import RindIsa.X86_64.Sha2
public import RindIsa.X86_64.Sqrx8x
public import RindIsa.X86_64.Sqrx8xMont
public import RindIsa.X86_64.Sqr8x
public import RindIsa.X86_64.Sqr8xMont
public import RindIsa.X86_64.S2nKeccak
public import RindIsa.X86_64.S2nKeccak4
public import RindIsa.X86_64.S2nMlKem
public import RindIsa.X86_64.Zero
@[expose] public section

/-! The functions rind proves in its models of AArch64 and x86_64, which
`rind-asm` prints and `vg-cosim --rind` cosimulates. -/

namespace Rind.AArch64

/-- A function rind proves, its body's program, and the statics it reads:
each its symbol in the program, its Rust path, and the words it begins
with. -/
structure Proven where
  path : String
  prog : VG.Prog isa
  statics : List (String × String × List (BitVec 32))

def proven : List Proven :=
  [{ path := "rind::low::aarch64::cpu::zero_bytes", prog := Zero.prog, statics := [] },
   { path := "rind::low::aarch64::argon2::neon", prog := Argon2.prog false, statics := [] },
   { path := "rind::low::aarch64::argon2::sha3", prog := Argon2.prog true, statics := [] },
   { path := "rind::low::aarch64::aes::aes128_block_asm", prog := AesBlock.prog false 10, statics := [] },
   { path := "rind::low::aarch64::aes::aes128_block_dec_asm", prog := AesBlock.prog true 10, statics := [] },
   { path := "rind::low::aarch64::aes::aes192_block_asm", prog := AesBlock.prog false 12, statics := [] },
   { path := "rind::low::aarch64::aes::aes192_block_dec_asm", prog := AesBlock.prog true 12, statics := [] },
   { path := "rind::low::aarch64::aes::aes256_block_asm", prog := AesBlock.prog false 14, statics := [] },
   { path := "rind::low::aarch64::aes::aes256_block_dec_asm", prog := AesBlock.prog true 14, statics := [] },
   { path := "rind::low::aarch64::aes::aes128_expand_asm", prog := AesBlock.schedule128 false, statics := [] },
   { path := "rind::low::aarch64::aes::aes192_expand_asm", prog := AesBlock.schedule192 false, statics := [] },
   { path := "rind::low::aarch64::aes::aes256_expand_asm", prog := AesBlock.schedule256 false, statics := [] },
   { path := "rind::low::aarch64::aes::aes128_expand_inverse_asm", prog := AesBlock.schedule128 true, statics := [] },
   { path := "rind::low::aarch64::aes::aes192_expand_inverse_asm", prog := AesBlock.schedule192 true, statics := [] },
   { path := "rind::low::aarch64::aes::aes256_expand_inverse_asm", prog := AesBlock.schedule256 true, statics := [] },
   { path := "rind::low::aarch64::aes_ctr::aes128_ctr8_asm", prog := AesBlock.ctr8 10, statics := [] },
   { path := "rind::low::aarch64::aes_ctr::aes192_ctr8_asm", prog := AesBlock.ctr8 12, statics := [] },
   { path := "rind::low::aarch64::aes_ctr::aes256_ctr8_asm", prog := AesBlock.ctr8 14, statics := [] },
   { path := "rind::low::aarch64::aes_cbc::aes128_cbc_encrypt_asm", prog := AesBlock.cbcEnc 10, statics := [] },
   { path := "rind::low::aarch64::aes_cbc::aes192_cbc_encrypt_asm", prog := AesBlock.cbcEnc 12, statics := [] },
   { path := "rind::low::aarch64::aes_cbc::aes256_cbc_encrypt_asm", prog := AesBlock.cbcEnc 14, statics := [] },
   { path := "rind::low::aarch64::aes_cbc::aes128_cbc_decrypt_asm", prog := AesBlock.cbcDec 10, statics := [] },
   { path := "rind::low::aarch64::aes_cbc::aes192_cbc_decrypt_asm", prog := AesBlock.cbcDec 12, statics := [] },
   { path := "rind::low::aarch64::aes_cbc::aes256_cbc_decrypt_asm", prog := AesBlock.cbcDec 14, statics := [] },
   { path := "rind::low::aarch64::mlkem::mlkem_poly_compress_d4_aarch64_asm",
     prog := MlKemCompress.d4, statics := [] },
   { path := "rind::low::aarch64::mlkem::mlkem_poly_compress_d5_aarch64_asm",
     prog := MlKemCompress.d5, statics := [] },
   { path := "rind::low::aarch64::mlkem::mlkem_poly_compress_d10_aarch64_asm",
     prog := MlKemCompress.d10, statics := [] },
   { path := "rind::low::aarch64::mlkem::mlkem_poly_compress_d11_aarch64_asm",
     prog := MlKemCompress.d11, statics := [] },
   { path := "rind::low::aarch64::bignum_point_select::bignum_aff_point_select_p521_neon",
     prog := PointSelect.prog, statics := [] },
   { path := "rind::low::aarch64::ghash_neon_armv8::gcm_init_neon", prog := GhashNeon.init, statics := [] },
   { path := "rind::low::aarch64::ghash_neon_armv8::gcm_ghash_neon", prog := GhashNeon.prog,
     statics := [(GhashNeon.masksName, "rind::low::aarch64::ghash_neon_armv8::MASKS", GhashNeon.masks)] },
   { path := "rind::low::aarch64::ghash_pmull::gcm_init_pmull", prog := GhashPmull.init, statics := [] },
   { path := "rind::low::aarch64::ghash_pmull::gcm_ghash_pmull", prog := GhashPmull.prog, statics := [] },
   { path := "rind::low::aarch64::sha256::sha256_block_data_order_nohw", prog := Sha256Scalar.prog,
     statics := [(Sha256Hw.kName, "rind::low::aarch64::sha256::K256", Sha256Scalar.table)] },
   { path := "rind::low::aarch64::sha256::sha256_block_data_order_hw", prog := Sha256Hw.prog,
     statics := [(Sha256Hw.kName, "rind::low::aarch64::sha256::K256", Sha256Hw.table)] },
   { path := "rind::low::aarch64::sha256x8::sha256_compress_x4", prog := Sha256x4.prog,
     statics := [(Sha256x4.kName, "rind::low::aarch64::sha256::K256", Sha256x4.table)] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_set_encrypt_key", prog := Vpaes.setKey false,
     statics := [] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_set_decrypt_key", prog := Vpaes.setKey true,
     statics := [] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_schedule_core", prog := Vpaes.scheduleCore,
     statics := [(Vpaes.consts, "rind::low::aarch64::vpaes_armv8::VPAES_CONSTS", Vpaes.table)] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_schedule_mangle", prog := Vpaes.scheduleMangle,
     statics := [] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_ctr32_encrypt_blocks", prog := Vpaes.ctr,
     statics := [] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_cbc_encrypt", prog := Vpaes.cbc,
     statics := [] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_encrypt_core", prog := Vpaes.encryptOne,
     statics := [(Vpaes.consts, "rind::low::aarch64::vpaes_armv8::VPAES_CONSTS", Vpaes.table)] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_encrypt_2x", prog := Vpaes.encryptPair,
     statics := [(Vpaes.consts, "rind::low::aarch64::vpaes_armv8::VPAES_CONSTS", Vpaes.table)] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_encrypt", prog := Vpaes.encrypt, statics := [] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_decrypt_core", prog := Vpaes.decryptOne,
     statics := [(Vpaes.consts, "rind::low::aarch64::vpaes_armv8::VPAES_CONSTS", Vpaes.table)] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_decrypt_2x", prog := Vpaes.decryptPair,
     statics := [(Vpaes.consts, "rind::low::aarch64::vpaes_armv8::VPAES_CONSTS", Vpaes.table)] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_decrypt", prog := Vpaes.decrypt, statics := [] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_key_preheat", prog := .block Vpaes.keyPreheat,
     statics := [(Vpaes.consts, "rind::low::aarch64::vpaes_armv8::VPAES_CONSTS", Vpaes.table)] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_encrypt_preheat", prog := .block Vpaes.encryptPreheat,
     statics := [(Vpaes.consts, "rind::low::aarch64::vpaes_armv8::VPAES_CONSTS", Vpaes.table)] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_decrypt_preheat", prog := .block Vpaes.decryptPreheat,
     statics := [(Vpaes.consts, "rind::low::aarch64::vpaes_armv8::VPAES_CONSTS", Vpaes.table)] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_schedule_transform", prog := .block Vpaes.transform,
     statics := [] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_schedule_192_smear", prog := .block Vpaes.smear,
     statics := [] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_schedule_low_round", prog := .block Vpaes.lowRound,
     statics := [] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_schedule_round", prog := .block Vpaes.scheduleRound,
     statics := [] },
   { path := "rind::low::aarch64::chacha20poly1305::chacha20_poly1305_seal",
     prog := ChaCha20Poly1305.sealProg,
     statics := [(ChaCha20Poly1305.constsName, "rind::low::aarch64::chacha20poly1305::CHACHA20_CONSTS",
       ChaCha20Poly1305.consts)] },
   { path := "rind::low::aarch64::chacha20poly1305::chacha20_poly1305_open",
     prog := ChaCha20Poly1305.openProg,
     statics := [(ChaCha20Poly1305.constsName, "rind::low::aarch64::chacha20poly1305::CHACHA20_CONSTS",
       ChaCha20Poly1305.consts)] },
   { path := "rind::low::aarch64::aes_gcm::aesv8_gcm_8x_enc_192", prog := AesGcm8x192.encProg, statics := [] },
   { path := "rind::low::aarch64::aes_gcm::aesv8_gcm_8x_dec_192", prog := AesGcm8x192.decProg, statics := [] },
   { path := "rind::low::aarch64::aes_gcm_short::aes128_gcm_short_seal", prog := AesGcmShort.prog false 10, statics := [] },
   { path := "rind::low::aarch64::aes_gcm_short::aes128_gcm_short_open", prog := AesGcmShort.prog true 10, statics := [] },
   { path := "rind::low::aarch64::aes_gcm_short::aes192_gcm_short_seal", prog := AesGcmShort.prog false 12, statics := [] },
   { path := "rind::low::aarch64::aes_gcm_short::aes192_gcm_short_open", prog := AesGcmShort.prog true 12, statics := [] },
   { path := "rind::low::aarch64::aes_gcm_short::aes256_gcm_short_seal", prog := AesGcmShort.prog false 14, statics := [] },
   { path := "rind::low::aarch64::aes_gcm_short::aes256_gcm_short_open", prog := AesGcmShort.prog true 14, statics := [] }]

/-- Relocation-free inline assembly blocks, without the enclosing Rust function. -/
def provenBlocks : List (String × VG.Prog isa) :=
  [("rind::low::aarch64::cpu::ct_compare_16", Compare.fixed),
   ("rind::low::aarch64::cpu::ct_compare_bytes", Compare.bytes),
   ("rind::low::aarch64::bignum_eq::bignum_eq", BignumEq.prog),
   ("rind::low::aarch64::bignum_cmp_lt::bignum_cmp_lt", BignumCmpLt.prog),
   ("rind::low::aarch64::bignum_mux::bignum_mux_unchecked", BignumMux.prog),
   ("rind::low::aarch64::bignum_modadd::bignum_modadd_unchecked", BignumModAdd.prog),
   ("rind::low::aarch64::bignum_modsub::bignum_modsub_unchecked", BignumModSub.prog),
   ("rind::low::aarch64::bignum_demont::bignum_demont_unchecked", BignumDemont.prog),
   ("rind::low::aarch64::bignum_montmul::bignum_montmul_unchecked", BignumMontmul.prog),
   ("rind::low::aarch64::bignum_modinv::bignum_modinv_unchecked", BignumModinv.prog),
   ("rind::low::aarch64::p256_montjmixadd::p256_montjmixadd", MixAdd.program .p256),
   ("rind::low::aarch64::p384_montjmixadd::p384_montjmixadd", MixAdd.program .p384),
   ("rind::low::aarch64::mldsa_pointwise_acc_l4::mldsa_pointwise_acc_l4", MlDsa.pointwiseAcc 4),
   ("rind::low::aarch64::mldsa_pointwise_acc_l5::mldsa_pointwise_acc_l5", MlDsa.pointwiseAcc 5),
   ("rind::low::aarch64::mldsa_pointwise_acc_l7::mldsa_pointwise_acc_l7", MlDsa.pointwiseAcc 7)]

namespace BnMulMont

def path := "rind::low::aarch64::mont::bn_mul_mont"

/-- The same blocks and branch tests for inventory and hardware comparison. -/
def pieces : List (String × VG.Prog isa) :=
  order.map fun l =>
    let (is, exit) := piece l
    (path, match exit with
      | .branch c .. => .seq (.block is) (.ite c (.block []) (.block []))
      | _ => .block is)

end BnMulMont

end Rind.AArch64

namespace Rind.X86_64

/-- A function rind proves in its model of x86_64, its body's program, its
return's bytes (`repRet` or `plainRet`), and the statics it reads: each its
name in the program, its Rust path, and the words it begins with. -/
structure Proven where
  path : String
  prog : VG.Prog isa
  ret : List Nat
  statics : List (String × String × List (BitVec 64))
  locals : List Local := []

/-- The symbol and contents of the shared permutation table. -/
def vpaesStatics : List (String × String × List (BitVec 64)) :=
  [(Vpaes.constsName, "rind::low::x86_64::vpaes_x86_64::VPAES_CONSTS", Vpaes.consts)]

def proven : List Proven :=
  [{ path := "rind::low::x86_64::argon2::compress_avx2_asm", prog := Argon2Avx2.prog,
     ret := plainRet, statics := [(Argon2Avx2.rot24Name, "rind::low::x86_64::argon2::ROT24", Argon2Avx2.rot24),
       (Argon2Avx2.rot16Name, "rind::low::x86_64::argon2::ROT16", Argon2Avx2.rot16)] },
   { path := "rind::low::x86_64::argon2_avx512::compress_avx512_asm", prog := Argon2Avx512.prog,
     ret := plainRet, statics := [] },
   { path := "rind::low::x86_64::argon2_ssse3::compress_ssse3_asm", prog := Argon2Ssse3.prog,
     ret := plainRet, statics := [(Argon2Avx2.rot24Name, "rind::low::x86_64::argon2::ROT24", Argon2Avx2.rot24),
       (Argon2Avx2.rot16Name, "rind::low::x86_64::argon2::ROT16", Argon2Avx2.rot16)] },
   { path := "rind::low::x86_64::cpu::zero_bytes_avx2", prog := Zero.prog true, ret := plainRet, statics := [] },
   { path := "rind::low::x86_64::bignum_copy_row_from_table_avx2::copy_row_avx2",
     prog := CopyRow.prog, ret := plainRet, statics := [] },
   { path := "rind::low::x86_64::cpu::zero_bytes_sse2", prog := Zero.prog false, ret := plainRet, statics := [] },
   { path := "rind::low::x86_64::ecp_nistz256::ecp_nistz256_point_add_affine",
     prog := Affine.prog false, ret := repRet, locals := Affine.locals,
     statics := [(Affine.polyName, "rind::low::x86_64::ecp_nistz256::POLY", Affine.poly)] },
   { path := "rind::low::x86_64::ecp_nistz256::ecp_nistz256_point_add_affinex",
     prog := Affine.prog true, ret := repRet, locals := Affine.locals,
     statics := [(Affine.polyName, "rind::low::x86_64::ecp_nistz256::POLY", Affine.poly)] },
   { path := "rind::low::x86_64::mlkem_compress::mlkem_poly_compress_d4_avx2_asm",
     prog := MlKemCompress.d4, ret := plainRet, statics := [] },
   { path := "rind::low::x86_64::mlkem_compress::mlkem_poly_compress_d5_avx2_asm",
     prog := MlKemCompress.d5, ret := plainRet, statics := [] },
   { path := "rind::low::x86_64::mlkem_compress::mlkem_poly_compress_d10_avx2_asm",
     prog := MlKemCompress.d10, ret := plainRet, statics := [] },
   { path := "rind::low::x86_64::mlkem_compress::mlkem_poly_compress_d11_avx2_asm",
     prog := MlKemCompress.d11, ret := plainRet, statics := [] },
   { path := "rind::low::x86_64::mont::bn_mul_mont_nohw", prog := MontNohw.prog, ret := repRet, statics := [] },
   { path := "rind::low::x86_64::mont::bn_mul4x_mont", prog := Mul4x.prog, ret := repRet, statics := [] },
   { path := "rind::low::x86_64::mont::bn_mulx4x_mont", prog := Mulx4x.prog, ret := repRet, statics := [] },
   { path := "rind::low::x86_64::vpaes_x86_64::vpaes_cbc_encrypt",
     prog := Vpaes.cbcEncrypt, ret := repRet, statics := [] },
   { path := "rind::low::x86_64::vpaes_x86_64::vpaes_ctr32_encrypt_blocks",
     prog := Vpaes.ctr32EncryptBlocks, ret := repRet, statics := vpaesStatics },
   { path := "rind::low::x86_64::vpaes_x86_64::vpaes_decrypt",
     prog := Vpaes.decrypt, ret := repRet, statics := [] },
   { path := "rind::low::x86_64::vpaes_x86_64::vpaes_decrypt_core",
     prog := Vpaes.decryptCore, ret := repRet, statics := vpaesStatics },
   { path := "rind::low::x86_64::vpaes_x86_64::vpaes_encrypt",
     prog := Vpaes.encrypt, ret := repRet, statics := [] },
   { path := "rind::low::x86_64::vpaes_x86_64::vpaes_encrypt_core",
     prog := Vpaes.encryptCore, ret := repRet, statics := vpaesStatics },
   { path := "rind::low::x86_64::vpaes_x86_64::vpaes_encrypt_core_2x",
     prog := Vpaes.encryptCore2x, ret := repRet, statics := vpaesStatics },
   { path := "rind::low::x86_64::vpaes_x86_64::vpaes_preheat",
     prog := Vpaes.preheat, ret := repRet, statics := vpaesStatics },
   { path := "rind::low::x86_64::vpaes_x86_64::vpaes_schedule_192_smear",
     prog := Vpaes.schedule192Smear, ret := repRet, statics := [] },
   { path := "rind::low::x86_64::vpaes_x86_64::vpaes_schedule_core",
     prog := Vpaes.scheduleCore, ret := repRet, statics := vpaesStatics },
   { path := "rind::low::x86_64::vpaes_x86_64::vpaes_schedule_low_round",
     prog := Vpaes.scheduleLowRound, ret := repRet, statics := vpaesStatics },
   { path := "rind::low::x86_64::vpaes_x86_64::vpaes_schedule_mangle",
     prog := Vpaes.scheduleMangle, ret := repRet, statics := vpaesStatics },
   { path := "rind::low::x86_64::vpaes_x86_64::vpaes_schedule_round",
     prog := Vpaes.scheduleRound, ret := repRet, statics := vpaesStatics },
   { path := "rind::low::x86_64::vpaes_x86_64::vpaes_schedule_transform",
     prog := Vpaes.scheduleTransform, ret := repRet, statics := [] },
   { path := "rind::low::x86_64::vpaes_x86_64::vpaes_set_decrypt_key",
     prog := Vpaes.setDecryptKey, ret := repRet, statics := [] },
   { path := "rind::low::x86_64::vpaes_x86_64::vpaes_set_encrypt_key",
     prog := Vpaes.setEncryptKey, ret := repRet, statics := [] },
   { path := "rind::low::x86_64::ghash_ssse3_x86_64::gcm_ghash_ssse3", prog := GhashSsse3.prog, ret := repRet,
     statics := [(GhashSsse3.reverseName, "rind::low::x86_64::ghash_ssse3_x86_64::REVERSE_BYTES", GhashSsse3.reverseBytes),
       (GhashSsse3.maskName, "rind::low::x86_64::ghash_ssse3_x86_64::LOW4_MASK", GhashSsse3.low4Mask)] },
   { path := "rind::low::x86_64::aes_cbc::aes_cbc_decrypt_vaes", prog := AesCbcVaes.prog,
     ret := plainRet, statics := [] },
   { path := "rind::low::x86_64::aes_gcm_vaes::gcm_init_vpclmulqdq_avx2", prog := GcmInitAvx2.prog,
     ret := plainRet,
     statics := [(GcmInitAvx2.carryName, "rind::low::x86_64::aes_gcm_vaes::AVX2_GFPOLY_AND_INTERNAL_CARRYBIT",
         GcmInitAvx2.carry),
       (GcmInitAvx2.gfpolyName, "rind::low::x86_64::aes_gcm_vaes::AVX2_GFPOLY", GcmInitAvx2.gfpoly)] },
   { path := "rind::low::x86_64::aes_gcm_vaes::gcm_init_vpclmulqdq_avx512", prog := GcmInitAvx512.prog,
     ret := plainRet,
     statics := [(GcmInitAvx512.carryName, "rind::low::x86_64::aes_gcm_vaes::AVX512_GFPOLY_AND_INTERNAL_CARRYBIT",
         GcmInitAvx512.carry),
       (GcmInitAvx512.gfpolyName, "rind::low::x86_64::aes_gcm_vaes::AVX512_GFPOLY", GcmInitAvx512.gfpoly)] },
   { path := "rind::low::x86_64::aes_gcm_vaes::aes_gcm_enc_update_vaes_avx2", prog := AesGcmAvx2.encUpdate,
     ret := plainRet, statics := AesGcmAvx2.statics },
   { path := "rind::low::x86_64::aes_gcm_vaes::aes_gcm_dec_update_vaes_avx2", prog := AesGcmAvx2.decUpdate,
     ret := plainRet, statics := AesGcmAvx2.statics },
   { path := "rind::low::x86_64::aes_gcm_vaes::aes_gcm_enc_update_vaes_avx512", prog := AesGcmAvx512.encUpdate,
     ret := plainRet, statics := AesGcmAvx512.statics },
   { path := "rind::low::x86_64::aes_gcm_vaes::aes_gcm_dec_update_vaes_avx512", prog := AesGcmAvx512.decUpdate,
     ret := plainRet, statics := AesGcmAvx512.statics },
   { path := "rind::low::x86_64::chacha20poly1305::seal_avx2", prog := ChaCha20Poly1305.sealAvx2,
     ret := repRet,
     statics := [(ChaCha20Poly1305.constsName, "rind::low::x86_64::chacha20poly1305::CONSTS",
       ChaCha20Poly1305.consts)] },
   { path := "rind::low::x86_64::chacha20poly1305::open_avx2", prog := ChaCha20Poly1305.openAvx2,
     ret := repRet,
     statics := [(ChaCha20Poly1305.constsName, "rind::low::x86_64::chacha20poly1305::CONSTS",
       ChaCha20Poly1305.consts)] },
   { path := "rind::low::x86_64::chacha20poly1305::seal_sse", prog := ChaCha20Poly1305.sealSse,
     ret := repRet,
     statics := [(ChaCha20Poly1305.constsName, "rind::low::x86_64::chacha20poly1305::CONSTS",
       ChaCha20Poly1305.consts)] },
   { path := "rind::low::x86_64::chacha20poly1305::open_sse", prog := ChaCha20Poly1305.openSse,
     ret := repRet,
     statics := [(ChaCha20Poly1305.constsName, "rind::low::x86_64::chacha20poly1305::CONSTS",
       ChaCha20Poly1305.consts)] },
   { path := "rind::low::x86_64::mont::bn_sqrx8x_internal", prog := Sqrx8x.prog, ret := repRet, statics := [] },
   { path := "rind::low::x86_64::mont::bn_sqrx8x_mont", prog := Sqrx8xMont.prog, ret := repRet, statics := [] },
   { path := "rind::low::x86_64::mont::bn_sqr8x_internal", prog := Sqr8x.prog, ret := repRet, statics := [] },
   { path := "rind::low::x86_64::mont::bn_sqr8x_mont", prog := Sqr8xMont.prog, ret := repRet, statics := [] },
   { path := "rind::low::x86_64::mont_exp::bn_postx4x_internal", prog := Postx4x.prog, ret := repRet,
     statics := [] },
   { path := "rind::low::x86_64::mont_exp::bn_mulx4x_internal", prog := Mulx4xInternal.prog, ret := repRet,
     statics := [(Mulx4xInternal.incName, "rind::low::x86_64::mont_exp::INC", Mulx4xInternal.incWords)] },
   { path := "rind::low::x86_64::mont_exp::bn_powerx5", prog := Powerx5.prog, ret := repRet, statics := [] },
   { path := "rind::low::x86_64::mont_exp::bn_post4x_internal", prog := Post4x.prog, ret := repRet,
     statics := [] },
   { path := "rind::low::x86_64::mont_exp::bn_mul4x_internal", prog := Mul4xInternal.prog, ret := repRet,
     statics := [(Mulx4xInternal.incName, "rind::low::x86_64::mont_exp::INC", Mulx4xInternal.incWords)] },
   { path := "rind::low::x86_64::mont_exp::bn_power5", prog := Power5.prog, ret := repRet, statics := [] },
   { path := "rind::low::x86_64::rsaz::rsaz_1024_mul_avx2", prog := RsazMul.prog, ret := repRet,
     statics := [(RsazMul.andMaskName, "rind::low::x86_64::rsaz::AND_MASK", RsazMul.andMask)] },
   { path := "rind::low::x86_64::rsaz::rsaz_1024_sqr_avx2", prog := RsazSqr.prog, ret := repRet,
     statics := [(RsazSqr.andMaskName, "rind::low::x86_64::rsaz::AND_MASK", RsazSqr.andMask)] },
   { path := "rind::low::x86_64::rsaz::rsaz_1024_scatter5_avx2", prog := RsazScatter5.prog, ret := repRet,
     statics := [(RsazScatter5.scatterPermdName, "rind::low::x86_64::rsaz::SCATTER_PERMD", RsazScatter5.scatterPermd)] },
   { path := "rind::low::x86_64::rsaz::rsaz_1024_gather5_avx2", prog := RsazGather5.prog, ret := repRet,
     statics := [(RsazScatter5.scatterPermdName, "rind::low::x86_64::rsaz::SCATTER_PERMD", RsazScatter5.scatterPermd)] },
   { path := "rind::low::x86_64::rsaz::rsaz_1024_norm2red_avx2", prog := RsazNorm2Red.prog, ret := repRet,
     statics := [] },
   { path := "rind::low::x86_64::rsaz::rsaz_1024_red2norm_avx2", prog := RsazRed2Norm.prog, ret := repRet,
     statics := [] },
   { path := "rind::low::x86_64::sha1::sha1_block_data_order_nohw", prog := Sha1.prog, ret := repRet,
     statics := [] },
   { path := "rind::low::x86_64::sha256::sha256_block_data_order_nohw", prog := Sha2.prog .scalar256,
     ret := repRet, statics := [(Sha2.k256Name, "rind::low::x86_64::sha256::K256", Sha2.table256)] },
   { path := "rind::low::x86_64::sha256::sha256_block_data_order_ssse3", prog := Sha2.prog .ssse3,
     ret := repRet, statics := [(Sha2.k256Name, "rind::low::x86_64::sha256::K256", Sha2.table256)] },
   { path := "rind::low::x86_64::sha256::sha256_block_data_order_avx", prog := Sha2.prog .avx,
     ret := repRet, statics := [(Sha2.k256Name, "rind::low::x86_64::sha256::K256", Sha2.table256)] },
   { path := "rind::low::x86_64::sha512::sha512_block_data_order_nohw", prog := Sha2.prog .scalar512,
     ret := repRet, statics := [(Sha2.k512Name, "rind::low::x86_64::sha512::K512", Sha2.table512)] }]

namespace ChaCha20Ssse3

def path := "rind::low::x86_64::chacha20::chacha20_ctr32_ssse3_4x"

def tables : List (String × String × List (BitVec 64)) :=
  [(rotName, "rind::low::x86_64::chacha20::ROT16", rot16),
   (zeroName, "rind::low::x86_64::chacha20::ZERO", zero)]

/-- The graph's trace includes the return address read after restoring RSP. -/
def GraphCT (pre : State → Prop) (pub : State → State → Prop) : Prop :=
  ∀ s s' t t' u u', pre s → pre s' → pub s s' →
    Run (some .start) s t u → Run (some .start) s' t' u' →
    t ++ (isa.retAddrs u).map VG.Leak.addr = t' ++ (isa.retAddrs u').map VG.Leak.addr

/-- Cosimulate the pieces and the conditional branches between them. -/
def pieces : List (VG.Prog isa) :=
  order.map fun l =>
    let (body, exit) := piece l
    match exit with
    | .branch c .. => .seq body (.ite c (.block []) (.block []))
    | _ => body

end ChaCha20Ssse3

/-- Inline assembly blocks with a proven rewrite. The HOL Light object
ends in a return, which the Rust wrapper supplies separately. -/
structure Rewrite where
  blockPath : String
  original : VG.Prog isa
  rewritten : VG.Prog isa

def rewrites : List Rewrite :=
  [{ blockPath := "rind::low::x86_64::bignum_mul_p521::bignum_mul_p521",
     original := MulP521.original, rewritten := MulP521.rewritten }]

/-- Table prefixes passed by address to inline blocks, without a relocation. -/
structure InlineStatic where
  staticPath : String
  words : List (BitVec 32)

def inlineStatics : List InlineStatic :=
  [{ staticPath := "rind::low::x86_64::mldsa::POINTWISE_QDATA",
     words := List.replicate 8 58728449 ++ List.replicate 8 8380417 },
   { staticPath := "rind::low::x86_64::mldsa::qdata::QDATA",
     words := List.replicate 8 8380417 ++ List.replicate 8 58728449 }]

/-- Relocation-free inline assembly blocks, without the enclosing Rust function. -/
def provenBlocks : List (String × VG.Prog isa) :=
  [("rind::low::x86_64::cpu::ct_compare_16", Compare.fixed),
   ("rind::low::x86_64::cpu::ct_compare_bytes", Compare.bytes),
   ("rind::low::x86_64::aes::aes128_expand", AesNi.expand128),
   ("rind::low::x86_64::aes::aes128_encrypt", AesNi.encrypt 10),
   ("rind::low::x86_64::aes::aes128_decrypt", AesNi.decrypt 10),
   ("rind::low::x86_64::aes::aes128_invert", AesNi.invert 10),
   ("rind::low::x86_64::aes::aes192_expand", AesNi.expand192),
   ("rind::low::x86_64::aes::aes192_encrypt", AesNi.encrypt 12),
   ("rind::low::x86_64::aes::aes192_decrypt", AesNi.decrypt 12),
   ("rind::low::x86_64::aes::aes192_invert", AesNi.invert 12),
   ("rind::low::x86_64::aes::aes256_expand", AesNi.expand256),
   ("rind::low::x86_64::aes::aes256_encrypt", AesNi.encrypt 14),
   ("rind::low::x86_64::aes::aes256_decrypt", AesNi.decrypt 14),
   ("rind::low::x86_64::aes::aes256_invert", AesNi.invert 14),
   ("rind::low::x86_64::aes_ctr::xor_ctr5", AesCtr.prog 5),
   ("rind::low::x86_64::aes_ctr::xor_ctr8", AesCtr.prog 8),
   ("rind::low::x86_64::ghash::hash_blocks", GhashClmul.prog),
   ("rind::low::x86_64::ghash::key_powers", GhashClmul.keyPowers),
   ("rind::low::x86_64::sha3_keccak4x_avx2::permute", KeccakPermute.prog),
   ("rind::low::x86_64::sha3_keccak_lanes::permute4", KeccakLanes.permute4),
   ("rind::low::x86_64::sha3_keccak_lanes::permute8", KeccakLanes.permute8),
   ("rind::low::x86_64::sha3_keccak_lanes::absorb8", KeccakLanes.absorb8),
   ("rind::low::x86_64::sha3_keccak_lanes::digests4", KeccakLanes.digests4),
   ("rind::low::x86_64::sha3_keccak_lanes::digests8", KeccakLanes.digests8),
   ("rind::low::x86_64::sha3_keccak_lanes::interleave", KeccakLanes.interleave),
   ("rind::low::x86_64::sha3_keccak_lanes::deinterleave", KeccakLanes.deinterleave),
   ("rind::low::x86_64::sha256x8::compress", Sha256x8.prog),
   ("rind::low::x86_64::mldsa_ntt::mldsa_ntt", MlDsa.ntt),
   ("rind::low::x86_64::mldsa_intt::mldsa_intt", MlDsa.intt),
   ("rind::low::x86_64::mldsa_reduce::mldsa_reduce", MlDsa.reduce),
   ("rind::low::x86_64::mldsa_pointwise::mldsa_pointwise", MlDsa.pointwise),
   ("rind::low::x86_64::mldsa_pointwise_acc_l4::mldsa_pointwise_acc_l4", MlDsa.pointwiseAcc 4),
   ("rind::low::x86_64::mldsa_pointwise_acc_l5::mldsa_pointwise_acc_l5", MlDsa.pointwiseAcc 5),
   ("rind::low::x86_64::mldsa_pointwise_acc_l7::mldsa_pointwise_acc_l7", MlDsa.pointwiseAcc 7),
   ("rind::low::x86_64::mlkem_ntt::mlkem_ntt", S2nMlKem.ntt),
   ("rind::low::x86_64::mlkem_intt::mlkem_intt", S2nMlKem.intt),
   ("rind::low::x86_64::mlkem_basemul_k2::mlkem_basemul_k2", S2nMlKem.baseMul 2),
   ("rind::low::x86_64::mlkem_basemul_k3::mlkem_basemul_k3", S2nMlKem.baseMul 3),
   ("rind::low::x86_64::mlkem_basemul_k4::mlkem_basemul_k4", S2nMlKem.baseMul 4),
   ("rind::low::x86_64::mlkem_mulcache_compute::mlkem_mulcache_compute", S2nMlKem.mulcache),
   ("rind::low::x86_64::mlkem_tomont::mlkem_tomont", S2nMlKem.toMont),
   ("rind::low::x86_64::mlkem_frombytes::mlkem_frombytes", S2nMlKem.fromBytes),
   ("rind::low::x86_64::mlkem_tobytes::mlkem_tobytes", S2nMlKem.toBytes),
   ("rind::low::x86_64::mlkem_unpack::mlkem_unpack", S2nMlKem.unpack),
   ("rind::low::x86_64::p256_montjmixadd::p256_montjmixadd", MixAdd.block256 MixAdd.p256),
   ("rind::low::x86_64::p256_montjmixadd_alt::p256_montjmixadd_alt", MixAdd.block256 MixAdd.p256Alt),
   ("rind::low::x86_64::p384_montjmixadd::p384_montjmixadd", MixAdd.block384 MixAdd.p384),
   ("rind::low::x86_64::p384_montjmixadd_alt::p384_montjmixadd_alt", MixAdd.block384 MixAdd.p384Alt),
   ("rind::low::x86_64::sha3_keccak_f1600::sha3_keccak_f1600", S2nKeccak.prog),
   ("rind::low::x86_64::sha3_keccak4_f1600_alt::sha3_keccak4_f1600", S2nKeccak4.prog)] ++
  rewrites.map fun p => (p.blockPath, p.rewritten)

/-- Parts of functions whose whole body does not yet lay out in `layout`,
proven on their own: each function's Rust path, byte offset and program.
`vg-cosim --rind` cosimulates their instructions, and `admin/prove`
checks the encoded bytes at that offset in the release function. -/
def provenParts : List (String × Nat × VG.Prog isa) :=
  [("rind::low::x86_64::aes_cbc::aes_hw_cbc_encrypt", 0x30, AesHwCbc.encLoop)]

end Rind.X86_64
