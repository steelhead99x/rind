module
public import RindIsa.AArch64.AesGcm8x192
public import RindIsa.AArch64.ChaCha20Poly1305
public import RindIsa.AArch64.GhashNeon
public import RindIsa.AArch64.MlDsa
public import RindIsa.AArch64.MlKemCompress
public import RindIsa.AArch64.Sha256Hw
public import RindIsa.X86_64.AesCbcVaes
public import RindIsa.X86_64.AesGcmAvx2
public import RindIsa.X86_64.AesGcmAvx512
public import RindIsa.X86_64.ChaCha20Poly1305
public import RindIsa.X86_64.MulP521
public import RindIsa.X86_64.MlDsa
public import RindIsa.X86_64.Mul4x
public import RindIsa.X86_64.GcmInitAvx2
public import RindIsa.X86_64.GcmInitAvx512
public import RindIsa.X86_64.MlKemCompress
public import RindIsa.X86_64.Mulx4x
public import RindIsa.X86_64.Sqrx8x
public import RindIsa.X86_64.Sqrx8xMont
public import RindIsa.X86_64.Sqr8x
public import RindIsa.X86_64.Sqr8xMont
public import RindIsa.X86_64.S2nKeccak
public import RindIsa.X86_64.S2nKeccak4
public import RindIsa.X86_64.S2nMlKem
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
  [{ path := "rind::low::aarch64::mlkem::mlkem_poly_compress_d4_aarch64_asm",
     prog := MlKemCompress.d4, statics := [] },
   { path := "rind::low::aarch64::mlkem::mlkem_poly_compress_d5_aarch64_asm",
     prog := MlKemCompress.d5, statics := [] },
   { path := "rind::low::aarch64::mlkem::mlkem_poly_compress_d10_aarch64_asm",
     prog := MlKemCompress.d10, statics := [] },
   { path := "rind::low::aarch64::mlkem::mlkem_poly_compress_d11_aarch64_asm",
     prog := MlKemCompress.d11, statics := [] },
   { path := "rind::low::aarch64::ghash_neon_armv8::gcm_ghash_neon", prog := GhashNeon.prog,
     statics := [(GhashNeon.masksName, "rind::low::aarch64::ghash_neon_armv8::MASKS", GhashNeon.masks)] },
   { path := "rind::low::aarch64::sha256::sha256_block_data_order_hw", prog := Sha256Hw.prog,
     statics := [(Sha256Hw.kName, "rind::low::aarch64::sha256::K256", Sha256Hw.table)] },
   { path := "rind::low::aarch64::chacha20poly1305::chacha20_poly1305_seal",
     prog := ChaCha20Poly1305.sealProg,
     statics := [(ChaCha20Poly1305.constsName, "rind::low::aarch64::chacha20poly1305::CHACHA20_CONSTS",
       ChaCha20Poly1305.consts)] },
   { path := "rind::low::aarch64::chacha20poly1305::chacha20_poly1305_open",
     prog := ChaCha20Poly1305.openProg,
     statics := [(ChaCha20Poly1305.constsName, "rind::low::aarch64::chacha20poly1305::CHACHA20_CONSTS",
       ChaCha20Poly1305.consts)] }]

/-- Loops rind proves ahead of their functions, paired with the function's
Rust path. `rind-asm` prints each body and back branch for `admin/prove lean`
to match in the build. `vg-cosim --rind` checks their instructions and
branch conditions. -/
def provenLoops : List (String × VG.Prog isa) :=
  [("rind::low::aarch64::aes_gcm::aesv8_gcm_8x_enc_192", AesGcm8x192.encMainLoop),
   ("rind::low::aarch64::aes_gcm::aesv8_gcm_8x_dec_192", AesGcm8x192.decMainLoop)]

/-- Relocation-free inline assembly blocks, without the enclosing Rust function. -/
def provenBlocks : List (String × VG.Prog isa) :=
  [("rind::low::aarch64::mldsa_pointwise_acc_l4::mldsa_pointwise_acc_l4", MlDsa.pointwiseAcc 4),
   ("rind::low::aarch64::mldsa_pointwise_acc_l5::mldsa_pointwise_acc_l5", MlDsa.pointwiseAcc 5),
   ("rind::low::aarch64::mldsa_pointwise_acc_l7::mldsa_pointwise_acc_l7", MlDsa.pointwiseAcc 7)]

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

def proven : List Proven :=
  [{ path := "rind::low::x86_64::mlkem_compress::mlkem_poly_compress_d4_avx2_asm",
     prog := MlKemCompress.d4, ret := plainRet, statics := [] },
   { path := "rind::low::x86_64::mlkem_compress::mlkem_poly_compress_d5_avx2_asm",
     prog := MlKemCompress.d5, ret := plainRet, statics := [] },
   { path := "rind::low::x86_64::mlkem_compress::mlkem_poly_compress_d10_avx2_asm",
     prog := MlKemCompress.d10, ret := plainRet, statics := [] },
   { path := "rind::low::x86_64::mlkem_compress::mlkem_poly_compress_d11_avx2_asm",
     prog := MlKemCompress.d11, ret := plainRet, statics := [] },
   { path := "rind::low::x86_64::mont::bn_mul4x_mont", prog := Mul4x.prog, ret := repRet, statics := [] },
   { path := "rind::low::x86_64::mont::bn_mulx4x_mont", prog := Mulx4x.prog, ret := repRet, statics := [] },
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
   { path := "rind::low::x86_64::mont::bn_sqr8x_mont", prog := Sqr8xMont.prog, ret := repRet, statics := [] }]

/-- Inline assembly blocks with a proven rewrite. The HOL Light object
ends in a return, which the Rust wrapper supplies separately. -/
structure Rewrite where
  blockPath : String
  original : VG.Prog isa
  rewritten : VG.Prog isa

def rewrites : List Rewrite :=
  [{ blockPath := "rind::low::x86_64::bignum_mul_p521::bignum_mul_p521",
     original := MulP521.original, rewritten := MulP521.rewritten }]

/-- Relocation-free inline assembly blocks, without the enclosing Rust function. -/
def provenBlocks : List (String × VG.Prog isa) :=
  [("rind::low::x86_64::mldsa_ntt::mldsa_ntt", MlDsa.ntt),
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
   ("rind::low::x86_64::sha3_keccak_f1600::sha3_keccak_f1600", S2nKeccak.prog),
   ("rind::low::x86_64::sha3_keccak4_f1600_alt::sha3_keccak4_f1600", S2nKeccak4.prog)] ++
  rewrites.map fun p => (p.blockPath, p.rewritten)

end Rind.X86_64
