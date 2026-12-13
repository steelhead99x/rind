module
import Rind.X86_64.Generated.S2nBignum
public import Rind.X86_64.Md5
public import Rind.X86_64.RistrettoMul
public import Rind.X86_64.PanicFree
public import Rind.X86_64.NistKeys
public import Rind.X86_64.NistSuites
public import Rind.X86_64.NistScalars
public import Rind.X86_64.RistrettoHash
public import Rind.X86_64.Xmd
public import Rind.X86_64.X25519
public import Rind.X86_64.HashToCurve
public import Rind.X86_64.Ristretto255
public import Rind.Ristretto255
public import Rind.X86_64.P256Agree
public import Rind.X86_64.P256
public import Rind.X86_64.P256Base
public import Rind.X86_64.P384
public import Rind.X86_64.P384Keygen
public import Rind.X86_64.P521
public import Rind.X86_64.P521Keygen
public import Rind.X86_64.P521KeyLoad
public import Rind.X86_64.Sha512
public import Rind.X86_64.Pbkdf2
public import Rind.X86_64.ChaCha20
public import Rind.X86_64.AesGcm
public import Rind.X86_64.ChaCha20Poly1305
public import Rind.X86_64.VgChaCha20Poly1305
public import Rind.X86_64.ChaCha20Cipher
public import Rind.X86_64.ChaCha20Poly1305Separate
public import Rind.X86_64.GcmKey
public import Rind.X86_64.HkdfAead
public import Rind.X86_64.Hpke
public import Rind.X86_64.Ed25519
public import Rind.X86_64.Ed25519Ifma
public import Rind.X86_64.Ed25519AvxIfma
public import Rind.X86_64.Ed25519Verify
public import Rind.X86_64.Vrf
public import Rind.X86_64.VrfEdwards
public import Rind.X86_64.VrfP256
public import Rind.X86_64.OprfRistretto
public import Rind.X86_64.OprfP384
public import Rind.X86_64.OprfP256
public import Rind.X86_64.FrostP256
public import Rind.X86_64.FrostEd25519
public import Rind.X86_64.FrostRistretto
public import Rind.X86_64.RsaDispatch
public import Rind.X86_64.RsaPrivate
public import Rind.X86_64.RsaPrivKey
public import Rind.X86_64.RsaLoad
public import Rind.X86_64.Sha3
public import Rind.X86_64.AesKw
public import Rind.X86_64.AesModesApi
public import Rind.X86_64.VgAesCtrCt
public import Rind.X86_64.P256Signature
public import Rind.X86_64.P384Signature
public import Rind.X86_64.P521Signature
public import Rind.X86_64.KeyLoad
public import Rind.X86_64.EcdsaPublicKey
public import Rind.X86_64.PointSelect
public import Rind.X86_64.S2nMlKemCt
public import Rind.X86_64.S2nKeccakCt
public import Rind.X86_64.MlKemCoding
public import Rind.X86_64.MlKemCompressCt
public import Rind.X86_64.MlKemGeneric
public import Rind.X86_64.MlKemPortable
public import Rind.X86_64.MlKemPortableBytes
public import Rind.X86_64.VgMlKem768Ct
public import Rind.X86_64.VgP256Ct
public import Rind.X86_64.MlKemCbd
public import Rind.X86_64.MlKemRoutines
public import Rind.X86_64.MlKemApi
public import Rind.X86_64.MlKemSample8x
public import Rind.X86_64.XWingApi
public import Rind.X86_64.Sha256x8
public import Rind.X86_64.Shake8Avx512
public import Rind.X86_64.MlDsaCt
public import Rind.X86_64.MlDsaRoutines
public import Rind.X86_64.MlDsaVerifyFips
public import Rind.X86_64.MlDsaApi
public import Rind.X86_64.MlDsaKeygen
public import Rind.X86_64.MlDsaKeyPair
public import Rind.X86_64.MlDsaSignApi
public import Rind.X86_64.MlDsaLoad
public import Rind.X86_64.MlDsaPkcs8
public import Rind.X86_64.MlDsaSpki
public import Rind.X86_64.SlhDsaSign
@[expose] public section
open rind.x86_64

/-!
The HOL Light contracts below are theorems derived from the axioms in
`Rind.X86_64.Generated.S2nBignum`. The dependency lists name the generated
axioms. They include s2n-bignum's contracts
in `Rind.X86_64.S2nBignum` for X25519, P-256 key generation, ECDH, and
ECDSA, P-384, Ed25519, RSA verification, signing, key loading, and the
private operation, and the Keccak-f of SHA-3 and ML-KEM's SHAKE; for the SHA-512
family, for HMAC, HKDF,
and PBKDF2, which cover SHA-384 and SHA-512, and for Ed25519's hashes, aws-lc's
AVX routine's in `Rind.X86_64.AwsLc` and rind's HOL Light proof there of
OpenSSL's AVX2 routine; for SHA-256, which the theorems over every HMAC algorithm cover,
rind's HOL Light proofs of its routines for the SHA extensions in
`Rind.X86_64.Sha256Shaext` and of OpenSSL's AVX2 routine in
`Rind.X86_64.ShaBlocks`; Vale's in
`Rind.X86_64.ValeAesGcm` for AES-GCM, with, on CPUs with VAES, rind's Lean
proofs of its copies of BoringSSL's update kernels in `Rind.X86_64.VaesUpdate`
and, on Zen 5, pyca/verified-garbage's of its routines in
`Rind.X86_64.VgAesGcm`, rind's HOL Light proof of aws-lc's
`bn_mul_mont_nohw` in `Rind.X86_64.RsaMont` for RSA's Montgomery products at
the widths aws-lc's 4x and 8x routines do not take, and the generated
axioms in `Rind.X86_64.Generated` from rind's Lean proofs of
`bn_mul4x_mont` and `bn_mulx4x_mont` for the 4x products and of
`bn_sqrx8x_mont` and `bn_sqr8x_mont` for the 8x squares, rind's HOL Light proofs
of its constant-time compares in `Rind.X86_64.CtEqual` for HMAC's and PBKDF2's
`verify`, AES-GCM's tag check, ChaCha20-Poly1305's one-pass tag check,
RSASSA-PSS's hash compare, and key wrap's `unwrap` and
`unwrap_padded` checks, and its HOL Light proofs of aws-lc's AES-NI routines
in `Rind.X86_64.AesModesLow` for AES-CTR and AES-CBC; for RSA's public
operation on AVX-512 IFMA, which
verification and the private operation's fault check run,
pyca/verified-garbage's Lean proof of its routine, which
`Rind.X86_64.VgRsa` restates; pyca/verified-garbage's for ChaCha20's
`apply_keystream` in `Rind.X86_64.VgChaCha20`, with rind's HOL Light proof of
aws-lc's SSSE3 routine in `Rind.X86_64.ChaCha20Cipher`, for X25519 and Ed25519 on
AVX-512 IFMA in `Rind.X86_64.VgCurve25519`, and with AVX-IFMA alone, for
X25519's ladder and Ed25519 verification of a loaded key, rind's re-encoding
of those in `Rind.X86_64.AvxIfmaCurve25519`, and for P-256's public key, ECDH,
and ECDSA verification in `Rind.X86_64.VgP256`, and for P-384's `d·G`,
which key generation and each ECDSA signature's nonce point take, and its
ECDSA verification, in `Rind.X86_64.VgP384`, and for ChaCha20-Poly1305's
and XChaCha20-Poly1305's one pass on AVX-512 IFMA in
`Rind.X86_64.VgChaCha20Poly1305`, and, for the leakage of its ML-KEM-768
routines and its P-256 ECDH on AVX-512 IFMA (which no theorem about rind's
wrappers uses), in `Rind.X86_64.VgMlKem768Ct` and `Rind.X86_64.VgP256Ct`; for
ML-KEM's AVX2 polynomial routines, s2n-bignum's and mlkem-native's contracts
in `Rind.X86_64.MlKemRoutines`; for
ML-DSA's AVX2 NTTs, pointwise product, reduction, decomposition, hint use, norm
check, `z` unpacking, and rejection sampling, s2n-bignum's contracts, and for
its multiply-accumulates rind's HOL Light proofs, in `Rind.X86_64.MlDsaRoutines`.
Eight-way SHA-256 compression uses the `bv_decide` compiled-checker axioms
pinned below.
Ed25519 verification and ECVRF-EDWARDS25519 verification take the hypothesis
`MsmRuns`, that `HaveAvx2::check_ed25519_verify` answers and `Mcdt::enter`
returns, which no axiom states: its multi-scalar multiplication is proven on
curve25519-dalek's AVX2 port and on s2n-bignum's point routines alike, in
`Rind.X86_64.Ed25519MsmDispatch`. ECVRF-EDWARDS25519 proving takes
`MulAvx2`, that the AVX2 multiplication by a scalar multiplies every point.
ristretto255-SHA512's OPRF and VOPRF take both, since its group contract
bundles every group operation, and so does FROST(Ed25519, SHA-512), whose
element decoding multiplies by a scalar to check the subgroup;
FROST(ristretto255, SHA-512) takes `MsmRuns`.
ChaCha20-Poly1305's one pass also takes rind's copies of aws-lc's
seal and open as the hypotheses `RunsSeal` and `RunsOpen`, which no axiom states, whose `OnePass`
takes them on CPUs without IFMA, and below the family cutoffs
`check_seal` and `check_open` select (see ALGORITHMS.md), and the AEAD API above it takes the one pass
as the hypotheses `Seals` and `Opens`. The separate-pass theorems
`seals_separate` and `opens_separate` take `RunsSeparateSeal` and
`RunsSeparateOpen` respectively, and both take `Poly1305Mac` as a separate
hypothesis. Both depend on the ChaCha20 cipher's axioms, and open also on
the constant-time compares. None of these hypotheses states an axiom. ChaCha20's
`apply_keystream` takes the hypothesis `LinuxBuild`, which no axiom states
either, where `new` picks no VG routine and finds SSSE3, since rind's HOL Light
proof of the SSSE3 routine covers the `x86_64-unknown-linux-gnu` build's object,
whose two tables share one read-only section. RSA's `mont_products` needs
`LinuxBuild` on CPUs with BMI2 and ADX for `bn_mulx4x_mont` alone.
`admin/apple-bytes` checks the other Montgomery routines and the AES-CTR
and AES-CBC routines against Apple's build.
`Rind.X86_64.ChaCha20Avx2` proves rind's two-block kernel
over `Rind.X86_64.Simd`'s models of the AVX2 intrinsics, and
`Rind.X86_64.Keccak8Avx512` rind's eight-way Keccak-f, which SHA-3's and
SHAKE's theorems take on AVX-512, over its models of the AVX-512 ones and
`Rind.X86_64.FunsExternal`'s hand model of its one store, and
`Rind.X86_64.Shake4xAvx2` and `Rind.X86_64.Shake8Avx512` SLH-DSA's four-way
AVX2 and eight-way AVX-512 SHAKE256 over the same models and the hand models
there of the four-way kernel's slice compare, row load, and store.
ML-KEM-768's key check, encapsulation, key generation and decapsulation take
VG's bounded contracts in `Rind.X86_64.VgMlKem`. `Rind.VgMlKemSpec` proves
that a successful matrix sample witnesses termination on every entry, so
the fallback needs no termination assumption.
ML-KEM-1024's matrix sampling, `MlKemSample8x.sample_ntt_fips`, takes
`RunsMlKem8x` for the eight-way sampler and `RunsSha3` for the SHA-3 entry
guard and dispatch. The sampler's AVX-512 body rests on that Keccak-f, those
models, and `Rind.X86_64.FunsExternal`'s hand models of its load and stores,
and its tails on s2n-bignum's Keccak-f; it returns FIPS 203's matrix when
`SampleNTT` finishes on every input and diverges without failing or panicking
otherwise. The generator tables' point selects rest on
no axiom, only on the hand model in
`Rind.X86_64.PointSelectModel`, as RSA's AVX2 table gather does on
`Rind.X86_64.GatherModel`; without AVX2, the gather rests on s2n-bignum's
`bignum_copy_row_from_table`. P-256's generator multiplication also rests
on `p256_point_add_affine_spec` in `Rind.X86_64.S2nBignum`, which restates
rind's HOL Light proofs of aws-lc's mixed addition.
X-Wing's construction rests on X25519's and SHA-3's axioms and the hand
model in `Rind.X86_64.XWingModel`; it takes ML-KEM-768's operations as
contracts, hypotheses no axiom states. `XWingApi` discharges them with
the ML-KEM proofs above, including both VG selectors and the fallback.
ML-DSA's key generation, signing, expanded private key loading, and
verification take the hypothesis `HasAvx2`, that the CPU has AVX2, so that
each wrapper runs s2n-bignum's routine. Key generation rests on SHA-3's
axioms and those routines' in `Rind.X86_64.MlDsaRoutines`, `Mcdt::enter`
returning, and `IsSet`; its key pair API also on the entry guard returning,
on `Rind.ReuseCache`'s hand model of the expansion cache, and the `Params` impl's `keygen` (`IsKeygen`), which the macro
`Rind.X86_64.MlDsaApi` quotes writes. The random draw `KeyPair::generate`
expands is a hypothesis, outside the functional spec. Verification rests
also on SHA-3's axioms and on `Rind.ReuseCache`'s hand model of the key's
expansion cache, takes a key whose cache owns its build (`Owned`), which
loading the key establishes, and takes as hypotheses, which no axiom states,
that the entry guard and
`Mcdt::enter`, which sets the MXCSR mitigation, return, and what the
parameter set's `Params` impl is (`IsSet`, `IsImpl`), a hand model of the
macro `Rind.X86_64.MlDsaApi` quotes, which `admin/prove` fails on when the
macro changes.
Eight-way SHA-256 compression uses the modeled AVX2 intrinsics and the
quote-checked code in `Rind.X86_64.Sha256x8Model`.
SLH-DSA's key generation, signing, private key loading, and verification,
for every parameter set, rest on SHA-256's, the SHA-512 family's, and SHA-3's
axioms above and the eight-way SHA-256 compression's `bv_decide` axioms. They
take as hypotheses, which no axiom states, that each hash's dispatch runs
those routines (`Sha256Blocks`, `RunsSha512`, `RunsSha3`; on a CPU whose
SHA-256 dispatch picks neither the SHA extensions' nor the AVX2 routine,
`Sha256Blocks` assumes the SSSE3, AVX, or no-hardware routine it picks
computes FIPS 180-4's block function, `Sha256Routine`), that the entry
guard returns, what the parameter set's `Params` impl is (`Consts`,
`IsBytes`), since Aeneas cannot translate it, and that the multilane hash
glue, which Aeneas cannot translate either, is its models in
`Rind.X86_64.SlhDsaGlue` (`Glue`), which `admin/prove` quote-checks against
the Rust. The random draws `KeyPair::generate` and `KeyPair::sign` take are
hypotheses, outside the functional spec.
MD5's digest API rests on no axiom, only on `Rind.Hide`'s hand model of
the optimiser barrier its steps run; `RunsMd5`, its hypothesis, states only
its entry checks.
A change here is a
change to the trust base.
-/

/-- info: 'rind.x86_64.vrf_split_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vrf_split_proof

/-- info: 'rind.x86_64.vrf_edwards_response' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated] -/
#guard_msgs in
#print axioms vrf_edwards_response

/-- info: 'rind.x86_64.vrf_edwards_challenge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated] -/
#guard_msgs in
#print axioms vrf_edwards_challenge

/-- info: 'rind.x86_64.vrf_p256_response' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated] -/
#guard_msgs in
#print axioms vrf_p256_response

/-- info: 'rind.x86_64.Edwards25519.encode_to_curve_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms Edwards25519.encode_to_curve_spec

/-- info: 'rind.x86_64.Edwards25519.proof_to_hash_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms Edwards25519.proof_to_hash_spec

/-- info: 'rind.x86_64.Edwards25519.from_seed_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mod_n25519_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms Edwards25519.from_seed_spec

/-- info: 'rind.x86_64.Edwards25519.public_key_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_eq_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated] -/
#guard_msgs in
#print axioms Edwards25519.public_key_new_spec

/-- info: 'rind.x86_64.Edwards25519.prove_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms Edwards25519.prove_spec

/-- info: 'rind.x86_64.Edwards25519.verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms Edwards25519.verify_spec

/-- info: 'rind.x86_64.VrfP256.encode_to_curve_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms VrfP256.encode_to_curve_spec

/-- info: 'rind.x86_64.VrfP256.proof_to_hash_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms VrfP256.proof_to_hash_spec

/-- info: 'rind.x86_64.VrfP256.from_seed_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_point_add_affine_generated] -/
#guard_msgs in
#print axioms VrfP256.from_seed_spec

/-- info: 'rind.x86_64.VrfP256.public_key_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated] -/
#guard_msgs in
#print axioms VrfP256.public_key_new_spec

/-- info: 'rind.x86_64.VrfP256.prove_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_point_add_affine_generated,
 p256_scalarmul_alt_spec_generated,
 p256_scalarmul_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms VrfP256.prove_spec

/-- info: 'rind.x86_64.VrfP256.verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms VrfP256.verify_spec

/-- info: 'rind.x86_64.OprfRistretto.server_derive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfRistretto.server_derive

/-- info: 'rind.x86_64.OprfRistretto.server_blind_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfRistretto.server_blind_evaluate

/-- info: 'rind.x86_64.OprfRistretto.server_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfRistretto.server_evaluate

/-- info: 'rind.x86_64.OprfRistretto.blind_finalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfRistretto.blind_finalize

/-- info: 'rind.x86_64.OprfRistretto.blind_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfRistretto.blind_new

/-- info: 'rind.x86_64.OprfRistretto.voprf_server_derive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfRistretto.voprf_server_derive

/-- info: 'rind.x86_64.OprfRistretto.voprf_server_blind_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfRistretto.voprf_server_blind_evaluate

/-- info: 'rind.x86_64.OprfRistretto.voprf_server_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfRistretto.voprf_server_evaluate

/-- info: 'rind.x86_64.OprfRistretto.public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfRistretto.public_key_new

/-- info: 'rind.x86_64.OprfRistretto.voprf_blind_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfRistretto.voprf_blind_new

/-- info: 'rind.x86_64.OprfRistretto.voprf_blind_finalize_batch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfRistretto.voprf_blind_finalize_batch

/-- info: 'rind.x86_64.OprfRistretto.voprf_blind_finalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfRistretto.voprf_blind_finalize

/-- info: 'rind.x86_64.OprfP384.server_derive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 p384_montjscalarmul_alt_spec_generated,
 p384_montjscalarmul_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfP384.server_derive

/-- info: 'rind.x86_64.OprfP384.server_blind_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 p384_montjscalarmul_alt_spec_generated,
 p384_montjscalarmul_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfP384.server_blind_evaluate

/-- info: 'rind.x86_64.OprfP384.server_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 p384_montjscalarmul_alt_spec_generated,
 p384_montjscalarmul_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfP384.server_evaluate

/-- info: 'rind.x86_64.OprfP384.blind_finalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 p384_montjscalarmul_alt_spec_generated,
 p384_montjscalarmul_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfP384.blind_finalize

/-- info: 'rind.x86_64.OprfP384.blind_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 p384_montjscalarmul_alt_spec_generated,
 p384_montjscalarmul_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfP384.blind_new

/-- info: 'rind.x86_64.OprfP384.voprf_server_derive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 p384_montjscalarmul_alt_spec_generated,
 p384_montjscalarmul_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfP384.voprf_server_derive

/-- info: 'rind.x86_64.OprfP384.voprf_server_blind_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 p384_montjscalarmul_alt_spec_generated,
 p384_montjscalarmul_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfP384.voprf_server_blind_evaluate

/-- info: 'rind.x86_64.OprfP384.voprf_server_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 p384_montjscalarmul_alt_spec_generated,
 p384_montjscalarmul_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfP384.voprf_server_evaluate

/-- info: 'rind.x86_64.OprfP384.public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 p384_montjscalarmul_alt_spec_generated,
 p384_montjscalarmul_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfP384.public_key_new

/-- info: 'rind.x86_64.OprfP384.voprf_blind_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 p384_montjscalarmul_alt_spec_generated,
 p384_montjscalarmul_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfP384.voprf_blind_new

/-- info: 'rind.x86_64.OprfP384.voprf_blind_finalize_batch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 p384_montjscalarmul_alt_spec_generated,
 p384_montjscalarmul_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfP384.voprf_blind_finalize_batch

/-- info: 'rind.x86_64.OprfP384.voprf_blind_finalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 p384_montjscalarmul_alt_spec_generated,
 p384_montjscalarmul_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfP384.voprf_blind_finalize

/-- info: 'rind.x86_64.OprfP256.server_derive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 p256_point_add_affine_generated,
 p256_scalarmul_alt_spec_generated,
 p256_scalarmul_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms OprfP256.server_derive

/-- info: 'rind.x86_64.OprfP256.server_blind_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 p256_point_add_affine_generated,
 p256_scalarmul_alt_spec_generated,
 p256_scalarmul_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms OprfP256.server_blind_evaluate

/-- info: 'rind.x86_64.OprfP256.server_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 p256_point_add_affine_generated,
 p256_scalarmul_alt_spec_generated,
 p256_scalarmul_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms OprfP256.server_evaluate

/-- info: 'rind.x86_64.OprfP256.blind_finalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 p256_point_add_affine_generated,
 p256_scalarmul_alt_spec_generated,
 p256_scalarmul_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms OprfP256.blind_finalize

/-- info: 'rind.x86_64.OprfP256.blind_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 p256_point_add_affine_generated,
 p256_scalarmul_alt_spec_generated,
 p256_scalarmul_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms OprfP256.blind_new

/-- info: 'rind.x86_64.OprfP256.voprf_server_derive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 p256_point_add_affine_generated,
 p256_scalarmul_alt_spec_generated,
 p256_scalarmul_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms OprfP256.voprf_server_derive

/-- info: 'rind.x86_64.OprfP256.voprf_server_blind_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 p256_point_add_affine_generated,
 p256_scalarmul_alt_spec_generated,
 p256_scalarmul_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms OprfP256.voprf_server_blind_evaluate

/-- info: 'rind.x86_64.OprfP256.voprf_server_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 p256_point_add_affine_generated,
 p256_scalarmul_alt_spec_generated,
 p256_scalarmul_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms OprfP256.voprf_server_evaluate

/-- info: 'rind.x86_64.OprfP256.public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 p256_point_add_affine_generated,
 p256_scalarmul_alt_spec_generated,
 p256_scalarmul_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms OprfP256.public_key_new

/-- info: 'rind.x86_64.OprfP256.voprf_blind_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 p256_point_add_affine_generated,
 p256_scalarmul_alt_spec_generated,
 p256_scalarmul_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms OprfP256.voprf_blind_new

/-- info: 'rind.x86_64.OprfP256.voprf_blind_finalize_batch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 p256_point_add_affine_generated,
 p256_scalarmul_alt_spec_generated,
 p256_scalarmul_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms OprfP256.voprf_blind_finalize_batch

/-- info: 'rind.x86_64.OprfP256.voprf_blind_finalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 p256_point_add_affine_generated,
 p256_scalarmul_alt_spec_generated,
 p256_scalarmul_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms OprfP256.voprf_blind_finalize

/-- info: 'rind.x86_64.FrostP256.deal_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 p256_point_add_affine_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms FrostP256.deal_with

/-- info: 'rind.x86_64.FrostP256.commit_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 p256_point_add_affine_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms FrostP256.commit_with

/-- info: 'rind.x86_64.FrostP256.package_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 p256_point_add_affine_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms FrostP256.package_new

/-- info: 'rind.x86_64.FrostP256.sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 p256_point_add_affine_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms FrostP256.sign

/-- info: 'rind.x86_64.FrostP256.verify_share' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 p256_point_add_affine_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms FrostP256.verify_share

/-- info: 'rind.x86_64.FrostP256.aggregate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 p256_point_add_affine_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms FrostP256.aggregate

/-- info: 'rind.x86_64.FrostP256.verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 p256_point_add_affine_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms FrostP256.verify

/-- info: 'rind.x86_64.FrostP256.public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated] -/
#guard_msgs in
#print axioms FrostP256.public_key_new

/-- info: 'rind.x86_64.FrostP256.vss_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated] -/
#guard_msgs in
#print axioms FrostP256.vss_new

/-- info: 'rind.x86_64.FrostP256.from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 p256_point_add_affine_generated] -/
#guard_msgs in
#print axioms FrostP256.from_scalar

/-- info: 'rind.x86_64.FrostP256.commitments_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated] -/
#guard_msgs in
#print axioms FrostP256.commitments_new

/-- info: 'rind.x86_64.FrostP256.share_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated] -/
#guard_msgs in
#print axioms FrostP256.share_new

/-- info: 'rind.x86_64.FrostRistretto.deal_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms FrostRistretto.deal_with

/-- info: 'rind.x86_64.FrostRistretto.commit_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms FrostRistretto.commit_with

/-- info: 'rind.x86_64.FrostRistretto.package_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms FrostRistretto.package_new

/-- info: 'rind.x86_64.FrostRistretto.sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms FrostRistretto.sign

/-- info: 'rind.x86_64.FrostRistretto.verify_share' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms FrostRistretto.verify_share

/-- info: 'rind.x86_64.FrostRistretto.aggregate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms FrostRistretto.aggregate

/-- info: 'rind.x86_64.FrostRistretto.verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms FrostRistretto.verify

/-- info: 'rind.x86_64.FrostRistretto.public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated] -/
#guard_msgs in
#print axioms FrostRistretto.public_key_new

/-- info: 'rind.x86_64.FrostRistretto.vss_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated] -/
#guard_msgs in
#print axioms FrostRistretto.vss_new

/-- info: 'rind.x86_64.FrostRistretto.from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated] -/
#guard_msgs in
#print axioms FrostRistretto.from_scalar

/-- info: 'rind.x86_64.FrostRistretto.commitments_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated] -/
#guard_msgs in
#print axioms FrostRistretto.commitments_new

/-- info: 'rind.x86_64.FrostRistretto.share_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated] -/
#guard_msgs in
#print axioms FrostRistretto.share_new

/-- info: 'rind.x86_64.FrostEd25519.deal_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms FrostEd25519.deal_with

/-- info: 'rind.x86_64.FrostEd25519.commit_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms FrostEd25519.commit_with

/-- info: 'rind.x86_64.FrostEd25519.package_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms FrostEd25519.package_new

/-- info: 'rind.x86_64.FrostEd25519.sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_avx_spec,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms FrostEd25519.sign

/-- info: 'rind.x86_64.FrostEd25519.verify_share' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms FrostEd25519.verify_share

/-- info: 'rind.x86_64.FrostEd25519.aggregate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms FrostEd25519.aggregate

/-- info: 'rind.x86_64.FrostEd25519.verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_neg_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms FrostEd25519.verify

/-- info: 'rind.x86_64.FrostEd25519.public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated] -/
#guard_msgs in
#print axioms FrostEd25519.public_key_new

/-- info: 'rind.x86_64.FrostEd25519.vss_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated] -/
#guard_msgs in
#print axioms FrostEd25519.vss_new

/-- info: 'rind.x86_64.FrostEd25519.from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated] -/
#guard_msgs in
#print axioms FrostEd25519.from_scalar

/-- info: 'rind.x86_64.FrostEd25519.commitments_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated] -/
#guard_msgs in
#print axioms FrostEd25519.commitments_new

/-- info: 'rind.x86_64.FrostEd25519.share_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated] -/
#guard_msgs in
#print axioms FrostEd25519.share_new

/-- info: 'rind.x86_64.sha256x8.compress_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.majority_V._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.permutehi_V._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.permutelo_V._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.shuffle_spec._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpackhi32_V._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpackhi64_V._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpacklo32_V._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpacklo64_V._native.bv_decide.ax_1_6] -/
#guard_msgs in
#print axioms rind.x86_64.sha256x8.compress_spec

/-- info: 'rind.x86_64.x25519_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_alt_spec_generated,
 curve25519_x25519base_spec_generated,
 vg_x25519_base_spec] -/
#guard_msgs in
#print axioms x25519_generate

/-- info: 'rind.x86_64.x25519_from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_alt_spec_generated,
 curve25519_x25519base_spec_generated,
 vg_x25519_base_spec] -/
#guard_msgs in
#print axioms x25519_from_scalar

/-- info: 'rind.x86_64.x25519_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms x25519_public_key

/-- info: 'rind.x86_64.x25519_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_x25519_spec,
 bignum_eq_spec_generated,
 curve25519_x25519_alt_spec_generated,
 curve25519_x25519_spec_generated,
 vg_x25519_exchange_spec] -/
#guard_msgs in
#print axioms x25519_agree

/-- info: 'rind.x86_64.x25519_shared_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms x25519_shared_secret

/-- info: 'rind.x86_64.p256_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_point_add_affine_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_generate

/-- info: 'rind.x86_64.p256_from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_point_add_affine_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_from_scalar

/-- info: 'rind.x86_64.p256_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_point_add_affine_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_from_pkcs8

/-- info: 'rind.x86_64.p256_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_point_add_affine_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_from_sec1

/-- info: 'rind.x86_64.p256_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p256_public_key

/-- info: 'rind.x86_64.p256_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmul_alt_spec_generated,
 p256_scalarmul_spec_generated,
 vg_p256_ecdh_spec] -/
#guard_msgs in
#print axioms p256_agree

/-- info: 'rind.x86_64.p256_shared_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p256_shared_secret

/-- info: 'rind.x86_64.p384_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_generate

/-- info: 'rind.x86_64.p384_from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_from_scalar

/-- info: 'rind.x86_64.p384_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_from_pkcs8

/-- info: 'rind.x86_64.p384_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_from_sec1

/-- info: 'rind.x86_64.p384_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p384_public_key

/-- info: 'rind.x86_64.p384_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjscalarmul_alt_spec_generated,
 p384_montjscalarmul_spec_generated] -/
#guard_msgs in
#print axioms p384_agree

/-- info: 'rind.x86_64.p384_shared_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p384_shared_secret

/-- info: 'rind.x86_64.sha512_family_digest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms sha512_family_digest

/-- info: 'rind.x86_64.sha512_family_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms sha512_family_context

/-- info: 'rind.x86_64.expand_message_xmd_sha256' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms expand_message_xmd_sha256

/-- info: 'rind.x86_64.expand_message_xmd_sha384' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms expand_message_xmd_sha384

/-- info: 'rind.x86_64.expand_message_xmd_sha512' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms expand_message_xmd_sha512

/-- info: 'rind.x86_64.key_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 vg_hmac_sha384_init_avx512_spec,
 vg_hmac_sha512_init_avx512_spec] -/
#guard_msgs in
#print axioms key_new_spec

/-- info: 'rind.x86_64.sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms sign_spec

/-- info: 'rind.x86_64.verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms verify_spec

/-- info: 'rind.x86_64.context_with_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms context_with_key_spec

/-- info: 'rind.x86_64.context_update_spec'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms context_update_spec'

/-- info: 'rind.x86_64.context_sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms context_sign_spec

/-- info: 'rind.x86_64.kdf.salt_extract_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 vg_hmac_sha384_init_avx512_spec,
 vg_hmac_sha512_init_avx512_spec] -/
#guard_msgs in
#print axioms kdf.salt_extract_spec

/-- info: 'rind.x86_64.kdf.prk_fill_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms kdf.prk_fill_spec

/-- info: 'rind.x86_64.kdf.hkdf_fill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 vg_hmac_sha384_init_avx512_spec,
 vg_hmac_sha512_init_avx512_spec] -/
#guard_msgs in
#print axioms kdf.hkdf_fill

/-- info: 'rind.x86_64.kdf.prk_new_fill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 vg_hmac_sha384_init_avx512_spec,
 vg_hmac_sha512_init_avx512_spec] -/
#guard_msgs in
#print axioms kdf.prk_new_fill

/-- info: 'rind.x86_64.kdf.aead_key_from_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms kdf.aead_key_from_spec

/-- info: 'rind.x86_64.kdf.aead_key_from_chacha20_poly1305_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms kdf.aead_key_from_chacha20_poly1305_spec

/-- info: 'rind.x86_64.kdf.derive_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms kdf.derive_spec

/-- info: 'rind.x86_64.kdf.verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms kdf.verify_spec

/-- info: 'rind.x86_64.kdf.shared_secret_dh_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 vg_hmac_sha384_init_avx512_spec,
 vg_hmac_sha512_init_avx512_spec] -/
#guard_msgs in
#print axioms kdf.shared_secret_dh_spec

/-- info: 'rind.x86_64.kdf.shared_secret_kem_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kdf.shared_secret_kem_spec

/-- info: 'rind.x86_64.kdf.exporter_export_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms kdf.exporter_export_spec

/-- info: 'rind.x86_64.kdf.exporter_schedule_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 vg_hmac_sha384_init_avx512_spec,
 vg_hmac_sha512_init_avx512_spec] -/
#guard_msgs in
#print axioms kdf.exporter_schedule_spec

/-- info: 'rind.x86_64.kdf.schedule_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 vg_hmac_sha384_init_avx512_spec,
 vg_hmac_sha512_init_avx512_spec] -/
#guard_msgs in
#print axioms kdf.schedule_spec

/-- info: 'rind.x86_64.chacha20_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_new

/-- info: 'rind.x86_64.chacha20_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_mask

/-- info: 'rind.x86_64.chacha20_apply_keystream' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 chacha20_ctr32_ssse3_4x_generated,
 vg_chacha20_apply_avx2_spec,
 vg_chacha20_apply_avx512vl_spec,
 vg_chacha20_init_spec] -/
#guard_msgs in
#print axioms chacha20_apply_keystream

/-- info: 'rind.x86_64.avx2.kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms avx2.kernel

/-- info: 'rind.x86_64.generic.cipher_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms generic.cipher_spec

/-- info: 'rind.x86_64.chacha20_poly1305_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_new

/-- info: 'rind.x86_64.chacha20_poly1305_seal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_seal

/-- info: 'rind.x86_64.chacha20_poly1305_seal_append_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_seal_append_tag

/-- info: 'rind.x86_64.chacha20_poly1305_seal_append_tag_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_seal_append_tag_vec

/-- info: 'rind.x86_64.chacha20_poly1305_open_separate_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_open_separate_tag

/-- info: 'rind.x86_64.chacha20_poly1305_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_open

/-- info: 'rind.x86_64.randomized_nonce_key_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms randomized_nonce_key_new

/-- info: 'rind.x86_64.randomized_nonce_key_seal_append_tag_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms randomized_nonce_key_seal_append_tag_vec

/-- info: 'rind.x86_64.randomized_nonce_key_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms randomized_nonce_key_open

/-- info: 'rind.x86_64.seals' depends on axioms: [propext, Classical.choice, Quot.sound, vg_chacha20_poly1305_seal_spec] -/
#guard_msgs in
#print axioms seals

/-- info: 'rind.x86_64.opens' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 vg_chacha20_poly1305_open_spec] -/
#guard_msgs in
#print axioms opens

/-- info: 'rind.x86_64.seals_separate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 chacha20_ctr32_ssse3_4x_generated,
 vg_chacha20_apply_avx2_spec,
 vg_chacha20_apply_avx512vl_spec,
 vg_chacha20_init_spec] -/
#guard_msgs in
#print axioms seals_separate

/-- info: 'rind.x86_64.opens_separate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 chacha20_ctr32_ssse3_4x_generated,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 vg_chacha20_apply_avx2_spec,
 vg_chacha20_apply_avx512vl_spec,
 vg_chacha20_init_spec] -/
#guard_msgs in
#print axioms opens_separate

/-- info: 'rind.x86_64.aes_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_new

/-- info: 'rind.x86_64.aes_encrypt_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_encrypt_block

/-- info: 'rind.x86_64.aes_header_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_header_new

/-- info: 'rind.x86_64.aes_header_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_header_mask

/-- info: 'rind.x86_64.aes_gcm_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_gcm_new

/-- info: 'rind.x86_64.aes_gcm_seal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx2_update_spec,
 avx512_update_spec,
 counter_block_spec,
 gcm128_encrypt_opt_spec,
 gcm256_encrypt_opt_spec,
 vg_aes_gcm_prepare_vpclmul_avx512_spec,
 vg_aes_gcm_seal_prepared_vaes_vpclmul_avx512_spec] -/
#guard_msgs in
#print axioms aes_gcm_seal

/-- info: 'rind.x86_64.aes_gcm_seal_append_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx2_update_spec,
 avx512_update_spec,
 counter_block_spec,
 gcm128_encrypt_opt_spec,
 gcm256_encrypt_opt_spec,
 vg_aes_gcm_prepare_vpclmul_avx512_spec,
 vg_aes_gcm_seal_prepared_vaes_vpclmul_avx512_spec] -/
#guard_msgs in
#print axioms aes_gcm_seal_append_tag

/-- info: 'rind.x86_64.aes_gcm_seal_append_tag_vec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx2_update_spec,
 avx512_update_spec,
 counter_block_spec,
 gcm128_encrypt_opt_spec,
 gcm256_encrypt_opt_spec,
 vg_aes_gcm_prepare_vpclmul_avx512_spec,
 vg_aes_gcm_seal_prepared_vaes_vpclmul_avx512_spec] -/
#guard_msgs in
#print axioms aes_gcm_seal_append_tag_vec

/-- info: 'rind.x86_64.aes_gcm_open_separate_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx2_update_spec,
 avx512_update_spec,
 counter_block_spec,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 gcm128_decrypt_opt_spec,
 gcm256_decrypt_opt_spec,
 vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_spec,
 vg_aes_gcm_prepare_vpclmul_avx512_spec] -/
#guard_msgs in
#print axioms aes_gcm_open_separate_tag

/-- info: 'rind.x86_64.aes_gcm_open' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx2_update_spec,
 avx512_update_spec,
 counter_block_spec,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 gcm128_decrypt_opt_spec,
 gcm256_decrypt_opt_spec,
 vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_spec,
 vg_aes_gcm_prepare_vpclmul_avx512_spec] -/
#guard_msgs in
#print axioms aes_gcm_open

/-- info: 'rind.x86_64.gcm_key_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gcm_key_new

/-- info: 'rind.x86_64.gcm_key_seal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx2_update_spec,
 avx512_update_spec,
 counter_block_spec,
 gcm128_encrypt_opt_spec,
 gcm256_encrypt_opt_spec,
 vg_aes_gcm_prepare_vpclmul_avx512_spec,
 vg_aes_gcm_seal_prepared_vaes_vpclmul_avx512_spec] -/
#guard_msgs in
#print axioms gcm_key_seal

/-- info: 'rind.x86_64.gcm_key_seal_append_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx2_update_spec,
 avx512_update_spec,
 counter_block_spec,
 gcm128_encrypt_opt_spec,
 gcm256_encrypt_opt_spec,
 vg_aes_gcm_prepare_vpclmul_avx512_spec,
 vg_aes_gcm_seal_prepared_vaes_vpclmul_avx512_spec] -/
#guard_msgs in
#print axioms gcm_key_seal_append_tag

/-- info: 'rind.x86_64.gcm_key_open_separate_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx2_update_spec,
 avx512_update_spec,
 counter_block_spec,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 gcm128_decrypt_opt_spec,
 gcm256_decrypt_opt_spec,
 vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_spec,
 vg_aes_gcm_prepare_vpclmul_avx512_spec] -/
#guard_msgs in
#print axioms gcm_key_open_separate_tag

/-- info: 'rind.x86_64.gcm_key_open' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx2_update_spec,
 avx512_update_spec,
 counter_block_spec,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 gcm128_decrypt_opt_spec,
 gcm256_decrypt_opt_spec,
 vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_spec,
 vg_aes_gcm_prepare_vpclmul_avx512_spec] -/
#guard_msgs in
#print axioms gcm_key_open

/-- info: 'rind.x86_64.ed25519_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms ed25519_generate

/-- info: 'rind.x86_64.ed25519_from_seed_and_public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms ed25519_from_seed_and_public_key

/-- info: 'rind.x86_64.ed25519_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 compress_avx_spec,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms ed25519_sign

/-- info: 'rind.x86_64.ed25519_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ed25519_key_pair_public_key

/-- info: 'rind.x86_64.ed25519_key_pair_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_neg_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms ed25519_key_pair_verify

/-- info: 'rind.x86_64.ed25519_public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_neg_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms ed25519_public_key_new

/-- info: 'rind.x86_64.ed25519_generate_ifma' depends on axioms: [propext, Classical.choice, Quot.sound, vg_ed25519_key_pair_spec] -/
#guard_msgs in
#print axioms ed25519_generate_ifma

/-- info: 'rind.x86_64.ed25519_from_seed_and_public_key_ifma' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_ed25519_key_pair_spec] -/
#guard_msgs in
#print axioms ed25519_from_seed_and_public_key_ifma

/-- info: 'rind.x86_64.ed25519_sign_ifma' depends on axioms: [propext, Classical.choice, Quot.sound, vg_ed25519_sign_spec] -/
#guard_msgs in
#print axioms ed25519_sign_ifma

/-- info: 'rind.x86_64.ed25519_key_pair_public_key_ifma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ed25519_key_pair_public_key_ifma

/-- info: 'rind.x86_64.ed25519_key_pair_verify_ifma' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_ed25519_verify_spec] -/
#guard_msgs in
#print axioms ed25519_key_pair_verify_ifma

/-- info: 'rind.x86_64.ed25519_public_key_new_ifma' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_eq_spec_generated,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 vg_ed25519_verify_spec] -/
#guard_msgs in
#print axioms ed25519_public_key_new_ifma

/-- info: 'rind.x86_64.ed25519_public_key_new_avx_ifma' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_ed25519_verify_spec,
 bignum_eq_spec_generated,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated] -/
#guard_msgs in
#print axioms ed25519_public_key_new_avx_ifma

/-- info: 'rind.x86_64.p256_ecdsa_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_point_add_affine_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_generate

/-- info: 'rind.x86_64.p256_ecdsa_from_scalar_and_public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_point_add_affine_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_from_scalar_and_public_key

/-- info: 'rind.x86_64.p256_ecdsa_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_point_add_affine_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_from_pkcs8

/-- info: 'rind.x86_64.p256_ecdsa_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_point_add_affine_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_from_sec1

/-- info: 'rind.x86_64.p256_ecdsa_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_point_add_affine_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_sign

/-- info: 'rind.x86_64.p256_ecdsa_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p256_ecdsa_key_pair_public_key

/-- info: 'rind.x86_64.p256_ecdsa_key_pair_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 vg_p256_verify_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_key_pair_verify

/-- info: 'rind.x86_64.p256_ecdsa_public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 vg_p256_verify_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_public_key_new

/-- info: 'rind.der.der_to_fixed_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.der_to_fixed_correct

/-- info: 'rind.der.decodeSec1_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.decodeSec1_der

/-- info: 'rind.der.decodeSec1Pkcs8_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.decodeSec1Pkcs8_der

/-- info: 'rind.der.pkcs1Components_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.pkcs1Components_der

/-- info: 'rind.der.privateComponents_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.privateComponents_der

/-- info: 'rind.der.pkcs8PrivateComponents_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.pkcs8PrivateComponents_der

/-- info: 'rind.der.readSpki_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.readSpki_der

/-- info: 'rind.x86_64.p256_ecdsa_public_key_new_asn1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 vg_p256_verify_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_public_key_new_asn1

/-- info: 'rind.x86_64.p384_ecdsa_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_generate

/-- info: 'rind.x86_64.p384_ecdsa_from_scalar_and_public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_from_scalar_and_public_key

/-- info: 'rind.x86_64.p384_ecdsa_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_from_pkcs8

/-- info: 'rind.x86_64.p384_ecdsa_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_from_sec1

/-- info: 'rind.x86_64.p384_ecdsa_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 sha512_block_data_order_avx2_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_sign

/-- info: 'rind.x86_64.p384_ecdsa_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p384_ecdsa_key_pair_public_key

/-- info: 'rind.x86_64.p384_ecdsa_key_pair_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 sha512_block_data_order_avx2_generated,
 vg_p384_verify_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_key_pair_verify

/-- info: 'rind.x86_64.p384_ecdsa_public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 sha512_block_data_order_avx2_generated,
 vg_p384_verify_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_public_key_new

/-- info: 'rind.x86_64.p384_ecdsa_public_key_new_asn1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 sha512_block_data_order_avx2_generated,
 vg_p384_verify_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_public_key_new_asn1

/-- info: 'rind.x86_64.bignum_mul_p521_bisim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignum_mul_p521_bisim

/-- info: 'rind.x86_64.bignum_mul_p521_verified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mul_p521_hol,
 bignum_mul_p521_models] -/
#guard_msgs in
#print axioms bignum_mul_p521_verified

/-- info: 'rind.x86_64.p521_ecdsa_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_generate

/-- info: 'rind.x86_64.p521_ecdsa_from_scalar_and_public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_from_scalar_and_public_key

/-- info: 'rind.x86_64.p521_ecdsa_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_from_pkcs8

/-- info: 'rind.x86_64.p521_ecdsa_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_from_sec1

/-- info: 'rind.x86_64.p521_ecdsa_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 compress_avx_spec,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_sign

/-- info: 'rind.x86_64.p521_ecdsa_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p521_ecdsa_key_pair_public_key

/-- info: 'rind.x86_64.p521_ecdsa_key_pair_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 compress_avx_spec,
 p521_jadd_alt_spec_generated,
 p521_jadd_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_key_pair_verify

/-- info: 'rind.x86_64.p521_ecdsa_public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 compress_avx_spec,
 p521_jadd_alt_spec_generated,
 p521_jadd_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_public_key_new

/-- info: 'rind.x86_64.p521_ecdsa_public_key_new_asn1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 compress_avx_spec,
 p521_jadd_alt_spec_generated,
 p521_jadd_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_public_key_new_asn1

/-- info: 'rind.x86_64.rsa_signature_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_spec] -/
#guard_msgs in
#print axioms rsa_signature_new_spec

/-- info: 'rind.x86_64.rsa_signature_from_spki_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_spec] -/
#guard_msgs in
#print axioms rsa_signature_from_spki_spec

/-- info: 'rind.x86_64.rsa_signature_new_load_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_spec] -/
#guard_msgs in
#print axioms rsa_signature_new_load_spec

/-- info: 'rind.x86_64.rsa_signature_from_spki_load_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_spec] -/
#guard_msgs in
#print axioms rsa_signature_from_spki_load_spec

/-- info: 'rind.x86_64.rsa_signature_from_components_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_spec] -/
#guard_msgs in
#print axioms rsa_signature_from_components_spec

/-- info: 'rind.x86_64.rsa_pkcs1_sha256_verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_ifma_public_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms rsa_pkcs1_sha256_verify_spec

/-- info: 'rind.x86_64.rsa_pss_sha256_verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 rsa_ifma_public_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms rsa_pss_sha256_verify_spec

/-- info: 'rind.x86_64.rsa2048_mont_products' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_emontredc_8n_unchecked_spec_generated,
 bignum_kmul_16_32_unchecked_spec_generated,
 bignum_kmul_32_64_unchecked_spec_generated,
 bignum_ksqr_16_32_unchecked_spec_generated,
 bignum_ksqr_32_64_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated] -/
#guard_msgs in
#print axioms rsa2048_mont_products

/-- info: 'rind.x86_64.mont_products' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_emontredc_8n_unchecked_spec_generated,
 bignum_kmul_16_32_unchecked_spec_generated,
 bignum_kmul_32_64_unchecked_spec_generated,
 bignum_ksqr_16_32_unchecked_spec_generated,
 bignum_ksqr_32_64_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 bn_mul_mont_nohw_generated,
 mul4x_spec_generated,
 mulx4x_spec_generated,
 sqr8x_spec_generated,
 sqrx8x_spec_generated] -/
#guard_msgs in
#print axioms mont_products

/-- info: 'rind.x86_64.private_op_rsa2048_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
 bignum_digitsize_spec_generated,
 bignum_emontredc_8n_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_kmul_16_32_unchecked_spec_generated,
 bignum_kmul_32_64_unchecked_spec_generated,
 bignum_ksqr_16_32_unchecked_spec_generated,
 bignum_ksqr_32_64_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montredc_unchecked_spec_generated,
 bignum_mul_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 ifma_crt_spec,
 rsa_ifma_public_spec] -/
#guard_msgs in
#print axioms private_op_rsa2048_spec

/-- info: 'rind.x86_64.rsa_private_key_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_bitsize_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_montifier_unchecked_spec_generated,
 bignum_montredc_unchecked_spec_generated,
 bignum_mul_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 rsa_vg_precompute_spec,
 word_recip_spec_generated] -/
#guard_msgs in
#print axioms rsa_private_key_new_spec

/-- info: 'rind.x86_64.rsa_pkcs1_sha256_sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
 bignum_digitsize_spec_generated,
 bignum_eq_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montredc_unchecked_spec_generated,
 bignum_mul_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 ifma_crt_spec,
 rsa_ifma_public_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms rsa_pkcs1_sha256_sign_spec

/-- info: 'rind.x86_64.rsa_pss_sha256_sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
 bignum_digitsize_spec_generated,
 bignum_eq_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montredc_unchecked_spec_generated,
 bignum_mul_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 ifma_crt_spec,
 rsa_ifma_public_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms rsa_pss_sha256_sign_spec

/-- info: 'rind.x86_64.rsa2048_pkcs1_sha256_sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
 bignum_digitsize_spec_generated,
 bignum_emontredc_8n_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_kmul_16_32_unchecked_spec_generated,
 bignum_kmul_32_64_unchecked_spec_generated,
 bignum_ksqr_16_32_unchecked_spec_generated,
 bignum_ksqr_32_64_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montredc_unchecked_spec_generated,
 bignum_mul_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 ifma_crt_spec,
 rsa_ifma_public_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms rsa2048_pkcs1_sha256_sign_spec

/-- info: 'rind.x86_64.rsa2048_pss_sha256_sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
 bignum_digitsize_spec_generated,
 bignum_emontredc_8n_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_kmul_16_32_unchecked_spec_generated,
 bignum_kmul_32_64_unchecked_spec_generated,
 bignum_ksqr_16_32_unchecked_spec_generated,
 bignum_ksqr_32_64_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montredc_unchecked_spec_generated,
 bignum_mul_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 ifma_crt_spec,
 rsa_ifma_public_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms rsa2048_pss_sha256_sign_spec

/-- info: 'rind.x86_64.rsa_key_pair_from_components_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_bitsize_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_montifier_unchecked_spec_generated,
 bignum_montredc_unchecked_spec_generated,
 bignum_mul_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 rsa_vg_precompute_spec,
 word_recip_spec_generated] -/
#guard_msgs in
#print axioms rsa_key_pair_from_components_spec

/-- info: 'rind.x86_64.rsa_key_pair_from_pkcs1_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_bitsize_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_emontredc_8n_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_kmul_16_32_unchecked_spec_generated,
 bignum_kmul_32_64_unchecked_spec_generated,
 bignum_ksqr_16_32_unchecked_spec_generated,
 bignum_ksqr_32_64_unchecked_spec_generated,
 bignum_montifier_unchecked_spec_generated,
 bignum_montredc_unchecked_spec_generated,
 bignum_mul_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 bn_mul_mont_nohw_generated,
 mul4x_spec_generated,
 mulx4x_spec_generated,
 rsa_vg_precompute_spec,
 sqr8x_spec_generated,
 sqrx8x_spec_generated,
 word_recip_spec_generated] -/
#guard_msgs in
#print axioms rsa_key_pair_from_pkcs1_spec

/-- info: 'rind.x86_64.rsa_key_pair_from_pkcs8_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_bitsize_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_emontredc_8n_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_kmul_16_32_unchecked_spec_generated,
 bignum_kmul_32_64_unchecked_spec_generated,
 bignum_ksqr_16_32_unchecked_spec_generated,
 bignum_ksqr_32_64_unchecked_spec_generated,
 bignum_montifier_unchecked_spec_generated,
 bignum_montredc_unchecked_spec_generated,
 bignum_mul_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 bn_mul_mont_nohw_generated,
 mul4x_spec_generated,
 mulx4x_spec_generated,
 rsa_vg_precompute_spec,
 sqr8x_spec_generated,
 sqrx8x_spec_generated,
 word_recip_spec_generated] -/
#guard_msgs in
#print axioms rsa_key_pair_from_pkcs8_spec

/-- info: 'rind.x86_64.rsa2048_key_pair_from_pkcs1_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_bitsize_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_emontredc_8n_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_kmul_16_32_unchecked_spec_generated,
 bignum_kmul_32_64_unchecked_spec_generated,
 bignum_ksqr_16_32_unchecked_spec_generated,
 bignum_ksqr_32_64_unchecked_spec_generated,
 bignum_montifier_unchecked_spec_generated,
 bignum_montredc_unchecked_spec_generated,
 bignum_mul_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 rsa_vg_precompute_spec,
 word_recip_spec_generated] -/
#guard_msgs in
#print axioms rsa2048_key_pair_from_pkcs1_spec

/-- info: 'rind.x86_64.rsa2048_key_pair_from_pkcs8_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_bitsize_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_emontredc_8n_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_kmul_16_32_unchecked_spec_generated,
 bignum_kmul_32_64_unchecked_spec_generated,
 bignum_ksqr_16_32_unchecked_spec_generated,
 bignum_ksqr_32_64_unchecked_spec_generated,
 bignum_montifier_unchecked_spec_generated,
 bignum_montredc_unchecked_spec_generated,
 bignum_mul_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 rsa_vg_precompute_spec,
 word_recip_spec_generated] -/
#guard_msgs in
#print axioms rsa2048_key_pair_from_pkcs8_spec

/-- info: 'rind.x86_64.sha3_family_digest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms sha3_family_digest

/-- info: 'rind.x86_64.sha3_family_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms sha3_family_context

/-- info: 'rind.x86_64.sha3Family_fips202' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha3Family_fips202

/-- info: 'rind.x86_64.sponge_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sponge_new_spec

/-- info: 'rind.x86_64.sponge_absorb_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms sponge_absorb_spec

/-- info: 'rind.x86_64.sponge_finish_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sponge_finish_spec

/-- info: 'rind.x86_64.squeezing_squeeze_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms squeezing_squeeze_spec

/-- info: 'rind.x86_64.shake128x4_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms shake128x4_new_spec

/-- info: 'rind.x86_64.shake128x4_squeeze_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms shake128x4_squeeze_spec

/-- info: 'rind.x86_64.shake256_batch_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms shake256_batch_spec

/-- info: 'rind.x86_64.keccak4x.shake256_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms keccak4x.shake256_spec

/-- info: 'rind.x86_64.keccak4x.shake256_vl_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms keccak4x.shake256_vl_spec

/-- info: 'rind.x86_64.keccak8.shake256_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms keccak8.shake256_spec

/-- info: 'rind.x86_64.kek_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kek_new_spec

/-- info: 'rind.x86_64.kek_wrap_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kek_wrap_spec

/-- info: 'rind.x86_64.kek_unwrap_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated] -/
#guard_msgs in
#print axioms kek_unwrap_spec

/-- info: 'rind.x86_64.kek_wrap_padded_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kek_wrap_padded_spec

/-- info: 'rind.x86_64.kek_unwrap_padded_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated] -/
#guard_msgs in
#print axioms kek_unwrap_padded_spec

/-- info: 'rind.x86_64.kek_wrap_key_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kek_wrap_key_spec

/-- info: 'rind.x86_64.kek_unwrap_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated] -/
#guard_msgs in
#print axioms kek_unwrap_key_spec

/-- info: 'rind.x86_64.expand_key_mode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms expand_key_mode_spec

/-- info: 'rind.x86_64.dec_key_new_mode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dec_key_new_mode_spec

/-- info: 'rind.x86_64.aes_ctr_apply_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes_hw_ctr32_encrypt_blocks_generated,
 vg_aes_ctr_vaes_spec] -/
#guard_msgs in
#print axioms aes_ctr_apply_spec

/-- info: 'rind.x86_64.aes_cbc_encrypt_spec' depends on axioms: [propext, Classical.choice, Quot.sound, hw_encrypt_generated] -/
#guard_msgs in
#print axioms aes_cbc_encrypt_spec

/-- info: 'rind.x86_64.aes_cbc_decrypt_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 hw_decrypt_generated,
 vaes_cbc_decrypt_ffi] -/
#guard_msgs in
#print axioms aes_cbc_decrypt_spec

/-- info: 'rind.x86_64.aes_ctr_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_ctr_new_spec

/-- info: 'rind.x86_64.aes_ctr_apply_keystream_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes_hw_ctr32_encrypt_blocks_generated,
 vg_aes_ctr_vaes_spec] -/
#guard_msgs in
#print axioms aes_ctr_apply_keystream_spec

/-- info: 'rind.x86_64.vg_aes_ctr_vaes_ct' depends on axioms: [propext, Classical.choice, Quot.sound, vg_aes_ctr_vaes_ct] -/
#guard_msgs in
#print axioms vg_aes_ctr_vaes_ct

/-- info: 'rind.x86_64.aes_cbc_encrypting_key_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_cbc_encrypting_key_new_spec

/-- info: 'rind.x86_64.aes_cbc_decrypting_key_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_cbc_decrypting_key_new_spec

/-- info: 'rind.x86_64.aes_cbc_encrypt_blocks_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 hw_encrypt_generated] -/
#guard_msgs in
#print axioms aes_cbc_encrypt_blocks_spec

/-- info: 'rind.x86_64.aes_cbc_decrypt_blocks_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 hw_decrypt_generated,
 vaes_cbc_decrypt_ffi] -/
#guard_msgs in
#print axioms aes_cbc_decrypt_blocks_spec

/-- info: 'rind.x86_64.aes_cbc_encrypt_vec_spec' depends on axioms: [propext, Classical.choice, Quot.sound, hw_encrypt_generated] -/
#guard_msgs in
#print axioms aes_cbc_encrypt_vec_spec

/-- info: 'rind.x86_64.aes_cbc_decrypting_key_decrypt_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 hw_decrypt_generated,
 vaes_cbc_decrypt_ffi] -/
#guard_msgs in
#print axioms aes_cbc_decrypting_key_decrypt_spec

/-- info: 'rind.x86_64.bignum_aff_point_select_p256_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignum_aff_point_select_p256_spec

/-- info: 'rind.x86_64.bignum_aff_point_select_p384_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignum_aff_point_select_p384_spec

/-- info: 'rind.x86_64.bignum_aff_point_select_p521_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignum_aff_point_select_p521_spec

/-- info: 'rind.x86_64.bignum_aff_point_select_p384_rows16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignum_aff_point_select_p384_rows16

/-- info: 'rind.x86_64.P256Base.tabulated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms P256Base.tabulated

/-- info: 'rind.x86_64.P256Base.first_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms P256Base.first_row

/-- info: 'rind.x86_64.P256Base.jac_base_multiply_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 p256_point_add_affine_generated] -/
#guard_msgs in
#print axioms P256Base.jac_base_multiply_spec

/-- info: 'rind.x86_64.P256Base.base_multiply_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_point_add_affine_generated] -/
#guard_msgs in
#print axioms P256Base.base_multiply_spec

/-- info: 'rind.x86_64.vg_ecdh_p256_ifma_ct' depends on axioms: [propext, Classical.choice, Quot.sound, vg_ecdh_p256_ifma_ct] -/
#guard_msgs in
#print axioms vg_ecdh_p256_ifma_ct

/-- info: 'rind.x86_64.MlKemCompress.d4_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCompress.d4_constant_time

/-- info: 'rind.x86_64.MlKemCompress.d5_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCompress.d5_constant_time

/-- info: 'rind.x86_64.MlKemCompress.d10_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCompress.d10_constant_time

/-- info: 'rind.x86_64.MlKemCompress.d11_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCompress.d11_constant_time

/-- info: 'rind.x86_64.MlKemCoding.decompress_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCoding.decompress_spec

/-- info: 'rind.x86_64.MlKemCoding.from_message_bits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCoding.from_message_bits_spec

/-- info: 'rind.x86_64.MlKemCoding.to_message_bits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCoding.to_message_bits_spec

/-- info: 'rind.x86_64.MlKemCoding.sample_cbd2_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCoding.sample_cbd2_spec

/-- info: 'rind.x86_64.MlKemCoding.sample_cbd3_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCoding.sample_cbd3_spec

/-- info: 'rind.x86_64.MlKemGeneric.compress_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemGeneric.compress_spec

/-- info: 'rind.x86_64.MlKemGeneric.mlkem_compress_d4_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemGeneric.mlkem_compress_d4_spec

/-- info: 'rind.x86_64.MlKemGeneric.mlkem_compress_d5_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemGeneric.mlkem_compress_d5_spec

/-- info: 'rind.x86_64.MlKemGeneric.mlkem_compress_d10_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemGeneric.mlkem_compress_d10_spec

/-- info: 'rind.x86_64.MlKemGeneric.mlkem_compress_d11_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemGeneric.mlkem_compress_d11_spec

/-- info: 'rind.x86_64.MlKemPortable.mlkem_reduce_fallback_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemPortable.mlkem_reduce_fallback_spec

/-- info: 'rind.x86_64.MlKemPortable.mlkem_tomont_fallback_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemPortable.mlkem_tomont_fallback_spec

/-- info: 'rind.x86_64.MlKemPortable.mlkem_ntt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemPortable.mlkem_ntt_spec

/-- info: 'rind.x86_64.MlKemPortable.mlkem_intt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemPortable.mlkem_intt_spec

/-- info: 'rind.x86_64.MlKemPortable.mlkem_mulcache_compute_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemPortable.mlkem_mulcache_compute_spec

/-- info: 'rind.x86_64.MlKemPortable.mlkem_basemul_k2_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemPortable.mlkem_basemul_k2_spec

/-- info: 'rind.x86_64.MlKemPortable.mlkem_basemul_k3_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemPortable.mlkem_basemul_k3_spec

/-- info: 'rind.x86_64.MlKemPortable.mlkem_basemul_k4_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemPortable.mlkem_basemul_k4_spec

/-- info: 'rind.x86_64.MlKemPortable.mlkem_tobytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemPortable.mlkem_tobytes_spec

/-- info: 'rind.x86_64.MlKemPortable.mlkem_rej_uniform_vartime_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemPortable.mlkem_rej_uniform_vartime_spec

/-- info: 'rind.x86_64.MlKemGeneric.mlkem_frombytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemGeneric.mlkem_frombytes_spec

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_rej_uniform_vartime_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_rej_uniform_vartime_unchecked_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_rej_uniform_vartime_spec

/-- info: 'rind.x86_64.vg_mlkem768_keygen_avx512_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_mlkem768_keygen_avx512_ct] -/
#guard_msgs in
#print axioms vg_mlkem768_keygen_avx512_ct

/-- info: 'rind.x86_64.vg_mlkem768_encaps_h_avx512_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_mlkem768_encaps_h_avx512_ct] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_h_avx512_ct

/-- info: 'rind.x86_64.vg_mlkem768_encaps_avx512_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_mlkem768_encaps_avx512_ct] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_avx512_ct

/-- info: 'rind.x86_64.vg_mlkem768_decaps_avx512_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_mlkem768_decaps_avx512_ct] -/
#guard_msgs in
#print axioms vg_mlkem768_decaps_avx512_ct

/-- info: 'rind.x86_64.vg_mlkem768_encaps_h_avx2_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_mlkem768_encaps_h_avx2_ct] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_h_avx2_ct

/-- info: 'rind.x86_64.vg_mlkem768_encaps_avx2_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_mlkem768_encaps_avx2_ct] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_avx2_ct

/-- info: 'rind.x86_64.vg_mlkem768_encaps_h_avx_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_mlkem768_encaps_h_avx_ct] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_h_avx_ct

/-- info: 'rind.x86_64.vg_mlkem768_encaps_avx_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_mlkem768_encaps_avx_ct] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_avx_ct

/-- info: 'rind.x86_64.vg_mlkem768_encaps_h_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_mlkem768_encaps_h_ct] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_h_ct

/-- info: 'rind.x86_64.vg_mlkem768_encaps_ct' depends on axioms: [propext, Classical.choice, Quot.sound, vg_mlkem768_encaps_ct] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_ct
/-- info: 'rind.x86_64.MlKemCbd.sample_poly_cbd_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemCbd.sample_poly_cbd_spec

/-- info: 'rind.x86_64.MlKemRoutines.q_data_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemRoutines.q_data_eq

/-- info: 'rind.x86_64.s2n.mlkem_ntt_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.mlkem_ntt_ct

/-- info: 'rind.x86_64.s2n.mlkem_intt_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.mlkem_intt_ct

/-- info: 'rind.x86_64.s2n.mlkem_basemul_k2_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.mlkem_basemul_k2_ct

/-- info: 'rind.x86_64.s2n.mlkem_basemul_k3_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.mlkem_basemul_k3_ct

/-- info: 'rind.x86_64.s2n.mlkem_basemul_k4_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.mlkem_basemul_k4_ct

/-- info: 'rind.x86_64.s2n.mlkem_mulcache_compute_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.mlkem_mulcache_compute_ct

/-- info: 'rind.x86_64.s2n.mlkem_tomont_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.mlkem_tomont_ct

/-- info: 'rind.x86_64.s2n.mlkem_frombytes_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.mlkem_frombytes_ct

/-- info: 'rind.x86_64.s2n.mlkem_tobytes_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.mlkem_tobytes_ct

/-- info: 'rind.x86_64.s2n.mlkem_unpack_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.mlkem_unpack_ct

/-- info: 'rind.x86_64.s2n.sha3_keccak4_f1600_alt_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.sha3_keccak4_f1600_alt_ct

/-- info: 'rind.x86_64.s2n.sha3_keccak_f1600_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.sha3_keccak_f1600_ct

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_ntt_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_ntt_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_ntt_spec

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_intt_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_intt_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_intt_spec

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_mulcache_compute_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_mulcache_compute_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_mulcache_compute_spec

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_basemul_k3_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k3_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_basemul_k3_spec

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_reduce_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_reduce_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_reduce_spec

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_unpack_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_unpack_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_unpack_spec

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_frombytes_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_frombytes_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_frombytes_spec

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_tobytes_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_tobytes_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_tobytes_spec

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_compress_d10_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_compress_d10_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_compress_d10_spec

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_compress_d4_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_compress_d4_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_compress_d4_spec

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_tomont_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_tomont_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_tomont_spec

/-- info: 'rind.x86_64.MlKemPke.kpke_decrypt_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_frombytes_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated] -/
#guard_msgs in
#print axioms MlKemPke.kpke_decrypt_fips

/-- info: 'rind.x86_64.MlKemEncrypt.kpke_encrypt_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemEncrypt.kpke_encrypt_fips

/-- info: 'rind.x86_64.MlKemSample.decoded_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_frombytes_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemSample.decoded_new_spec

/-- info: 'rind.x86_64.MlKemKeygen.kpke_keygen_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_tomont_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemKeygen.kpke_keygen_fips

/-- info: 'rind.x86_64.MlKemKem.encaps_rind_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemKem.encaps_rind_fips

/-- info: 'rind.x86_64.MlKemKem.decaps_rind_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_frombytes_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemKem.decaps_rind_fips

/-- info: 'rind.x86_64.MlKemKem.decaps_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_frombytes_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemKem.decaps_mitigated_fips

/-- info: 'rind.x86_64.MlKemKem.encaps_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_frombytes_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_encaps_spec] -/
#guard_msgs in
#print axioms MlKemKem.encaps_mitigated_fips

/-- info: 'rind.x86_64.MlKemKem.parse_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_frombytes_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_check_ek_spec] -/
#guard_msgs in
#print axioms MlKemKem.parse_mitigated_fips

/-- info: 'rind.x86_64.MlKemDecapKey.from_bytes_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_frombytes_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemDecapKey.from_bytes_mitigated_fips

/-- info: 'rind.x86_64.MlKemDecapKey.parse_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mlkem_frombytes_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemDecapKey.parse_mitigated_fips

/-- info: 'rind.x86_64.MlKemDecapKey.keygen_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_frombytes_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_tomont_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_keygen_spec] -/
#guard_msgs in
#print axioms MlKemDecapKey.keygen_mitigated_fips

/-- info: 'rind.x86_64.MlKemDecapKey.decaps_undecoded_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_frombytes_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_decaps_spec] -/
#guard_msgs in
#print axioms MlKemDecapKey.decaps_undecoded_fips

/-- info: 'rind.x86_64.MlKemDecapKey.decaps_parsed_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_frombytes_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_decaps_spec] -/
#guard_msgs in
#print axioms MlKemDecapKey.decaps_parsed_fips

/-- info: 'rind.x86_64.MlKemDecapKey.encode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemDecapKey.encode_spec

/-- info: 'rind.x86_64.MlKemApi.from_seed_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_frombytes_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_tomont_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_keygen_spec] -/
#guard_msgs in
#print axioms MlKemApi.from_seed_fips

/-- info: 'rind.x86_64.MlKemApi.generate_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_frombytes_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_tomont_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_keygen_spec] -/
#guard_msgs in
#print axioms MlKemApi.generate_fips

/-- info: 'rind.x86_64.MlKemApi.decapsulate_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_frombytes_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_decaps_spec] -/
#guard_msgs in
#print axioms MlKemApi.decapsulate_fips

/-- info: 'rind.x86_64.MlKemApi.new_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mlkem_frombytes_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemApi.new_fips

/-- info: 'rind.x86_64.MlKemApi.encapsulation_key_new_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_frombytes_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_check_ek_spec] -/
#guard_msgs in
#print axioms MlKemApi.encapsulation_key_new_fips

/-- info: 'rind.x86_64.MlKemApi.encapsulate_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_frombytes_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_encaps_spec] -/
#guard_msgs in
#print axioms MlKemApi.encapsulate_fips

/-- info: 'rind.x86_64.MlKemApi.message_encapsulate_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_frombytes_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_encaps_spec] -/
#guard_msgs in
#print axioms MlKemApi.message_encapsulate_fips

/-- info: 'rind.x86_64.MlKemSample8x.sample_ntt_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemSample8x.sample_ntt_fips

/-- info: 'rind.spec.ristretto255.decode_with_invsqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.spec.ristretto255.decode_with_invsqrt

/-- info: 'rind.spec.ristretto255.encode_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.spec.ristretto255.encode_even

/-- info: 'rind.spec.ristretto255.sqrt_ratio_m1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.spec.ristretto255.sqrt_ratio_m1

/-- info: 'rind.spec.ristretto255.map_extended' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.spec.ristretto255.map_extended

/-- info: 'rind.spec.ristretto255.equal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.spec.ristretto255.equal_iff

/-- info: 'rind.x86_64.Radix16.recode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Radix16.recode

/-- info: 'rind.x86_64.RistrettoMul.mul_s2n' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated] -/
#guard_msgs in
#print axioms RistrettoMul.mul_s2n

/-- info: 'rind.x86_64.RistrettoMul.mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated] -/
#guard_msgs in
#print axioms RistrettoMul.mul

/-- info: 'rind.x86_64.P256.Swu.hash_to_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms P256.Swu.hash_to_key

/-- info: 'rind.x86_64.P384.Swu.hash_to_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms P384.Swu.hash_to_key

/-- info: 'rind.x86_64.P521.Swu.hash_to_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 compress_avx_spec,
 p521_jadd_alt_spec_generated,
 p521_jadd_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms P521.Swu.hash_to_key

/-- info: 'rind.x86_64.P521.Swu.as_affine_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_inv_p521_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated] -/
#guard_msgs in
#print axioms P521.Swu.as_affine_spec

/-- info: 'rind.x86_64.p521_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jscalarmul_alt_spec_generated,
 p521_jscalarmul_spec_generated] -/
#guard_msgs in
#print axioms p521_agree

/-- info: 'rind.x86_64.p521_shared_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p521_shared_secret

/-- info: 'rind.x86_64.p521_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_generate

/-- info: 'rind.x86_64.p521_from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_from_scalar

/-- info: 'rind.x86_64.p521_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_from_pkcs8

/-- info: 'rind.x86_64.p521_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_from_sec1

/-- info: 'rind.x86_64.p521_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p521_public_key

/-- info: 'rind.x86_64.ristretto255_from_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated] -/
#guard_msgs in
#print axioms ristretto255_from_bytes

/-- info: 'rind.x86_64.ristretto255_to_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated] -/
#guard_msgs in
#print axioms ristretto255_to_bytes

/-- info: 'rind.x86_64.ristretto255_mul_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated] -/
#guard_msgs in
#print axioms ristretto255_mul_base

/-- info: 'rind.x86_64.ristretto255_from_uniform_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated] -/
#guard_msgs in
#print axioms ristretto255_from_uniform_bytes

/-- info: 'rind.x86_64.ristretto255_hash_to_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mod_n25519_spec_generated,
 compress_avx_spec,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms ristretto255_hash_to_scalar

/-- info: 'rind.x86_64.ristretto255_hash_to_group' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms ristretto255_hash_to_group

/-- info: 'rind.x86_64.P256.Swu.hash_to_curve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms P256.Swu.hash_to_curve

/-- info: 'rind.x86_64.P256.hash_to_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms P256.hash_to_scalar

/-- info: 'rind.x86_64.P384.Swu.hash_to_curve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms P384.Swu.hash_to_curve

/-- info: 'rind.x86_64.P384.hash_to_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 compress_avx_spec,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms P384.hash_to_scalar

/-- info: 'rind.x86_64.P521.Swu.hash_to_curve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 compress_avx_spec,
 p521_jadd_alt_spec_generated,
 p521_jadd_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms P521.Swu.hash_to_curve

/-- info: 'rind.x86_64.P521.hash_to_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 compress_avx_spec,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms P521.hash_to_scalar

/-- info: 'rind.x86_64.ristretto255_constants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ristretto255_constants

/-- info: 'rind.x86_64.sqrt_ratio_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sqrt_ratio_spec

/-- info: 'rind.x86_64.map_to_curve_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms map_to_curve_spec

/-- info: 'rind.x86_64.sum_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_spec

/-- info: 'rind.x86_64.affine_or_small_order_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affine_or_small_order_spec

/-- info: 'rind.x86_64.XWing.combiner_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms XWing.combiner_spec

/-- info: 'rind.x86_64.XWing.expand_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms XWing.expand_spec

/-- info: 'rind.x86_64.XWing.xwing_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_alt_spec_generated,
 curve25519_x25519base_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_x25519_base_spec] -/
#guard_msgs in
#print axioms XWing.xwing_generate

/-- info: 'rind.x86_64.XWing.xwing_from_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_alt_spec_generated,
 curve25519_x25519base_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_x25519_base_spec] -/
#guard_msgs in
#print axioms XWing.xwing_from_seed

/-- info: 'rind.x86_64.XWing.xwing_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XWing.xwing_public_key

/-- info: 'rind.x86_64.XWing.xwing_encapsulation_key_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XWing.xwing_encapsulation_key_bytes

/-- info: 'rind.x86_64.XWing.xwing_parse_encapsulation_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XWing.xwing_parse_encapsulation_key

/-- info: 'rind.x86_64.XWing.xwing_encapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_x25519_spec,
 curve25519_x25519_alt_spec_generated,
 curve25519_x25519_spec_generated,
 curve25519_x25519base_alt_spec_generated,
 curve25519_x25519base_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_x25519_base_spec,
 vg_x25519_exchange_spec] -/
#guard_msgs in
#print axioms XWing.xwing_encapsulate

/-- info: 'rind.x86_64.XWing.xwing_parse_ciphertext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XWing.xwing_parse_ciphertext

/-- info: 'rind.x86_64.XWing.xwing_decapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_x25519_spec,
 curve25519_x25519_alt_spec_generated,
 curve25519_x25519_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_x25519_exchange_spec] -/
#guard_msgs in
#print axioms XWing.xwing_decapsulate

/-- info: 'rind.x86_64.XWingApi.keygen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_alt_spec_generated,
 curve25519_x25519base_spec_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_frombytes_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_tomont_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_keygen_spec,
 vg_x25519_base_spec] -/
#guard_msgs in
#print axioms XWingApi.keygen

/-- info: 'rind.x86_64.XWingApi.encapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_x25519_spec,
 curve25519_x25519_alt_spec_generated,
 curve25519_x25519_spec_generated,
 curve25519_x25519base_alt_spec_generated,
 curve25519_x25519base_spec_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_frombytes_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_check_ek_spec,
 vg_mlkem768_encaps_spec,
 vg_x25519_base_spec,
 vg_x25519_exchange_spec] -/
#guard_msgs in
#print axioms XWingApi.encapsulate

/-- info: 'rind.x86_64.XWingApi.decapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_x25519_spec,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 curve25519_x25519_alt_spec_generated,
 curve25519_x25519_spec_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_frombytes_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_decaps_spec,
 vg_x25519_exchange_spec] -/
#guard_msgs in
#print axioms XWingApi.decapsulate

/-- info: 'rind.x86_64.XWingApi.from_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_alt_spec_generated,
 curve25519_x25519base_spec_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_frombytes_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_tomont_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_keygen_spec,
 vg_x25519_base_spec] -/
#guard_msgs in
#print axioms XWingApi.from_seed

/-- info: 'rind.x86_64.XWingApi.parse_encapsulation_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_frombytes_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_check_ek_spec] -/
#guard_msgs in
#print axioms XWingApi.parse_encapsulation_key

/-- info: 'rind.x86_64.XWingApi.from_seed_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_alt_spec_generated,
 curve25519_x25519base_spec_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_frombytes_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_tomont_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_keygen_spec,
 vg_x25519_base_spec] -/
#guard_msgs in
#print axioms XWingApi.from_seed_panic_free

/-- info: 'rind.x86_64.XWingApi.encapsulation_key_new_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_frombytes_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_check_ek_spec] -/
#guard_msgs in
#print axioms XWingApi.encapsulation_key_new_panic_free

/-- info: 'rind.x86_64.XWingApi.decapsulate_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_x25519_spec,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 curve25519_x25519_alt_spec_generated,
 curve25519_x25519_spec_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_frombytes_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_decaps_spec,
 vg_x25519_exchange_spec] -/
#guard_msgs in
#print axioms XWingApi.decapsulate_panic_free

/-- info: 'rind.x86_64.MlDsaCt.ntt_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaCt.ntt_ct

/-- info: 'rind.x86_64.MlDsaCt.intt_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaCt.intt_ct

/-- info: 'rind.x86_64.MlDsaCt.reduce_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaCt.reduce_ct

/-- info: 'rind.x86_64.MlDsaCt.pointwise_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaCt.pointwise_ct

/-- info: 'rind.x86_64.MlDsaCt.pointwise_acc_l4_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaCt.pointwise_acc_l4_ct

/-- info: 'rind.x86_64.MlDsaCt.pointwise_acc_l5_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaCt.pointwise_acc_l5_ct

/-- info: 'rind.x86_64.MlDsaCt.pointwise_acc_l7_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaCt.pointwise_acc_l7_ct

/-- info: 'rind.x86_64.MlDsaRoutines.decompose32_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_decompose_32_generated] -/
#guard_msgs in
#print axioms MlDsaRoutines.decompose32_spec

/-- info: 'rind.x86_64.MlDsaRoutines.decompose88_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_decompose_88_generated] -/
#guard_msgs in
#print axioms MlDsaRoutines.decompose88_spec

/-- info: 'rind.x86_64.MlDsaRoutines.useHint32_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_poly_use_hint_32_generated] -/
#guard_msgs in
#print axioms MlDsaRoutines.useHint32_spec

/-- info: 'rind.x86_64.MlDsaRoutines.useHint88_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_poly_use_hint_88_generated] -/
#guard_msgs in
#print axioms MlDsaRoutines.useHint88_spec

/-- info: 'rind.x86_64.MlDsaRoutines.pointwiseAcc_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated] -/
#guard_msgs in
#print axioms MlDsaRoutines.pointwiseAcc_spec

/-- info: 'rind.x86_64.MlDsaRoutines.rej_uniform_table_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaRoutines.rej_uniform_table_spec

/-- info: 'rind.x86_64.MlDsaKeygen.keygen_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeygen.keygen_44

/-- info: 'rind.x86_64.MlDsaKeygen.keygen_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeygen.keygen_65

/-- info: 'rind.x86_64.MlDsaKeygen.keygen_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeygen.keygen_87

/-- info: 'rind.x86_64.MlDsaKeyPair.from_seed_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_44

/-- info: 'rind.x86_64.MlDsaKeyPair.from_seed_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_65

/-- info: 'rind.x86_64.MlDsaKeyPair.from_seed_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_87

/-- info: 'rind.x86_64.MlDsaKeyPair.generate_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_44

/-- info: 'rind.x86_64.MlDsaKeyPair.generate_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_65

/-- info: 'rind.x86_64.MlDsaKeyPair.generate_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_87

/-- info: 'rind.x86_64.MlDsaKeyPair.from_seed_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_44_returns

/-- info: 'rind.x86_64.MlDsaKeyPair.from_seed_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_65_returns

/-- info: 'rind.x86_64.MlDsaKeyPair.from_seed_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_87_returns

/-- info: 'rind.x86_64.MlDsaKeyPair.generate_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_44_returns

/-- info: 'rind.x86_64.MlDsaKeyPair.generate_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_65_returns

/-- info: 'rind.x86_64.MlDsaKeyPair.generate_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_87_returns

/-- info: 'rind.x86_64.MlDsaLoad.from_secret_key_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_44

/-- info: 'rind.x86_64.MlDsaLoad.from_secret_key_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_65

/-- info: 'rind.x86_64.MlDsaLoad.from_secret_key_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_87

/-- info: 'rind.x86_64.MlDsaLoad.from_secret_key_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_44_returns

/-- info: 'rind.x86_64.MlDsaLoad.from_secret_key_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_65_returns

/-- info: 'rind.x86_64.MlDsaLoad.from_secret_key_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_87_returns

/-- info: 'rind.x86_64.MlDsaLoad.keyGen_loads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaLoad.keyGen_loads

/-- info: 'rind.der.decodeMlDsa_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.decodeMlDsa_der

/-- info: 'rind.der.ml_dsa_decode_pkcs8_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.ml_dsa_decode_pkcs8_spec

/-- info: 'rind.x86_64.MlDsaStream.wrong_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaStream.wrong_length

/-- info: 'rind.x86_64.MlDsaStream.sign_mu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaStream.sign_mu

/-- info: 'rind.x86_64.MlDsaStream.verify_mu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaStream.verify_mu

/-- info: 'rind.x86_64.MlDsaStream.sign_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaStream.sign_eq

/-- info: 'rind.x86_64.MlDsaStream.verify_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaStream.verify_eq

/-- info: 'rind.x86_64.MlDsaPkcs8.from_pkcs8_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaPkcs8.from_pkcs8_44

/-- info: 'rind.x86_64.MlDsaPkcs8.from_pkcs8_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaPkcs8.from_pkcs8_65

/-- info: 'rind.x86_64.MlDsaPkcs8.from_pkcs8_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaPkcs8.from_pkcs8_87

/-- info: 'rind.der.ml_dsa_decode_spki_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.ml_dsa_decode_spki_spec

/-- info: 'rind.der.decodeSpki_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.decodeSpki_der

/-- info: 'rind.x86_64.MlDsaSpki.from_spki_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSpki.from_spki_44

/-- info: 'rind.x86_64.MlDsaSpki.from_spki_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSpki.from_spki_65

/-- info: 'rind.x86_64.MlDsaSpki.from_spki_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSpki.from_spki_87

/-- info: 'rind.x86_64.MlDsaSpki.loads_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaSpki.loads_der

/-- info: 'rind.x86_64.MlDsaSpki.holds_verifies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaSpki.holds_verifies

/-- info: 'rind.x86_64.MlDsaSignFips.sign_mu_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_44

/-- info: 'rind.x86_64.MlDsaSignFips.sign_mu_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_65

/-- info: 'rind.x86_64.MlDsaSignFips.sign_mu_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_87

/-- info: 'rind.x86_64.MlDsaSignFips.sign_mu_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_44_returns

/-- info: 'rind.x86_64.MlDsaSignFips.sign_mu_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_65_returns

/-- info: 'rind.x86_64.MlDsaSignFips.sign_mu_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_87_returns

/-- info: 'rind.x86_64.MlDsaSignApi.sign_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_44

/-- info: 'rind.x86_64.MlDsaSignApi.sign_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_65

/-- info: 'rind.x86_64.MlDsaSignApi.sign_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_87

/-- info: 'rind.x86_64.MlDsaSignApi.sign_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_44_returns

/-- info: 'rind.x86_64.MlDsaSignApi.sign_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_65_returns

/-- info: 'rind.x86_64.MlDsaSignApi.sign_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_87_returns

/-- info: 'rind.x86_64.MlDsaVerifyFips.verify_mu_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_mu_44

/-- info: 'rind.x86_64.MlDsaVerifyFips.verify_mu_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_mu_65

/-- info: 'rind.x86_64.MlDsaVerifyFips.verify_mu_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_mu_87

/-- info: 'rind.x86_64.MlDsaVerifyFips.verify_internal_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_44

/-- info: 'rind.x86_64.MlDsaVerifyFips.verify_internal_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_44_returns

/-- info: 'rind.x86_64.MlDsaVerifyFips.verify_internal_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_65

/-- info: 'rind.x86_64.MlDsaVerifyFips.verify_internal_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_65_returns

/-- info: 'rind.x86_64.MlDsaVerifyFips.verify_internal_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_87

/-- info: 'rind.x86_64.MlDsaVerifyFips.verify_internal_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_87_returns

/-- info: 'rind.x86_64.MlDsaApi.verify_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaApi.verify_44

/-- info: 'rind.x86_64.MlDsaApi.verify_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaApi.verify_44_returns

/-- info: 'rind.x86_64.MlDsaApi.verify_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaApi.verify_65

/-- info: 'rind.x86_64.MlDsaApi.verify_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaApi.verify_65_returns

/-- info: 'rind.x86_64.MlDsaApi.verify_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaApi.verify_87

/-- info: 'rind.x86_64.MlDsaApi.verify_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaApi.verify_87_returns

/-- info: 'rind.x86_64.MlDsaApi.new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaApi.new_spec

/-- info: 'rind.x86_64.SlhDsaApi.api_verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sha512_block_data_order_avx2_generated,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.majority_V._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.permutehi_V._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.permutelo_V._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.shuffle_spec._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpackhi32_V._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpackhi64_V._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpacklo32_V._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpacklo64_V._native.bv_decide.ax_1_6] -/
#guard_msgs in
#print axioms SlhDsaApi.api_verify_spec

/-- info: 'rind.x86_64.SlhDsaSign.api_sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sha512_block_data_order_avx2_generated,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.majority_V._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.permutehi_V._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.permutelo_V._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.shuffle_spec._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpackhi32_V._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpackhi64_V._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpacklo32_V._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpacklo64_V._native.bv_decide.ax_1_6] -/
#guard_msgs in
#print axioms SlhDsaSign.api_sign_spec

/-- info: 'rind.x86_64.SlhDsaSign.api_generate_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sha512_block_data_order_avx2_generated,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.majority_V._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.permutehi_V._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.permutelo_V._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.shuffle_spec._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpackhi32_V._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpackhi64_V._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpacklo32_V._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpacklo64_V._native.bv_decide.ax_1_6] -/
#guard_msgs in
#print axioms SlhDsaSign.api_generate_spec

/-- info: 'rind.x86_64.SlhDsaSign.from_secret_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sha512_block_data_order_avx2_generated,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.majority_V._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.permutehi_V._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.permutelo_V._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.shuffle_spec._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpackhi32_V._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpackhi64_V._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpacklo32_V._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpacklo64_V._native.bv_decide.ax_1_6] -/
#guard_msgs in
#print axioms SlhDsaSign.from_secret_key_spec

/-! Panic freedom: each hostile-input entry point's `PanicFree` corollary,
which rests on its total-correctness theorem's axioms and nothing more. -/

/-- info: 'rind.x86_64.p256_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_point_add_affine_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_from_pkcs8_panic_free

/-- info: 'rind.x86_64.p256_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_point_add_affine_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_from_sec1_panic_free

/-- info: 'rind.x86_64.p384_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_from_pkcs8_panic_free

/-- info: 'rind.x86_64.p384_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_from_sec1_panic_free

/-- info: 'rind.x86_64.p521_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_from_pkcs8_panic_free

/-- info: 'rind.x86_64.p521_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_from_sec1_panic_free

/-- info: 'rind.x86_64.p256_ecdsa_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_point_add_affine_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_from_pkcs8_panic_free

/-- info: 'rind.x86_64.p256_ecdsa_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_point_add_affine_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_from_sec1_panic_free

/-- info: 'rind.x86_64.p384_ecdsa_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_from_pkcs8_panic_free

/-- info: 'rind.x86_64.p384_ecdsa_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_from_sec1_panic_free

/-- info: 'rind.x86_64.p521_ecdsa_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_from_pkcs8_panic_free

/-- info: 'rind.x86_64.p521_ecdsa_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_from_sec1_panic_free

/-- info: 'rind.x86_64.p256_ecdsa_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 vg_p256_verify_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_verify_panic_free

/-- info: 'rind.x86_64.p256_ecdsa_verify_asn1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 vg_p256_verify_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_verify_asn1_panic_free

/-- info: 'rind.x86_64.p384_ecdsa_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 sha512_block_data_order_avx2_generated,
 vg_p384_verify_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_verify_panic_free

/-- info: 'rind.x86_64.p384_ecdsa_verify_asn1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 sha512_block_data_order_avx2_generated,
 vg_p384_verify_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_verify_asn1_panic_free

/-- info: 'rind.x86_64.p521_ecdsa_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 compress_avx_spec,
 p521_jadd_alt_spec_generated,
 p521_jadd_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_verify_panic_free

/-- info: 'rind.x86_64.p521_ecdsa_verify_asn1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 compress_avx_spec,
 p521_jadd_alt_spec_generated,
 p521_jadd_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_verify_asn1_panic_free

/-- info: 'rind.x86_64.ed25519_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_neg_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms ed25519_verify_panic_free

/-- info: 'rind.x86_64.ed25519_verify_ifma_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_eq_spec_generated,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 vg_ed25519_verify_spec] -/
#guard_msgs in
#print axioms ed25519_verify_ifma_panic_free

/-- info: 'rind.x86_64.ed25519_verify_avx_ifma_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_ed25519_verify_spec,
 bignum_eq_spec_generated,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated] -/
#guard_msgs in
#print axioms ed25519_verify_avx_ifma_panic_free

/-- info: 'rind.x86_64.x25519_agree_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_x25519_spec,
 bignum_eq_spec_generated,
 curve25519_x25519_alt_spec_generated,
 curve25519_x25519_spec_generated,
 vg_x25519_exchange_spec] -/
#guard_msgs in
#print axioms x25519_agree_panic_free

/-- info: 'rind.x86_64.p256_agree_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmul_alt_spec_generated,
 p256_scalarmul_spec_generated,
 vg_p256_ecdh_spec] -/
#guard_msgs in
#print axioms p256_agree_panic_free

/-- info: 'rind.x86_64.p384_agree_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjscalarmul_alt_spec_generated,
 p384_montjscalarmul_spec_generated] -/
#guard_msgs in
#print axioms p384_agree_panic_free

/-- info: 'rind.x86_64.p521_agree_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jscalarmul_alt_spec_generated,
 p521_jscalarmul_spec_generated] -/
#guard_msgs in
#print axioms p521_agree_panic_free

/-- info: 'rind.x86_64.rsa_signature_new_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_spec] -/
#guard_msgs in
#print axioms rsa_signature_new_panic_free

/-- info: 'rind.x86_64.rsa_signature_from_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_spec] -/
#guard_msgs in
#print axioms rsa_signature_from_spki_panic_free

/-- info: 'rind.x86_64.rsa_key_pair_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_bitsize_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_emontredc_8n_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_kmul_16_32_unchecked_spec_generated,
 bignum_kmul_32_64_unchecked_spec_generated,
 bignum_ksqr_16_32_unchecked_spec_generated,
 bignum_ksqr_32_64_unchecked_spec_generated,
 bignum_montifier_unchecked_spec_generated,
 bignum_montredc_unchecked_spec_generated,
 bignum_mul_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 bn_mul_mont_nohw_generated,
 mul4x_spec_generated,
 mulx4x_spec_generated,
 rsa_vg_precompute_spec,
 sqr8x_spec_generated,
 sqrx8x_spec_generated,
 word_recip_spec_generated] -/
#guard_msgs in
#print axioms rsa_key_pair_from_pkcs8_panic_free

/-- info: 'rind.x86_64.rsa_key_pair_from_pkcs1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_bitsize_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_emontredc_8n_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_kmul_16_32_unchecked_spec_generated,
 bignum_kmul_32_64_unchecked_spec_generated,
 bignum_ksqr_16_32_unchecked_spec_generated,
 bignum_ksqr_32_64_unchecked_spec_generated,
 bignum_montifier_unchecked_spec_generated,
 bignum_montredc_unchecked_spec_generated,
 bignum_mul_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 bn_mul_mont_nohw_generated,
 mul4x_spec_generated,
 mulx4x_spec_generated,
 rsa_vg_precompute_spec,
 sqr8x_spec_generated,
 sqrx8x_spec_generated,
 word_recip_spec_generated] -/
#guard_msgs in
#print axioms rsa_key_pair_from_pkcs1_panic_free

/-- info: 'rind.x86_64.rsa_sha256_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_emontredc_8n_unchecked_spec_generated,
 bignum_kmul_16_32_unchecked_spec_generated,
 bignum_kmul_32_64_unchecked_spec_generated,
 bignum_ksqr_16_32_unchecked_spec_generated,
 bignum_ksqr_32_64_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 bn_mul_mont_nohw_generated,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mul4x_spec_generated,
 mulx4x_spec_generated,
 rsa_ifma_public_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sqr8x_spec_generated,
 sqrx8x_spec_generated] -/
#guard_msgs in
#print axioms rsa_sha256_verify_panic_free

/-- info: 'rind.x86_64.rsa_spki_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_emontredc_8n_unchecked_spec_generated,
 bignum_kmul_16_32_unchecked_spec_generated,
 bignum_kmul_32_64_unchecked_spec_generated,
 bignum_ksqr_16_32_unchecked_spec_generated,
 bignum_ksqr_32_64_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 bn_mul_mont_nohw_generated,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mul4x_spec_generated,
 mulx4x_spec_generated,
 rsa_ifma_public_spec,
 rsa_vg_precompute_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sqr8x_spec_generated,
 sqrx8x_spec_generated] -/
#guard_msgs in
#print axioms rsa_spki_verify_panic_free

/-- info: 'rind.x86_64.rsa_pkcs1_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_emontredc_8n_unchecked_spec_generated,
 bignum_kmul_16_32_unchecked_spec_generated,
 bignum_kmul_32_64_unchecked_spec_generated,
 bignum_ksqr_16_32_unchecked_spec_generated,
 bignum_ksqr_32_64_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 bn_mul_mont_nohw_generated,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mul4x_spec_generated,
 mulx4x_spec_generated,
 rsa_ifma_public_spec,
 rsa_vg_precompute_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sqr8x_spec_generated,
 sqrx8x_spec_generated] -/
#guard_msgs in
#print axioms rsa_pkcs1_verify_panic_free

/-- info: 'rind.x86_64.aes_gcm_open_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx2_update_spec,
 avx512_update_spec,
 counter_block_spec,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 gcm128_decrypt_opt_spec,
 gcm256_decrypt_opt_spec,
 vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_spec,
 vg_aes_gcm_prepare_vpclmul_avx512_spec] -/
#guard_msgs in
#print axioms aes_gcm_open_panic_free

/-- info: 'rind.x86_64.aes_gcm_open_separate_tag_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx2_update_spec,
 avx512_update_spec,
 counter_block_spec,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 gcm128_decrypt_opt_spec,
 gcm256_decrypt_opt_spec,
 vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_spec,
 vg_aes_gcm_prepare_vpclmul_avx512_spec] -/
#guard_msgs in
#print axioms aes_gcm_open_separate_tag_panic_free

/-- info: 'rind.x86_64.gcm_key_open_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx2_update_spec,
 avx512_update_spec,
 counter_block_spec,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 gcm128_decrypt_opt_spec,
 gcm256_decrypt_opt_spec,
 vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_spec,
 vg_aes_gcm_prepare_vpclmul_avx512_spec] -/
#guard_msgs in
#print axioms gcm_key_open_panic_free

/-- info: 'rind.x86_64.gcm_key_open_separate_tag_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx2_update_spec,
 avx512_update_spec,
 counter_block_spec,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 gcm128_decrypt_opt_spec,
 gcm256_decrypt_opt_spec,
 vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_spec,
 vg_aes_gcm_prepare_vpclmul_avx512_spec] -/
#guard_msgs in
#print axioms gcm_key_open_separate_tag_panic_free

/-- info: 'rind.x86_64.chacha20_poly1305_open_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_open_panic_free

/-- info: 'rind.x86_64.chacha20_poly1305_open_separate_tag_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_open_separate_tag_panic_free

/-- info: 'rind.x86_64.randomized_nonce_key_open_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms randomized_nonce_key_open_panic_free

/-- info: 'rind.x86_64.kek_unwrap_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated] -/
#guard_msgs in
#print axioms kek_unwrap_panic_free

/-- info: 'rind.x86_64.mlkem_ciphertext_new_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mlkem_ciphertext_new_panic_free

/-- info: 'rind.x86_64.mlkem_encapsulation_key_new_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_frombytes_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_check_ek_spec] -/
#guard_msgs in
#print axioms mlkem_encapsulation_key_new_panic_free

/-- info: 'rind.x86_64.mlkem_decapsulation_key_new_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mlkem_frombytes_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mlkem_decapsulation_key_new_panic_free

/-- info: 'rind.x86_64.mlkem_decapsulate_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_frombytes_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_decaps_spec] -/
#guard_msgs in
#print axioms mlkem_decapsulate_panic_free

/-- info: 'rind.x86_64.xwing_ciphertext_new_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms xwing_ciphertext_new_panic_free

/-- info: 'rind.x86_64.xwing_encapsulation_key_new_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms xwing_encapsulation_key_new_panic_free

/-- info: 'rind.x86_64.xwing_decapsulate_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_x25519_spec,
 curve25519_x25519_alt_spec_generated,
 curve25519_x25519_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_x25519_exchange_spec] -/
#guard_msgs in
#print axioms xwing_decapsulate_panic_free

/-- info: 'rind.x86_64.mldsa_public_key_new_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mldsa_public_key_new_panic_free

/-- info: 'rind.x86_64.mldsa_public_key_from_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mldsa_public_key_from_spki_panic_free

/-- info: 'rind.x86_64.mldsa44_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mldsa44_verify_panic_free

/-- info: 'rind.x86_64.mldsa65_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mldsa65_verify_panic_free

/-- info: 'rind.x86_64.mldsa87_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mldsa87_verify_panic_free

/-- info: 'rind.x86_64.mldsa44_from_secret_key_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mldsa44_from_secret_key_panic_free

/-- info: 'rind.x86_64.mldsa65_from_secret_key_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mldsa65_from_secret_key_panic_free

/-- info: 'rind.x86_64.mldsa87_from_secret_key_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mldsa87_from_secret_key_panic_free

/-- info: 'rind.x86_64.slhdsa_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sha512_block_data_order_avx2_generated,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.majority_V._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.permutehi_V._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.permutelo_V._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.shuffle_spec._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpackhi32_V._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpackhi64_V._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpacklo32_V._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpacklo64_V._native.bv_decide.ax_1_6] -/
#guard_msgs in
#print axioms slhdsa_verify_panic_free

/-- info: 'rind.der.ecdsa_sig_from_bytes_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.ecdsa_sig_from_bytes_panic_free

/-- info: 'rind.der.der_to_fixed_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.der_to_fixed_panic_free

/-- info: 'rind.der.decode_rsa_public_key_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.decode_rsa_public_key_panic_free

/-- info: 'rind.der.pkcs8_decode_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.pkcs8_decode_panic_free

/-- info: 'rind.der.sec1_decode_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.sec1_decode_panic_free

/-- info: 'rind.der.sec1_decode_pkcs8_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.sec1_decode_pkcs8_panic_free

/-- info: 'rind.der.spki_decode_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.spki_decode_panic_free

/-- info: 'rind.der.pkcs1_components_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.pkcs1_components_panic_free

/-- info: 'rind.der.spki_components_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.spki_components_panic_free

/-- info: 'rind.der.private_components_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.private_components_panic_free

/-- info: 'rind.der.pkcs8_private_components_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.pkcs8_private_components_panic_free

/-- info: 'rind.x86_64.md5_digest_api_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms md5_digest_api_spec

/-- info: 'rind.x86_64.md5_context_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms md5_context_spec
