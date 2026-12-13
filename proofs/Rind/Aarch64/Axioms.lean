module
public import Rind.Aarch64.Md5
public import Rind.Aarch64.PanicFree
public import Rind.Aarch64.RistrettoMul
public import Rind.Aarch64.Generated.S2nBignum
public import Rind.Aarch64.NistKeys
public import Rind.Aarch64.NistSuites
public import Rind.Aarch64.NistScalars
public import Rind.Aarch64.RistrettoHash
public import Rind.Aarch64.Xmd
public import Rind.Aarch64.X25519
public import Rind.Aarch64.HashToCurve
public import Rind.Aarch64.Ristretto255
public import Rind.Ristretto255
public import Rind.Aarch64.P384
public import Rind.Aarch64.P384Keygen
public import Rind.Aarch64.P521
public import Rind.Aarch64.P521Keygen
public import Rind.Aarch64.P521KeyLoad
public import Rind.Aarch64.Sha512
public import Rind.Aarch64.Pbkdf2
public import Rind.Aarch64.Pbkdf2Vg
public import Rind.Aarch64.P256
public import Rind.Aarch64.ChaCha20
public import Rind.Aarch64.Ed25519
public import Rind.Aarch64.Ed25519Verify
public import Rind.Aarch64.Vrf
public import Rind.Aarch64.VrfEdwards
public import Rind.Aarch64.VrfP256
public import Rind.Aarch64.OprfRistretto
public import Rind.Aarch64.OprfP384
public import Rind.Aarch64.OprfP256
public import Rind.Aarch64.FrostP256
public import Rind.Aarch64.FrostEd25519
public import Rind.Aarch64.FrostRistretto
public import Rind.Aarch64.Sha3
public import Rind.Aarch64.P256Signature
public import Rind.Aarch64.P384Signature
public import Rind.Aarch64.P521Signature
public import Rind.Aarch64.KeyLoad
public import Rind.Aarch64.EcdsaPublicKey
public import Rind.Aarch64.AesModesLow
public import Rind.Aarch64.AesKw
public import Rind.Aarch64.AesModesApi
public import Rind.Aarch64.MlKemCoding
public import Rind.Aarch64.MlKemCompressCt
public import Rind.Aarch64.MlDsaCt
public import Rind.Aarch64.MlDsaRoutines
public import Rind.Aarch64.MlDsaVerifyFips
public import Rind.Aarch64.MlDsaApi
public import Rind.Aarch64.MlDsaKeygen
public import Rind.Aarch64.MlDsaKeyPair
public import Rind.Aarch64.MlDsaSignApi
public import Rind.Aarch64.MlDsaLoad
public import Rind.Aarch64.MlDsaPkcs8
public import Rind.Aarch64.MlDsaSpki
public import Rind.Aarch64.MlKemGeneric
public import Rind.Aarch64.MlKemPke
public import Rind.Aarch64.MlKemEncrypt
public import Rind.Aarch64.MlKemSample
public import Rind.Aarch64.MlKemKem
public import Rind.Aarch64.MlKemDecapKey
public import Rind.Aarch64.MlKemApi
public import Rind.Aarch64.GhashPmull
public import Rind.Aarch64.AesGcm
public import Rind.Aarch64.AesGcmLong
public import Rind.Aarch64.GcmKey
public import Rind.Aarch64.HkdfAead
public import Rind.Aarch64.Hpke
public import Rind.Aarch64.ChaCha20Poly1305
public import Rind.Aarch64.VgChaCha20Poly1305
public import Rind.Aarch64.ChaCha20Neon
public import Rind.Aarch64.RsaMont
public import Rind.Aarch64.VgChaCha20Poly1305Ct
public import Rind.Aarch64.VgAesGcmCt
public import Rind.Aarch64.VgAesGcm
public import Rind.Aarch64.XWingDispatch
public import Rind.Aarch64.Sha256x4
public import Rind.Aarch64.SlhDsaSign
@[expose] public section
open rind.aarch64

/-!
The axioms each theorem rests on, beyond Lean's own: s2n-bignum's contracts
in `Rind.Aarch64.S2nBignum` for X25519, P-256, P-384, Ed25519, the
Keccak-f of SHA-3 and ML-KEM's SHAKE, and AES-GCM with AES-128 and AES-256
keys past the short path; in `Rind.Aarch64.MlDsaRoutines` for ML-DSA's
NTTs, decomposition, hint use, multiply-accumulate, norm check, `z`
unpacking, and uniform sampling; for the SHA-512 family, for HMAC,
HKDF, and PBKDF2, which cover SHA-384 and SHA-512, and for Ed25519's hashes,
aws-lc's scalar routine's in `Rind.Aarch64.AwsLc` and, on the SHA-512
instructions, pyca/verified-garbage's Lean proof of its block function,
which `Rind.Aarch64.VgSha512` restates; the generated axiom in `Rind.Aarch64.Generated.Sha256Hw`
for SHA-256 with the crypto extension, which `admin/prove lean` derives from
`sha256_block_data_order_hw_correct`, for the theorems over every HMAC
algorithm; rind's HOL Light proofs of its
constant-time compares in `Rind.Aarch64.CtEqualBindings` for HMAC's and PBKDF2's
`verify`, key wrap's `unwrap` and `unwrap_padded`, AES-GCM's open, ML-KEM-768's
decapsulation and decapsulation key parsing, and ML-DSA's verification; for P-256's public
key, ECDH, and ECDSA verification, pyca/verified-garbage's Lean proofs of its
routines, which `Rind.Aarch64.VgP256` restates; for P-384's `d·G`, which
key generation and each ECDSA signature's nonce point take, and its ECDSA
verification, pyca/verified-garbage's Lean proofs of its routines, which
`Rind.Aarch64.VgP384` restates; for PBKDF2 on
pyca/verified-garbage's routines, its contracts in `Rind.Aarch64.VgPbkdf2`;
for ML-KEM-768, s2n-bignum's and mlkem-native's contracts for its routines in
`Rind.Aarch64.MlKemRoutines`, SHA-3's for its hashes, and VG's contracts in
`Rind.Aarch64.VgMlKem` for the key check and encapsulation with SHA-3
instructions. `Rind.VgMlKemSpec` proves that a successful matrix sample
witnesses termination on every entry, so the fallback needs no termination
assumption.
P-384's comb table select rests on no axiom, only on the hand model in
`Rind.Aarch64.PointSelectModel`. The PMULL GHASH's table and `Ghash::add`, and
AES-GCM's counter blocks and its `tagged_from` and `tagged` on short messages
with the crypto extension's key, rest on no axiom, only on the hand model in
`Rind.Aarch64.AesGcmModel`. The all-length `tagged_from` and `tagged` proofs,
and the AEAD API and `gcm::Key` above them, rest also on s2n-bignum's
stitched kernels' contracts for AES-128 and AES-256 keys, the `_alt` ones'
taking their address bound from the compare `stitched` makes before running
one, `KernelBuffersLow` in the hand model. AES-192 past the short path, proven
only on cores without SHA3, runs pyca/verified-garbage's routines, whose
three axioms in `Rind.Aarch64.VgAesGcm` the `seal` and `open` proofs, and the
AEAD API above them, rest on; `composed`, the AES-CTR and GHASH it replaced
there, rests on no axiom. Those three axioms state VG's contracts over VG's own
spec, which `Rind.VgGcm` proves is `Rind.Vale`'s `gcmEncrypt` and `gcmDecrypt`
for AES-192. Beyond VG's proofs they trust a hand model of `VgKey::new`
(`VgCtxOf`), from which the key context's `KeyRepr` is proven, and that
`LazyVgKey::get` returns that context on a cell empty or holding that key's
(`VgCellFor`), which `RunsAesGcm` and `aes_gcm_clone_spec` take as hypotheses
of the opaque cell's `new` and `clone`.
ML-KEM's decompression, message coding, CBD sampling, and 12-bit unpacking
rest on no axiom; its noise sampling, `sample_poly_cbd`, rests on SHAKE256's.
ChaCha20-Poly1305's one pass on pyca/verified-garbage's SVE2 and NEON
routines rests on the axioms restating its theorems for them in
`Rind.Aarch64.VgChaCha20Poly1305`, and its open on rind's HOL Light proofs
of its constant-time compares where aws-lc's runs; at the lengths rind's
copy of aws-lc's routines runs, it rests on the restatement in
`Rind.Aarch64.ChaCha20Poly1305` of rind's Lean proofs of that copy, a
trusted axiom each for seal and open, whose bytes `admin/prove lean` checks
in the Linux build and `admin/apple-bytes` in Apple's: the kernel checks the proofs,
`seal_correct` and `open_correct`, but not the restatement, since Aeneas
cannot reach the routines through their opaque wrappers. The AEAD API above
it rests on none, taking the one pass as the hypotheses `Seals` and `Opens`.
Its two axioms that VG's SVE2 routines are constant time under their contracts,
in `Rind.Aarch64.VgChaCha20Poly1305Ct`, are used by no theorem about rind's
wrappers.
So are the three that VG's AES-GCM routines for AES-192 are, in
`Rind.Aarch64.VgAesGcmCt`.
X-Wing's construction rests on X25519's and SHA-3's axioms and the hand
model in `Rind.Aarch64.XWingModel`; it takes ML-KEM-768's operations as
contracts, hypotheses no axiom states. `XWingApi` discharges them with
the ML-KEM proofs above, including VG on cores with SHA3.
ML-DSA's key generation rests on SHA-3's axioms and s2n-bignum's ML-DSA
routines' in `Rind.Aarch64.MlDsaRoutines`, `Mcdt::enter` returning, and
`IsSet`; its key pair API also on the entry guard returning, on
`Rind.ReuseCache`'s hand model of the expansion cache, and the
`Params` impl's `keygen` (`IsKeygen`), which the macro `Rind.Aarch64.MlDsaApi`
quotes writes. The random draw `KeyPair::generate` expands is a hypothesis,
outside the functional spec.
ML-DSA's verification rests also on SHA-3's axioms and on `Rind.ReuseCache`'s
hand model of the key's expansion cache, takes a key whose cache owns its
build (`Owned`), which loading the key establishes, and takes as hypotheses,
which no axiom states, that the entry guard and
`Mcdt::enter`, which does nothing on aarch64, return, and, since Aeneas cannot
translate a parameter set's `Params` impl, what the impl is (`IsSet`,
`IsImpl`), a hand model of the macro `Rind.Aarch64.MlDsaApi` quotes, which
`admin/prove` fails on when the macro changes.
ChaCha20's `apply_keystream` rests on the axioms restating
pyca/verified-garbage's theorems for its routines in `Rind.Aarch64.VgChaCha20`.
`Rind.Aarch64.ChaCha20Neon` proves rind's NEON code's contract, `Neon`, over
`Rind.Aarch64.Neon`'s models of the NEON intrinsics, which
`admin/neon-vectors.rs` tests against the CPU, and the hand models of its three
transmutes in `Rind.Aarch64.ChaCha20NeonModel`, which nothing runs.
Four-way SHA-256 compression also uses those intrinsic models and the
quote-checked block model in `Rind.Aarch64.Sha256x4Model`.
RSA's Montgomery products rest on the axiom in `Rind.Aarch64.RsaMont` that
restates rind's HOL Light proof of aws-lc's `bn_mul_mont`. `admin/apple-bytes`
checks that Apple's build holds the same bytes. The axiom trusts that Linux
and macOS user-space addresses leave room for the 4x path's `x + 32` and
`m + 32` additions.
SLH-DSA's key generation, signing, private key loading, and verification,
for every parameter set, rest on SHA-256's, the SHA-512 family's, and SHA-3's
axioms above. They take as hypotheses, which no axiom states, that each
hash's dispatch runs those routines (`Sha256Blocks`, `RunsSha512`,
`RunsSha3`), that the entry guard returns, what the parameter set's `Params`
impl is (`Consts`, `IsBytes`), since Aeneas cannot translate it, and that the
multilane hash glue, which Aeneas cannot translate either, is its models in
`Rind.Aarch64.SlhDsaGlue` (`Glue`), which `admin/prove` quote-checks against
the Rust. The random draws `KeyPair::generate` and `KeyPair::sign` take are
hypotheses, outside the functional spec.
MD5's digest API rests on no axiom, only on `Rind.Hide`'s hand model of
the optimiser barrier its steps run; `RunsMd5`, its hypothesis, states only
its entry checks.
A change here is a change to the trust base.
-/

/-- info: 'rind.aarch64.vrf_split_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vrf_split_proof

/-- info: 'rind.aarch64.vrf_edwards_response' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated] -/
#guard_msgs in
#print axioms vrf_edwards_response

/-- info: 'rind.aarch64.vrf_edwards_challenge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated] -/
#guard_msgs in
#print axioms vrf_edwards_challenge

/-- info: 'rind.aarch64.vrf_p256_response' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated] -/
#guard_msgs in
#print axioms vrf_p256_response

/-- info: 'rind.aarch64.Edwards25519.encode_to_curve_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mul_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_decode_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms Edwards25519.encode_to_curve_spec

/-- info: 'rind.aarch64.Edwards25519.proof_to_hash_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mul_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms Edwards25519.proof_to_hash_spec

/-- info: 'rind.aarch64.Edwards25519.from_seed_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mod_n25519_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_decode_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms Edwards25519.from_seed_spec

/-- info: 'rind.aarch64.Edwards25519.public_key_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_eq_spec_generated,
 bignum_mul_p25519_spec_generated,
 edwards25519_decode_spec_generated] -/
#guard_msgs in
#print axioms Edwards25519.public_key_new_spec

/-- info: 'rind.aarch64.Edwards25519.prove_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms Edwards25519.prove_spec

/-- info: 'rind.aarch64.Edwards25519.verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms Edwards25519.verify_spec

/-- info: 'rind.aarch64.VrfP256.encode_to_curve_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms VrfP256.encode_to_curve_spec

/-- info: 'rind.aarch64.VrfP256.proof_to_hash_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms VrfP256.proof_to_hash_spec

/-- info: 'rind.aarch64.VrfP256.from_seed_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmulbase_spec] -/
#guard_msgs in
#print axioms VrfP256.from_seed_spec

/-- info: 'rind.aarch64.VrfP256.public_key_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated] -/
#guard_msgs in
#print axioms VrfP256.public_key_new_spec

/-- info: 'rind.aarch64.VrfP256.prove_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmul_spec_generated,
 p256_scalarmulbase_spec,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms VrfP256.prove_spec

/-- info: 'rind.aarch64.VrfP256.verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms VrfP256.verify_spec

/-- info: 'rind.aarch64.OprfRistretto.server_derive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfRistretto.server_derive

/-- info: 'rind.aarch64.OprfRistretto.server_blind_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfRistretto.server_blind_evaluate

/-- info: 'rind.aarch64.OprfRistretto.server_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfRistretto.server_evaluate

/-- info: 'rind.aarch64.OprfRistretto.blind_finalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfRistretto.blind_finalize

/-- info: 'rind.aarch64.OprfRistretto.blind_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfRistretto.blind_new

/-- info: 'rind.aarch64.OprfRistretto.voprf_server_derive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfRistretto.voprf_server_derive

/-- info: 'rind.aarch64.OprfRistretto.voprf_server_blind_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfRistretto.voprf_server_blind_evaluate

/-- info: 'rind.aarch64.OprfRistretto.voprf_server_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfRistretto.voprf_server_evaluate

/-- info: 'rind.aarch64.OprfRistretto.public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfRistretto.public_key_new

/-- info: 'rind.aarch64.OprfRistretto.voprf_blind_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfRistretto.voprf_blind_new

/-- info: 'rind.aarch64.OprfRistretto.voprf_blind_finalize_batch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfRistretto.voprf_blind_finalize_batch

/-- info: 'rind.aarch64.OprfRistretto.voprf_blind_finalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfRistretto.voprf_blind_finalize

/-- info: 'rind.aarch64.OprfP384.server_derive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 p384_montjscalarmul_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfP384.server_derive

/-- info: 'rind.aarch64.OprfP384.server_blind_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 p384_montjscalarmul_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfP384.server_blind_evaluate

/-- info: 'rind.aarch64.OprfP384.server_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 p384_montjscalarmul_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfP384.server_evaluate

/-- info: 'rind.aarch64.OprfP384.blind_finalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 p384_montjscalarmul_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfP384.blind_finalize

/-- info: 'rind.aarch64.OprfP384.blind_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 p384_montjscalarmul_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfP384.blind_new

/-- info: 'rind.aarch64.OprfP384.voprf_server_derive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 p384_montjscalarmul_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfP384.voprf_server_derive

/-- info: 'rind.aarch64.OprfP384.voprf_server_blind_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 p384_montjscalarmul_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfP384.voprf_server_blind_evaluate

/-- info: 'rind.aarch64.OprfP384.voprf_server_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 p384_montjscalarmul_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfP384.voprf_server_evaluate

/-- info: 'rind.aarch64.OprfP384.public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 p384_montjscalarmul_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfP384.public_key_new

/-- info: 'rind.aarch64.OprfP384.voprf_blind_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 p384_montjscalarmul_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfP384.voprf_blind_new

/-- info: 'rind.aarch64.OprfP384.voprf_blind_finalize_batch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 p384_montjscalarmul_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfP384.voprf_blind_finalize_batch

/-- info: 'rind.aarch64.OprfP384.voprf_blind_finalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 p384_montjscalarmul_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfP384.voprf_blind_finalize

/-- info: 'rind.aarch64.OprfP256.server_derive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmul_spec_generated,
 p256_scalarmulbase_spec,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms OprfP256.server_derive

/-- info: 'rind.aarch64.OprfP256.server_blind_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmul_spec_generated,
 p256_scalarmulbase_spec,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms OprfP256.server_blind_evaluate

/-- info: 'rind.aarch64.OprfP256.server_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmul_spec_generated,
 p256_scalarmulbase_spec,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms OprfP256.server_evaluate

/-- info: 'rind.aarch64.OprfP256.blind_finalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmul_spec_generated,
 p256_scalarmulbase_spec,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms OprfP256.blind_finalize

/-- info: 'rind.aarch64.OprfP256.blind_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmul_spec_generated,
 p256_scalarmulbase_spec,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms OprfP256.blind_new

/-- info: 'rind.aarch64.OprfP256.voprf_server_derive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmul_spec_generated,
 p256_scalarmulbase_spec,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms OprfP256.voprf_server_derive

/-- info: 'rind.aarch64.OprfP256.voprf_server_blind_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmul_spec_generated,
 p256_scalarmulbase_spec,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms OprfP256.voprf_server_blind_evaluate

/-- info: 'rind.aarch64.OprfP256.voprf_server_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmul_spec_generated,
 p256_scalarmulbase_spec,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms OprfP256.voprf_server_evaluate

/-- info: 'rind.aarch64.OprfP256.public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmul_spec_generated,
 p256_scalarmulbase_spec,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms OprfP256.public_key_new

/-- info: 'rind.aarch64.OprfP256.voprf_blind_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmul_spec_generated,
 p256_scalarmulbase_spec,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms OprfP256.voprf_blind_new

/-- info: 'rind.aarch64.OprfP256.voprf_blind_finalize_batch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmul_spec_generated,
 p256_scalarmulbase_spec,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms OprfP256.voprf_blind_finalize_batch

/-- info: 'rind.aarch64.OprfP256.voprf_blind_finalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmul_spec_generated,
 p256_scalarmulbase_spec,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms OprfP256.voprf_blind_finalize

/-- info: 'rind.aarch64.FrostP256.deal_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmulbase_spec,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms FrostP256.deal_with

/-- info: 'rind.aarch64.FrostP256.commit_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmulbase_spec,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms FrostP256.commit_with

/-- info: 'rind.aarch64.FrostP256.package_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmulbase_spec,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms FrostP256.package_new

/-- info: 'rind.aarch64.FrostP256.sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmulbase_spec,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms FrostP256.sign

/-- info: 'rind.aarch64.FrostP256.verify_share' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmulbase_spec,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms FrostP256.verify_share

/-- info: 'rind.aarch64.FrostP256.aggregate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmulbase_spec,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms FrostP256.aggregate

/-- info: 'rind.aarch64.FrostP256.verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmulbase_spec,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms FrostP256.verify

/-- info: 'rind.aarch64.FrostP256.public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated] -/
#guard_msgs in
#print axioms FrostP256.public_key_new

/-- info: 'rind.aarch64.FrostP256.vss_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated] -/
#guard_msgs in
#print axioms FrostP256.vss_new

/-- info: 'rind.aarch64.FrostP256.from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmulbase_spec] -/
#guard_msgs in
#print axioms FrostP256.from_scalar

/-- info: 'rind.aarch64.FrostP256.commitments_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated] -/
#guard_msgs in
#print axioms FrostP256.commitments_new

/-- info: 'rind.aarch64.FrostP256.share_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated] -/
#guard_msgs in
#print axioms FrostP256.share_new

/-- info: 'rind.aarch64.FrostRistretto.deal_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms FrostRistretto.deal_with

/-- info: 'rind.aarch64.FrostRistretto.commit_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms FrostRistretto.commit_with

/-- info: 'rind.aarch64.FrostRistretto.package_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms FrostRistretto.package_new

/-- info: 'rind.aarch64.FrostRistretto.sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms FrostRistretto.sign

/-- info: 'rind.aarch64.FrostRistretto.verify_share' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms FrostRistretto.verify_share

/-- info: 'rind.aarch64.FrostRistretto.aggregate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms FrostRistretto.aggregate

/-- info: 'rind.aarch64.FrostRistretto.verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms FrostRistretto.verify

/-- info: 'rind.aarch64.FrostRistretto.public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated] -/
#guard_msgs in
#print axioms FrostRistretto.public_key_new

/-- info: 'rind.aarch64.FrostRistretto.vss_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated] -/
#guard_msgs in
#print axioms FrostRistretto.vss_new

/-- info: 'rind.aarch64.FrostRistretto.from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated] -/
#guard_msgs in
#print axioms FrostRistretto.from_scalar

/-- info: 'rind.aarch64.FrostRistretto.commitments_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated] -/
#guard_msgs in
#print axioms FrostRistretto.commitments_new

/-- info: 'rind.aarch64.FrostRistretto.share_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated] -/
#guard_msgs in
#print axioms FrostRistretto.share_new

/-- info: 'rind.aarch64.FrostEd25519.deal_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms FrostEd25519.deal_with

/-- info: 'rind.aarch64.FrostEd25519.commit_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms FrostEd25519.commit_with

/-- info: 'rind.aarch64.FrostEd25519.package_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms FrostEd25519.package_new

/-- info: 'rind.aarch64.FrostEd25519.sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_aligned_spec,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms FrostEd25519.sign

/-- info: 'rind.aarch64.FrostEd25519.verify_share' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms FrostEd25519.verify_share

/-- info: 'rind.aarch64.FrostEd25519.aggregate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms FrostEd25519.aggregate

/-- info: 'rind.aarch64.FrostEd25519.verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_neg_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms FrostEd25519.verify

/-- info: 'rind.aarch64.FrostEd25519.public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated] -/
#guard_msgs in
#print axioms FrostEd25519.public_key_new

/-- info: 'rind.aarch64.FrostEd25519.vss_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated] -/
#guard_msgs in
#print axioms FrostEd25519.vss_new

/-- info: 'rind.aarch64.FrostEd25519.from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated] -/
#guard_msgs in
#print axioms FrostEd25519.from_scalar

/-- info: 'rind.aarch64.FrostEd25519.commitments_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated] -/
#guard_msgs in
#print axioms FrostEd25519.commitments_new

/-- info: 'rind.aarch64.FrostEd25519.share_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated] -/
#guard_msgs in
#print axioms FrostEd25519.share_new

/-- info: 'rind.aarch64.sha256x4.block_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.sha256x4.block_spec

/-- info: 'rind.aarch64.x25519_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_spec_generated] -/
#guard_msgs in
#print axioms x25519_generate

/-- info: 'rind.aarch64.x25519_from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_spec_generated] -/
#guard_msgs in
#print axioms x25519_from_scalar

/-- info: 'rind.aarch64.x25519_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms x25519_public_key

/-- info: 'rind.aarch64.x25519_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_eq_spec_generated,
 curve25519_x25519_spec_generated] -/
#guard_msgs in
#print axioms x25519_agree

/-- info: 'rind.aarch64.x25519_shared_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms x25519_shared_secret

/-- info: 'rind.aarch64.p256_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmulbase_spec,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_generate

/-- info: 'rind.aarch64.p256_from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmulbase_spec,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_from_scalar

/-- info: 'rind.aarch64.p256_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmulbase_spec,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_from_pkcs8

/-- info: 'rind.aarch64.p256_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmulbase_spec,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_from_sec1

/-- info: 'rind.aarch64.p256_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p256_public_key

/-- info: 'rind.aarch64.p256_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmul_spec_generated,
 vg_p256_ecdh_spec] -/
#guard_msgs in
#print axioms p256_agree

/-- info: 'rind.aarch64.p256_shared_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p256_shared_secret

/-- info: 'rind.aarch64.p384_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_generate

/-- info: 'rind.aarch64.p384_from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_from_scalar

/-- info: 'rind.aarch64.p384_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_from_pkcs8

/-- info: 'rind.aarch64.p384_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_from_sec1

/-- info: 'rind.aarch64.p384_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p384_public_key

/-- info: 'rind.aarch64.p384_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjscalarmul_spec_generated] -/
#guard_msgs in
#print axioms p384_agree

/-- info: 'rind.aarch64.p384_shared_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p384_shared_secret

/-- info: 'rind.aarch64.bignum_aff_point_select_p384_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignum_aff_point_select_p384_spec

/-- info: 'rind.aarch64.sha512_family_digest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms sha512_family_digest

/-- info: 'rind.aarch64.sha512_family_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms sha512_family_context

/-- info: 'rind.aarch64.expand_message_xmd_sha256' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms expand_message_xmd_sha256

/-- info: 'rind.aarch64.expand_message_xmd_sha384' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms expand_message_xmd_sha384

/-- info: 'rind.aarch64.expand_message_xmd_sha512' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms expand_message_xmd_sha512

/-- info: 'rind.aarch64.key_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms key_new_spec

/-- info: 'rind.aarch64.sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms sign_spec

/-- info: 'rind.aarch64.verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms verify_spec

/-- info: 'rind.aarch64.context_with_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms context_with_key_spec

/-- info: 'rind.aarch64.context_update_spec'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms context_update_spec'

/-- info: 'rind.aarch64.context_sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms context_sign_spec

/-- info: 'rind.aarch64.kdf.salt_extract_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms kdf.salt_extract_spec

/-- info: 'rind.aarch64.kdf.prk_fill_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms kdf.prk_fill_spec

/-- info: 'rind.aarch64.kdf.hkdf_fill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms kdf.hkdf_fill

/-- info: 'rind.aarch64.kdf.prk_new_fill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms kdf.prk_new_fill

/-- info: 'rind.aarch64.kdf.aead_key_from_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms kdf.aead_key_from_spec

/-- info: 'rind.aarch64.kdf.aead_key_from_chacha20_poly1305_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms kdf.aead_key_from_chacha20_poly1305_spec

/-- info: 'rind.aarch64.kdf.derive_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms kdf.derive_spec

/-- info: 'rind.aarch64.kdf.verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms kdf.verify_spec

/-- info: 'rind.aarch64.kdf.shared_secret_dh_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms kdf.shared_secret_dh_spec

/-- info: 'rind.aarch64.kdf.shared_secret_kem_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kdf.shared_secret_kem_spec

/-- info: 'rind.aarch64.kdf.exporter_export_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms kdf.exporter_export_spec

/-- info: 'rind.aarch64.kdf.exporter_schedule_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms kdf.exporter_schedule_spec

/-- info: 'rind.aarch64.kdf.schedule_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms kdf.schedule_spec

/-- info: 'rind.aarch64.kdf.secret_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms kdf.secret_new_spec

/-- info: 'rind.aarch64.kdf.secret_derive_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_pbkdf2_hmac_sha1_sha2_spec,
 vg_pbkdf2_hmac_sha256_sha2_spec,
 vg_pbkdf2_hmac_sha384_sha512_spec,
 vg_pbkdf2_hmac_sha512_sha512_spec,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms kdf.secret_derive_spec

/-- info: 'rind.aarch64.kdf.secret_verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 vg_pbkdf2_hmac_sha1_sha2_spec,
 vg_pbkdf2_hmac_sha256_sha2_spec,
 vg_pbkdf2_hmac_sha384_sha512_spec,
 vg_pbkdf2_hmac_sha512_sha512_spec,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms kdf.secret_verify_spec

/-- info: 'rind.aarch64.chacha20_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_new

/-- info: 'rind.aarch64.chacha20_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_mask

/-- info: 'rind.aarch64.ed25519_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms ed25519_generate

/-- info: 'rind.aarch64.ed25519_from_seed_and_public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms ed25519_from_seed_and_public_key

/-- info: 'rind.aarch64.ed25519_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 compress_aligned_spec,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms ed25519_sign

/-- info: 'rind.aarch64.ed25519_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ed25519_key_pair_public_key

/-- info: 'rind.aarch64.ed25519_key_pair_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_neg_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms ed25519_key_pair_verify

/-- info: 'rind.aarch64.ed25519_public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_neg_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms ed25519_public_key_new

/-- info: 'rind.aarch64.p256_ecdsa_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmulbase_spec,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_generate

/-- info: 'rind.aarch64.p256_ecdsa_from_scalar_and_public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmulbase_spec,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_from_scalar_and_public_key

/-- info: 'rind.aarch64.p256_ecdsa_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmulbase_spec,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_from_pkcs8

/-- info: 'rind.aarch64.p256_ecdsa_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmulbase_spec,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_from_sec1

/-- info: 'rind.aarch64.p256_ecdsa_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmulbase_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_sign

/-- info: 'rind.aarch64.p256_ecdsa_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p256_ecdsa_key_pair_public_key

/-- info: 'rind.aarch64.p256_ecdsa_key_pair_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 vg_p256_verify_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_key_pair_verify

/-- info: 'rind.aarch64.p256_ecdsa_public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 sha256_block_data_order_hw_spec_generated,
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

/-- info: 'rind.aarch64.p256_ecdsa_public_key_new_asn1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 vg_p256_verify_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_public_key_new_asn1

/-- info: 'rind.aarch64.p384_ecdsa_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_generate

/-- info: 'rind.aarch64.p384_ecdsa_from_scalar_and_public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_from_scalar_and_public_key

/-- info: 'rind.aarch64.p384_ecdsa_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_from_pkcs8

/-- info: 'rind.aarch64.p384_ecdsa_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_from_sec1

/-- info: 'rind.aarch64.p384_ecdsa_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_spec,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_sign

/-- info: 'rind.aarch64.p384_ecdsa_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p384_ecdsa_key_pair_public_key

/-- info: 'rind.aarch64.p384_ecdsa_key_pair_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_verify_spec,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_key_pair_verify

/-- info: 'rind.aarch64.p384_ecdsa_public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_verify_spec,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_public_key_new

/-- info: 'rind.aarch64.p384_ecdsa_public_key_new_asn1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_verify_spec,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_public_key_new_asn1

/-- info: 'rind.aarch64.p521_ecdsa_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_generate

/-- info: 'rind.aarch64.p521_ecdsa_from_scalar_and_public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_from_scalar_and_public_key

/-- info: 'rind.aarch64.p521_ecdsa_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_from_pkcs8

/-- info: 'rind.aarch64.p521_ecdsa_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_from_sec1

/-- info: 'rind.aarch64.p521_ecdsa_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 compress_aligned_spec,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms p521_ecdsa_sign

/-- info: 'rind.aarch64.p521_ecdsa_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p521_ecdsa_key_pair_public_key

/-- info: 'rind.aarch64.p521_ecdsa_key_pair_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 compress_aligned_spec,
 p521_jadd_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms p521_ecdsa_key_pair_verify

/-- info: 'rind.aarch64.p521_ecdsa_public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 compress_aligned_spec,
 p521_jadd_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms p521_ecdsa_public_key_new

/-- info: 'rind.aarch64.p521_ecdsa_public_key_new_asn1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 compress_aligned_spec,
 p521_jadd_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms p521_ecdsa_public_key_new_asn1

/-- info: 'rind.aarch64.sha3_family_digest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms sha3_family_digest

/-- info: 'rind.aarch64.sha3_family_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms sha3_family_context

/-- info: 'rind.aarch64.sha3Family_fips202' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha3Family_fips202

/-- info: 'rind.aarch64.sponge_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sponge_new_spec

/-- info: 'rind.aarch64.sponge_absorb_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms sponge_absorb_spec

/-- info: 'rind.aarch64.sponge_finish_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sponge_finish_spec

/-- info: 'rind.aarch64.squeezing_squeeze_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms squeezing_squeeze_spec

/-- info: 'rind.aarch64.shake128x4_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms shake128x4_new_spec

/-- info: 'rind.aarch64.shake128x4_squeeze_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms shake128x4_squeeze_spec

/-- info: 'rind.aarch64.shake256_batch_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms shake256_batch_spec

/-- info: 'rind.aarch64.expand_key_mode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms expand_key_mode_spec

/-- info: 'rind.aarch64.dec_key_new_mode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dec_key_new_mode_spec

/-- info: 'rind.aarch64.aes_ctr_apply_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_ctr_apply_spec

/-- info: 'rind.aarch64.aes_cbc_encrypt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_cbc_encrypt_spec

/-- info: 'rind.aarch64.aes_cbc_decrypt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_cbc_decrypt_spec

/-- info: 'rind.aarch64.kek_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kek_new_spec

/-- info: 'rind.aarch64.kek_wrap_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kek_wrap_spec

/-- info: 'rind.aarch64.kek_unwrap_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated] -/
#guard_msgs in
#print axioms kek_unwrap_spec

/-- info: 'rind.aarch64.kek_wrap_padded_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kek_wrap_padded_spec

/-- info: 'rind.aarch64.kek_unwrap_padded_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated] -/
#guard_msgs in
#print axioms kek_unwrap_padded_spec

/-- info: 'rind.aarch64.kek_wrap_key_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kek_wrap_key_spec

/-- info: 'rind.aarch64.kek_unwrap_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated] -/
#guard_msgs in
#print axioms kek_unwrap_key_spec

/-- info: 'rind.aarch64.aes_ctr_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_ctr_new_spec

/-- info: 'rind.aarch64.aes_ctr_apply_keystream_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_ctr_apply_keystream_spec

/-- info: 'rind.aarch64.aes_cbc_encrypting_key_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_cbc_encrypting_key_new_spec

/-- info: 'rind.aarch64.aes_cbc_decrypting_key_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_cbc_decrypting_key_new_spec

/-- info: 'rind.aarch64.aes_cbc_encrypt_blocks_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_cbc_encrypt_blocks_spec

/-- info: 'rind.aarch64.aes_cbc_decrypt_blocks_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_cbc_decrypt_blocks_spec

/-- info: 'rind.aarch64.aes_cbc_encrypt_vec_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_cbc_encrypt_vec_spec

/-- info: 'rind.aarch64.aes_cbc_decrypting_key_decrypt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_cbc_decrypting_key_decrypt_spec

/-- info: 'rind.aarch64.MlKemCompress.d4_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCompress.d4_constant_time

/-- info: 'rind.aarch64.MlKemCompress.d5_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCompress.d5_constant_time

/-- info: 'rind.aarch64.MlKemCompress.d10_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCompress.d10_constant_time

/-- info: 'rind.aarch64.MlKemCompress.d11_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCompress.d11_constant_time

/-- info: 'rind.aarch64.MlKemCoding.decompress_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCoding.decompress_spec

/-- info: 'rind.aarch64.MlKemCoding.from_message_bits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCoding.from_message_bits_spec

/-- info: 'rind.aarch64.MlKemCoding.to_message_bits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCoding.to_message_bits_spec

/-- info: 'rind.aarch64.MlKemCoding.sample_cbd2_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCoding.sample_cbd2_spec

/-- info: 'rind.aarch64.MlKemCoding.sample_cbd3_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCoding.sample_cbd3_spec

/-- info: 'rind.aarch64.MlKemGeneric.mlkem_frombytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemGeneric.mlkem_frombytes_spec

/-- info: 'rind.aarch64.MlKemPke.kpke_decrypt_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_intt_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom] -/
#guard_msgs in
#print axioms MlKemPke.kpke_decrypt_fips

/-- info: 'rind.aarch64.MlKemCbd.sample_poly_cbd_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms MlKemCbd.sample_poly_cbd_spec

/-- info: 'rind.aarch64.MlKemEncrypt.kpke_encrypt_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_compress_d10_axiom,
 MlKemRoutines.mlkem_compress_d11_axiom,
 MlKemRoutines.mlkem_compress_d4_axiom,
 MlKemRoutines.mlkem_compress_d5_axiom,
 MlKemRoutines.mlkem_intt_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom] -/
#guard_msgs in
#print axioms MlKemEncrypt.kpke_encrypt_fips

/-- info: 'rind.aarch64.MlKemSample.decoded_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom] -/
#guard_msgs in
#print axioms MlKemSample.decoded_new_spec

/-- info: 'rind.aarch64.MlKemKeygen.kpke_keygen_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom,
 MlKemRoutines.mlkem_tobytes_axiom,
 MlKemRoutines.mlkem_tomont_axiom] -/
#guard_msgs in
#print axioms MlKemKeygen.kpke_keygen_fips

/-- info: 'rind.aarch64.MlKemKem.encaps_rind_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_compress_d10_axiom,
 MlKemRoutines.mlkem_compress_d11_axiom,
 MlKemRoutines.mlkem_compress_d4_axiom,
 MlKemRoutines.mlkem_compress_d5_axiom,
 MlKemRoutines.mlkem_intt_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom] -/
#guard_msgs in
#print axioms MlKemKem.encaps_rind_fips

/-- info: 'rind.aarch64.MlKemKem.decaps_rind_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_compress_d10_axiom,
 MlKemRoutines.mlkem_compress_d11_axiom,
 MlKemRoutines.mlkem_compress_d4_axiom,
 MlKemRoutines.mlkem_compress_d5_axiom,
 MlKemRoutines.mlkem_intt_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom] -/
#guard_msgs in
#print axioms MlKemKem.decaps_rind_fips

/-- info: 'rind.aarch64.MlKemKem.decaps_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_compress_d10_axiom,
 MlKemRoutines.mlkem_compress_d11_axiom,
 MlKemRoutines.mlkem_compress_d4_axiom,
 MlKemRoutines.mlkem_compress_d5_axiom,
 MlKemRoutines.mlkem_intt_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom] -/
#guard_msgs in
#print axioms MlKemKem.decaps_mitigated_fips

/-- info: 'rind.aarch64.MlKemKem.encaps_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 vg_mlkem768_encaps_spec,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_compress_d10_axiom,
 MlKemRoutines.mlkem_compress_d11_axiom,
 MlKemRoutines.mlkem_compress_d4_axiom,
 MlKemRoutines.mlkem_compress_d5_axiom,
 MlKemRoutines.mlkem_intt_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom] -/
#guard_msgs in
#print axioms MlKemKem.encaps_mitigated_fips

/-- info: 'rind.aarch64.MlKemKem.parse_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 vg_mlkem768_check_ek_spec,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom,
 MlKemRoutines.mlkem_tobytes_axiom] -/
#guard_msgs in
#print axioms MlKemKem.parse_mitigated_fips

/-- info: 'rind.aarch64.MlKemDecapKey.from_bytes_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom] -/
#guard_msgs in
#print axioms MlKemDecapKey.from_bytes_mitigated_fips

/-- info: 'rind.aarch64.MlKemDecapKey.parse_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom,
 MlKemRoutines.mlkem_tobytes_axiom] -/
#guard_msgs in
#print axioms MlKemDecapKey.parse_mitigated_fips

/-- info: 'rind.aarch64.MlKemDecapKey.keygen_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom,
 MlKemRoutines.mlkem_tobytes_axiom,
 MlKemRoutines.mlkem_tomont_axiom] -/
#guard_msgs in
#print axioms MlKemDecapKey.keygen_mitigated_fips

/-- info: 'rind.aarch64.MlKemDecapKey.decaps_undecoded_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_compress_d10_axiom,
 MlKemRoutines.mlkem_compress_d11_axiom,
 MlKemRoutines.mlkem_compress_d4_axiom,
 MlKemRoutines.mlkem_compress_d5_axiom,
 MlKemRoutines.mlkem_intt_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom] -/
#guard_msgs in
#print axioms MlKemDecapKey.decaps_undecoded_fips

/-- info: 'rind.aarch64.MlKemDecapKey.decaps_parsed_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_compress_d10_axiom,
 MlKemRoutines.mlkem_compress_d11_axiom,
 MlKemRoutines.mlkem_compress_d4_axiom,
 MlKemRoutines.mlkem_compress_d5_axiom,
 MlKemRoutines.mlkem_intt_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom] -/
#guard_msgs in
#print axioms MlKemDecapKey.decaps_parsed_fips

/-- info: 'rind.aarch64.MlKemDecapKey.encode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemDecapKey.encode_spec

/-- info: 'rind.aarch64.MlKemApi.from_seed_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom,
 MlKemRoutines.mlkem_tobytes_axiom,
 MlKemRoutines.mlkem_tomont_axiom] -/
#guard_msgs in
#print axioms MlKemApi.from_seed_fips

/-- info: 'rind.aarch64.MlKemApi.generate_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom,
 MlKemRoutines.mlkem_tobytes_axiom,
 MlKemRoutines.mlkem_tomont_axiom] -/
#guard_msgs in
#print axioms MlKemApi.generate_fips

/-- info: 'rind.aarch64.MlKemApi.decapsulate_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_compress_d10_axiom,
 MlKemRoutines.mlkem_compress_d11_axiom,
 MlKemRoutines.mlkem_compress_d4_axiom,
 MlKemRoutines.mlkem_compress_d5_axiom,
 MlKemRoutines.mlkem_intt_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom] -/
#guard_msgs in
#print axioms MlKemApi.decapsulate_fips

/-- info: 'rind.aarch64.MlKemApi.new_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom,
 MlKemRoutines.mlkem_tobytes_axiom] -/
#guard_msgs in
#print axioms MlKemApi.new_fips

/-- info: 'rind.aarch64.MlKemApi.encapsulation_key_new_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 vg_mlkem768_check_ek_spec,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom,
 MlKemRoutines.mlkem_tobytes_axiom] -/
#guard_msgs in
#print axioms MlKemApi.encapsulation_key_new_fips

/-- info: 'rind.aarch64.MlKemApi.encapsulate_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 vg_mlkem768_encaps_spec,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_compress_d10_axiom,
 MlKemRoutines.mlkem_compress_d11_axiom,
 MlKemRoutines.mlkem_compress_d4_axiom,
 MlKemRoutines.mlkem_compress_d5_axiom,
 MlKemRoutines.mlkem_intt_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom] -/
#guard_msgs in
#print axioms MlKemApi.encapsulate_fips

/-- info: 'rind.aarch64.MlKemApi.message_encapsulate_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 vg_mlkem768_encaps_spec,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_compress_d10_axiom,
 MlKemRoutines.mlkem_compress_d11_axiom,
 MlKemRoutines.mlkem_compress_d4_axiom,
 MlKemRoutines.mlkem_compress_d5_axiom,
 MlKemRoutines.mlkem_intt_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom] -/
#guard_msgs in
#print axioms MlKemApi.message_encapsulate_fips

/-- info: 'rind.aarch64.MlKemPoly.to_bytes_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 MlKemRoutines.mlkem_tobytes_axiom] -/
#guard_msgs in
#print axioms MlKemPoly.to_bytes_spec

/-- info: 'rind.aarch64.MlKemPoly.inverse_ntt_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 MlKemRoutines.mlkem_intt_axiom] -/
#guard_msgs in
#print axioms MlKemPoly.inverse_ntt_spec

/-- info: 'rind.aarch64.MlKemPoly.reduce_in_place_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 MlKemRoutines.mlkem_reduce_axiom] -/
#guard_msgs in
#print axioms MlKemPoly.reduce_in_place_spec

/-- info: 'rind.aarch64.MlKemPoly.add1_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemPoly.add1_spec

/-- info: 'rind.aarch64.MlKemRoutines.mlkem_tomont_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 MlKemRoutines.mlkem_tomont_axiom] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_tomont_spec

/-- info: 'rind.aarch64.MlKemRoutines.mlkem_compress_d10_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 MlKemRoutines.mlkem_compress_d10_axiom] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_compress_d10_spec

/-- info: 'rind.aarch64.MlKemRoutines.mlkem_compress_d4_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 MlKemRoutines.mlkem_compress_d4_axiom] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_compress_d4_spec

/-- info: 'rind.aarch64.pmull.ghash_table_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pmull.ghash_table_new_spec

/-- info: 'rind.aarch64.pmull.ghash_add_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pmull.ghash_add_spec

/-- info: 'rind.aarch64.counter_block_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms counter_block_eq

/-- info: 'rind.aarch64.initial_counter_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms initial_counter_spec

/-- info: 'rind.aarch64.tagged_from_short_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tagged_from_short_spec

/-- info: 'rind.aarch64.tagged_seal_short_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tagged_seal_short_spec

/-- info: 'rind.aarch64.tagged_open_short_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tagged_open_short_spec

/-- info: 'rind.aarch64.long.tagged_from_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes128_gcm_dec_alt_spec,
 aes128_gcm_dec_spec,
 aes128_gcm_enc_alt_spec,
 aes128_gcm_enc_spec,
 aes256_gcm_dec_alt_spec,
 aes256_gcm_dec_spec,
 aes256_gcm_enc_alt_spec,
 aes256_gcm_enc_spec] -/
#guard_msgs in
#print axioms long.tagged_from_spec

/-- info: 'rind.aarch64.long.tagged_seal_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes128_gcm_dec_alt_spec,
 aes128_gcm_dec_spec,
 aes128_gcm_enc_alt_spec,
 aes128_gcm_enc_spec,
 aes256_gcm_dec_alt_spec,
 aes256_gcm_dec_spec,
 aes256_gcm_enc_alt_spec,
 aes256_gcm_enc_spec] -/
#guard_msgs in
#print axioms long.tagged_seal_spec

/-- info: 'rind.aarch64.long.tagged_open_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes128_gcm_dec_alt_spec,
 aes128_gcm_dec_spec,
 aes128_gcm_enc_alt_spec,
 aes128_gcm_enc_spec,
 aes256_gcm_dec_alt_spec,
 aes256_gcm_dec_spec,
 aes256_gcm_enc_alt_spec,
 aes256_gcm_enc_spec] -/
#guard_msgs in
#print axioms long.tagged_open_spec

/-- info: 'rind.aarch64.composed.composed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms composed.composed_spec

/-- info: 'rind.aarch64.aes_gcm_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_gcm_new

/-- info: 'rind.aarch64.aes_gcm_seal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes128_gcm_dec_alt_spec,
 aes128_gcm_dec_spec,
 aes128_gcm_enc_alt_spec,
 aes128_gcm_enc_spec,
 aes256_gcm_dec_alt_spec,
 aes256_gcm_dec_spec,
 aes256_gcm_enc_alt_spec,
 aes256_gcm_enc_spec,
 vg_aes_gcm_seal_with_powers_aes_spec,
 vg_aes_gcm_store_powers_aes_spec] -/
#guard_msgs in
#print axioms aes_gcm_seal

/-- info: 'rind.aarch64.aes_gcm_seal_append_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes128_gcm_dec_alt_spec,
 aes128_gcm_dec_spec,
 aes128_gcm_enc_alt_spec,
 aes128_gcm_enc_spec,
 aes256_gcm_dec_alt_spec,
 aes256_gcm_dec_spec,
 aes256_gcm_enc_alt_spec,
 aes256_gcm_enc_spec,
 vg_aes_gcm_seal_with_powers_aes_spec,
 vg_aes_gcm_store_powers_aes_spec] -/
#guard_msgs in
#print axioms aes_gcm_seal_append_tag

/-- info: 'rind.aarch64.aes_gcm_seal_append_tag_vec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes128_gcm_dec_alt_spec,
 aes128_gcm_dec_spec,
 aes128_gcm_enc_alt_spec,
 aes128_gcm_enc_spec,
 aes256_gcm_dec_alt_spec,
 aes256_gcm_dec_spec,
 aes256_gcm_enc_alt_spec,
 aes256_gcm_enc_spec,
 vg_aes_gcm_seal_with_powers_aes_spec,
 vg_aes_gcm_store_powers_aes_spec] -/
#guard_msgs in
#print axioms aes_gcm_seal_append_tag_vec

/-- info: 'rind.aarch64.aes_gcm_open_separate_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes128_gcm_dec_alt_spec,
 aes128_gcm_dec_spec,
 aes128_gcm_enc_alt_spec,
 aes128_gcm_enc_spec,
 aes256_gcm_dec_alt_spec,
 aes256_gcm_dec_spec,
 aes256_gcm_enc_alt_spec,
 aes256_gcm_enc_spec,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 vg_aes_gcm_open_with_powers_aes_spec,
 vg_aes_gcm_store_powers_aes_spec] -/
#guard_msgs in
#print axioms aes_gcm_open_separate_tag

/-- info: 'rind.aarch64.aes_gcm_open' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes128_gcm_dec_alt_spec,
 aes128_gcm_dec_spec,
 aes128_gcm_enc_alt_spec,
 aes128_gcm_enc_spec,
 aes256_gcm_dec_alt_spec,
 aes256_gcm_dec_spec,
 aes256_gcm_enc_alt_spec,
 aes256_gcm_enc_spec,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 vg_aes_gcm_open_with_powers_aes_spec,
 vg_aes_gcm_store_powers_aes_spec] -/
#guard_msgs in
#print axioms aes_gcm_open

/-- info: 'rind.aarch64.gcm_key_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gcm_key_new

/-- info: 'rind.aarch64.gcm_key_seal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes128_gcm_dec_alt_spec,
 aes128_gcm_dec_spec,
 aes128_gcm_enc_alt_spec,
 aes128_gcm_enc_spec,
 aes256_gcm_dec_alt_spec,
 aes256_gcm_dec_spec,
 aes256_gcm_enc_alt_spec,
 aes256_gcm_enc_spec,
 vg_aes_gcm_seal_with_powers_aes_spec,
 vg_aes_gcm_store_powers_aes_spec] -/
#guard_msgs in
#print axioms gcm_key_seal

/-- info: 'rind.aarch64.gcm_key_seal_append_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes128_gcm_dec_alt_spec,
 aes128_gcm_dec_spec,
 aes128_gcm_enc_alt_spec,
 aes128_gcm_enc_spec,
 aes256_gcm_dec_alt_spec,
 aes256_gcm_dec_spec,
 aes256_gcm_enc_alt_spec,
 aes256_gcm_enc_spec,
 vg_aes_gcm_seal_with_powers_aes_spec,
 vg_aes_gcm_store_powers_aes_spec] -/
#guard_msgs in
#print axioms gcm_key_seal_append_tag

/-- info: 'rind.aarch64.gcm_key_open_separate_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes128_gcm_dec_alt_spec,
 aes128_gcm_dec_spec,
 aes128_gcm_enc_alt_spec,
 aes128_gcm_enc_spec,
 aes256_gcm_dec_alt_spec,
 aes256_gcm_dec_spec,
 aes256_gcm_enc_alt_spec,
 aes256_gcm_enc_spec,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 vg_aes_gcm_open_with_powers_aes_spec,
 vg_aes_gcm_store_powers_aes_spec] -/
#guard_msgs in
#print axioms gcm_key_open_separate_tag

/-- info: 'rind.aarch64.gcm_key_open' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes128_gcm_dec_alt_spec,
 aes128_gcm_dec_spec,
 aes128_gcm_enc_alt_spec,
 aes128_gcm_enc_spec,
 aes256_gcm_dec_alt_spec,
 aes256_gcm_dec_spec,
 aes256_gcm_enc_alt_spec,
 aes256_gcm_enc_spec,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 vg_aes_gcm_open_with_powers_aes_spec,
 vg_aes_gcm_store_powers_aes_spec] -/
#guard_msgs in
#print axioms gcm_key_open

/-- info: 'rind.aarch64.chacha20_poly1305_seal_sve2_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_chacha20_poly1305_seal_sve2_spec] -/
#guard_msgs in
#print axioms chacha20_poly1305_seal_sve2_spec

/-- info: 'rind.aarch64.chacha20_poly1305_open_sve2_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_chacha20_poly1305_open_sve2_spec] -/
#guard_msgs in
#print axioms chacha20_poly1305_open_sve2_spec

/-- info: 'rind.aarch64.chacha20_poly1305_seal_neon_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_chacha20_poly1305_seal_neon_spec] -/
#guard_msgs in
#print axioms chacha20_poly1305_seal_neon_spec

/-- info: 'rind.aarch64.chacha20_poly1305_open_neon_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_chacha20_poly1305_open_neon_spec] -/
#guard_msgs in
#print axioms chacha20_poly1305_open_neon_spec

/-- info: 'rind.aarch64.chacha20_poly1305_seal_aws_lc_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 seal_aws_lc_spec] -/
#guard_msgs in
#print axioms chacha20_poly1305_seal_aws_lc_spec

/-- info: 'rind.aarch64.chacha20_poly1305_open_aws_lc_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 open_aws_lc_spec] -/
#guard_msgs in
#print axioms chacha20_poly1305_open_aws_lc_spec

/-- info: 'rind.aarch64.seals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 seal_aws_lc_spec,
 vg_chacha20_poly1305_seal_neon_spec,
 vg_chacha20_poly1305_seal_sve2_spec] -/
#guard_msgs in
#print axioms seals

/-- info: 'rind.aarch64.opens' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 open_aws_lc_spec,
 vg_chacha20_poly1305_open_neon_spec,
 vg_chacha20_poly1305_open_sve2_spec] -/
#guard_msgs in
#print axioms opens

/-- info: 'rind.aarch64.chacha20_poly1305_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_new

/-- info: 'rind.aarch64.chacha20_poly1305_seal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_seal

/-- info: 'rind.aarch64.chacha20_poly1305_seal_append_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_seal_append_tag

/-- info: 'rind.aarch64.chacha20_poly1305_seal_append_tag_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_seal_append_tag_vec

/-- info: 'rind.aarch64.chacha20_poly1305_open_separate_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_open_separate_tag

/-- info: 'rind.aarch64.chacha20_poly1305_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_open

/-- info: 'rind.aarch64.randomized_nonce_key_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms randomized_nonce_key_new

/-- info: 'rind.aarch64.randomized_nonce_key_seal_append_tag_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms randomized_nonce_key_seal_append_tag_vec

/-- info: 'rind.aarch64.randomized_nonce_key_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms randomized_nonce_key_open

/-- info: 'rind.aarch64.chacha20_apply_keystream' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_chacha20_apply_neon_spec,
 vg_chacha20_apply_sve2_spec,
 vg_chacha20_init_spec] -/
#guard_msgs in
#print axioms chacha20_apply_keystream

-- `Classical.choice` reaches these two through VG's `AArch64.eval`, which uses Lean
-- core's `BitVec.instLinearOrderPackage`, whose proof uses `Classical.not_not` from 4.36.
/-- info: 'rind.aarch64.vg_chacha20_poly1305_seal_sve2_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_chacha20_poly1305_seal_sve2_ct] -/
#guard_msgs in
#print axioms vg_chacha20_poly1305_seal_sve2_ct

/-- info: 'rind.aarch64.vg_chacha20_poly1305_open_sve2_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_chacha20_poly1305_open_sve2_ct] -/
#guard_msgs in
#print axioms vg_chacha20_poly1305_open_sve2_ct

/-- info: 'rind.aarch64.vg_aes_gcm_seal_with_powers_aes_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_aes_gcm_seal_with_powers_aes_ct] -/
#guard_msgs in
#print axioms vg_aes_gcm_seal_with_powers_aes_ct

/-- info: 'rind.aarch64.vg_aes_gcm_open_with_powers_aes_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_aes_gcm_open_with_powers_aes_ct] -/
#guard_msgs in
#print axioms vg_aes_gcm_open_with_powers_aes_ct

/-- info: 'rind.aarch64.vg_aes_gcm_store_powers_aes_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_aes_gcm_store_powers_aes_ct] -/
#guard_msgs in
#print axioms vg_aes_gcm_store_powers_aes_ct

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

/-- info: 'rind.aarch64.Radix16.recode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Radix16.recode

/-- info: 'rind.aarch64.RistrettoMul.mul_s2n' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated] -/
#guard_msgs in
#print axioms RistrettoMul.mul_s2n

/-- info: 'rind.aarch64.RistrettoMul.mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated] -/
#guard_msgs in
#print axioms RistrettoMul.mul

/-- info: 'rind.aarch64.P256.Swu.hash_to_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms P256.Swu.hash_to_key

/-- info: 'rind.aarch64.P384.Swu.hash_to_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms P384.Swu.hash_to_key

/-- info: 'rind.aarch64.P521.Swu.hash_to_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 compress_aligned_spec,
 p521_jadd_spec_generated,
 p521_jdouble_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms P521.Swu.hash_to_key

/-- info: 'rind.aarch64.P521.Swu.as_affine_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_inv_p521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_sqr_p521_spec_generated] -/
#guard_msgs in
#print axioms P521.Swu.as_affine_spec

/-- info: 'rind.aarch64.p521_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jscalarmul_spec] -/
#guard_msgs in
#print axioms p521_agree

/-- info: 'rind.aarch64.p521_shared_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p521_shared_secret

/-- info: 'rind.aarch64.p521_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_generate

/-- info: 'rind.aarch64.p521_from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_from_scalar

/-- info: 'rind.aarch64.p521_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_from_pkcs8

/-- info: 'rind.aarch64.p521_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_from_sec1

/-- info: 'rind.aarch64.p521_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p521_public_key

/-- info: 'rind.aarch64.ristretto255_from_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated] -/
#guard_msgs in
#print axioms ristretto255_from_bytes

/-- info: 'rind.aarch64.ristretto255_to_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated] -/
#guard_msgs in
#print axioms ristretto255_to_bytes

/-- info: 'rind.aarch64.ristretto255_mul_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mul_p25519_spec_generated,
 edwards25519_scalarmulbase_spec_generated] -/
#guard_msgs in
#print axioms ristretto255_mul_base

/-- info: 'rind.aarch64.ristretto255_from_uniform_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 edwards25519_epadd_spec_generated] -/
#guard_msgs in
#print axioms ristretto255_from_uniform_bytes

/-- info: 'rind.aarch64.ristretto255_hash_to_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mod_n25519_spec_generated,
 compress_aligned_spec,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms ristretto255_hash_to_scalar

/-- info: 'rind.aarch64.ristretto255_hash_to_group' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms ristretto255_hash_to_group

/-- info: 'rind.aarch64.P256.Swu.hash_to_curve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms P256.Swu.hash_to_curve

/-- info: 'rind.aarch64.P256.hash_to_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms P256.hash_to_scalar

/-- info: 'rind.aarch64.P384.Swu.hash_to_curve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms P384.Swu.hash_to_curve

/-- info: 'rind.aarch64.P384.hash_to_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 compress_aligned_spec,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms P384.hash_to_scalar

/-- info: 'rind.aarch64.P521.Swu.hash_to_curve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 compress_aligned_spec,
 p521_jadd_spec_generated,
 p521_jdouble_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms P521.Swu.hash_to_curve

/-- info: 'rind.aarch64.P521.hash_to_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mod_n521_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 compress_aligned_spec,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms P521.hash_to_scalar

/-- info: 'rind.aarch64.ristretto255_constants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ristretto255_constants

/-- info: 'rind.aarch64.sqrt_ratio_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sqrt_ratio_spec

/-- info: 'rind.aarch64.map_to_curve_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms map_to_curve_spec

/-- info: 'rind.aarch64.sum_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_spec

/-- info: 'rind.aarch64.affine_or_small_order_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affine_or_small_order_spec

/-- info: 'rind.aarch64.MlDsaCt.pointwise_acc_l4_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaCt.pointwise_acc_l4_ct

/-- info: 'rind.aarch64.MlDsaCt.pointwise_acc_l5_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaCt.pointwise_acc_l5_ct

/-- info: 'rind.aarch64.MlDsaCt.pointwise_acc_l7_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaCt.pointwise_acc_l7_ct

/-- info: 'rind.aarch64.MlDsaRoutines.decompose32_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 MlDsaRoutines.decompose32_axiom] -/
#guard_msgs in
#print axioms MlDsaRoutines.decompose32_spec

/-- info: 'rind.aarch64.MlDsaRoutines.decompose88_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 MlDsaRoutines.decompose88_axiom] -/
#guard_msgs in
#print axioms MlDsaRoutines.decompose88_spec

/-- info: 'rind.aarch64.MlDsaRoutines.useHint32_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 MlDsaRoutines.useHint32_axiom] -/
#guard_msgs in
#print axioms MlDsaRoutines.useHint32_spec

/-- info: 'rind.aarch64.MlDsaRoutines.useHint88_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 MlDsaRoutines.useHint88_axiom] -/
#guard_msgs in
#print axioms MlDsaRoutines.useHint88_spec

/-- info: 'rind.aarch64.MlDsaRoutines.pointwiseAcc_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom] -/
#guard_msgs in
#print axioms MlDsaRoutines.pointwiseAcc_spec

/-- info: 'rind.aarch64.MlDsaKeygen.keygen_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.rejEta2_axiom,
 MlDsaRoutines.rejEta4_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom] -/
#guard_msgs in
#print axioms MlDsaKeygen.keygen_44

/-- info: 'rind.aarch64.MlDsaKeygen.keygen_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.rejEta2_axiom,
 MlDsaRoutines.rejEta4_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom] -/
#guard_msgs in
#print axioms MlDsaKeygen.keygen_65

/-- info: 'rind.aarch64.MlDsaKeygen.keygen_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.rejEta2_axiom,
 MlDsaRoutines.rejEta4_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom] -/
#guard_msgs in
#print axioms MlDsaKeygen.keygen_87

/-- info: 'rind.aarch64.MlDsaKeyPair.from_seed_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.rejEta2_axiom,
 MlDsaRoutines.rejEta4_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_44

/-- info: 'rind.aarch64.MlDsaKeyPair.from_seed_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.rejEta2_axiom,
 MlDsaRoutines.rejEta4_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_65

/-- info: 'rind.aarch64.MlDsaKeyPair.from_seed_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.rejEta2_axiom,
 MlDsaRoutines.rejEta4_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_87

/-- info: 'rind.aarch64.MlDsaKeyPair.generate_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.rejEta2_axiom,
 MlDsaRoutines.rejEta4_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_44

/-- info: 'rind.aarch64.MlDsaKeyPair.generate_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.rejEta2_axiom,
 MlDsaRoutines.rejEta4_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_65

/-- info: 'rind.aarch64.MlDsaKeyPair.generate_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.rejEta2_axiom,
 MlDsaRoutines.rejEta4_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_87

/-- info: 'rind.aarch64.MlDsaKeyPair.from_seed_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.rejEta2_axiom,
 MlDsaRoutines.rejEta4_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_44_returns

/-- info: 'rind.aarch64.MlDsaKeyPair.from_seed_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.rejEta2_axiom,
 MlDsaRoutines.rejEta4_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_65_returns

/-- info: 'rind.aarch64.MlDsaKeyPair.from_seed_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.rejEta2_axiom,
 MlDsaRoutines.rejEta4_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_87_returns

/-- info: 'rind.aarch64.MlDsaKeyPair.generate_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.rejEta2_axiom,
 MlDsaRoutines.rejEta4_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_44_returns

/-- info: 'rind.aarch64.MlDsaKeyPair.generate_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.rejEta2_axiom,
 MlDsaRoutines.rejEta4_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_65_returns

/-- info: 'rind.aarch64.MlDsaKeyPair.generate_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.rejEta2_axiom,
 MlDsaRoutines.rejEta4_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_87_returns

/-- info: 'rind.aarch64.MlDsaLoad.from_secret_key_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_44

/-- info: 'rind.aarch64.MlDsaLoad.from_secret_key_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_65

/-- info: 'rind.aarch64.MlDsaLoad.from_secret_key_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_87

/-- info: 'rind.aarch64.MlDsaLoad.from_secret_key_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_44_returns

/-- info: 'rind.aarch64.MlDsaLoad.from_secret_key_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_65_returns

/-- info: 'rind.aarch64.MlDsaLoad.from_secret_key_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_87_returns

/-- info: 'rind.aarch64.MlDsaLoad.keyGen_loads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaLoad.keyGen_loads

/-- info: 'rind.der.decodeMlDsa_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.decodeMlDsa_der

/-- info: 'rind.der.ml_dsa_decode_pkcs8_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.ml_dsa_decode_pkcs8_spec

/-- info: 'rind.aarch64.MlDsaStream.wrong_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms MlDsaStream.wrong_length

/-- info: 'rind.aarch64.MlDsaStream.sign_mu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms MlDsaStream.sign_mu

/-- info: 'rind.aarch64.MlDsaStream.verify_mu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms MlDsaStream.verify_mu

/-- info: 'rind.aarch64.MlDsaStream.sign_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms MlDsaStream.sign_eq

/-- info: 'rind.aarch64.MlDsaStream.verify_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms MlDsaStream.verify_eq

/-- info: 'rind.aarch64.MlDsaPkcs8.from_pkcs8_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.rejEta2_axiom,
 MlDsaRoutines.rejEta4_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom] -/
#guard_msgs in
#print axioms MlDsaPkcs8.from_pkcs8_44

/-- info: 'rind.aarch64.MlDsaPkcs8.from_pkcs8_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.rejEta2_axiom,
 MlDsaRoutines.rejEta4_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom] -/
#guard_msgs in
#print axioms MlDsaPkcs8.from_pkcs8_65

/-- info: 'rind.aarch64.MlDsaPkcs8.from_pkcs8_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.rejEta2_axiom,
 MlDsaRoutines.rejEta4_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom] -/
#guard_msgs in
#print axioms MlDsaPkcs8.from_pkcs8_87

/-- info: 'rind.der.ml_dsa_decode_spki_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.ml_dsa_decode_spki_spec

/-- info: 'rind.der.decodeSpki_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.decodeSpki_der

/-- info: 'rind.aarch64.MlDsaSpki.from_spki_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms MlDsaSpki.from_spki_44

/-- info: 'rind.aarch64.MlDsaSpki.from_spki_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms MlDsaSpki.from_spki_65

/-- info: 'rind.aarch64.MlDsaSpki.from_spki_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms MlDsaSpki.from_spki_87

/-- info: 'rind.aarch64.MlDsaSpki.loads_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaSpki.loads_der

/-- info: 'rind.aarch64.MlDsaSpki.holds_verifies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaSpki.holds_verifies

/-- info: 'rind.aarch64.MlDsaSignFips.sign_mu_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.decompose32_axiom,
 MlDsaRoutines.decompose88_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_44

/-- info: 'rind.aarch64.MlDsaSignFips.sign_mu_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.decompose32_axiom,
 MlDsaRoutines.decompose88_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_65

/-- info: 'rind.aarch64.MlDsaSignFips.sign_mu_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.decompose32_axiom,
 MlDsaRoutines.decompose88_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_87

/-- info: 'rind.aarch64.MlDsaSignFips.sign_mu_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.decompose32_axiom,
 MlDsaRoutines.decompose88_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_44_returns

/-- info: 'rind.aarch64.MlDsaSignFips.sign_mu_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.decompose32_axiom,
 MlDsaRoutines.decompose88_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_65_returns

/-- info: 'rind.aarch64.MlDsaSignFips.sign_mu_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.decompose32_axiom,
 MlDsaRoutines.decompose88_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_87_returns

/-- info: 'rind.aarch64.MlDsaSignApi.sign_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.decompose32_axiom,
 MlDsaRoutines.decompose88_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_44

/-- info: 'rind.aarch64.MlDsaSignApi.sign_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.decompose32_axiom,
 MlDsaRoutines.decompose88_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_65

/-- info: 'rind.aarch64.MlDsaSignApi.sign_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.decompose32_axiom,
 MlDsaRoutines.decompose88_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_87

/-- info: 'rind.aarch64.MlDsaSignApi.sign_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.decompose32_axiom,
 MlDsaRoutines.decompose88_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_44_returns

/-- info: 'rind.aarch64.MlDsaSignApi.sign_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.decompose32_axiom,
 MlDsaRoutines.decompose88_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_65_returns

/-- info: 'rind.aarch64.MlDsaSignApi.sign_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.decompose32_axiom,
 MlDsaRoutines.decompose88_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_87_returns

/-- info: 'rind.aarch64.MlDsaVerifyFips.verify_mu_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom,
 MlDsaRoutines.useHint32_axiom,
 MlDsaRoutines.useHint88_axiom] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_mu_44

/-- info: 'rind.aarch64.MlDsaVerifyFips.verify_mu_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom,
 MlDsaRoutines.useHint32_axiom,
 MlDsaRoutines.useHint88_axiom] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_mu_65

/-- info: 'rind.aarch64.MlDsaVerifyFips.verify_mu_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom,
 MlDsaRoutines.useHint32_axiom,
 MlDsaRoutines.useHint88_axiom] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_mu_87

/-- info: 'rind.aarch64.MlDsaVerifyFips.verify_internal_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom,
 MlDsaRoutines.useHint32_axiom,
 MlDsaRoutines.useHint88_axiom] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_44

/-- info: 'rind.aarch64.MlDsaVerifyFips.verify_internal_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom,
 MlDsaRoutines.useHint32_axiom,
 MlDsaRoutines.useHint88_axiom] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_44_returns

/-- info: 'rind.aarch64.MlDsaVerifyFips.verify_internal_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom,
 MlDsaRoutines.useHint32_axiom,
 MlDsaRoutines.useHint88_axiom] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_65

/-- info: 'rind.aarch64.MlDsaVerifyFips.verify_internal_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom,
 MlDsaRoutines.useHint32_axiom,
 MlDsaRoutines.useHint88_axiom] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_65_returns

/-- info: 'rind.aarch64.MlDsaVerifyFips.verify_internal_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom,
 MlDsaRoutines.useHint32_axiom,
 MlDsaRoutines.useHint88_axiom] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_87

/-- info: 'rind.aarch64.MlDsaVerifyFips.verify_internal_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom,
 MlDsaRoutines.useHint32_axiom,
 MlDsaRoutines.useHint88_axiom] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_87_returns

/-- info: 'rind.aarch64.MlDsaApi.verify_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom,
 MlDsaRoutines.useHint32_axiom,
 MlDsaRoutines.useHint88_axiom] -/
#guard_msgs in
#print axioms MlDsaApi.verify_44

/-- info: 'rind.aarch64.MlDsaApi.verify_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom,
 MlDsaRoutines.useHint32_axiom,
 MlDsaRoutines.useHint88_axiom] -/
#guard_msgs in
#print axioms MlDsaApi.verify_44_returns

/-- info: 'rind.aarch64.MlDsaApi.verify_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom,
 MlDsaRoutines.useHint32_axiom,
 MlDsaRoutines.useHint88_axiom] -/
#guard_msgs in
#print axioms MlDsaApi.verify_65

/-- info: 'rind.aarch64.MlDsaApi.verify_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom,
 MlDsaRoutines.useHint32_axiom,
 MlDsaRoutines.useHint88_axiom] -/
#guard_msgs in
#print axioms MlDsaApi.verify_65_returns

/-- info: 'rind.aarch64.MlDsaApi.verify_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom,
 MlDsaRoutines.useHint32_axiom,
 MlDsaRoutines.useHint88_axiom] -/
#guard_msgs in
#print axioms MlDsaApi.verify_87

/-- info: 'rind.aarch64.MlDsaApi.verify_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom,
 MlDsaRoutines.useHint32_axiom,
 MlDsaRoutines.useHint88_axiom] -/
#guard_msgs in
#print axioms MlDsaApi.verify_87_returns

/-- info: 'rind.aarch64.MlDsaApi.new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms MlDsaApi.new_spec

/-- info: 'rind.aarch64.XWing.combiner_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms XWing.combiner_spec

/-- info: 'rind.aarch64.XWing.expand_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms XWing.expand_spec

/-- info: 'rind.aarch64.XWing.xwing_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_spec_generated,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms XWing.xwing_generate

/-- info: 'rind.aarch64.XWing.xwing_from_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_spec_generated,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms XWing.xwing_from_seed

/-- info: 'rind.aarch64.XWing.xwing_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XWing.xwing_public_key

/-- info: 'rind.aarch64.XWing.xwing_encapsulation_key_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XWing.xwing_encapsulation_key_bytes

/-- info: 'rind.aarch64.XWing.xwing_parse_encapsulation_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XWing.xwing_parse_encapsulation_key

/-- info: 'rind.aarch64.XWing.xwing_encapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519_spec_generated,
 curve25519_x25519base_spec_generated,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms XWing.xwing_encapsulate

/-- info: 'rind.aarch64.XWing.xwing_parse_ciphertext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XWing.xwing_parse_ciphertext

/-- info: 'rind.aarch64.XWing.xwing_decapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519_spec_generated,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms XWing.xwing_decapsulate

/-- info: 'rind.aarch64.mont_mul_spec' depends on axioms: [propext, Classical.choice, Quot.sound, mul_mont_spec] -/
#guard_msgs in
#print axioms mont_mul_spec

/-- info: 'rind.aarch64.mont_sqr_spec' depends on axioms: [propext, Classical.choice, Quot.sound, mul_mont_spec] -/
#guard_msgs in
#print axioms mont_sqr_spec

/-- info: 'rind.aarch64.mont_products' depends on axioms: [propext, Classical.choice, Quot.sound, mul_mont_spec] -/
#guard_msgs in
#print axioms mont_products

/-- info: 'rind.aarch64.SlhDsaApi.api_verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms SlhDsaApi.api_verify_spec

/-- info: 'rind.aarch64.SlhDsaSign.api_sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms SlhDsaSign.api_sign_spec

/-- info: 'rind.aarch64.SlhDsaSign.api_generate_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms SlhDsaSign.api_generate_spec

/-- info: 'rind.aarch64.SlhDsaSign.from_secret_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms SlhDsaSign.from_secret_key_spec

/-- info: 'rind.aarch64.XWingApi.keygen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom,
 MlKemRoutines.mlkem_tobytes_axiom,
 MlKemRoutines.mlkem_tomont_axiom] -/
#guard_msgs in
#print axioms XWingApi.keygen

/-- info: 'rind.aarch64.XWingApi.encapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519_spec_generated,
 curve25519_x25519base_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 vg_mlkem768_check_ek_spec,
 vg_mlkem768_encaps_spec,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_compress_d10_axiom,
 MlKemRoutines.mlkem_compress_d11_axiom,
 MlKemRoutines.mlkem_compress_d4_axiom,
 MlKemRoutines.mlkem_compress_d5_axiom,
 MlKemRoutines.mlkem_intt_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom,
 MlKemRoutines.mlkem_tobytes_axiom] -/
#guard_msgs in
#print axioms XWingApi.encapsulate

/-- info: 'rind.aarch64.XWingApi.decapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 curve25519_x25519_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_compress_d10_axiom,
 MlKemRoutines.mlkem_compress_d11_axiom,
 MlKemRoutines.mlkem_compress_d4_axiom,
 MlKemRoutines.mlkem_compress_d5_axiom,
 MlKemRoutines.mlkem_intt_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom] -/
#guard_msgs in
#print axioms XWingApi.decapsulate

/-- info: 'rind.aarch64.XWingApi.from_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom,
 MlKemRoutines.mlkem_tobytes_axiom,
 MlKemRoutines.mlkem_tomont_axiom] -/
#guard_msgs in
#print axioms XWingApi.from_seed

/-- info: 'rind.aarch64.XWingApi.parse_encapsulation_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 vg_mlkem768_check_ek_spec,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom,
 MlKemRoutines.mlkem_tobytes_axiom] -/
#guard_msgs in
#print axioms XWingApi.parse_encapsulation_key

/-- info: 'rind.aarch64.XWingApi.from_seed_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom,
 MlKemRoutines.mlkem_tobytes_axiom,
 MlKemRoutines.mlkem_tomont_axiom] -/
#guard_msgs in
#print axioms XWingApi.from_seed_panic_free

/-- info: 'rind.aarch64.XWingApi.encapsulation_key_new_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 vg_mlkem768_check_ek_spec,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom,
 MlKemRoutines.mlkem_tobytes_axiom] -/
#guard_msgs in
#print axioms XWingApi.encapsulation_key_new_panic_free

/-- info: 'rind.aarch64.XWingApi.decapsulate_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 curve25519_x25519_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_compress_d10_axiom,
 MlKemRoutines.mlkem_compress_d11_axiom,
 MlKemRoutines.mlkem_compress_d4_axiom,
 MlKemRoutines.mlkem_compress_d5_axiom,
 MlKemRoutines.mlkem_intt_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom] -/
#guard_msgs in
#print axioms XWingApi.decapsulate_panic_free

/-- info: 'rind.aarch64.XWingApi.vgKeyPairChecks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XWingApi.vgKeyPairChecks

/-- info: 'rind.aarch64.XWingApi.vgEncapsChecks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XWingApi.vgEncapsChecks

/-! Panic freedom: each hostile-input entry point's `PanicFree` corollary,
which rests on its total-correctness theorem's axioms and nothing more. -/

/-- info: 'rind.aarch64.p256_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmulbase_spec,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_from_pkcs8_panic_free

/-- info: 'rind.aarch64.p256_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmulbase_spec,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_from_sec1_panic_free

/-- info: 'rind.aarch64.p384_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_from_pkcs8_panic_free

/-- info: 'rind.aarch64.p384_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_from_sec1_panic_free

/-- info: 'rind.aarch64.p521_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_from_pkcs8_panic_free

/-- info: 'rind.aarch64.p521_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_from_sec1_panic_free

/-- info: 'rind.aarch64.p256_ecdsa_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmulbase_spec,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_from_pkcs8_panic_free

/-- info: 'rind.aarch64.p256_ecdsa_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmulbase_spec,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_from_sec1_panic_free

/-- info: 'rind.aarch64.p384_ecdsa_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_from_pkcs8_panic_free

/-- info: 'rind.aarch64.p384_ecdsa_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_from_sec1_panic_free

/-- info: 'rind.aarch64.p521_ecdsa_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_from_pkcs8_panic_free

/-- info: 'rind.aarch64.p521_ecdsa_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_from_sec1_panic_free

/-- info: 'rind.aarch64.p256_ecdsa_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 vg_p256_verify_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_verify_panic_free

/-- info: 'rind.aarch64.p256_ecdsa_verify_asn1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 vg_p256_verify_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_verify_asn1_panic_free

/-- info: 'rind.aarch64.p384_ecdsa_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_verify_spec,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_verify_panic_free

/-- info: 'rind.aarch64.p384_ecdsa_verify_asn1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_verify_spec,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_verify_asn1_panic_free

/-- info: 'rind.aarch64.p521_ecdsa_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 compress_aligned_spec,
 p521_jadd_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms p521_ecdsa_verify_panic_free

/-- info: 'rind.aarch64.p521_ecdsa_verify_asn1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 compress_aligned_spec,
 p521_jadd_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms p521_ecdsa_verify_asn1_panic_free

/-- info: 'rind.aarch64.ed25519_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_neg_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms ed25519_verify_panic_free

/-- info: 'rind.aarch64.x25519_agree_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_eq_spec_generated,
 curve25519_x25519_spec_generated] -/
#guard_msgs in
#print axioms x25519_agree_panic_free

/-- info: 'rind.aarch64.p256_agree_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmul_spec_generated,
 vg_p256_ecdh_spec] -/
#guard_msgs in
#print axioms p256_agree_panic_free

/-- info: 'rind.aarch64.p384_agree_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjscalarmul_spec_generated] -/
#guard_msgs in
#print axioms p384_agree_panic_free

/-- info: 'rind.aarch64.p521_agree_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jscalarmul_spec] -/
#guard_msgs in
#print axioms p521_agree_panic_free

/-- info: 'rind.aarch64.aes_gcm_open_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes128_gcm_dec_alt_spec,
 aes128_gcm_dec_spec,
 aes128_gcm_enc_alt_spec,
 aes128_gcm_enc_spec,
 aes256_gcm_dec_alt_spec,
 aes256_gcm_dec_spec,
 aes256_gcm_enc_alt_spec,
 aes256_gcm_enc_spec,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 vg_aes_gcm_open_with_powers_aes_spec,
 vg_aes_gcm_store_powers_aes_spec] -/
#guard_msgs in
#print axioms aes_gcm_open_panic_free

/-- info: 'rind.aarch64.aes_gcm_open_separate_tag_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes128_gcm_dec_alt_spec,
 aes128_gcm_dec_spec,
 aes128_gcm_enc_alt_spec,
 aes128_gcm_enc_spec,
 aes256_gcm_dec_alt_spec,
 aes256_gcm_dec_spec,
 aes256_gcm_enc_alt_spec,
 aes256_gcm_enc_spec,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 vg_aes_gcm_open_with_powers_aes_spec,
 vg_aes_gcm_store_powers_aes_spec] -/
#guard_msgs in
#print axioms aes_gcm_open_separate_tag_panic_free

/-- info: 'rind.aarch64.gcm_key_open_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes128_gcm_dec_alt_spec,
 aes128_gcm_dec_spec,
 aes128_gcm_enc_alt_spec,
 aes128_gcm_enc_spec,
 aes256_gcm_dec_alt_spec,
 aes256_gcm_dec_spec,
 aes256_gcm_enc_alt_spec,
 aes256_gcm_enc_spec,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 vg_aes_gcm_open_with_powers_aes_spec,
 vg_aes_gcm_store_powers_aes_spec] -/
#guard_msgs in
#print axioms gcm_key_open_panic_free

/-- info: 'rind.aarch64.gcm_key_open_separate_tag_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes128_gcm_dec_alt_spec,
 aes128_gcm_dec_spec,
 aes128_gcm_enc_alt_spec,
 aes128_gcm_enc_spec,
 aes256_gcm_dec_alt_spec,
 aes256_gcm_dec_spec,
 aes256_gcm_enc_alt_spec,
 aes256_gcm_enc_spec,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 vg_aes_gcm_open_with_powers_aes_spec,
 vg_aes_gcm_store_powers_aes_spec] -/
#guard_msgs in
#print axioms gcm_key_open_separate_tag_panic_free

/-- info: 'rind.aarch64.chacha20_poly1305_open_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_open_panic_free

/-- info: 'rind.aarch64.chacha20_poly1305_open_separate_tag_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_open_separate_tag_panic_free

/-- info: 'rind.aarch64.randomized_nonce_key_open_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms randomized_nonce_key_open_panic_free

/-- info: 'rind.aarch64.kek_unwrap_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated] -/
#guard_msgs in
#print axioms kek_unwrap_panic_free

/-- info: 'rind.aarch64.mlkem_ciphertext_new_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mlkem_ciphertext_new_panic_free

/-- info: 'rind.aarch64.mlkem_encapsulation_key_new_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 vg_mlkem768_check_ek_spec,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom,
 MlKemRoutines.mlkem_tobytes_axiom] -/
#guard_msgs in
#print axioms mlkem_encapsulation_key_new_panic_free

/-- info: 'rind.aarch64.mlkem_decapsulation_key_new_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom,
 MlKemRoutines.mlkem_tobytes_axiom] -/
#guard_msgs in
#print axioms mlkem_decapsulation_key_new_panic_free

/-- info: 'rind.aarch64.mlkem_decapsulate_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_compress_d10_axiom,
 MlKemRoutines.mlkem_compress_d11_axiom,
 MlKemRoutines.mlkem_compress_d4_axiom,
 MlKemRoutines.mlkem_compress_d5_axiom,
 MlKemRoutines.mlkem_intt_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom] -/
#guard_msgs in
#print axioms mlkem_decapsulate_panic_free

/-- info: 'rind.aarch64.xwing_ciphertext_new_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms xwing_ciphertext_new_panic_free

/-- info: 'rind.aarch64.xwing_encapsulation_key_new_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms xwing_encapsulation_key_new_panic_free

/-- info: 'rind.aarch64.xwing_decapsulate_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519_spec_generated,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms xwing_decapsulate_panic_free

/-- info: 'rind.aarch64.mldsa_public_key_new_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms mldsa_public_key_new_panic_free

/-- info: 'rind.aarch64.mldsa_public_key_from_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms mldsa_public_key_from_spki_panic_free

/-- info: 'rind.aarch64.mldsa44_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom,
 MlDsaRoutines.useHint32_axiom,
 MlDsaRoutines.useHint88_axiom] -/
#guard_msgs in
#print axioms mldsa44_verify_panic_free

/-- info: 'rind.aarch64.mldsa65_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom,
 MlDsaRoutines.useHint32_axiom,
 MlDsaRoutines.useHint88_axiom] -/
#guard_msgs in
#print axioms mldsa65_verify_panic_free

/-- info: 'rind.aarch64.mldsa87_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom,
 MlDsaRoutines.useHint32_axiom,
 MlDsaRoutines.useHint88_axiom] -/
#guard_msgs in
#print axioms mldsa87_verify_panic_free

/-- info: 'rind.aarch64.mldsa44_from_secret_key_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom] -/
#guard_msgs in
#print axioms mldsa44_from_secret_key_panic_free

/-- info: 'rind.aarch64.mldsa65_from_secret_key_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom] -/
#guard_msgs in
#print axioms mldsa65_from_secret_key_panic_free

/-- info: 'rind.aarch64.mldsa87_from_secret_key_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.rejUniform_unchecked_axiom] -/
#guard_msgs in
#print axioms mldsa87_from_secret_key_panic_free

/-- info: 'rind.aarch64.slhdsa_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 sha3_keccak2_f1600_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak4_f1600_spec,
 sha3_keccak_f1600_alt2_spec,
 sha3_keccak_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 vg_sha512_compress_sha512_spec] -/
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

/-- info: 'rind.aarch64.md5_digest_api_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms md5_digest_api_spec

/-- info: 'rind.aarch64.md5_context_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms md5_context_spec
