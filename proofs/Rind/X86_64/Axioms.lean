module
import Rind.HypothesisWitness
public import Rind.X86_64.ChaCha20Poly1305Audit
public import Rind.X86_64.ChaCha20Audit
public import Rind.X86_64.VgHmacAudit
public import Rind.X86_64.P384SignatureAudit
public import Rind.X86_64.Sha2Audit
import all Rind.FunsExternal
import all Rind.X86_64.FunsExternal
import all Rind.X86_64.Rsa.AssemblyExternal
public import Rind.X86_64.AssemblyWitnesses
public import Rind.X86_64.AnyKeyWitness
public import Rind.X86_64.ChaChaApiWitnesses
public import Rind.X86_64.MlDsaWitnesses
public import Rind.X86_64.MlDsaApiWitnesses
public import Rind.X86_64.SlhDsaWitnesses
public import Rind.X86_64.MlKemAvx2Witnesses
public import Rind.X86_64.EcdsaPublicWitnesses
public import Rind.X86_64.AgreementWitnesses
public import Rind.X86_64.ChaChaDispatchWitnesses
public import Rind.X86_64.Ed25519Witnesses
public import Rind.X86_64.GcmWitnesses
public import Rind.X86_64.KwWitnesses
public import Rind.X86_64.AesWitnesses
public import Rind.X86_64.Ssse3Witnesses
public import Rind.SpecWitnesses
public import Rind.X86_64.DispatchWitnesses
public import Rind.X86_64.MlKemWitnesses
public import Rind.X86_64.RsaWitnesses
public import Rind.X86_64.RngWitnesses
public import Rind.X86_64.ChaChaWitnesses
public import Rind.X86_64.HashWitnesses
public import Rind.X86_64.KdfWitnesses
public import Rind.X86_64.HpkeWitnesses
public import Rind.X86_64.MlKemApiWitnesses
public import Rind.X86_64.Sha3Witnesses
public import Rind.X86_64.XWingWitnesses
public import Rind.X86_64.ShakeWitnesses
import all Rind.X86_64.AesOps.FunsExternal
import all Rind.X86_64.Aes.FunsExternal
import all Rind.X86_64.ChaCha20.FunsExternal
import Rind.X86_64.Generated.Sha256Avx
import Rind.X86_64.Generated.Sha256Nohw
import Rind.X86_64.Generated.Sha256Ssse3
import Rind.X86_64.Generated.Sha512Nohw
import Rind.BvAxioms
-- Inspect the private bv_decide declarations behind the exported proofs.
import all Rind.Aes
import all Rind.AesInverse
import all Rind.AesRoundtrip
import all Rind.Argon2Avx2.Mixing
import all Rind.Argon2Avx2.Rounds
import all Rind.X86_64.Argon2Avx2Stack
import all Rind.Argon2Avx512.Mixing
import all Rind.Argon2Avx512.Rounds
import all Rind.Argon2Avx512.Permutation
import all Rind.X86_64.Argon2Avx512Stack
import all Rind.Argon2Ssse3.Mixing
import all Rind.Argon2Ssse3.Round
import all Rind.Argon2Ssse3.Block
import all Rind.X86_64.Argon2Ssse3Stack
import all Rind.X86_64.AesNohw
import all Rind.X86_64.AesNohwCtr
import all Rind.X86_64.AesNohwKey
import all Rind.X86_64.AesNohwLanes
import all Rind.X86_64.AesNohwRound
import all Rind.X86_64.GhashFold
import all Rind.X86_64.GhashNohw
import all Rind.X86_64.GhashSsse3
import all Rind.X86_64.GhashSsse3Product
import all Rind.X86_64.GhashSsse3Reduce
import all Rind.X86_64.GhashSsse3Table
import all Rind.X86_64.GhashWide
import all Rind.X86_64.VpaesBasis
import all Rind.X86_64.VpaesCipher
import all Rind.X86_64.VpaesCtr
import all Rind.X86_64.VpaesHelpers
import all Rind.X86_64.VpaesKeys
import all Rind.X86_64.VpaesRound
public import Rind.X86_64.AesGcmComposed
public import Rind.X86_64.AesNohwCbc
public import Rind.X86_64.AesNohwKey
import Rind.X86_64.Generated.CompareBytes
import Rind.X86_64.Generated.S2nBignum
import Rind.X86_64.Generated.S2nMlDsa
import Rind.X86_64.Generated.S2nMlKem
import Rind.X86_64.Generated.S2nSha3
import Rind.X86_64.Generated.S2nAes
import Rind.X86_64.Generated.ChaCha20Ssse3
public import Rind.X86_64.Argon2
public import Rind.X86_64.Md5
public import Rind.X86_64.PanicFree
public import Rind.X86_64.X25519Agreement
public import Rind.X86_64.P256Agree
public import Rind.X86_64.P256
public import Rind.X86_64.P256Base
public import Rind.X86_64.P384
public import Rind.X86_64.P384Keygen
public import Rind.X86_64.P521
public import Rind.X86_64.P521Keygen
public import Rind.X86_64.P256AgreementKeyLoad
public import Rind.X86_64.P384AgreementKeyLoad
public import Rind.X86_64.P521AgreementKeyLoad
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
public import Rind.X86_64.HkdfAes
public import Rind.X86_64.HpkeConstructors
public import Rind.X86_64.Ed25519
public import Rind.X86_64.Ed25519Ifma
public import Rind.X86_64.Ed25519AvxIfma
public import Rind.X86_64.Ed25519Verify
public import Rind.X86_64.RsaDispatch
public import Rind.X86_64.RsaPrivate
public import Rind.X86_64.RsaPrivKey
public import Rind.X86_64.RsaLoad
public import Rind.X86_64.Sha3
public import Rind.X86_64.AesKw
public import Rind.X86_64.AesModesApi
public import Rind.X86_64.VaesApi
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
public import Rind.X86_64.VpaesCt
public import Rind.X86_64.VpaesModesFfi
public import Rind.X86_64.GhashSsse3Ffi
public import Rind.X86_64.MlKemGeneric
public import Rind.X86_64.MlKemPortable
public import Rind.X86_64.MlKemPortableBytes
public import Rind.X86_64.MlDsaPortable
public import Rind.X86_64.VgMlKem768Ct
public import Rind.X86_64.VgMlKem768Scrub
public import Rind.X86_64.VgP256Ct
public import Rind.X86_64.VgAesGcmCt
public import Rind.X86_64.VgChaCha20Ct
public import Rind.X86_64.VgPoly1305Ct
public import Rind.X86_64.VgChaCha20Poly1305Ct
public import Rind.X86_64.VgCurve25519Ct
public import Rind.X86_64.VgHmacCt
public import Rind.X86_64.VgP384Ct
public import Rind.X86_64.VgRsaCt
public import Rind.X86_64.MlKemCbd
public import Rind.X86_64.MlKemRoutines
public import Rind.X86_64.MlKemApi
public import Rind.X86_64.MlKemSample8x
public import Rind.X86_64.XWingApi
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
set_option rind.requireWitness true
open rind.x86_64

/-!
The HOL Light contracts below are theorems derived from the axioms in
`Rind.X86_64.Generated`. The dependency lists name the generated
axioms. They include s2n-bignum's contracts
in `Rind.X86_64.S2nBignum` and its family modules for X25519, P-256 key generation, ECDH, and
ECDSA, P-384, Ed25519, RSA verification, signing, key loading, and the
private operation, and the Keccak-f of SHA-3 and ML-KEM's SHAKE; for the SHA-512
family, for HMAC, HKDF,
and PBKDF2, which cover SHA-384 and SHA-512, and for Ed25519's hashes, aws-lc's
AVX routine's in `Rind.X86_64.AwsLc` and rind's HOL Light proof there of
OpenSSL's AVX2 routine, and the scalar routine from `Rind.X86_64.Sha2Proof`; for SHA-256, which the theorems over every HMAC algorithm cover,
rind's HOL Light proofs of its routines for the SHA extensions in
`Rind.X86_64.Sha256Shaext` and of OpenSSL's AVX2 routine in
`Rind.X86_64.ShaBlocks` and the AVX, SSSE3 and scalar routines from
`Rind.X86_64.Sha2Proof`; Vale's in
`Rind.X86_64.ValeAesGcm` for AES-GCM, with, on CPUs with VAES, rind's Lean
proofs of its copies of BoringSSL's update kernels in `Rind.X86_64.VaesUpdate`
and, on Zen 5, pyca/verified-garbage's of its routines in
`Rind.X86_64.VgAesGcm`, the generated applications of `sysv_x86_64_call.rsamont` in `Rind.X86_64.Generated`
from rind's Lean proofs of `bn_mul_mont_nohw` for scalar RSA Montgomery products,
`bn_mul4x_mont` and `bn_mulx4x_mont` for the 4x products and of
`bn_sqrx8x_mont` and `bn_sqr8x_mont` for the 8x squares, the generated contracts
of the Lean comparison proofs in `Rind.X86_64.CompareAsm`, used by
`Rind.X86_64.CtEqual` for HMAC's and PBKDF2's
`verify`, AES-GCM's tag check, ChaCha20-Poly1305's one-pass tag check,
RSASSA-PSS's hash compare, and key wrap's `unwrap` and
`unwrap_padded` checks, and its HOL Light proofs of aws-lc's AES-NI routines
in `Rind.X86_64.AesModesLow` for AES-CTR and AES-CBC; for RSA's public
operation on AVX-512 IFMA, which
verification and the private operation's fault check run,
pyca/verified-garbage's Lean proof of its routine, which
`Rind.X86_64.VgRsa` uses; for ChaCha20's `apply_keystream`, the registered
executions of pyca/verified-garbage's routines, which
`Rind.X86_64.ChaCha20Audit` applies through `sysv_x86_64_call.vgchacha20`, with rind's Lean proof of
aws-lc's SSSE3 routine in `Rind.X86_64.ChaCha20Ssse3Proof` through its
generated binding in `Rind.X86_64.Generated.ChaCha20Ssse3`, for X25519 and Ed25519 on
AVX-512 IFMA in `Rind.X86_64.VgCurve25519`, and with AVX-IFMA alone, for
X25519's ladder and Ed25519 verification of a loaded key, rind's re-encoding
of those in `Rind.X86_64.AvxIfmaCurve25519`, and for P-256's public key, ECDH,
and ECDSA verification in `Rind.X86_64.VgP256`, and for P-384's `d·G`,
which key generation and each ECDSA signature's nonce point take, and its
ECDSA verification, in `Rind.X86_64.VgP384`; for
ML-KEM's AVX2 polynomial routines, s2n-bignum's and mlkem-native's contracts
in `Rind.X86_64.MlKemRoutines`; for
ML-DSA's AVX2 NTTs, reduction, decomposition, hint use, norm check,
`z` unpacking, and rejection sampling, s2n-bignum's contracts, and for its
pointwise product and multiply-accumulates `sysv_x86_64_call.mldsa` for rind's
Lean proofs in `Rind.X86_64.MlDsaRoutines`.
The assembly leakage theorems in the `Vg*Ct` modules and the scrubbing
theorems in `VgMlKem768Scrub` follow from VG’s checked registrations.
Eight-way SHA-256 compression uses the `bv_decide` compiled-checker axioms
pinned below.
Ed25519 verification uses the generic Straus multi-scalar multiplication over
s2n-bignum's point routines, proven in `Rind.X86_64.Ed25519Msm`.
ChaCha20-Poly1305's one pass takes the feature and entry checks in
`RunsSeal` and `RunsOpen`. For AVX-512 IFMA,
`Rind.X86_64.ChaCha20Poly1305Audit` applies the registered executions
through `sysv_x86_64_call.vgchacha20poly1305`. Where `check_seal` or `check_open` declines IFMA
and SSE4.1 is available, `one_pass_abi` applies `sysv_x86_64_call.chacha20poly1305`
with the AAD object bound and the message counter limit to the selected theorem from
`Rind.X86_64.ChaCha20Poly1305Correct`. Its lane identities use the
`bv_decide` certificates below. The AEAD API takes `Seals` and `Opens`,
which `seals` and `opens` discharge for this dispatch.
The separate-pass theorems
`seals_separate` and `opens_separate` take `RunsCipher`, and `SealsSeparately`
or `OpensSeparately`, and prove Graviola's scalar Poly1305 they run. Both depend on the ChaCha20 cipher's ABI rule, and open also on
the constant-time compares. None of these hypotheses states an axiom. ChaCha20's
`apply_keystream` takes the hypothesis `LinuxBuild`, which no axiom states
either, where `new` picks no VG routine and finds SSSE3, since the Lean proof
of the SSSE3 routine covers the `x86_64-unknown-linux-gnu` object. RSA's `mont_products` needs
`LinuxBuild` on CPUs with BMI2 and ADX for `bn_mulx4x_mont` alone.
`admin/apple-bytes` checks the other Montgomery routines and the AES-CTR
and AES-CBC routines against Apple's build.
`Rind.X86_64.KeccakRows` takes rind's eight-way Keccak-f, which SHA-3's and
SHAKE's theorems take on AVX-512, from its assembly's proof, and
`Rind.X86_64.Shake4xAvx2` and `Rind.X86_64.Shake8Avx512` SLH-DSA's four- and
eight-way SHAKE256 from the same blocks'.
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
otherwise. The generator tables' point selects and RSA's table gather
use `Rind.X86_64.CopyRow` through `sysv_x86_64_call.copyrow` on AVX2 and
s2n-bignum's scalar row copy elsewhere. P-256's generator multiplication also rests
on `p256_point_add_affine_spec` in `Rind.X86_64.S2nNist`, which dispatches
between the two Lean-proved mixed additions in `Rind.X86_64.AffineProof`.
X-Wing's construction rests on X25519's and SHA-3's axioms and the hand
model in `Rind.X86_64.XWingModel`; it takes ML-KEM-768's operations as
contracts, hypotheses no axiom states. `XWingApi` discharges them with
the ML-KEM proofs above, including both VG selectors and the fallback.
ML-DSA's key generation, signing, expanded private key loading, and
verification use the AVX2 probe in `RunsSha3`. Its result selects the AVX2
routines or portable Rust in natural order. Key generation rests on SHA-3's
axioms and those routines' in `Rind.X86_64.MlDsaRoutines`, `Mcdt::enter`
returning, and `IsSet`; its key pair API also on the entry guard returning,
on `Rind.ReuseCache`'s hand model of the expansion cache, and the `Params` impl's `keygen` (`IsKeygen`), which the macro
`Rind.X86_64.MlDsaApi` quotes writes. The random draw `KeyPair::generate`
expands is a hypothesis, outside the functional spec. Verification rests
also on SHA-3's axioms and on `Rind.ReuseCache`'s hand model of the key's
expansion cache, requires any cached expansion to match the key
(`Owned`), which loading the key establishes, and takes as hypotheses, which no axiom states,
that the entry guard and
`Mcdt::enter`, which sets the MXCSR mitigation, return, and what the
parameter set's `Params` impl is (`IsSet`, `IsImpl`), a hand model of the
macro `Rind.X86_64.MlDsaApi` quotes, which `admin/prove` fails on when the
macro changes.
`Rind.X86_64.Sha256x8Proof` proves the eight-way SHA-256 compression's
assembly on the unaudited RindIsa model, and `sysv_x86_64_call.sha256x8`
applies it.
SLH-DSA's key generation, signing, private key loading, and verification,
for every parameter set, rest on SHA-256's, the SHA-512 family's, and SHA-3's
axioms above and `sysv_x86_64_call.sha256x8`. They
take as hypotheses, which no axiom states, that each hash's dispatch runs
those routines (`Sha256Blocks`, `RunsSha512`, `RunsSha3`), that the entry
guard returns, what the parameter set's `Params` impl is (`Consts`,
`IsBytes`), since Aeneas cannot translate it, and that the eight-way SHA-256
finish's CPU checks return (`Glue`). Aeneas translates the SHAKE dispatch,
both batch adapters and their kernels, and the eight-way SHA-256 finish. The random draws
`KeyPair::generate` and `KeyPair::sign` take are hypotheses, outside the
functional spec.
MD5's digest API rests on no axiom, only on `Rind.Hide`'s hand model of
the optimiser barrier its steps run; `RunsMd5`, its hypothesis, states only
its entry checks.
A change here is a
change to the trust base.
-/

/-! The bitsliced key expansion, cipher, CTR and CBC proofs cover the
translated Rust with Lean's axioms and the compiled certificate checker for
bit identities. The mode proofs consume the key and GHASH contracts that setup
establishes. The GCM iterators are the quoted models in `AesGcmModel`.
For SSSE3, Aeneas translates
the Rust wrappers down to the opaque assembly calls in `VpaesModel`. The seven System V bindings below connect opaque
calls to checked assembly and expose only their buffers and return values. -/

/-- info: rind.x86_64.witness.nohwNew witnesses rind.x86_64.low.x86_64.aes_nohw.new_spec; outside facts: [] -/
#guard_msgs in
#check_witness low.x86_64.aes_nohw.new_spec using witness.nohwNew
#bv_axioms low.x86_64.aes_nohw.new_spec

/-- info: rind.x86_64.witness.nohwEncrypt witnesses rind.x86_64.low.x86_64.aes_nohw.KeyIs.encrypt; outside facts: [] -/
#guard_msgs in
#check_witness low.x86_64.aes_nohw.KeyIs.encrypt using witness.nohwEncrypt
#bv_axioms low.x86_64.aes_nohw.KeyIs.encrypt

/-- info: rind.x86_64.witness.nohwDecrypt witnesses rind.x86_64.low.x86_64.aes_nohw.KeyIs.decrypt; outside facts: [] -/
#guard_msgs in
#check_witness low.x86_64.aes_nohw.KeyIs.decrypt using witness.nohwDecrypt
#bv_axioms low.x86_64.aes_nohw.KeyIs.decrypt

/-- info: rind.x86_64.witness.nohwCbcEncrypt witnesses rind.x86_64.low.x86_64.aes_nohw.KeyIs.cbc_encrypt; outside facts: [] -/
#guard_msgs in
#check_witness low.x86_64.aes_nohw.KeyIs.cbc_encrypt using witness.nohwCbcEncrypt
#bv_axioms low.x86_64.aes_nohw.KeyIs.cbc_encrypt

/-- info: rind.x86_64.witness.nohwCbcDecrypt witnesses rind.x86_64.low.x86_64.aes_nohw.KeyIs.cbc_decrypt; outside facts: [] -/
#guard_msgs in
#check_witness low.x86_64.aes_nohw.KeyIs.cbc_decrypt using witness.nohwCbcDecrypt
#bv_axioms low.x86_64.aes_nohw.KeyIs.cbc_decrypt

/-- info: rind.x86_64.witness.nohwCtr witnesses rind.x86_64.nohw_ctr_apply_spec; outside facts: [] -/
#guard_msgs in
#check_witness nohw_ctr_apply_spec using witness.nohwCtr
#bv_axioms nohw_ctr_apply_spec

/-- info: rind.x86_64.witness.gcmMulWide witnesses rind.x86_64.gcm_mul64_wide_spec; outside facts: [] -/
#guard_msgs in
#check_witness gcm_mul64_wide_spec using witness.gcmMulWide
#bv_axioms gcm_mul64_wide_spec

/-- info: rind.x86_64.witness.integerTable witnesses rind.x86_64.integer.table_new_spec; outside facts: [] -/
#guard_msgs in
#check_witness integer.table_new_spec using witness.integerTable
#bv_axioms integer.table_new_spec

/-- info: rind.x86_64.witness.integerGhash witnesses rind.x86_64.integer.ghash_spec; outside facts: [] -/
#guard_msgs in
#check_witness integer.ghash_spec using witness.integerGhash
#bv_axioms integer.ghash_spec

/-- info: rind.x86_64.witness.ssse3.table_new_spec witnesses rind.x86_64.ssse3.table_new_spec; outside facts: [∃ ss,
   low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok (some ss)] -/
#guard_msgs in
#check_witness ssse3.table_new_spec using witness.ssse3.table_new_spec
#bv_axioms ssse3.table_new_spec

/-- info: rind.x86_64.witness.ssse3.rows_spec witnesses rind.x86_64.ssse3.TableFor.rows; outside facts: [∃ ss,
   low.x86_64.cpu.HaveSsse3.check =
     Aeneas.Std.Result.ok
       (some
         ss)]; additional axioms: [_private.Rind.X86_64.GhashSsse3Table.0.rind.x86_64.ssse3.times_x_spec._native.bv_decide.ax_1_20,
 _private.Rind.X86_64.GhashSsse3Table.0.rind.x86_64.ssse3.xor_spec._native.bv_decide.ax_1_17] -/
#guard_msgs in
#check_witness ssse3.TableFor.rows using witness.ssse3.rows_spec with [
  rind.x86_64.ssse3.times_x_spec._native.bv_decide.ax_1_20,
  rind.x86_64.ssse3.xor_spec._native.bv_decide.ax_1_17]
#bv_axioms ssse3.TableFor.rows

/-- info: rind.x86_64.witness.ssse3.product_spec witnesses rind.x86_64.ssse3.product_spec; outside facts: [] -/
#guard_msgs in
#check_witness ssse3.product_spec using witness.ssse3.product_spec
#bv_axioms ssse3.product_spec

/-- info: rind.x86_64.witness.ssse3.ghash_spec witnesses rind.x86_64.ssse3.ghash_spec; outside facts: [] -/
#guard_msgs in
#check_witness ssse3.ghash_spec using witness.ssse3.ghash_spec
#bv_axioms ssse3.ghash_spec

/-- info: rind.x86_64.witness.ssse3.new_hashes witnesses rind.x86_64.ssse3.new_hashes; outside facts: [∃ ss,
   low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok (some ss)] -/
#guard_msgs in
#check_witness ssse3.new_hashes using witness.ssse3.new_hashes
#bv_axioms ssse3.new_hashes sysv_x86_64_call.ghash

/-- info: rind.x86_64.witness.ssse3.hashes witnesses rind.x86_64.ssse3_hashes; outside facts: [∃ ss,
   low.x86_64.cpu.HaveSsse3.check =
     Aeneas.Std.Result.ok
       (some
         ss)]; additional axioms: [rind.x86_64.sysv_x86_64_call.ghash,
 _private.Rind.X86_64.GhashSsse3.0.rind.x86_64.ssse3.mask_high._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.GhashSsse3.0.rind.x86_64.ssse3.round_len._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Product.0.rind.x86_64.ssse3.advance_xor._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Product.0.rind.x86_64.ssse3.rows_top._native.bv_decide.ax_1_14,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.advance_eight._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.advance_low._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.fold_row._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.high_eq._native.bv_decide.ax_1_17,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.reduce_eq._native.bv_decide.ax_1_17,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_15,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_20,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_25,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_30,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_eq._native.bv_decide.ax_1_17,
 _private.Rind.X86_64.GhashSsse3Table.0.rind.x86_64.ssse3.times_x_spec._native.bv_decide.ax_1_20,
 _private.Rind.X86_64.GhashSsse3Table.0.rind.x86_64.ssse3.xor_spec._native.bv_decide.ax_1_17] -/
#guard_msgs in
#check_witness ssse3_hashes using witness.ssse3.hashes with [
  rind.x86_64.ssse3.mask_high._native.bv_decide.ax_1_7,
  rind.x86_64.ssse3.round_len._native.bv_decide.ax_1_5,
  rind.x86_64.ssse3.advance_xor._native.bv_decide.ax_1_5,
  rind.x86_64.ssse3.rows_top._native.bv_decide.ax_1_14,
  rind.x86_64.ssse3.advance_eight._native.bv_decide.ax_1_5,
  rind.x86_64.ssse3.advance_low._native.bv_decide.ax_1_5,
  rind.x86_64.ssse3.fold_row._native.bv_decide.ax_1_5,
  rind.x86_64.ssse3.high_eq._native.bv_decide.ax_1_17,
  rind.x86_64.ssse3.reduce_eq._native.bv_decide.ax_1_17,
  rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_10,
  rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_15,
  rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_20,
  rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_25,
  rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_30,
  rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_5,
  rind.x86_64.ssse3.spill_eq._native.bv_decide.ax_1_17,
  rind.x86_64.ssse3.times_x_spec._native.bv_decide.ax_1_20,
  rind.x86_64.ssse3.xor_spec._native.bv_decide.ax_1_17,
  sysv_x86_64_call.ghash]
#bv_axioms ssse3_hashes

/-- info: rind.x86_64.witness.ssse3.preheat_spec witnesses Rind.X86_64.Vpaes.preheat_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.Vpaes.preheat_spec using witness.ssse3.preheat_spec
#bv_axioms Rind.X86_64.Vpaes.preheat_spec

/-- info: rind.x86_64.witness.ssse3.smear_spec witnesses Rind.X86_64.Vpaes.smear_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.Vpaes.smear_spec using witness.ssse3.smear_spec
#bv_axioms Rind.X86_64.Vpaes.smear_spec

/-- info: rind.x86_64.witness.ssse3.transform_spec witnesses Rind.X86_64.Vpaes.transform_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.Vpaes.transform_spec using witness.ssse3.transform_spec
#bv_axioms Rind.X86_64.Vpaes.transform_spec

/-- info: rind.x86_64.witness.ssse3.transform_encode witnesses Rind.X86_64.Vpaes.transform_encode; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.Vpaes.transform_encode using witness.ssse3.transform_encode
#bv_axioms Rind.X86_64.Vpaes.transform_encode

/-- info: rind.x86_64.witness.ssse3.transform_decode witnesses Rind.X86_64.Vpaes.transform_decode; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.Vpaes.transform_decode using witness.ssse3.transform_decode
#bv_axioms Rind.X86_64.Vpaes.transform_decode

/-- info: rind.x86_64.witness.ssse3.transform_inverse witnesses Rind.X86_64.Vpaes.transform_inverse; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.Vpaes.transform_inverse using witness.ssse3.transform_inverse
#bv_axioms Rind.X86_64.Vpaes.transform_inverse

/-- info: rind.x86_64.witness.ssse3.substitute_encode witnesses Rind.X86_64.Vpaes.substitute_encode; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.Vpaes.substitute_encode using witness.ssse3.substitute_encode
#bv_axioms Rind.X86_64.Vpaes.substitute_encode

/-- info: rind.x86_64.witness.ssse3.substitute_double witnesses Rind.X86_64.Vpaes.substitute_double; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.Vpaes.substitute_double using witness.ssse3.substitute_double
#bv_axioms Rind.X86_64.Vpaes.substitute_double

/-- info: rind.x86_64.witness.ssse3.substitute_last witnesses Rind.X86_64.Vpaes.substitute_last; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.Vpaes.substitute_last using witness.ssse3.substitute_last
#bv_axioms Rind.X86_64.Vpaes.substitute_last

/-- info: rind.x86_64.witness.ssse3.inverse_substitute witnesses Rind.X86_64.Vpaes.inverse_substitute; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.Vpaes.inverse_substitute using witness.ssse3.inverse_substitute
#bv_axioms Rind.X86_64.Vpaes.inverse_substitute

/-- info: rind.x86_64.witness.ssse3.low_round_spec witnesses Rind.X86_64.Vpaes.low_round_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.Vpaes.low_round_spec using witness.ssse3.low_round_spec
#bv_axioms Rind.X86_64.Vpaes.low_round_spec

/-- info: rind.x86_64.witness.ssse3.round_spec witnesses Rind.X86_64.Vpaes.round_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.Vpaes.round_spec using witness.ssse3.round_spec
#bv_axioms Rind.X86_64.Vpaes.round_spec

/-- info: rind.x86_64.witness.ssse3.mangle_spec witnesses Rind.X86_64.Vpaes.mangle_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.Vpaes.mangle_spec using witness.ssse3.mangle_spec
#bv_axioms Rind.X86_64.Vpaes.mangle_spec

/-- info: rind.x86_64.witness.ssse3.byte_permute witnesses Rind.X86_64.Vpaes.byte_permute; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.Vpaes.byte_permute using witness.ssse3.byte_permute
#bv_axioms Rind.X86_64.Vpaes.byte_permute

/-- info: rind.x86_64.witness.ssse3.byte_forwardKey witnesses Rind.X86_64.Vpaes.byte_forwardKey; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.Vpaes.byte_forwardKey using witness.ssse3.byte_forwardKey
#bv_axioms Rind.X86_64.Vpaes.byte_forwardKey

/-- info: rind.x86_64.witness.ssse3.backwardKey_encode witnesses Rind.X86_64.Vpaes.backwardKey_encode; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.Vpaes.backwardKey_encode using witness.ssse3.backwardKey_encode
#bv_axioms Rind.X86_64.Vpaes.backwardKey_encode

/-- info: rind.x86_64.witness.ssse3.expand128 witnesses Rind.X86_64.Vpaes.expand128; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.Vpaes.expand128 using witness.ssse3.expand128
#bv_axioms Rind.X86_64.Vpaes.expand128

/-- info: rind.x86_64.witness.ssse3.expand192 witnesses Rind.X86_64.Vpaes.expand192; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.Vpaes.expand192 using witness.ssse3.expand192
#bv_axioms Rind.X86_64.Vpaes.expand192

/-- info: rind.x86_64.witness.ssse3.expand192_tail witnesses Rind.X86_64.Vpaes.expand192_tail; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.Vpaes.expand192_tail using witness.ssse3.expand192_tail
#bv_axioms Rind.X86_64.Vpaes.expand192_tail

/-- info: rind.x86_64.witness.ssse3.expand256_even witnesses Rind.X86_64.Vpaes.expand256_even; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.Vpaes.expand256_even using witness.ssse3.expand256_even
#bv_axioms Rind.X86_64.Vpaes.expand256_even

/-- info: rind.x86_64.witness.ssse3.expand256_odd witnesses Rind.X86_64.Vpaes.expand256_odd; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.Vpaes.expand256_odd using witness.ssse3.expand256_odd
#bv_axioms Rind.X86_64.Vpaes.expand256_odd

/-- info: rind.x86_64.witness.ssse3.inverse_mask witnesses Rind.X86_64.Vpaes.inverse_mask; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.Vpaes.inverse_mask using witness.ssse3.inverse_mask
#bv_axioms Rind.X86_64.Vpaes.inverse_mask

/-- info: rind.x86_64.witness.ssse3.encrypt_result witnesses Rind.X86_64.Vpaes.encrypt_result; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.Vpaes.encrypt_result using witness.ssse3.encrypt_result
#bv_axioms Rind.X86_64.Vpaes.encrypt_result

/-- info: rind.x86_64.witness.ssse3.decrypt_result witnesses Rind.X86_64.Vpaes.decrypt_result; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.Vpaes.decrypt_result using witness.ssse3.decrypt_result
#bv_axioms Rind.X86_64.Vpaes.decrypt_result

/-- info: rind.x86_64.witness.ssse3.encrypt_core_spec witnesses Rind.X86_64.Vpaes.encrypt_core_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.Vpaes.encrypt_core_spec using witness.ssse3.encrypt_core_spec
#bv_axioms Rind.X86_64.Vpaes.encrypt_core_spec

/-- info: rind.x86_64.witness.ssse3.decrypt_core_spec witnesses Rind.X86_64.Vpaes.decrypt_core_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.Vpaes.decrypt_core_spec using witness.ssse3.decrypt_core_spec
#bv_axioms Rind.X86_64.Vpaes.decrypt_core_spec

/-- info: rind.x86_64.witness.ssse3.encrypt_core_2x_spec witnesses Rind.X86_64.Vpaes.encrypt_core_2x_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.Vpaes.encrypt_core_2x_spec using witness.ssse3.encrypt_core_2x_spec
#bv_axioms Rind.X86_64.Vpaes.encrypt_core_2x_spec

/-- info: rind.x86_64.witness.ssse3.schedule_core_spec witnesses Rind.X86_64.Vpaes.schedule_core_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.Vpaes.schedule_core_spec using witness.ssse3.schedule_core_spec
#bv_axioms Rind.X86_64.Vpaes.schedule_core_spec

/-- info: rind.x86_64.witness.ssse3.set_encrypt_key_spec witnesses Rind.X86_64.Vpaes.set_encrypt_key_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.Vpaes.set_encrypt_key_spec using witness.ssse3.set_encrypt_key_spec
#bv_axioms Rind.X86_64.Vpaes.set_encrypt_key_spec

/-- info: rind.x86_64.witness.ssse3.set_decrypt_key_spec witnesses Rind.X86_64.Vpaes.set_decrypt_key_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.Vpaes.set_decrypt_key_spec using witness.ssse3.set_decrypt_key_spec
#bv_axioms Rind.X86_64.Vpaes.set_decrypt_key_spec

/-- info: rind.x86_64.witness.ssse3.encrypt_spec witnesses Rind.X86_64.Vpaes.encrypt_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.Vpaes.encrypt_spec using witness.ssse3.encrypt_spec
#bv_axioms Rind.X86_64.Vpaes.encrypt_spec

/-- info: rind.x86_64.witness.ssse3.decrypt_spec witnesses Rind.X86_64.Vpaes.decrypt_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.Vpaes.decrypt_spec using witness.ssse3.decrypt_spec
#bv_axioms Rind.X86_64.Vpaes.decrypt_spec

/-- info: rind.x86_64.witness.ssse3.cbc_spec witnesses Rind.X86_64.Vpaes.cbc_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.Vpaes.cbc_spec using witness.ssse3.cbc_spec
#bv_axioms Rind.X86_64.Vpaes.cbc_spec

/-- info: rind.x86_64.witness.ssse3.ctr_spec witnesses Rind.X86_64.Vpaes.ctr_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.Vpaes.ctr_spec using witness.ssse3.ctr_spec
#bv_axioms Rind.X86_64.Vpaes.ctr_spec

/-- info: rind.x86_64.witness.ssse3.new_spec witnesses rind.x86_64.vpaes.new_spec; outside facts: [∃ ss,
   low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok (some ss)] -/
#guard_msgs in
#check_witness vpaes.new_spec using witness.ssse3.new_spec
#bv_axioms vpaes.new_spec sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.ssse3.dec_new_spec witnesses rind.x86_64.vpaes.dec_new_spec; outside facts: [∃ ss,
   low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok (some ss)] -/
#guard_msgs in
#check_witness vpaes.dec_new_spec using witness.ssse3.dec_new_spec
#bv_axioms vpaes.dec_new_spec sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.ssse3.encrypt witnesses rind.x86_64.vpaes.KeyIs.encrypt; outside facts: [∃ ss,
   low.x86_64.cpu.HaveSsse3.check =
     Aeneas.Std.Result.ok
       (some
         ss)]; additional axioms: [_private.Rind.X86_64.VpaesHelpers.0.Rind.X86_64.Vpaes.smear_eq._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.VpaesKeys.0.Rind.X86_64.Vpaes.join192._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.VpaesKeys.0.Rind.X86_64.Vpaes.smear_window._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_11,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.low_eq._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.next_eq._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.pre._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.rcon_next._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.rotate._native.bv_decide.ax_1_7] -/
#guard_msgs in
#check_witness vpaes.KeyIs.encrypt using witness.ssse3.encrypt with [
  Rind.X86_64.Vpaes.smear_eq._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.join192._native.bv_decide.ax_1_6,
  Rind.X86_64.Vpaes.smear_window._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_11,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.low_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.next_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.pre._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rcon_next._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rotate._native.bv_decide.ax_1_7]
#bv_axioms vpaes.KeyIs.encrypt sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.ssse3.decrypt witnesses rind.x86_64.vpaes.DecKeyIs.decrypt; outside facts: [∃ ss,
   low.x86_64.cpu.HaveSsse3.check =
     Aeneas.Std.Result.ok
       (some
         ss)]; additional axioms: [_private.Rind.X86_64.VpaesHelpers.0.Rind.X86_64.Vpaes.smear_eq._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.VpaesKeys.0.Rind.X86_64.Vpaes.join192._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.VpaesKeys.0.Rind.X86_64.Vpaes.smear_window._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_11,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.low_eq._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.next_eq._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.pre._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.rcon_next._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.rotate._native.bv_decide.ax_1_7] -/
#guard_msgs in
#check_witness vpaes.DecKeyIs.decrypt using witness.ssse3.decrypt with [
  Rind.X86_64.Vpaes.smear_eq._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.join192._native.bv_decide.ax_1_6,
  Rind.X86_64.Vpaes.smear_window._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_11,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.low_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.next_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.pre._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rcon_next._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rotate._native.bv_decide.ax_1_7]
#bv_axioms vpaes.DecKeyIs.decrypt sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.ssse3.cbc_encrypt witnesses rind.x86_64.vpaes.KeyIs.cbc_encrypt; outside facts: [∃ ss,
   low.x86_64.cpu.HaveSsse3.check =
     Aeneas.Std.Result.ok
       (some
         ss)]; additional axioms: [_private.Rind.X86_64.VpaesHelpers.0.Rind.X86_64.Vpaes.smear_eq._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.VpaesKeys.0.Rind.X86_64.Vpaes.join192._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.VpaesKeys.0.Rind.X86_64.Vpaes.smear_window._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_11,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.low_eq._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.next_eq._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.pre._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.rcon_next._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.rotate._native.bv_decide.ax_1_7] -/
#guard_msgs in
#check_witness vpaes.KeyIs.cbc_encrypt using witness.ssse3.cbc_encrypt with [
  Rind.X86_64.Vpaes.smear_eq._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.join192._native.bv_decide.ax_1_6,
  Rind.X86_64.Vpaes.smear_window._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_11,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.low_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.next_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.pre._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rcon_next._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rotate._native.bv_decide.ax_1_7]
#bv_axioms vpaes.KeyIs.cbc_encrypt sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.ssse3.cbc_decrypt witnesses rind.x86_64.vpaes.DecKeyIs.cbc_decrypt; outside facts: [∃ ss,
   low.x86_64.cpu.HaveSsse3.check =
     Aeneas.Std.Result.ok
       (some
         ss)]; additional axioms: [_private.Rind.X86_64.VpaesHelpers.0.Rind.X86_64.Vpaes.smear_eq._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.VpaesKeys.0.Rind.X86_64.Vpaes.join192._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.VpaesKeys.0.Rind.X86_64.Vpaes.smear_window._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_11,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.low_eq._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.next_eq._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.pre._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.rcon_next._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.rotate._native.bv_decide.ax_1_7] -/
#guard_msgs in
#check_witness vpaes.DecKeyIs.cbc_decrypt using witness.ssse3.cbc_decrypt with [
  Rind.X86_64.Vpaes.smear_eq._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.join192._native.bv_decide.ax_1_6,
  Rind.X86_64.Vpaes.smear_window._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_11,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.low_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.next_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.pre._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rcon_next._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rotate._native.bv_decide.ax_1_7]
#bv_axioms vpaes.DecKeyIs.cbc_decrypt sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.ssse3.ctr32 witnesses rind.x86_64.vpaes.KeyIs.ctr32; outside facts: [∃ ss,
   low.x86_64.cpu.HaveSsse3.check =
     Aeneas.Std.Result.ok
       (some
         ss)]; additional axioms: [_private.Rind.X86_64.VpaesHelpers.0.Rind.X86_64.Vpaes.smear_eq._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.VpaesKeys.0.Rind.X86_64.Vpaes.join192._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.VpaesKeys.0.Rind.X86_64.Vpaes.smear_window._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_11,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.low_eq._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.next_eq._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.pre._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.rcon_next._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.rotate._native.bv_decide.ax_1_7] -/
#guard_msgs in
#check_witness vpaes.KeyIs.ctr32 using witness.ssse3.ctr32 with [
  Rind.X86_64.Vpaes.smear_eq._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.join192._native.bv_decide.ax_1_6,
  Rind.X86_64.Vpaes.smear_window._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_11,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.low_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.next_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.pre._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rcon_next._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rotate._native.bv_decide.ax_1_7]
#bv_axioms vpaes.KeyIs.ctr32 sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.aesGcmNewSsse3 witnesses rind.x86_64.aes_gcm_new_ssse3; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
   ∃ ss, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok (some ss)] -/
#guard_msgs in
#check_witness aes_gcm_new_ssse3 using witness.aesGcmNewSsse3
#bv_axioms aes_gcm_new_ssse3 sysv_x86_64_call.ghash sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.composedTagged witnesses rind.x86_64.composed_tagged_from; outside facts: []; additional axioms: [_private.Rind.X86_64.GhashNohw.0.rind.x86_64.join_masked._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashFold.0.rind.x86_64.integer.join_halves._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashFold.0.rind.x86_64.integer.reduce_bv._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.GhashFold.0.rind.x86_64.integer.xor_halves._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashWide.0.rind.x86_64.wide.distribute._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashWide.0.rind.x86_64.wide.extra_eq._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.GhashWide.0.rind.x86_64.wide.mul_spec._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.GhashWide.0.rind.x86_64.wide.mul_spec._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness composed_tagged_from using witness.composedTagged with [
  rind.x86_64.join_masked._native.bv_decide.ax_1_5,
  rind.x86_64.integer.join_halves._native.bv_decide.ax_1_5,
  rind.x86_64.integer.reduce_bv._native.bv_decide.ax_1_6,
  rind.x86_64.integer.xor_halves._native.bv_decide.ax_1_5,
  rind.x86_64.wide.distribute._native.bv_decide.ax_1_5,
  rind.x86_64.wide.extra_eq._native.bv_decide.ax_1_7,
  rind.x86_64.wide.mul_spec._native.bv_decide.ax_1_10,
  rind.x86_64.wide.mul_spec._native.bv_decide.ax_1_5]
#bv_axioms composed_tagged_from sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.aesGcmNewSse2 witnesses rind.x86_64.aes_gcm_new_sse2; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
   low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness aes_gcm_new_sse2 using witness.aesGcmNewSse2
#bv_axioms aes_gcm_new_sse2

/-- info: rind.x86_64.witness.hmacRoutines witnesses rind.x86_64.hmacVg; outside facts: [] -/
#guard_msgs in
#check_witness hmacVg using witness.hmacRoutines

/-- info: 'rind.x86_64.hmacVg' depends on axioms: [propext, Classical.choice, Quot.sound, sysv_x86_64_call.vghmac] -/
#guard_msgs in
#print axioms hmacVg

/-- info: rind.x86_64.witness.hmacChecks witnesses rind.x86_64.runsHmac512; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness runsHmac512 using witness.hmacChecks

/-- info: 'rind.x86_64.runsHmac512' depends on axioms: [propext, Classical.choice, Quot.sound, sysv_x86_64_call.vghmac] -/
#guard_msgs in
#print axioms runsHmac512

/-- info: rind.x86_64.witness.hmacSha384Key witnesses rind.x86_64.key_sha384_closed; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness key_sha384_closed using witness.hmacSha384Key

/-- info: 'rind.x86_64.key_sha384_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.vghmac] -/
#guard_msgs in
#print axioms key_sha384_closed

/-- info: rind.x86_64.witness.hmacSha512Key witnesses rind.x86_64.key_sha512_closed; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness key_sha512_closed using witness.hmacSha512Key

/-- info: 'rind.x86_64.key_sha512_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.vghmac] -/
#guard_msgs in
#print axioms key_sha512_closed

/-- info: rind.x86_64.witness.sha2.digest witnesses rind.x86_64.sha2.digest_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness sha2.digest_spec using witness.sha2.digest

/-- info: 'rind.x86_64.sha2.digest_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms sha2.digest_spec

/-- info: rind.x86_64.witness.sha2.digestUpdate witnesses rind.x86_64.sha2.digest_ctx_update_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness sha2.digest_ctx_update_spec using witness.sha2.digestUpdate

/-- info: 'rind.x86_64.sha2.digest_ctx_update_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms sha2.digest_ctx_update_spec

/-- info: rind.x86_64.witness.sha2.digestFinish witnesses rind.x86_64.sha2.digest_ctx_finish_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness sha2.digest_ctx_finish_spec using witness.sha2.digestFinish

/-- info: 'rind.x86_64.sha2.digest_ctx_finish_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms sha2.digest_ctx_finish_spec

/-- info: rind.x86_64.witness.sha2.newKey witnesses rind.x86_64.sha2.key_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness sha2.key_new_spec using witness.sha2.newKey

/-- info: 'rind.x86_64.sha2.key_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.sha1,
 sysv_x86_64_call.vghmac] -/
#guard_msgs in
#print axioms sha2.key_new_spec

/-- info: rind.x86_64.witness.sha2.sign witnesses rind.x86_64.sha2.sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness sha2.sign_spec using witness.sha2.sign

/-- info: 'rind.x86_64.sha2.sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.sha1,
 sysv_x86_64_call.vghmac] -/
#guard_msgs in
#print axioms sha2.sign_spec

/-- info: rind.x86_64.witness.sha2.verify witnesses rind.x86_64.sha2.verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness sha2.verify_spec using witness.sha2.verify

/-- info: 'rind.x86_64.sha2.verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 ct_compare_bytes_generated,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.sha1,
 sysv_x86_64_call.vghmac] -/
#guard_msgs in
#print axioms sha2.verify_spec

/-- info: rind.x86_64.witness.sha2.withKey witnesses rind.x86_64.sha2.context_with_key_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness sha2.context_with_key_spec using witness.sha2.withKey

/-- info: 'rind.x86_64.sha2.context_with_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.sha1,
 sysv_x86_64_call.vghmac] -/
#guard_msgs in
#print axioms sha2.context_with_key_spec

/-- info: rind.x86_64.witness.sha2.update witnesses rind.x86_64.sha2.context_update_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness sha2.context_update_spec using witness.sha2.update

/-- info: 'rind.x86_64.sha2.context_update_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.sha1,
 sysv_x86_64_call.vghmac] -/
#guard_msgs in
#print axioms sha2.context_update_spec

/-- info: rind.x86_64.witness.sha2.finish witnesses rind.x86_64.sha2.context_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness sha2.context_sign_spec using witness.sha2.finish

/-- info: 'rind.x86_64.sha2.context_sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.sha1,
 sysv_x86_64_call.vghmac] -/
#guard_msgs in
#print axioms sha2.context_sign_spec

/-- info: rind.x86_64.witness.sha2.extract witnesses rind.x86_64.sha2.salt_extract_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness sha2.salt_extract_spec using witness.sha2.extract

/-- info: 'rind.x86_64.sha2.salt_extract_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.sha1,
 sysv_x86_64_call.vghmac] -/
#guard_msgs in
#print axioms sha2.salt_extract_spec

/-- info: rind.x86_64.witness.sha2.fill witnesses rind.x86_64.sha2.prk_fill_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness sha2.prk_fill_spec using witness.sha2.fill

/-- info: 'rind.x86_64.sha2.prk_fill_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.sha1,
 sysv_x86_64_call.vghmac] -/
#guard_msgs in
#print axioms sha2.prk_fill_spec

/-- info: rind.x86_64.witness.sha2.hkdf witnesses rind.x86_64.sha2.hkdf_fill; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness sha2.hkdf_fill using witness.sha2.hkdf

/-- info: 'rind.x86_64.sha2.hkdf_fill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.sha1,
 sysv_x86_64_call.vghmac] -/
#guard_msgs in
#print axioms sha2.hkdf_fill

private theorem discharge_witness_newKey (h : RunsSha512) :
    hypotheses_of% key_new_spec := witness.newKey (runsHmac512 h)

private theorem discharge_witness_sign (h : RunsSha512) :
    hypotheses_of% sign_spec := witness.sign (runsHmac512 h)

private theorem discharge_witness_verify (h : RunsSha512) :
    hypotheses_of% verify_spec := witness.verify (runsHmac512 h)

private theorem discharge_witness_withKey (h : RunsSha512) :
    hypotheses_of% context_with_key_spec := witness.withKey (runsHmac512 h)

private theorem discharge_witness_update (h : RunsSha512) :
    hypotheses_of% context_update_spec' := witness.update (runsHmac512 h)

private theorem discharge_witness_finish (h : RunsSha512) :
    hypotheses_of% context_sign_spec := witness.finish (runsHmac512 h)

private theorem discharge_witness_prk (h : RunsSha512) :
    hypotheses_of% kdf.prk_fill_spec := witness.prk (runsHmac512 h)

private theorem discharge_witness_expand (h : RunsSha512) :
    hypotheses_of% kdf.hkdf_fill := witness.expand (runsHmac512 h)

private theorem discharge_witness_expandHmac (h : RunsSha512) :
    hypotheses_of% kdf.expand_hmac_spec := witness.expandHmac (runsHmac512 h)

private theorem discharge_witness_newPrk (h : RunsSha512) :
    hypotheses_of% kdf.prk_new_fill := witness.newPrk (runsHmac512 h)

private theorem discharge_witness_hkdfAesGcm (h : RunsSha512) (hg : RunsClmulAesGcm) :
    hypotheses_of% kdf.expand_aes_gcm_spec := witness.hkdfAesGcm (runsHmac512 h) hg

private theorem discharge_witness_hkdfChaCha (h : RunsSha512) :
    hypotheses_of% kdf.expand_chacha20_poly1305_spec := witness.hkdfChaCha (runsHmac512 h)

private theorem discharge_witness_derive (h : RunsSha512) :
    hypotheses_of% kdf.derive_spec := witness.derive (runsHmac512 h)

private theorem discharge_witness_hpkeDh (h : RunsSha512) :
    hypotheses_of% kdf.shared_secret_dh_spec := witness.hpkeDh (runsHmac512 h)

private theorem discharge_witness_hpkeExport (h : RunsSha512) :
    hypotheses_of% kdf.exporter_export_spec := witness.hpkeExport (runsHmac512 h)

private theorem discharge_witness_hpke_context_export_spec (h : RunsSha512) :
    hypotheses_of% kdf.context_export_spec := witness.hpke.context_export_spec (runsHmac512 h)

private theorem discharge_witness_hpke_sender_seal_spec (h : RunsSha512) (hs : witness.SealFacts) :
    hypotheses_of% kdf.sender_seal_spec := witness.hpke.sender_seal_spec (runsHmac512 h) hs

private theorem discharge_witness_hpke_recipient_open_spec (h : RunsSha512)
    (hs : witness.OpenFacts) :
    hypotheses_of% kdf.recipient_open_spec := witness.hpke.recipient_open_spec (runsHmac512 h) hs

private theorem discharge_witness_hpkeExporterSchedule (h : RunsSha512) :
    hypotheses_of% kdf.exporter_schedule_spec := witness.hpkeExporterSchedule (runsHmac512 h)

private theorem discharge_witness_hpkeSchedule (h : RunsSha512) :
    hypotheses_of% kdf.schedule_spec := witness.hpkeSchedule (runsHmac512 h)

private theorem discharge_witness_hpke_sender_result (h : Runs) (h3 : RunsSha3) (h5 : RunsSha512)
    (hf : getrandom.Returns 32#usize) :
    hypotheses_of% setup.sender_result := witness.hpke.sender_result h h3 (runsHmac512 h5) hf

private theorem discharge_witness_hpke_recipient_result (h : Runs) (h3 : RunsSha3)
    (h5 : RunsSha512) :
    hypotheses_of% setup.recipient_result := witness.hpke.recipient_result h h3 (runsHmac512 h5)

private theorem discharge_witness_hpke_dh_derive_p384 (h : Runs) (hv : RunsP384) (h5 : RunsSha512) :
    hypotheses_of% setup.dh_derive_p384 := witness.hpke.dh_derive_p384 h hv (runsHmac512 h5)

private theorem discharge_witness_hpke_dh_derive_p521 (h : Runs) (h5 : RunsSha512) :
    hypotheses_of% setup.dh_derive_p521 := witness.hpke.dh_derive_p521 h (runsHmac512 h5)

private theorem discharge_witness_hpke_dh_decap_result (h : Runs) (h5 : RunsSha512) :
    hypotheses_of% setup.dh_decap_result := witness.hpke.dh_decap_result h (runsHmac512 h5)

private theorem discharge_witness_hpke_first_seal (h : RunsSha512) (hs : witness.SealFacts) :
    hypotheses_of% setup.first_seal := witness.hpke.first_seal (runsHmac512 h) hs

private theorem discharge_witness_hpke_first_open (h : RunsSha512) (hs : witness.OpenFacts) :
    hypotheses_of% setup.first_open := witness.hpke.first_open (runsHmac512 h) hs

private theorem discharge_witness_hpke_export_context (h : RunsSha512) :
    hypotheses_of% setup.export_context := witness.hpke.export_context (runsHmac512 h)

private theorem discharge_witness_hpke_export_only (h : RunsSha512) :
    hypotheses_of% setup.export_only := witness.hpke.export_only (runsHmac512 h)

private theorem discharge_witness_hpke_decapDh (h : Runs) (hh : Held) (h5 : RunsSha512) :
    hypotheses_of% constructors.decap_dh_panic_free := witness.hpke.decapDh h hh (runsHmac512 h5)

private theorem discharge_witness_hpke_derive_p384 (h : Runs) (hv : RunsP384) (h5 : RunsSha512) :
    hypotheses_of% constructors.derive_p384 := witness.hpke.derive_p384 h hv (runsHmac512 h5)

private theorem discharge_witness_hpke_derive_p521 (h : Runs) (h5 : RunsSha512) :
    hypotheses_of% constructors.derive_p521 := witness.hpke.derive_p521 h (runsHmac512 h5)

private theorem discharge_witness_hpke_decap_dh (h : Runs) (hh : Held) (h5 : RunsSha512) :
    hypotheses_of% constructors.decap_dh := witness.hpke.decap_dh h hh (runsHmac512 h5)

private theorem discharge_witness_hkdfAesHeader (h : RunsSha512) (ha : RunsAes) :
    hypotheses_of% kdf.expand_aes_header_spec := witness.hkdfAesHeader (runsHmac512 h) ha

private theorem discharge_witness_p384EcdsaSign (h : Runs) (hv : RunsP384) (hs : RunsSha512)
    (hf : getrandom.Returns 16#usize) :
    hypotheses_of% p384_ecdsa_sign := witness.p384EcdsaSign h hv (runsHmac512 hs) hf

private theorem discharge_witness_p521EcdsaSign (h : Runs) (hs : RunsSha512)
    (hf : getrandom.Returns 16#usize) :
    hypotheses_of% p521_ecdsa_sign := witness.p521EcdsaSign h (runsHmac512 hs) hf

/-- info: rind.x86_64.witness.x25519Generate witnesses rind.x86_64.x25519_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 ∃ o, low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok o,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness x25519_generate using witness.x25519Generate

/-- info: 'rind.x86_64.x25519_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_alt_spec_generated,
 curve25519_x25519base_spec_generated,
 vg_x25519_base_ffi] -/
#guard_msgs in
#print axioms x25519_generate

/-- info: rind.x86_64.witness.x25519FromScalar witnesses rind.x86_64.x25519_from_scalar; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness x25519_from_scalar using witness.x25519FromScalar

/-- info: 'rind.x86_64.x25519_from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_alt_spec_generated,
 curve25519_x25519base_spec_generated,
 vg_x25519_base_ffi] -/
#guard_msgs in
#print axioms x25519_from_scalar

/-- info: rind.x86_64.witness.x25519FromScalar witnesses rind.x86_64.x25519_from_scalar_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs (whitespace := lax) in
#check_witness x25519_from_scalar_panic_free using witness.x25519FromScalar

/-- info: 'rind.x86_64.x25519_from_scalar_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_alt_spec_generated,
 curve25519_x25519base_spec_generated,
 vg_x25519_base_ffi] -/
#guard_msgs (whitespace := lax) in
#print axioms x25519_from_scalar_panic_free

/-- info: rind.x86_64.witness.x25519FromScalar witnesses rind.x86_64.x25519_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs (whitespace := lax) in
#check_witness x25519_pkcs8_panic_free using witness.x25519FromScalar

/-- info: 'rind.x86_64.x25519_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_alt_spec_generated,
 curve25519_x25519base_spec_generated,
 vg_x25519_base_ffi] -/
#guard_msgs (whitespace := lax) in
#print axioms x25519_pkcs8_panic_free

/-- info: rind.x86_64.witness.x25519Public witnesses rind.x86_64.x25519_public_key; outside facts: [∃ t,
   low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness x25519_public_key using witness.x25519Public

/-- info: 'rind.x86_64.x25519_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms x25519_public_key

/-- info: rind.x86_64.witness.x25519Agree witnesses rind.x86_64.x25519_agree; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness x25519_agree using witness.x25519Agree

/-- info: 'rind.x86_64.x25519_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_x25519_ffi,
 bignum_eq_spec_generated,
 curve25519_x25519_alt_spec_generated,
 curve25519_x25519_spec_generated,
 vg_x25519_exchange_ffi] -/
#guard_msgs in
#print axioms x25519_agree

/-- info: rind.x86_64.witness.bytes32 witnesses rind.x86_64.x25519_shared_secret; outside facts: [] -/
#guard_msgs in
#check_witness x25519_shared_secret using witness.bytes32

/-- info: 'rind.x86_64.x25519_shared_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms x25519_shared_secret

/-- info: rind.x86_64.witness.p256Generate witnesses rind.x86_64.p256_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 ∀ (i : ℕ), ∃ p, mid.p256.PrivateKey.draw i (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p256_generate using witness.p256Generate

/-- info: 'rind.x86_64.p256_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 vg_p256_public_key_ffi,
 sysv_x86_64_call.affine,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms p256_generate

/-- info: rind.x86_64.witness.p256FromScalar witnesses rind.x86_64.p256_from_scalar; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p256_from_scalar using witness.p256FromScalar

/-- info: 'rind.x86_64.p256_from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 vg_p256_public_key_ffi,
 sysv_x86_64_call.affine,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms p256_from_scalar

/-- info: rind.x86_64.witness.p256FromScalar witnesses rind.x86_64.p256_from_scalar_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t] -/
#guard_msgs (whitespace := lax) in
#check_witness p256_from_scalar_panic_free using witness.p256FromScalar

/-- info: 'rind.x86_64.p256_from_scalar_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 vg_p256_public_key_ffi,
 sysv_x86_64_call.affine,
 sysv_x86_64_call.copyrow] -/
#guard_msgs (whitespace := lax) in
#print axioms p256_from_scalar_panic_free

/-- info: rind.x86_64.witness.p256FromScalar witnesses rind.x86_64.p256_from_pkcs8; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p256_from_pkcs8 using witness.p256FromScalar

/-- info: 'rind.x86_64.p256_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 vg_p256_public_key_ffi,
 sysv_x86_64_call.affine,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms p256_from_pkcs8

/-- info: rind.x86_64.witness.p256FromScalar witnesses rind.x86_64.p256_from_sec1; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p256_from_sec1 using witness.p256FromScalar

/-- info: 'rind.x86_64.p256_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 vg_p256_public_key_ffi,
 sysv_x86_64_call.affine,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms p256_from_sec1

/-- info: rind.x86_64.witness.p256Public witnesses rind.x86_64.p256_public_key; outside facts: [] -/
#guard_msgs in
#check_witness p256_public_key using witness.p256Public

/-- info: 'rind.x86_64.p256_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p256_public_key

/-- info: rind.x86_64.witness.p256Agree witnesses rind.x86_64.p256_agree; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p256_agree using witness.p256Agree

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
 vg_p256_ecdh_ffi] -/
#guard_msgs in
#print axioms p256_agree

/-- info: rind.x86_64.witness.bytes32 witnesses rind.x86_64.p256_shared_secret; outside facts: [] -/
#guard_msgs in
#check_witness p256_shared_secret using witness.bytes32

/-- info: 'rind.x86_64.p256_shared_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p256_shared_secret

/-- info: rind.x86_64.witness.p384Generate witnesses rind.x86_64.p384_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 ∀ (i : ℕ), ∃ p, mid.p384.PrivateKey.draw i (Aeneas.Std.Array.repeat 48#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p384_generate using witness.p384Generate

/-- info: 'rind.x86_64.p384_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_ffi,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.mixadd] -/
#guard_msgs in
#print axioms p384_generate

/-- info: rind.x86_64.witness.p384FromScalar witnesses rind.x86_64.p384_from_scalar; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p384_from_scalar using witness.p384FromScalar

/-- info: 'rind.x86_64.p384_from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_ffi,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.mixadd] -/
#guard_msgs in
#print axioms p384_from_scalar

/-- info: rind.x86_64.witness.p384FromScalar witnesses rind.x86_64.p384_from_scalar_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t] -/
#guard_msgs (whitespace := lax) in
#check_witness p384_from_scalar_panic_free using witness.p384FromScalar

/-- info: 'rind.x86_64.p384_from_scalar_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_ffi,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.mixadd] -/
#guard_msgs (whitespace := lax) in
#print axioms p384_from_scalar_panic_free

/-- info: rind.x86_64.witness.p384FromScalar witnesses rind.x86_64.p384_from_pkcs8; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p384_from_pkcs8 using witness.p384FromScalar

/-- info: 'rind.x86_64.p384_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_ffi,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.mixadd] -/
#guard_msgs in
#print axioms p384_from_pkcs8

/-- info: rind.x86_64.witness.p384FromScalar witnesses rind.x86_64.p384_from_sec1; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p384_from_sec1 using witness.p384FromScalar

/-- info: 'rind.x86_64.p384_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_ffi,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.mixadd] -/
#guard_msgs in
#print axioms p384_from_sec1

/-- info: rind.x86_64.witness.p384Public witnesses rind.x86_64.p384_public_key; outside facts: [] -/
#guard_msgs in
#check_witness p384_public_key using witness.p384Public

/-- info: 'rind.x86_64.p384_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p384_public_key

/-- info: rind.x86_64.witness.p384Agree witnesses rind.x86_64.p384_agree; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p384_agree using witness.p384Agree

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

/-- info: rind.x86_64.witness.bytes48 witnesses rind.x86_64.p384_shared_secret; outside facts: [] -/
#guard_msgs in
#check_witness p384_shared_secret using witness.bytes48

/-- info: 'rind.x86_64.p384_shared_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p384_shared_secret

/-- info: rind.x86_64.witness.digest witnesses rind.x86_64.sha512_family_digest; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness sha512_family_digest using witness.digest

/-- info: 'rind.x86_64.sha512_family_digest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms sha512_family_digest

/-- info: rind.x86_64.witness.digestContext witnesses rind.x86_64.sha512_family_context; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness sha512_family_context using witness.digestContext

/-- info: 'rind.x86_64.sha512_family_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms sha512_family_context

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_newKey witnesses rind.x86_64.key_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p]; additional axioms: [rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs in
#check_witness key_new_spec using discharge_witness_newKey with [sysv_x86_64_call.vghmac]

/-- info: 'rind.x86_64.key_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms key_new_spec

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_sign witnesses rind.x86_64.sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p]; additional axioms: [rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs in
#check_witness sign_spec using discharge_witness_sign with [sysv_x86_64_call.vghmac]

/-- info: 'rind.x86_64.sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms sign_spec

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_verify witnesses rind.x86_64.verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p]; additional axioms: [rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs in
#check_witness verify_spec using discharge_witness_verify with [sysv_x86_64_call.vghmac]

/-- info: 'rind.x86_64.verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 ct_compare_bytes_generated,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms verify_spec

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_withKey witnesses rind.x86_64.context_with_key_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p]; additional axioms: [rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs in
#check_witness context_with_key_spec using discharge_witness_withKey with [sysv_x86_64_call.vghmac]

/-- info: 'rind.x86_64.context_with_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms context_with_key_spec

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_update witnesses rind.x86_64.context_update_spec'; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p]; additional axioms: [rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs in
#check_witness context_update_spec' using discharge_witness_update with [sysv_x86_64_call.vghmac]

/-- info: 'rind.x86_64.context_update_spec'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms context_update_spec'

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_finish witnesses rind.x86_64.context_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p]; additional axioms: [rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs in
#check_witness context_sign_spec using discharge_witness_finish with [sysv_x86_64_call.vghmac]

/-- info: 'rind.x86_64.context_sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms context_sign_spec

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_sign witnesses rind.x86_64.kdf.salt_extract_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p]; additional axioms: [rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs in
#check_witness kdf.salt_extract_spec using discharge_witness_sign with [sysv_x86_64_call.vghmac]

/-- info: 'rind.x86_64.kdf.salt_extract_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms kdf.salt_extract_spec

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_prk witnesses rind.x86_64.kdf.prk_fill_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p]; additional axioms: [rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs in
#check_witness kdf.prk_fill_spec using discharge_witness_prk with [sysv_x86_64_call.vghmac]

/-- info: 'rind.x86_64.kdf.prk_fill_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms kdf.prk_fill_spec

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_expand witnesses rind.x86_64.kdf.hkdf_fill; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p]; additional axioms: [rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs in
#check_witness kdf.hkdf_fill using discharge_witness_expand with [sysv_x86_64_call.vghmac]

/-- info: 'rind.x86_64.kdf.hkdf_fill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms kdf.hkdf_fill

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_expandHmac witnesses rind.x86_64.kdf.expand_hmac_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p]; additional axioms: [rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs in
#check_witness kdf.expand_hmac_spec using discharge_witness_expandHmac with [sysv_x86_64_call.vghmac]

/-- info: 'rind.x86_64.kdf.expand_hmac_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms kdf.expand_hmac_spec

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_newPrk witnesses rind.x86_64.kdf.prk_new_fill; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p]; additional axioms: [rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs in
#check_witness kdf.prk_new_fill using discharge_witness_newPrk with [sysv_x86_64_call.vghmac]

/-- info: 'rind.x86_64.kdf.prk_new_fill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms kdf.prk_new_fill

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_hkdfAesGcm witnesses rind.x86_64.kdf.expand_aes_gcm_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       aes.low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         aes.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           aes.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held =
               Aeneas.Std.Result.ok ()]; additional axioms: [rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs in
#check_witness kdf.expand_aes_gcm_spec using discharge_witness_hkdfAesGcm with [sysv_x86_64_call.vghmac]
#bv_axioms kdf.expand_aes_gcm_spec compress_avx_spec sha256_block_data_order_avx2_generated
  sha256_block_data_order_avx_spec_generated sha256_block_data_order_nohw_spec_generated
  sha256_block_data_order_ssse3_spec_generated sha256_compress_blocks_shaext_generated
  sha256_finish_shaext_generated sha512_block_data_order_avx2_generated
  sha512_block_data_order_nohw_spec_generated sysv_x86_64_call.ghash sysv_x86_64_call.sha1 sysv_x86_64_call.vpaes

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_hkdfChaCha witnesses rind.x86_64.kdf.expand_chacha20_poly1305_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p]; additional axioms: [rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs in
#check_witness kdf.expand_chacha20_poly1305_spec using discharge_witness_hkdfChaCha with [sysv_x86_64_call.vghmac]

/-- info: 'rind.x86_64.kdf.expand_chacha20_poly1305_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms kdf.expand_chacha20_poly1305_spec

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_derive witnesses rind.x86_64.kdf.derive_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p]; additional axioms: [rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs in
#check_witness kdf.derive_spec using discharge_witness_derive with [sysv_x86_64_call.vghmac]

/-- info: 'rind.x86_64.kdf.derive_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms kdf.derive_spec

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_derive witnesses rind.x86_64.kdf.verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p]; additional axioms: [rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs in
#check_witness kdf.verify_spec using discharge_witness_derive with [sysv_x86_64_call.vghmac]

/-- info: 'rind.x86_64.kdf.verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 ct_compare_bytes_generated,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms kdf.verify_spec

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_hpkeDh witnesses rind.x86_64.kdf.shared_secret_dh_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p]; additional axioms: [rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs in
#check_witness kdf.shared_secret_dh_spec using discharge_witness_hpkeDh with [sysv_x86_64_call.vghmac]

/-- info: 'rind.x86_64.kdf.shared_secret_dh_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms kdf.shared_secret_dh_spec

/-- info: rind.x86_64.witness.hpkeKem witnesses rind.x86_64.kdf.shared_secret_kem_spec; outside facts: [] -/
#guard_msgs in
#check_witness kdf.shared_secret_kem_spec using witness.hpkeKem

/-- info: 'rind.x86_64.kdf.shared_secret_kem_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kdf.shared_secret_kem_spec

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_hpkeExport witnesses rind.x86_64.kdf.exporter_export_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p]; additional axioms: [rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs in
#check_witness kdf.exporter_export_spec using discharge_witness_hpkeExport with [sysv_x86_64_call.vghmac]

/-- info: 'rind.x86_64.kdf.exporter_export_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms kdf.exporter_export_spec

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_hpke_context_export_spec witnesses rind.x86_64.kdf.context_export_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p]; additional axioms: [rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs in
#check_witness kdf.context_export_spec using discharge_witness_hpke_context_export_spec with [sysv_x86_64_call.vghmac]

/-- info: 'rind.x86_64.kdf.context_export_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms kdf.context_export_spec

/-- info: rind.x86_64.witness.hpke.sealing_step_spec witnesses rind.x86_64.kdf.sealing_step_spec; outside facts: [] -/
#guard_msgs in
#check_witness kdf.sealing_step_spec using witness.hpke.sealing_step_spec

/-- info: 'rind.x86_64.kdf.sealing_step_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kdf.sealing_step_spec

/-- info: rind.x86_64.witness.hpke.labeled_derive_seed_spec witnesses rind.x86_64.kdf.labeled_derive_seed_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness kdf.labeled_derive_seed_spec using witness.hpke.labeled_derive_seed_spec

/-- info: 'rind.x86_64.kdf.labeled_derive_seed_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms kdf.labeled_derive_seed_spec

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_hpke_sender_seal_spec witnesses rind.x86_64.kdf.sender_seal_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ s, chacha20.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s) ∧
     ∃ t,
       chacha20.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal 0#usize =
         Aeneas.Std.Result.ok
           (some
             t)]; additional axioms: [rind.x86_64.compress_avx_spec,
 rind.x86_64.sha256_block_data_order_avx2_generated,
 rind.x86_64.sha256_block_data_order_avx_spec_generated,
 rind.x86_64.sha256_block_data_order_nohw_spec_generated,
 rind.x86_64.sha256_block_data_order_ssse3_spec_generated,
 rind.x86_64.sha256_compress_blocks_shaext_generated,
 rind.x86_64.sha256_finish_shaext_generated,
 rind.x86_64.sha512_block_data_order_avx2_generated,
 rind.x86_64.sha512_block_data_order_nohw_spec_generated,
 rind.x86_64.sysv_x86_64_call.ghash,
 rind.x86_64.sysv_x86_64_call.sha1,
 rind.x86_64.sysv_x86_64_call.vgchacha20poly1305,
 rind.x86_64.sysv_x86_64_call.vghmac,
 _private.Rind.X86_64.GhashNohw.0.rind.x86_64.join_masked._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashFold.0.rind.x86_64.integer.join_halves._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashFold.0.rind.x86_64.integer.reduce_bv._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.GhashFold.0.rind.x86_64.integer.skBV_halves._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashFold.0.rind.x86_64.integer.xor_halves._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3.0.rind.x86_64.ssse3.mask_high._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.GhashSsse3.0.rind.x86_64.ssse3.round_len._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Product.0.rind.x86_64.ssse3.advance_xor._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Product.0.rind.x86_64.ssse3.rows_top._native.bv_decide.ax_1_14,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.advance_eight._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.advance_low._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.fold_row._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.high_eq._native.bv_decide.ax_1_17,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.reduce_eq._native.bv_decide.ax_1_17,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_15,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_20,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_25,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_30,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_eq._native.bv_decide.ax_1_17,
 _private.Rind.X86_64.GhashSsse3Table.0.rind.x86_64.ssse3.times_x_spec._native.bv_decide.ax_1_20,
 _private.Rind.X86_64.GhashSsse3Table.0.rind.x86_64.ssse3.xor_spec._native.bv_decide.ax_1_17,
 _private.Rind.X86_64.GhashWide.0.rind.x86_64.wide.distribute._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashWide.0.rind.x86_64.wide.extra_eq._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.GhashWide.0.rind.x86_64.wide.mul_spec._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.GhashWide.0.rind.x86_64.wide.mul_spec._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesHelpers.0.Rind.X86_64.Vpaes.smear_eq._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.VpaesKeys.0.Rind.X86_64.Vpaes.join192._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.VpaesKeys.0.Rind.X86_64.Vpaes.smear_window._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_11,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.low_eq._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.next_eq._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.pre._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.rcon_next._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.rotate._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_15,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_20,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_15,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_20,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness kdf.sender_seal_spec using discharge_witness_hpke_sender_seal_spec with [
  sysv_x86_64_call.sha1, sysv_x86_64_call.vghmac,
  compress_avx_spec,
  sha256_block_data_order_avx2_generated,
  sha256_block_data_order_avx_spec_generated,
  sha256_block_data_order_nohw_spec_generated,
  sha256_block_data_order_ssse3_spec_generated,
  sha256_compress_blocks_shaext_generated,
  sha256_finish_shaext_generated,
  sha512_block_data_order_avx2_generated,
  sha512_block_data_order_nohw_spec_generated,
  join_masked._native.bv_decide.ax_1_5,
  integer.join_halves._native.bv_decide.ax_1_5,
  integer.reduce_bv._native.bv_decide.ax_1_6,
  integer.skBV_halves._native.bv_decide.ax_1_5,
  integer.xor_halves._native.bv_decide.ax_1_5,
  ssse3.mask_high._native.bv_decide.ax_1_7,
  ssse3.round_len._native.bv_decide.ax_1_5,
  ssse3.advance_xor._native.bv_decide.ax_1_5,
  ssse3.rows_top._native.bv_decide.ax_1_14,
  ssse3.advance_eight._native.bv_decide.ax_1_5,
  ssse3.advance_low._native.bv_decide.ax_1_5,
  ssse3.fold_row._native.bv_decide.ax_1_5,
  ssse3.high_eq._native.bv_decide.ax_1_17,
  ssse3.reduce_eq._native.bv_decide.ax_1_17,
  ssse3.spill_bound._native.bv_decide.ax_1_10,
  ssse3.spill_bound._native.bv_decide.ax_1_15,
  ssse3.spill_bound._native.bv_decide.ax_1_20,
  ssse3.spill_bound._native.bv_decide.ax_1_25,
  ssse3.spill_bound._native.bv_decide.ax_1_30,
  ssse3.spill_bound._native.bv_decide.ax_1_5,
  ssse3.spill_eq._native.bv_decide.ax_1_17,
  ssse3.times_x_spec._native.bv_decide.ax_1_20,
  ssse3.xor_spec._native.bv_decide.ax_1_17,
  wide.distribute._native.bv_decide.ax_1_5,
  wide.extra_eq._native.bv_decide.ax_1_7,
  wide.mul_spec._native.bv_decide.ax_1_10,
  wide.mul_spec._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.smear_eq._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.join192._native.bv_decide.ax_1_6,
  Rind.X86_64.Vpaes.smear_window._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_11,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.low_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.next_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.pre._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rcon_next._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rotate._native.bv_decide.ax_1_7,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_10,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_15,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_20,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_5,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_10,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_15,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_20,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_5, sysv_x86_64_call.ghash, sysv_x86_64_call.vgchacha20poly1305]
#bv_axioms kdf.sender_seal_spec avx2_update_spec avx512_update_spec counter_block_spec
  gcm128_encrypt_opt_spec gcm256_encrypt_opt_spec vg_aes_gcm_prepare_vpclmul_avx512_ffi
  vg_aes_gcm_seal_contiguous_prepared_vaes_vpclmul_avx512_ffi sysv_x86_64_call.vpaes

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_hpke_recipient_open_spec witnesses rind.x86_64.kdf.recipient_open_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ s, chacha20.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s) ∧
     ∃ t,
       chacha20.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open 0#usize =
         Aeneas.Std.Result.ok
           (some
             t)]; additional axioms: [rind.x86_64.compress_avx_spec,
 rind.x86_64.sha256_block_data_order_avx2_generated,
 rind.x86_64.sha256_block_data_order_avx_spec_generated,
 rind.x86_64.sha256_block_data_order_nohw_spec_generated,
 rind.x86_64.sha256_block_data_order_ssse3_spec_generated,
 rind.x86_64.sha256_compress_blocks_shaext_generated,
 rind.x86_64.sha256_finish_shaext_generated,
 rind.x86_64.sha512_block_data_order_avx2_generated,
 rind.x86_64.sha512_block_data_order_nohw_spec_generated,
 rind.x86_64.sysv_x86_64_call.ghash,
 rind.x86_64.sysv_x86_64_call.sha1,
 rind.x86_64.sysv_x86_64_call.vgchacha20poly1305,
 rind.x86_64.sysv_x86_64_call.vghmac,
 _private.Rind.X86_64.GhashNohw.0.rind.x86_64.join_masked._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashFold.0.rind.x86_64.integer.join_halves._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashFold.0.rind.x86_64.integer.reduce_bv._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.GhashFold.0.rind.x86_64.integer.skBV_halves._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashFold.0.rind.x86_64.integer.xor_halves._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3.0.rind.x86_64.ssse3.mask_high._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.GhashSsse3.0.rind.x86_64.ssse3.round_len._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Product.0.rind.x86_64.ssse3.advance_xor._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Product.0.rind.x86_64.ssse3.rows_top._native.bv_decide.ax_1_14,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.advance_eight._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.advance_low._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.fold_row._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.high_eq._native.bv_decide.ax_1_17,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.reduce_eq._native.bv_decide.ax_1_17,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_15,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_20,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_25,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_30,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_eq._native.bv_decide.ax_1_17,
 _private.Rind.X86_64.GhashSsse3Table.0.rind.x86_64.ssse3.times_x_spec._native.bv_decide.ax_1_20,
 _private.Rind.X86_64.GhashSsse3Table.0.rind.x86_64.ssse3.xor_spec._native.bv_decide.ax_1_17,
 _private.Rind.X86_64.GhashWide.0.rind.x86_64.wide.distribute._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashWide.0.rind.x86_64.wide.extra_eq._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.GhashWide.0.rind.x86_64.wide.mul_spec._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.GhashWide.0.rind.x86_64.wide.mul_spec._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesHelpers.0.Rind.X86_64.Vpaes.smear_eq._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.VpaesKeys.0.Rind.X86_64.Vpaes.join192._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.VpaesKeys.0.Rind.X86_64.Vpaes.smear_window._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_11,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.low_eq._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.next_eq._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.pre._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.rcon_next._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.rotate._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_15,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_20,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_15,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_20,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness kdf.recipient_open_spec using discharge_witness_hpke_recipient_open_spec with [
  sysv_x86_64_call.sha1, sysv_x86_64_call.vghmac,
  compress_avx_spec,
  sha256_block_data_order_avx2_generated,
  sha256_block_data_order_avx_spec_generated,
  sha256_block_data_order_nohw_spec_generated,
  sha256_block_data_order_ssse3_spec_generated,
  sha256_compress_blocks_shaext_generated,
  sha256_finish_shaext_generated,
  sha512_block_data_order_avx2_generated,
  sha512_block_data_order_nohw_spec_generated,
  join_masked._native.bv_decide.ax_1_5,
  integer.join_halves._native.bv_decide.ax_1_5,
  integer.reduce_bv._native.bv_decide.ax_1_6,
  integer.skBV_halves._native.bv_decide.ax_1_5,
  integer.xor_halves._native.bv_decide.ax_1_5,
  ssse3.mask_high._native.bv_decide.ax_1_7,
  ssse3.round_len._native.bv_decide.ax_1_5,
  ssse3.advance_xor._native.bv_decide.ax_1_5,
  ssse3.rows_top._native.bv_decide.ax_1_14,
  ssse3.advance_eight._native.bv_decide.ax_1_5,
  ssse3.advance_low._native.bv_decide.ax_1_5,
  ssse3.fold_row._native.bv_decide.ax_1_5,
  ssse3.high_eq._native.bv_decide.ax_1_17,
  ssse3.reduce_eq._native.bv_decide.ax_1_17,
  ssse3.spill_bound._native.bv_decide.ax_1_10,
  ssse3.spill_bound._native.bv_decide.ax_1_15,
  ssse3.spill_bound._native.bv_decide.ax_1_20,
  ssse3.spill_bound._native.bv_decide.ax_1_25,
  ssse3.spill_bound._native.bv_decide.ax_1_30,
  ssse3.spill_bound._native.bv_decide.ax_1_5,
  ssse3.spill_eq._native.bv_decide.ax_1_17,
  ssse3.times_x_spec._native.bv_decide.ax_1_20,
  ssse3.xor_spec._native.bv_decide.ax_1_17,
  wide.distribute._native.bv_decide.ax_1_5,
  wide.extra_eq._native.bv_decide.ax_1_7,
  wide.mul_spec._native.bv_decide.ax_1_10,
  wide.mul_spec._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.smear_eq._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.join192._native.bv_decide.ax_1_6,
  Rind.X86_64.Vpaes.smear_window._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_11,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.low_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.next_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.pre._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rcon_next._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rotate._native.bv_decide.ax_1_7,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_10,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_15,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_20,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_5,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_10,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_15,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_20,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_5, sysv_x86_64_call.ghash, sysv_x86_64_call.vgchacha20poly1305]
#bv_axioms kdf.recipient_open_spec avx2_update_spec avx512_update_spec counter_block_spec sysv_x86_64_call.compare sysv_x86_64_call.vpaes
  ct_compare_bytes_generated gcm128_decrypt_opt_spec gcm256_decrypt_opt_spec
  vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_ffi vg_aes_gcm_prepare_vpclmul_avx512_ffi

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_hpke_recipient_open_spec witnesses rind.x86_64.kdf.recipient_open_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ s, chacha20.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s) ∧
     ∃ t,
       chacha20.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open 0#usize =
         Aeneas.Std.Result.ok
           (some
             t)]; additional axioms: [rind.x86_64.compress_avx_spec,
 rind.x86_64.sha256_block_data_order_avx2_generated,
 rind.x86_64.sha256_block_data_order_avx_spec_generated,
 rind.x86_64.sha256_block_data_order_nohw_spec_generated,
 rind.x86_64.sha256_block_data_order_ssse3_spec_generated,
 rind.x86_64.sha256_compress_blocks_shaext_generated,
 rind.x86_64.sha256_finish_shaext_generated,
 rind.x86_64.sha512_block_data_order_avx2_generated,
 rind.x86_64.sha512_block_data_order_nohw_spec_generated,
 rind.x86_64.sysv_x86_64_call.ghash,
 rind.x86_64.sysv_x86_64_call.sha1,
 rind.x86_64.sysv_x86_64_call.vgchacha20poly1305,
 rind.x86_64.sysv_x86_64_call.vghmac,
 _private.Rind.X86_64.GhashNohw.0.rind.x86_64.join_masked._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashFold.0.rind.x86_64.integer.join_halves._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashFold.0.rind.x86_64.integer.reduce_bv._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.GhashFold.0.rind.x86_64.integer.skBV_halves._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashFold.0.rind.x86_64.integer.xor_halves._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3.0.rind.x86_64.ssse3.mask_high._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.GhashSsse3.0.rind.x86_64.ssse3.round_len._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Product.0.rind.x86_64.ssse3.advance_xor._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Product.0.rind.x86_64.ssse3.rows_top._native.bv_decide.ax_1_14,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.advance_eight._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.advance_low._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.fold_row._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.high_eq._native.bv_decide.ax_1_17,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.reduce_eq._native.bv_decide.ax_1_17,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_15,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_20,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_25,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_30,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_eq._native.bv_decide.ax_1_17,
 _private.Rind.X86_64.GhashSsse3Table.0.rind.x86_64.ssse3.times_x_spec._native.bv_decide.ax_1_20,
 _private.Rind.X86_64.GhashSsse3Table.0.rind.x86_64.ssse3.xor_spec._native.bv_decide.ax_1_17,
 _private.Rind.X86_64.GhashWide.0.rind.x86_64.wide.distribute._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashWide.0.rind.x86_64.wide.extra_eq._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.GhashWide.0.rind.x86_64.wide.mul_spec._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.GhashWide.0.rind.x86_64.wide.mul_spec._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesHelpers.0.Rind.X86_64.Vpaes.smear_eq._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.VpaesKeys.0.Rind.X86_64.Vpaes.join192._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.VpaesKeys.0.Rind.X86_64.Vpaes.smear_window._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_11,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.low_eq._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.next_eq._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.pre._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.rcon_next._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.rotate._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_15,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_20,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_15,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_20,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_5] -/
#guard_msgs (whitespace := lax) in
#check_witness kdf.recipient_open_panic_free using discharge_witness_hpke_recipient_open_spec with [
  sysv_x86_64_call.sha1, sysv_x86_64_call.vghmac,
  compress_avx_spec,
  sha256_block_data_order_avx2_generated,
  sha256_block_data_order_avx_spec_generated,
  sha256_block_data_order_nohw_spec_generated,
  sha256_block_data_order_ssse3_spec_generated,
  sha256_compress_blocks_shaext_generated,
  sha256_finish_shaext_generated,
  sha512_block_data_order_avx2_generated,
  sha512_block_data_order_nohw_spec_generated,
  join_masked._native.bv_decide.ax_1_5,
  integer.join_halves._native.bv_decide.ax_1_5,
  integer.reduce_bv._native.bv_decide.ax_1_6,
  integer.skBV_halves._native.bv_decide.ax_1_5,
  integer.xor_halves._native.bv_decide.ax_1_5,
  ssse3.mask_high._native.bv_decide.ax_1_7,
  ssse3.round_len._native.bv_decide.ax_1_5,
  ssse3.advance_xor._native.bv_decide.ax_1_5,
  ssse3.rows_top._native.bv_decide.ax_1_14,
  ssse3.advance_eight._native.bv_decide.ax_1_5,
  ssse3.advance_low._native.bv_decide.ax_1_5,
  ssse3.fold_row._native.bv_decide.ax_1_5,
  ssse3.high_eq._native.bv_decide.ax_1_17,
  ssse3.reduce_eq._native.bv_decide.ax_1_17,
  ssse3.spill_bound._native.bv_decide.ax_1_10,
  ssse3.spill_bound._native.bv_decide.ax_1_15,
  ssse3.spill_bound._native.bv_decide.ax_1_20,
  ssse3.spill_bound._native.bv_decide.ax_1_25,
  ssse3.spill_bound._native.bv_decide.ax_1_30,
  ssse3.spill_bound._native.bv_decide.ax_1_5,
  ssse3.spill_eq._native.bv_decide.ax_1_17,
  ssse3.times_x_spec._native.bv_decide.ax_1_20,
  ssse3.xor_spec._native.bv_decide.ax_1_17,
  wide.distribute._native.bv_decide.ax_1_5,
  wide.extra_eq._native.bv_decide.ax_1_7,
  wide.mul_spec._native.bv_decide.ax_1_10,
  wide.mul_spec._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.smear_eq._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.join192._native.bv_decide.ax_1_6,
  Rind.X86_64.Vpaes.smear_window._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_11,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.low_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.next_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.pre._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rcon_next._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rotate._native.bv_decide.ax_1_7,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_10,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_15,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_20,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_5,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_10,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_15,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_20,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_5, sysv_x86_64_call.ghash, sysv_x86_64_call.vgchacha20poly1305]
#bv_axioms kdf.recipient_open_panic_free avx2_update_spec avx512_update_spec counter_block_spec
  sysv_x86_64_call.compare sysv_x86_64_call.vpaes ct_compare_bytes_generated gcm128_decrypt_opt_spec gcm256_decrypt_opt_spec
  vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_ffi vg_aes_gcm_prepare_vpclmul_avx512_ffi

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_hpkeExporterSchedule witnesses rind.x86_64.kdf.exporter_schedule_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p]; additional axioms: [rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs in
#check_witness kdf.exporter_schedule_spec using discharge_witness_hpkeExporterSchedule with [sysv_x86_64_call.vghmac]

/-- info: 'rind.x86_64.kdf.exporter_schedule_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms kdf.exporter_schedule_spec

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_hpkeSchedule witnesses rind.x86_64.kdf.schedule_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p]; additional axioms: [rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs in
#check_witness kdf.schedule_spec using discharge_witness_hpkeSchedule with [sysv_x86_64_call.vghmac]
#bv_axioms kdf.schedule_spec compress_avx_spec sha256_block_data_order_avx2_generated
  sha256_block_data_order_avx_spec_generated sha256_block_data_order_nohw_spec_generated
  sha256_block_data_order_ssse3_spec_generated sha256_compress_blocks_shaext_generated
  sha256_finish_shaext_generated sha512_block_data_order_avx2_generated
  sha512_block_data_order_nohw_spec_generated
  sysv_x86_64_call.ghash sysv_x86_64_call.sha1 sysv_x86_64_call.vpaes

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_hpke_sender_result witnesses rind.x86_64.setup.sender_result; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.x86_64.mlkem_basemul_k2_generated,
 rind.x86_64.mlkem_basemul_k3_generated,
 rind.x86_64.mlkem_basemul_k4_generated,
 rind.x86_64.mlkem_compress_d10_generated,
 rind.x86_64.mlkem_compress_d11_generated,
 rind.x86_64.mlkem_compress_d4_generated,
 rind.x86_64.mlkem_compress_d5_generated,
 rind.x86_64.mlkem_frombytes_generated,
 rind.x86_64.mlkem_intt_generated,
 rind.x86_64.mlkem_mulcache_compute_generated,
 rind.x86_64.mlkem_ntt_generated,
 rind.x86_64.mlkem_reduce_generated,
 rind.x86_64.mlkem_rej_uniform_vartime_unchecked_generated,
 rind.x86_64.mlkem_unpack_generated,
 rind.x86_64.sha3_keccak4_f1600_spec_generated,
 rind.x86_64.sha3_keccak_f1600_spec_generated,
 rind.x86_64.vg_mlkem768_encaps_ffi,
 rind.x86_64.vg_mlkem768_encaps_h_ffi,
 rind.x86_64.sysv_x86_64_call.keccak,
 rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs in
#check_witness setup.sender_result using discharge_witness_hpke_sender_result with [sysv_x86_64_call.keccak,
  sysv_x86_64_call.vghmac,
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
    vg_mlkem768_encaps_ffi,
    vg_mlkem768_encaps_h_ffi]
#bv_axioms setup.sender_result compress_avx_spec sha256_block_data_order_avx2_generated
  sha256_block_data_order_avx_spec_generated sha256_block_data_order_nohw_spec_generated
  sha256_block_data_order_ssse3_spec_generated sha256_compress_blocks_shaext_generated
  sha256_finish_shaext_generated sha512_block_data_order_avx2_generated
  sha512_block_data_order_nohw_spec_generated
  sysv_x86_64_call.ghash sysv_x86_64_call.sha1 sysv_x86_64_call.vpaes

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_hpke_recipient_result witnesses rind.x86_64.setup.recipient_result; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p,
       low.x86_64.sha512.path =
         Aeneas.Std.Result.ok
           p]; additional axioms: [rind.x86_64.ct_compare_bytes_generated,
 rind.x86_64.mlkem_basemul_k2_generated,
 rind.x86_64.mlkem_basemul_k3_generated,
 rind.x86_64.mlkem_basemul_k4_generated,
 rind.x86_64.mlkem_compress_d10_generated,
 rind.x86_64.mlkem_compress_d11_generated,
 rind.x86_64.mlkem_compress_d4_generated,
 rind.x86_64.mlkem_compress_d5_generated,
 rind.x86_64.mlkem_frombytes_generated,
 rind.x86_64.mlkem_intt_generated,
 rind.x86_64.mlkem_mulcache_compute_generated,
 rind.x86_64.mlkem_ntt_generated,
 rind.x86_64.mlkem_reduce_generated,
 rind.x86_64.mlkem_rej_uniform_vartime_unchecked_generated,
 rind.x86_64.mlkem_unpack_generated,
 rind.x86_64.sha3_keccak4_f1600_spec_generated,
 rind.x86_64.sha3_keccak_f1600_spec_generated,
 rind.x86_64.vg_mlkem768_decaps_ffi,
 rind.x86_64.sysv_x86_64_call.compare,
 rind.x86_64.sysv_x86_64_call.keccak,
 rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs in
#check_witness setup.recipient_result using discharge_witness_hpke_recipient_result with [sysv_x86_64_call.keccak,
  sysv_x86_64_call.vghmac,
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
  vg_mlkem768_decaps_ffi, sysv_x86_64_call.compare]
#bv_axioms setup.recipient_result compress_avx_spec sha256_block_data_order_avx2_generated
  sha256_block_data_order_avx_spec_generated sha256_block_data_order_nohw_spec_generated
  sha256_block_data_order_ssse3_spec_generated sha256_compress_blocks_shaext_generated
  sha256_finish_shaext_generated sha512_block_data_order_avx2_generated
  sha512_block_data_order_nohw_spec_generated
  sysv_x86_64_call.ghash sysv_x86_64_call.sha1 sysv_x86_64_call.vpaes

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_hpke_recipient_result witnesses rind.x86_64.setup.recipient_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p,
       low.x86_64.sha512.path =
         Aeneas.Std.Result.ok
           p]; additional axioms: [rind.x86_64.ct_compare_bytes_generated,
 rind.x86_64.mlkem_basemul_k2_generated,
 rind.x86_64.mlkem_basemul_k3_generated,
 rind.x86_64.mlkem_basemul_k4_generated,
 rind.x86_64.mlkem_compress_d10_generated,
 rind.x86_64.mlkem_compress_d11_generated,
 rind.x86_64.mlkem_compress_d4_generated,
 rind.x86_64.mlkem_compress_d5_generated,
 rind.x86_64.mlkem_frombytes_generated,
 rind.x86_64.mlkem_intt_generated,
 rind.x86_64.mlkem_mulcache_compute_generated,
 rind.x86_64.mlkem_ntt_generated,
 rind.x86_64.mlkem_reduce_generated,
 rind.x86_64.mlkem_rej_uniform_vartime_unchecked_generated,
 rind.x86_64.mlkem_unpack_generated,
 rind.x86_64.sha3_keccak4_f1600_spec_generated,
 rind.x86_64.sha3_keccak_f1600_spec_generated,
 rind.x86_64.vg_mlkem768_decaps_ffi,
 rind.x86_64.sysv_x86_64_call.compare,
 rind.x86_64.sysv_x86_64_call.keccak,
 rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs (whitespace := lax) in
#check_witness setup.recipient_panic_free using discharge_witness_hpke_recipient_result with [sysv_x86_64_call.keccak,
  sysv_x86_64_call.vghmac,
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
  vg_mlkem768_decaps_ffi, sysv_x86_64_call.compare]
#bv_axioms setup.recipient_panic_free compress_avx_spec sha256_block_data_order_avx2_generated
  sha256_block_data_order_avx_spec_generated sha256_block_data_order_nohw_spec_generated
  sha256_block_data_order_ssse3_spec_generated sha256_compress_blocks_shaext_generated
  sha256_finish_shaext_generated sha512_block_data_order_avx2_generated
  sha512_block_data_order_nohw_spec_generated
  sysv_x86_64_call.ghash sysv_x86_64_call.sha1 sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.hpke.x25519_parse witnesses rind.x86_64.setup.x25519_parse; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness setup.x25519_parse using witness.hpke.x25519_parse

/-- info: 'rind.x86_64.setup.x25519_parse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.x25519_parse

/-- info: rind.x86_64.witness.hpke.p256_parse witnesses rind.x86_64.setup.p256_parse; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness setup.p256_parse using witness.hpke.p256_parse

/-- info: 'rind.x86_64.setup.p256_parse' depends on axioms: [propext,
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
 bignum_tomont_p256_spec_generated] -/
#guard_msgs in
#print axioms setup.p256_parse

/-- info: rind.x86_64.witness.hpke.agreementSpki witnesses rind.x86_64.setup.agreement_spki_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness setup.agreement_spki_panic_free using witness.hpke.agreementSpki

/-- info: 'rind.x86_64.setup.agreement_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_add_p384_spec_generated,
 bignum_add_p521_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated] -/
#guard_msgs (whitespace := lax) in
#print axioms setup.agreement_spki_panic_free

/-- info: rind.x86_64.witness.hpke.x25519_parse witnesses rind.x86_64.setup.p384_parse; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness setup.p384_parse using witness.hpke.x25519_parse

/-- info: 'rind.x86_64.setup.p384_parse' depends on axioms: [propext,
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
 bignum_tomont_p384_spec_generated] -/
#guard_msgs in
#print axioms setup.p384_parse

/-- info: rind.x86_64.witness.hpke.x25519_parse witnesses rind.x86_64.setup.p521_parse; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness setup.p521_parse using witness.hpke.x25519_parse

/-- info: 'rind.x86_64.setup.p521_parse' depends on axioms: [propext,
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
 bignum_sqr_p521_spec_generated] -/
#guard_msgs in
#print axioms setup.p521_parse

/-- info: rind.x86_64.witness.hpke.recipient_length witnesses rind.x86_64.setup.recipient_length; outside facts: [] -/
#guard_msgs in
#check_witness setup.recipient_length using witness.hpke.recipient_length

/-- info: 'rind.x86_64.setup.recipient_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.recipient_length

/-- info: rind.x86_64.witness.hpke.recipient_hybrid witnesses rind.x86_64.setup.recipient_hybrid; outside facts: [] -/
#guard_msgs in
#check_witness setup.recipient_hybrid using witness.hpke.recipient_hybrid

/-- info: 'rind.x86_64.setup.recipient_hybrid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.recipient_hybrid

/-- info: rind.x86_64.witness.hpke.dh_pair witnesses rind.x86_64.setup.dh_pair; outside facts: [] -/
#guard_msgs in
#check_witness setup.dh_pair using witness.hpke.dh_pair

/-- info: 'rind.x86_64.setup.dh_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.dh_pair

/-- info: rind.x86_64.witness.hpke.dh_derive_x25519 witnesses rind.x86_64.setup.dh_derive_x25519; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p,
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness setup.dh_derive_x25519 using witness.hpke.dh_derive_x25519

/-- info: 'rind.x86_64.setup.dh_derive_x25519' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 curve25519_x25519base_alt_spec_generated,
 curve25519_x25519base_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 vg_x25519_base_ffi,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms setup.dh_derive_x25519

/-- info: rind.x86_64.witness.hpke.dh_derive_p256 witnesses rind.x86_64.setup.dh_derive_p256; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness setup.dh_derive_p256 using witness.hpke.dh_derive_p256

/-- info: 'rind.x86_64.setup.dh_derive_p256' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 vg_p256_public_key_ffi,
 sysv_x86_64_call.affine,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms setup.dh_derive_p256

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_hpke_dh_derive_p384 witnesses rind.x86_64.setup.dh_derive_p384; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p]; additional axioms: [rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs in
#check_witness setup.dh_derive_p384 using discharge_witness_hpke_dh_derive_p384 with [sysv_x86_64_call.vghmac]

/-- info: 'rind.x86_64.setup.dh_derive_p384' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 compress_avx_spec,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 vg_p384_public_key_ffi,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.mixadd,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms setup.dh_derive_p384

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_hpke_dh_derive_p521 witnesses rind.x86_64.setup.dh_derive_p521; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p]; additional axioms: [rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs in
#check_witness setup.dh_derive_p521 using discharge_witness_hpke_dh_derive_p521 with [sysv_x86_64_call.vghmac]

/-- info: 'rind.x86_64.setup.dh_derive_p521' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 compress_avx_spec,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms setup.dh_derive_p521

/-- info: rind.x86_64.witness.hpke.recipient_parse witnesses rind.x86_64.setup.recipient_parse; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness setup.recipient_parse using witness.hpke.recipient_parse

/-- info: 'rind.x86_64.setup.recipient_parse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.recipient_parse

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_hpke_dh_decap_result witnesses rind.x86_64.setup.dh_decap_result; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p,
       low.x86_64.sha512.path =
         Aeneas.Std.Result.ok
           p]; additional axioms: [rind.x86_64.bignum_add_p384_spec_generated,
 rind.x86_64.bignum_demont_p384_alt_spec_generated,
 rind.x86_64.bignum_demont_p384_spec_generated,
 rind.x86_64.bignum_eq_spec_generated,
 rind.x86_64.bignum_inv_p384_spec_generated,
 rind.x86_64.bignum_montmul_p384_alt_spec_generated,
 rind.x86_64.bignum_montmul_p384_spec_generated,
 rind.x86_64.bignum_montsqr_p384_alt_spec_generated,
 rind.x86_64.bignum_montsqr_p384_spec_generated,
 rind.x86_64.bignum_mux_unchecked_spec_generated,
 rind.x86_64.bignum_neg_p384_spec_generated,
 rind.x86_64.bignum_tomont_p384_alt_spec_generated,
 rind.x86_64.bignum_tomont_p384_spec_generated,
 rind.x86_64.p384_montjscalarmul_alt_spec_generated,
 rind.x86_64.p384_montjscalarmul_spec_generated,
 rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs in
#check_witness setup.dh_decap_result using discharge_witness_hpke_dh_decap_result with [
  sysv_x86_64_call.vghmac,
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
    p384_montjscalarmul_alt_spec_generated,
    p384_montjscalarmul_spec_generated]

/-- info: 'rind.x86_64.setup.dh_decap_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms setup.dh_decap_result

/-- info: rind.x86_64.witness.hpke.dh_encap_result witnesses rind.x86_64.setup.dh_encap_result; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness setup.dh_encap_result using witness.hpke.dh_encap_result

/-- info: 'rind.x86_64.setup.dh_encap_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms setup.dh_encap_result

/-- info: rind.x86_64.witness.hpke.pq_public witnesses rind.x86_64.setup.pq_public; outside facts: [] -/
#guard_msgs in
#check_witness setup.pq_public using witness.hpke.pq_public

/-- info: 'rind.x86_64.setup.pq_public' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.pq_public

/-- info: rind.x86_64.witness.hpke.pq_ciphertext witnesses rind.x86_64.setup.pq_ciphertext; outside facts: [] -/
#guard_msgs in
#check_witness setup.pq_ciphertext using witness.hpke.pq_ciphertext

/-- info: 'rind.x86_64.setup.pq_ciphertext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.pq_ciphertext

/-- info: rind.x86_64.witness.hpke.pq_public witnesses rind.x86_64.setup.pq_encap_result; outside facts: [] -/
#guard_msgs in
#check_witness setup.pq_encap_result using witness.hpke.pq_public

/-- info: 'rind.x86_64.setup.pq_encap_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.pq_encap_result

/-- info: rind.x86_64.witness.hpke.pq_decap_result witnesses rind.x86_64.setup.pq_decap_result; outside facts: [] -/
#guard_msgs in
#check_witness setup.pq_decap_result using witness.hpke.pq_decap_result

/-- info: 'rind.x86_64.setup.pq_decap_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.pq_decap_result

/-- info: rind.x86_64.witness.hpke.mlkem_seed witnesses rind.x86_64.setup.mlkem_seed; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_secret_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness setup.mlkem_seed using witness.hpke.mlkem_seed

/-- info: 'rind.x86_64.setup.mlkem_seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.mlkem_seed

/-- info: rind.x86_64.witness.hpke.xwing_seed witnesses rind.x86_64.setup.xwing_seed; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_secret_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness setup.xwing_seed using witness.hpke.xwing_seed

/-- info: 'rind.x86_64.setup.xwing_seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.xwing_seed

/-- info: rind.x86_64.witness.hpke.mlkem_bad_length witnesses rind.x86_64.setup.mlkem_bad_length; outside facts: [] -/
#guard_msgs in
#check_witness setup.mlkem_bad_length using witness.hpke.mlkem_bad_length

/-- info: 'rind.x86_64.setup.mlkem_bad_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.mlkem_bad_length

/-- info: rind.x86_64.witness.hpke.xwing_bad_length witnesses rind.x86_64.setup.xwing_bad_length; outside facts: [] -/
#guard_msgs in
#check_witness setup.xwing_bad_length using witness.hpke.xwing_bad_length

/-- info: 'rind.x86_64.setup.xwing_bad_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.xwing_bad_length

/-- info: rind.x86_64.witness.hpke.scalar_bytes witnesses rind.x86_64.setup.scalar_bytes; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_secret_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness setup.scalar_bytes using witness.hpke.scalar_bytes

/-- info: 'rind.x86_64.setup.scalar_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.scalar_bytes

/-- info: rind.x86_64.witness.hpke.dh_private witnesses rind.x86_64.setup.dh_private; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_secret_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness setup.dh_private using witness.hpke.dh_private

/-- info: 'rind.x86_64.setup.dh_private' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.dh_private

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_hpke_first_seal witnesses rind.x86_64.setup.first_seal; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ s, chacha20.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s) ∧
     ∃ t,
       chacha20.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal 0#usize =
         Aeneas.Std.Result.ok
           (some
             t)]; additional axioms: [rind.x86_64.compress_avx_spec,
 rind.x86_64.sha256_block_data_order_avx2_generated,
 rind.x86_64.sha256_block_data_order_avx_spec_generated,
 rind.x86_64.sha256_block_data_order_nohw_spec_generated,
 rind.x86_64.sha256_block_data_order_ssse3_spec_generated,
 rind.x86_64.sha256_compress_blocks_shaext_generated,
 rind.x86_64.sha256_finish_shaext_generated,
 rind.x86_64.sha512_block_data_order_avx2_generated,
 rind.x86_64.sha512_block_data_order_nohw_spec_generated,
 rind.x86_64.sysv_x86_64_call.ghash,
 rind.x86_64.sysv_x86_64_call.sha1,
 rind.x86_64.sysv_x86_64_call.vgchacha20poly1305,
 rind.x86_64.sysv_x86_64_call.vghmac,
 _private.Rind.X86_64.GhashNohw.0.rind.x86_64.join_masked._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashFold.0.rind.x86_64.integer.join_halves._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashFold.0.rind.x86_64.integer.reduce_bv._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.GhashFold.0.rind.x86_64.integer.skBV_halves._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashFold.0.rind.x86_64.integer.xor_halves._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3.0.rind.x86_64.ssse3.mask_high._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.GhashSsse3.0.rind.x86_64.ssse3.round_len._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Product.0.rind.x86_64.ssse3.advance_xor._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Product.0.rind.x86_64.ssse3.rows_top._native.bv_decide.ax_1_14,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.advance_eight._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.advance_low._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.fold_row._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.high_eq._native.bv_decide.ax_1_17,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.reduce_eq._native.bv_decide.ax_1_17,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_15,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_20,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_25,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_30,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_eq._native.bv_decide.ax_1_17,
 _private.Rind.X86_64.GhashSsse3Table.0.rind.x86_64.ssse3.times_x_spec._native.bv_decide.ax_1_20,
 _private.Rind.X86_64.GhashSsse3Table.0.rind.x86_64.ssse3.xor_spec._native.bv_decide.ax_1_17,
 _private.Rind.X86_64.GhashWide.0.rind.x86_64.wide.distribute._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashWide.0.rind.x86_64.wide.extra_eq._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.GhashWide.0.rind.x86_64.wide.mul_spec._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.GhashWide.0.rind.x86_64.wide.mul_spec._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesHelpers.0.Rind.X86_64.Vpaes.smear_eq._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.VpaesKeys.0.Rind.X86_64.Vpaes.join192._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.VpaesKeys.0.Rind.X86_64.Vpaes.smear_window._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_11,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.low_eq._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.next_eq._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.pre._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.rcon_next._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.rotate._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_15,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_20,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_15,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_20,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness setup.first_seal using discharge_witness_hpke_first_seal with [
  sysv_x86_64_call.sha1, sysv_x86_64_call.vghmac,
  compress_avx_spec,
  sha256_block_data_order_avx2_generated,
  sha256_block_data_order_avx_spec_generated,
  sha256_block_data_order_nohw_spec_generated,
  sha256_block_data_order_ssse3_spec_generated,
  sha256_compress_blocks_shaext_generated,
  sha256_finish_shaext_generated,
  sha512_block_data_order_avx2_generated,
  sha512_block_data_order_nohw_spec_generated,
  join_masked._native.bv_decide.ax_1_5,
  integer.join_halves._native.bv_decide.ax_1_5,
  integer.reduce_bv._native.bv_decide.ax_1_6,
  integer.skBV_halves._native.bv_decide.ax_1_5,
  integer.xor_halves._native.bv_decide.ax_1_5,
  ssse3.mask_high._native.bv_decide.ax_1_7,
  ssse3.round_len._native.bv_decide.ax_1_5,
  ssse3.advance_xor._native.bv_decide.ax_1_5,
  ssse3.rows_top._native.bv_decide.ax_1_14,
  ssse3.advance_eight._native.bv_decide.ax_1_5,
  ssse3.advance_low._native.bv_decide.ax_1_5,
  ssse3.fold_row._native.bv_decide.ax_1_5,
  ssse3.high_eq._native.bv_decide.ax_1_17,
  ssse3.reduce_eq._native.bv_decide.ax_1_17,
  ssse3.spill_bound._native.bv_decide.ax_1_10,
  ssse3.spill_bound._native.bv_decide.ax_1_15,
  ssse3.spill_bound._native.bv_decide.ax_1_20,
  ssse3.spill_bound._native.bv_decide.ax_1_25,
  ssse3.spill_bound._native.bv_decide.ax_1_30,
  ssse3.spill_bound._native.bv_decide.ax_1_5,
  ssse3.spill_eq._native.bv_decide.ax_1_17,
  ssse3.times_x_spec._native.bv_decide.ax_1_20,
  ssse3.xor_spec._native.bv_decide.ax_1_17,
  wide.distribute._native.bv_decide.ax_1_5,
  wide.extra_eq._native.bv_decide.ax_1_7,
  wide.mul_spec._native.bv_decide.ax_1_10,
  wide.mul_spec._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.smear_eq._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.join192._native.bv_decide.ax_1_6,
  Rind.X86_64.Vpaes.smear_window._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_11,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.low_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.next_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.pre._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rcon_next._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rotate._native.bv_decide.ax_1_7,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_10,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_15,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_20,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_5,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_10,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_15,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_20,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_5, sysv_x86_64_call.ghash, sysv_x86_64_call.vgchacha20poly1305]
#bv_axioms setup.first_seal avx2_update_spec avx512_update_spec counter_block_spec gcm128_encrypt_opt_spec
  gcm256_encrypt_opt_spec vg_aes_gcm_prepare_vpclmul_avx512_ffi
  vg_aes_gcm_seal_contiguous_prepared_vaes_vpclmul_avx512_ffi sysv_x86_64_call.vpaes

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_hpke_first_open witnesses rind.x86_64.setup.first_open; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ s, chacha20.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s) ∧
     ∃ t,
       chacha20.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open 0#usize =
         Aeneas.Std.Result.ok
           (some
             t)]; additional axioms: [rind.x86_64.compress_avx_spec,
 rind.x86_64.sha256_block_data_order_avx2_generated,
 rind.x86_64.sha256_block_data_order_avx_spec_generated,
 rind.x86_64.sha256_block_data_order_nohw_spec_generated,
 rind.x86_64.sha256_block_data_order_ssse3_spec_generated,
 rind.x86_64.sha256_compress_blocks_shaext_generated,
 rind.x86_64.sha256_finish_shaext_generated,
 rind.x86_64.sha512_block_data_order_avx2_generated,
 rind.x86_64.sha512_block_data_order_nohw_spec_generated,
 rind.x86_64.sysv_x86_64_call.ghash,
 rind.x86_64.sysv_x86_64_call.sha1,
 rind.x86_64.sysv_x86_64_call.vgchacha20poly1305,
 rind.x86_64.sysv_x86_64_call.vghmac,
 _private.Rind.X86_64.GhashNohw.0.rind.x86_64.join_masked._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashFold.0.rind.x86_64.integer.join_halves._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashFold.0.rind.x86_64.integer.reduce_bv._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.GhashFold.0.rind.x86_64.integer.skBV_halves._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashFold.0.rind.x86_64.integer.xor_halves._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3.0.rind.x86_64.ssse3.mask_high._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.GhashSsse3.0.rind.x86_64.ssse3.round_len._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Product.0.rind.x86_64.ssse3.advance_xor._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Product.0.rind.x86_64.ssse3.rows_top._native.bv_decide.ax_1_14,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.advance_eight._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.advance_low._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.fold_row._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.high_eq._native.bv_decide.ax_1_17,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.reduce_eq._native.bv_decide.ax_1_17,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_15,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_20,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_25,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_30,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_bound._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashSsse3Reduce.0.rind.x86_64.ssse3.spill_eq._native.bv_decide.ax_1_17,
 _private.Rind.X86_64.GhashSsse3Table.0.rind.x86_64.ssse3.times_x_spec._native.bv_decide.ax_1_20,
 _private.Rind.X86_64.GhashSsse3Table.0.rind.x86_64.ssse3.xor_spec._native.bv_decide.ax_1_17,
 _private.Rind.X86_64.GhashWide.0.rind.x86_64.wide.distribute._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashWide.0.rind.x86_64.wide.extra_eq._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.GhashWide.0.rind.x86_64.wide.mul_spec._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.GhashWide.0.rind.x86_64.wide.mul_spec._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesHelpers.0.Rind.X86_64.Vpaes.smear_eq._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.VpaesKeys.0.Rind.X86_64.Vpaes.join192._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.VpaesKeys.0.Rind.X86_64.Vpaes.smear_window._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_11,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.low_eq._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.next_eq._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.pre._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.rcon_next._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesRound.0.Rind.X86_64.Vpaes.rotate._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_15,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_20,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_15,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_20,
 _private.Rind.X86_64.AesNohwKey.0.rind.x86_64.low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness setup.first_open using discharge_witness_hpke_first_open with [
  sysv_x86_64_call.sha1, sysv_x86_64_call.vghmac,
  compress_avx_spec,
  sha256_block_data_order_avx2_generated,
  sha256_block_data_order_avx_spec_generated,
  sha256_block_data_order_nohw_spec_generated,
  sha256_block_data_order_ssse3_spec_generated,
  sha256_compress_blocks_shaext_generated,
  sha256_finish_shaext_generated,
  sha512_block_data_order_avx2_generated,
  sha512_block_data_order_nohw_spec_generated,
  join_masked._native.bv_decide.ax_1_5,
  integer.join_halves._native.bv_decide.ax_1_5,
  integer.reduce_bv._native.bv_decide.ax_1_6,
  integer.skBV_halves._native.bv_decide.ax_1_5,
  integer.xor_halves._native.bv_decide.ax_1_5,
  ssse3.mask_high._native.bv_decide.ax_1_7,
  ssse3.round_len._native.bv_decide.ax_1_5,
  ssse3.advance_xor._native.bv_decide.ax_1_5,
  ssse3.rows_top._native.bv_decide.ax_1_14,
  ssse3.advance_eight._native.bv_decide.ax_1_5,
  ssse3.advance_low._native.bv_decide.ax_1_5,
  ssse3.fold_row._native.bv_decide.ax_1_5,
  ssse3.high_eq._native.bv_decide.ax_1_17,
  ssse3.reduce_eq._native.bv_decide.ax_1_17,
  ssse3.spill_bound._native.bv_decide.ax_1_10,
  ssse3.spill_bound._native.bv_decide.ax_1_15,
  ssse3.spill_bound._native.bv_decide.ax_1_20,
  ssse3.spill_bound._native.bv_decide.ax_1_25,
  ssse3.spill_bound._native.bv_decide.ax_1_30,
  ssse3.spill_bound._native.bv_decide.ax_1_5,
  ssse3.spill_eq._native.bv_decide.ax_1_17,
  ssse3.times_x_spec._native.bv_decide.ax_1_20,
  ssse3.xor_spec._native.bv_decide.ax_1_17,
  wide.distribute._native.bv_decide.ax_1_5,
  wide.extra_eq._native.bv_decide.ax_1_7,
  wide.mul_spec._native.bv_decide.ax_1_10,
  wide.mul_spec._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.smear_eq._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.join192._native.bv_decide.ax_1_6,
  Rind.X86_64.Vpaes.smear_window._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_11,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.low_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.next_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.pre._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rcon_next._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rotate._native.bv_decide.ax_1_7,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_10,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_15,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_20,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_5,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_10,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_15,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_20,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_5, sysv_x86_64_call.ghash, sysv_x86_64_call.vgchacha20poly1305]
#bv_axioms setup.first_open avx2_update_spec avx512_update_spec counter_block_spec sysv_x86_64_call.compare sysv_x86_64_call.vpaes
  ct_compare_bytes_generated gcm128_decrypt_opt_spec gcm256_decrypt_opt_spec
  vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_ffi vg_aes_gcm_prepare_vpclmul_avx512_ffi

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_hpke_export_context witnesses rind.x86_64.setup.export_context; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p]; additional axioms: [rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs in
#check_witness setup.export_context using discharge_witness_hpke_export_context with [sysv_x86_64_call.vghmac]

/-- info: 'rind.x86_64.setup.export_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms setup.export_context

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_hpke_export_only witnesses rind.x86_64.setup.export_only; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p]; additional axioms: [rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs in
#check_witness setup.export_only using discharge_witness_hpke_export_only with [sysv_x86_64_call.vghmac]

/-- info: 'rind.x86_64.setup.export_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms setup.export_only

/-- info: rind.x86_64.witness.hpke.generate_result witnesses rind.x86_64.constructors.generate_result; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness constructors.generate_result using witness.hpke.generate_result

/-- info: 'rind.x86_64.constructors.generate_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms constructors.generate_result

/-- info: rind.x86_64.witness.hpke.parseDh witnesses rind.x86_64.constructors.parse_dh_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness constructors.parse_dh_panic_free using witness.hpke.parseDh
/-- info: 'rind.x86_64.constructors.parse_dh_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_add_p384_spec_generated,
 bignum_add_p521_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated] -/
#guard_msgs (whitespace := lax) in
#print axioms constructors.parse_dh_panic_free

/-- info: rind.x86_64.witness.hpke.mlkemKeys witnesses rind.x86_64.constructors.mlkem_keys_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs (whitespace := lax) in
#check_witness constructors.mlkem_keys_panic_free using witness.hpke.mlkemKeys
/-- info: 'rind.x86_64.constructors.mlkem_keys_panic_free' depends on axioms: [propext,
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
 vg_mlkem768_check_ek_ffi,
 vg_mlkem768_keygen_ffi,
 sysv_x86_64_call.keccak] -/
#guard_msgs (whitespace := lax) in
#print axioms constructors.mlkem_keys_panic_free

/-- info: rind.x86_64.witness.hpke.xwingKeys witnesses rind.x86_64.constructors.xwing_keys_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ o, low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok o,
 ∃ o, low.x86_64.mlkem768_vg.KeyPair.check = Aeneas.Std.Result.ok o,
 ∃ o, low.x86_64.mlkem768_vg.Encaps.check = Aeneas.Std.Result.ok o] -/
#guard_msgs (whitespace := lax) in
#check_witness constructors.xwing_keys_panic_free using witness.hpke.xwingKeys
/-- info: 'rind.x86_64.constructors.xwing_keys_panic_free' depends on axioms: [propext,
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
 vg_mlkem768_check_ek_ffi,
 vg_mlkem768_keygen_ffi,
 vg_x25519_base_ffi,
 sysv_x86_64_call.keccak] -/
#guard_msgs (whitespace := lax) in
#print axioms constructors.xwing_keys_panic_free

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_hpke_decapDh witnesses rind.x86_64.constructors.decap_dh_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p]; additional axioms: [rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs (whitespace := lax) in
#check_witness constructors.decap_dh_panic_free using discharge_witness_hpke_decapDh with [sysv_x86_64_call.vghmac]
#bv_axioms constructors.decap_dh_panic_free avx_ifma_x25519_ffi bignum_add_p256_spec_generated
  bignum_add_p384_spec_generated bignum_add_p521_spec_generated bignum_demont_p256_alt_spec_generated
  bignum_demont_p256_spec_generated bignum_demont_p384_alt_spec_generated
  bignum_demont_p384_spec_generated bignum_eq_spec_generated bignum_inv_p384_spec_generated
  bignum_inv_p521_spec_generated bignum_montmul_p256_alt_spec_generated bignum_montmul_p256_spec_generated
  bignum_montmul_p384_alt_spec_generated bignum_montmul_p384_spec_generated
  bignum_montsqr_p256_alt_spec_generated bignum_montsqr_p256_spec_generated
  bignum_montsqr_p384_alt_spec_generated bignum_montsqr_p384_spec_generated
  bignum_mul_p521_alt_spec_generated bignum_mul_p521_hol bignum_mul_p521_models
  bignum_mul_p521_spec_generated bignum_mux_unchecked_spec_generated bignum_neg_p256_spec_generated
  bignum_neg_p384_spec_generated bignum_neg_p521_spec_generated bignum_sqr_p521_alt_spec_generated
  bignum_sqr_p521_spec_generated bignum_tomont_p256_alt_spec_generated bignum_tomont_p256_spec_generated
  bignum_tomont_p384_alt_spec_generated bignum_tomont_p384_spec_generated compress_avx_spec
  sysv_x86_64_call.ghash sysv_x86_64_call.sha1 sysv_x86_64_call.vpaes curve25519_x25519_alt_spec_generated
  curve25519_x25519_spec_generated p256_scalarmul_alt_spec_generated p256_scalarmul_spec_generated
  p384_montjscalarmul_alt_spec_generated p384_montjscalarmul_spec_generated
  p521_jscalarmul_alt_spec_generated p521_jscalarmul_spec_generated sha256_block_data_order_avx2_generated
  sha256_block_data_order_avx_spec_generated sha256_block_data_order_nohw_spec_generated
  sha256_block_data_order_ssse3_spec_generated sha256_compress_blocks_shaext_generated
  sha256_finish_shaext_generated sha512_block_data_order_avx2_generated
  sha512_block_data_order_nohw_spec_generated
  vg_p256_ecdh_ffi vg_x25519_exchange_ffi

/-- info: rind.x86_64.witness.hpke.mlkem_decap_panic_free witnesses rind.x86_64.constructors.mlkem_decap_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs (whitespace := lax) in
#check_witness constructors.mlkem_decap_panic_free using witness.hpke.mlkem_decap_panic_free
#bv_axioms constructors.mlkem_decap_panic_free sysv_x86_64_call.keccak compress_avx_spec sysv_x86_64_call.compare sysv_x86_64_call.ghash sysv_x86_64_call.sha1 sysv_x86_64_call.vpaes
  ct_compare_bytes_generated mlkem_basemul_k2_generated mlkem_basemul_k3_generated
  mlkem_basemul_k4_generated mlkem_compress_d10_generated mlkem_compress_d11_generated
  mlkem_compress_d4_generated mlkem_compress_d5_generated mlkem_frombytes_generated mlkem_intt_generated
  mlkem_mulcache_compute_generated mlkem_ntt_generated mlkem_reduce_generated
  mlkem_rej_uniform_vartime_unchecked_generated mlkem_unpack_generated
  sha256_block_data_order_avx2_generated sha256_block_data_order_avx_spec_generated
  sha256_block_data_order_nohw_spec_generated sha256_block_data_order_ssse3_spec_generated
  sha256_compress_blocks_shaext_generated sha256_finish_shaext_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_spec_generated sha512_block_data_order_avx2_generated
  sha512_block_data_order_nohw_spec_generated
  vg_mlkem768_decaps_ffi

/-- info: rind.x86_64.witness.hpke.xwing_decap_panic_free witnesses rind.x86_64.constructors.xwing_decap_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check = Aeneas.Std.Result.ok none,
 ∃ o, low.x86_64.mlkem768_vg.KeyPair.check = Aeneas.Std.Result.ok o,
 ∃ o,
   low.x86_64.mlkem768_vg.Encaps.check =
     Aeneas.Std.Result.ok
       o]; additional axioms: [rind.x86_64.curve25519_x25519base_alt_spec_generated,
 rind.x86_64.curve25519_x25519base_spec_generated,
 rind.x86_64.mlkem_tobytes_generated,
 rind.x86_64.mlkem_tomont_generated,
 rind.x86_64.vg_mlkem768_keygen_ffi,
 rind.x86_64.vg_x25519_base_ffi] -/
#guard_msgs (whitespace := lax) in
#check_witness constructors.xwing_decap_panic_free using witness.hpke.xwing_decap_panic_free with [
  curve25519_x25519base_alt_spec_generated,
  curve25519_x25519base_spec_generated,
  mlkem_tobytes_generated,
  mlkem_tomont_generated,
  vg_mlkem768_keygen_ffi,
  vg_x25519_base_ffi]
#bv_axioms constructors.xwing_decap_panic_free sysv_x86_64_call.keccak avx_ifma_x25519_ffi compress_avx_spec sysv_x86_64_call.compare sysv_x86_64_call.ghash sysv_x86_64_call.sha1 sysv_x86_64_call.vpaes
  ct_compare_bytes_generated curve25519_x25519_alt_spec_generated curve25519_x25519_spec_generated
  mlkem_basemul_k2_generated mlkem_basemul_k3_generated mlkem_basemul_k4_generated
  mlkem_compress_d10_generated mlkem_compress_d11_generated mlkem_compress_d4_generated
  mlkem_compress_d5_generated mlkem_frombytes_generated mlkem_intt_generated
  mlkem_mulcache_compute_generated mlkem_ntt_generated mlkem_reduce_generated
  mlkem_rej_uniform_vartime_unchecked_generated mlkem_unpack_generated
  sha256_block_data_order_avx2_generated sha256_block_data_order_avx_spec_generated
  sha256_block_data_order_nohw_spec_generated sha256_block_data_order_ssse3_spec_generated
  sha256_compress_blocks_shaext_generated sha256_finish_shaext_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_spec_generated sha512_block_data_order_avx2_generated
  sha512_block_data_order_nohw_spec_generated
  vg_mlkem768_decaps_ffi vg_x25519_exchange_ffi

/-- info: rind.x86_64.witness.hpke.parse witnesses rind.x86_64.constructors.parse; outside facts: [] -/
#guard_msgs in
#check_witness constructors.parse using witness.hpke.parse

/-- info: 'rind.x86_64.constructors.parse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms constructors.parse

/-- info: rind.x86_64.witness.hpke.from_bytes witnesses rind.x86_64.constructors.from_bytes; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t,
         low.x86_64.cpu.HaveAvx2.check =
           Aeneas.Std.Result.ok
             t]; additional axioms: [rind.x86_64.bignum_add_p521_spec_generated,
 rind.x86_64.bignum_copy_row_from_table_unchecked_spec_generated,
 rind.x86_64.bignum_eq_spec_generated,
 rind.x86_64.bignum_inv_p521_spec_generated,
 rind.x86_64.bignum_mod_n521_alt_spec_generated,
 rind.x86_64.bignum_mod_n521_spec_generated,
 rind.x86_64.bignum_mul_p521_alt_spec_generated,
 rind.x86_64.bignum_mul_p521_hol,
 rind.x86_64.bignum_mul_p521_models,
 rind.x86_64.bignum_mul_p521_spec_generated,
 rind.x86_64.bignum_mux_unchecked_spec_generated,
 rind.x86_64.bignum_neg_p521_spec_generated,
 rind.x86_64.bignum_sqr_p521_alt_spec_generated,
 rind.x86_64.bignum_sqr_p521_spec_generated,
 rind.x86_64.p521_jdouble_alt_spec_generated,
 rind.x86_64.p521_jdouble_spec_generated,
 rind.x86_64.p521_jmixadd_alt_spec_generated,
 rind.x86_64.p521_jmixadd_spec_generated,
 rind.x86_64.sysv_x86_64_call.copyrow] -/
#guard_msgs in
#check_witness constructors.from_bytes using witness.hpke.from_bytes with [
    bignum_add_p521_spec_generated,
    bignum_copy_row_from_table_unchecked_spec_generated,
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
    p521_jmixadd_spec_generated,
    sysv_x86_64_call.copyrow]

/-- info: 'rind.x86_64.constructors.from_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms constructors.from_bytes

/-- info: rind.x86_64.witness.hpke.load_x25519 witnesses rind.x86_64.constructors.load_x25519; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness constructors.load_x25519 using witness.hpke.load_x25519

/-- info: 'rind.x86_64.constructors.load_x25519' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_alt_spec_generated,
 curve25519_x25519base_spec_generated,
 vg_x25519_base_ffi] -/
#guard_msgs in
#print axioms constructors.load_x25519

/-- info: rind.x86_64.witness.hpke.load_x25519 witnesses rind.x86_64.constructors.load_x25519_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs (whitespace := lax) in
#check_witness constructors.load_x25519_panic_free using witness.hpke.load_x25519

/-- info: 'rind.x86_64.constructors.load_x25519_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_alt_spec_generated,
 curve25519_x25519base_spec_generated,
 vg_x25519_base_ffi] -/
#guard_msgs (whitespace := lax) in
#print axioms constructors.load_x25519_panic_free

/-- info: rind.x86_64.witness.hpke.load_nist witnesses rind.x86_64.constructors.load_nist; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t,
         low.x86_64.cpu.HaveAvx2.check =
           Aeneas.Std.Result.ok
             t]; additional axioms: [rind.x86_64.bignum_add_p521_spec_generated,
 rind.x86_64.bignum_copy_row_from_table_unchecked_spec_generated,
 rind.x86_64.bignum_eq_spec_generated,
 rind.x86_64.bignum_inv_p521_spec_generated,
 rind.x86_64.bignum_mod_n521_alt_spec_generated,
 rind.x86_64.bignum_mod_n521_spec_generated,
 rind.x86_64.bignum_mul_p521_alt_spec_generated,
 rind.x86_64.bignum_mul_p521_hol,
 rind.x86_64.bignum_mul_p521_models,
 rind.x86_64.bignum_mul_p521_spec_generated,
 rind.x86_64.bignum_mux_unchecked_spec_generated,
 rind.x86_64.bignum_neg_p521_spec_generated,
 rind.x86_64.bignum_sqr_p521_alt_spec_generated,
 rind.x86_64.bignum_sqr_p521_spec_generated,
 rind.x86_64.p521_jdouble_alt_spec_generated,
 rind.x86_64.p521_jdouble_spec_generated,
 rind.x86_64.p521_jmixadd_alt_spec_generated,
 rind.x86_64.p521_jmixadd_spec_generated,
 rind.x86_64.sysv_x86_64_call.copyrow] -/
#guard_msgs in
#check_witness constructors.load_nist using witness.hpke.load_nist with [
    bignum_add_p521_spec_generated,
    bignum_copy_row_from_table_unchecked_spec_generated,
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
    p521_jmixadd_spec_generated,
    sysv_x86_64_call.copyrow]

/-- info: 'rind.x86_64.constructors.load_nist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms constructors.load_nist

/-- info: rind.x86_64.witness.hpke.load_nist witnesses rind.x86_64.constructors.load_nist_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t,
         low.x86_64.cpu.HaveAvx2.check =
           Aeneas.Std.Result.ok
             t]; additional axioms: [rind.x86_64.bignum_add_p521_spec_generated,
 rind.x86_64.bignum_copy_row_from_table_unchecked_spec_generated,
 rind.x86_64.bignum_eq_spec_generated,
 rind.x86_64.bignum_inv_p521_spec_generated,
 rind.x86_64.bignum_mod_n521_alt_spec_generated,
 rind.x86_64.bignum_mod_n521_spec_generated,
 rind.x86_64.bignum_mul_p521_alt_spec_generated,
 rind.x86_64.bignum_mul_p521_hol,
 rind.x86_64.bignum_mul_p521_models,
 rind.x86_64.bignum_mul_p521_spec_generated,
 rind.x86_64.bignum_mux_unchecked_spec_generated,
 rind.x86_64.bignum_neg_p521_spec_generated,
 rind.x86_64.bignum_sqr_p521_alt_spec_generated,
 rind.x86_64.bignum_sqr_p521_spec_generated,
 rind.x86_64.p521_jdouble_alt_spec_generated,
 rind.x86_64.p521_jdouble_spec_generated,
 rind.x86_64.p521_jmixadd_alt_spec_generated,
 rind.x86_64.p521_jmixadd_spec_generated,
 rind.x86_64.sysv_x86_64_call.copyrow] -/
#guard_msgs (whitespace := lax) in
#check_witness constructors.load_nist_panic_free using witness.hpke.load_nist with [
    bignum_add_p521_spec_generated,
    bignum_copy_row_from_table_unchecked_spec_generated,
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
    p521_jmixadd_spec_generated,
    sysv_x86_64_call.copyrow]

/-- info: 'rind.x86_64.constructors.load_nist_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms constructors.load_nist_panic_free

/-- info: rind.x86_64.witness.hpke.load_pq_result witnesses rind.x86_64.constructors.load_pq_result; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness constructors.load_pq_result using witness.hpke.load_pq_result

/-- info: 'rind.x86_64.constructors.load_pq_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms constructors.load_pq_result

/-- info: rind.x86_64.witness.hpke.parse_pq_result witnesses rind.x86_64.constructors.parse_pq_result; outside facts: [] -/
#guard_msgs in
#check_witness constructors.parse_pq_result using witness.hpke.parse_pq_result

/-- info: 'rind.x86_64.constructors.parse_pq_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms constructors.parse_pq_result

/-- info: rind.x86_64.witness.hpke.derive_x25519 witnesses rind.x86_64.constructors.derive_x25519; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness constructors.derive_x25519 using witness.hpke.derive_x25519

/-- info: 'rind.x86_64.constructors.derive_x25519' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 curve25519_x25519base_alt_spec_generated,
 curve25519_x25519base_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 vg_x25519_base_ffi,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms constructors.derive_x25519

/-- info: rind.x86_64.witness.hpke.derive_p256 witnesses rind.x86_64.constructors.derive_p256; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness constructors.derive_p256 using witness.hpke.derive_p256

/-- info: 'rind.x86_64.constructors.derive_p256' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 vg_p256_public_key_ffi,
 sysv_x86_64_call.affine,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms constructors.derive_p256

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_hpke_derive_p384 witnesses rind.x86_64.constructors.derive_p384; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p]; additional axioms: [rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs in
#check_witness constructors.derive_p384 using discharge_witness_hpke_derive_p384 with [sysv_x86_64_call.vghmac]

/-- info: 'rind.x86_64.constructors.derive_p384' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 compress_avx_spec,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 vg_p384_public_key_ffi,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.mixadd,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms constructors.derive_p384

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_hpke_derive_p521 witnesses rind.x86_64.constructors.derive_p521; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p]; additional axioms: [rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs in
#check_witness constructors.derive_p521 using discharge_witness_hpke_derive_p521 with [sysv_x86_64_call.vghmac]

/-- info: 'rind.x86_64.constructors.derive_p521' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 compress_avx_spec,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms constructors.derive_p521

/-- info: rind.x86_64.witness.hpke.derive_mlkem_result witnesses rind.x86_64.constructors.derive_mlkem_result; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness constructors.derive_mlkem_result using witness.hpke.derive_mlkem_result

/-- info: 'rind.x86_64.constructors.derive_mlkem_result' depends on axioms: [propext,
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
 vg_mlkem768_keygen_ffi,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms constructors.derive_mlkem_result

/-- info: rind.x86_64.witness.hpke.derive_xwing_result witnesses rind.x86_64.constructors.derive_xwing_result; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ o, low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok o,
 ∃ o, low.x86_64.mlkem768_vg.KeyPair.check = Aeneas.Std.Result.ok o,
 ∃ o, low.x86_64.mlkem768_vg.Encaps.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness constructors.derive_xwing_result using witness.hpke.derive_xwing_result

/-- info: 'rind.x86_64.constructors.derive_xwing_result' depends on axioms: [propext,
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
 vg_mlkem768_keygen_ffi,
 vg_x25519_base_ffi,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms constructors.derive_xwing_result

/-- info: rind.x86_64.witness.hpke.encap_dh witnesses rind.x86_64.constructors.encap_dh; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p,
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check = Aeneas.Std.Result.ok none,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness constructors.encap_dh using witness.hpke.encap_dh

/-- info: 'rind.x86_64.constructors.encap_dh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_x25519_ffi,
 bignum_add_p256_spec_generated,
 bignum_add_p384_spec_generated,
 bignum_add_p521_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 curve25519_x25519_alt_spec_generated,
 curve25519_x25519_spec_generated,
 curve25519_x25519base_alt_spec_generated,
 curve25519_x25519base_spec_generated,
 p256_scalarmul_alt_spec_generated,
 p256_scalarmul_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 p384_montjscalarmul_alt_spec_generated,
 p384_montjscalarmul_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated,
 p521_jscalarmul_alt_spec_generated,
 p521_jscalarmul_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 vg_p256_ecdh_ffi,
 vg_p256_public_key_ffi,
 vg_p384_public_key_ffi,
 vg_x25519_base_ffi,
 vg_x25519_exchange_ffi,
 sysv_x86_64_call.affine,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.mixadd,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms constructors.encap_dh

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_hpke_decap_dh witnesses rind.x86_64.constructors.decap_dh; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p]; additional axioms: [rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs in
#check_witness constructors.decap_dh using discharge_witness_hpke_decap_dh with [sysv_x86_64_call.vghmac]

/-- info: 'rind.x86_64.constructors.decap_dh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_x25519_ffi,
 bignum_add_p256_spec_generated,
 bignum_add_p384_spec_generated,
 bignum_add_p521_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 curve25519_x25519_alt_spec_generated,
 curve25519_x25519_spec_generated,
 p256_scalarmul_alt_spec_generated,
 p256_scalarmul_spec_generated,
 p384_montjscalarmul_alt_spec_generated,
 p384_montjscalarmul_spec_generated,
 p521_jscalarmul_alt_spec_generated,
 p521_jscalarmul_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 vg_p256_ecdh_ffi,
 vg_x25519_exchange_ffi,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms constructors.decap_dh

/-- info: rind.x86_64.witness.hpke.mlkem_encap_result witnesses rind.x86_64.constructors.mlkem_encap_result; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness constructors.mlkem_encap_result using witness.hpke.mlkem_encap_result

/-- info: 'rind.x86_64.constructors.mlkem_encap_result' depends on axioms: [propext,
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
 vg_mlkem768_encaps_ffi,
 vg_mlkem768_encaps_h_ffi,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms constructors.mlkem_encap_result

/-- info: rind.x86_64.witness.hpke.mlkem_decap_result witnesses rind.x86_64.constructors.mlkem_decap_result; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness constructors.mlkem_decap_result using witness.hpke.mlkem_decap_result

/-- info: 'rind.x86_64.constructors.mlkem_decap_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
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
 vg_mlkem768_decaps_ffi,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms constructors.mlkem_decap_result

/-- info: rind.x86_64.witness.hpke.xwing_encap_result witnesses rind.x86_64.constructors.xwing_encap_result; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check = Aeneas.Std.Result.ok none,
 ∃ o, low.x86_64.mlkem768_vg.KeyPair.check = Aeneas.Std.Result.ok o,
 ∃ o, low.x86_64.mlkem768_vg.Encaps.check = Aeneas.Std.Result.ok o,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 64#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.x86_64.mlkem_tobytes_generated,
 rind.x86_64.mlkem_tomont_generated,
 rind.x86_64.vg_mlkem768_keygen_ffi] -/
#guard_msgs in
#check_witness constructors.xwing_encap_result using witness.hpke.xwing_encap_result with [
    mlkem_tobytes_generated,
    mlkem_tomont_generated,
    vg_mlkem768_keygen_ffi]

/-- info: 'rind.x86_64.constructors.xwing_encap_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_x25519_ffi,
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
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_encaps_ffi,
 vg_mlkem768_encaps_h_ffi,
 vg_x25519_base_ffi,
 vg_x25519_exchange_ffi,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms constructors.xwing_encap_result

/-- info: rind.x86_64.witness.hpke.xwing_decap witnesses rind.x86_64.constructors.xwing_decap; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check = Aeneas.Std.Result.ok none,
 ∃ o, low.x86_64.mlkem768_vg.KeyPair.check = Aeneas.Std.Result.ok o,
 ∃ o,
   low.x86_64.mlkem768_vg.Encaps.check =
     Aeneas.Std.Result.ok
       o]; additional axioms: [rind.x86_64.curve25519_x25519base_alt_spec_generated,
 rind.x86_64.curve25519_x25519base_spec_generated,
 rind.x86_64.mlkem_tobytes_generated,
 rind.x86_64.mlkem_tomont_generated,
 rind.x86_64.vg_mlkem768_keygen_ffi,
 rind.x86_64.vg_x25519_base_ffi] -/
#guard_msgs in
#check_witness constructors.xwing_decap using witness.hpke.xwing_decap with [
    curve25519_x25519base_alt_spec_generated,
    curve25519_x25519base_spec_generated,
    mlkem_tobytes_generated,
    mlkem_tomont_generated,
    vg_mlkem768_keygen_ffi,
    vg_x25519_base_ffi]

/-- info: 'rind.x86_64.constructors.xwing_decap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_x25519_ffi,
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
 vg_mlkem768_decaps_ffi,
 vg_x25519_exchange_ffi,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms constructors.xwing_decap

/-- info: rind.x86_64.witness.chachaKey witnesses rind.x86_64.chacha20_new; outside facts: [] -/
#guard_msgs in
#check_witness chacha20_new using witness.chachaKey

/-- info: 'rind.x86_64.chacha20_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_new

/-- info: rind.x86_64.witness.mask witnesses rind.x86_64.chacha20_mask; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness chacha20_mask using witness.mask

/-- info: 'rind.x86_64.chacha20_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_mask

/-- info: rind.x86_64.witness.runsCipherLinux witnesses rind.x86_64.RunsCipher.linux; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ a, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok a) ∧
     (∃ b, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok b) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s,
 build.isLinuxGnu = Aeneas.Std.Result.ok true] -/
#guard_msgs in
#check_witness RunsCipher.linux using witness.runsCipherLinux

/-- info: 'rind.x86_64.RunsCipher.linux' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms RunsCipher.linux

/-- info: rind.x86_64.witness.runsCipherAvx2 witnesses rind.x86_64.RunsCipher.avx2; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ a, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok a) ∧
     (∃ b, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok b) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s,
 ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness RunsCipher.avx2 using witness.runsCipherAvx2

/-- info: 'rind.x86_64.RunsCipher.avx2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms RunsCipher.avx2

/-- info: rind.x86_64.witness.runsCipherNoSsse3 witnesses rind.x86_64.RunsCipher.no_ssse3; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ a, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok a) ∧
     (∃ b, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok b) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s,
 low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness RunsCipher.no_ssse3 using witness.runsCipherNoSsse3

/-- info: 'rind.x86_64.RunsCipher.no_ssse3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms RunsCipher.no_ssse3

/-- info: rind.x86_64.witness.chachaCipher witnesses rind.x86_64.chacha20_apply_keystream; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ a, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok a) ∧
     (∃ b, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok b) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s,
 low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness chacha20_apply_keystream using witness.chachaCipher

/-- info: 'rind.x86_64.chacha20_apply_keystream' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sysv_x86_64_call.chacha20,
 sysv_x86_64_call.vgchacha20] -/
#guard_msgs in
#print axioms chacha20_apply_keystream

/-- info: rind.x86_64.witness.polyUnbounded witnesses rind.x86_64.poly_simd.Unbounded.mac_spec; outside facts: [∃ o,
   chacha20.low.x86_64.cpu.HaveIfmaForVgPoly1305.check = Aeneas.Std.Result.ok o,
 ∃ o, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness poly_simd.Unbounded.mac_spec using witness.polyUnbounded

/-- info: 'rind.x86_64.poly_simd.Unbounded.mac_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sysv_x86_64_call.vgpoly1305] -/
#guard_msgs in
#print axioms poly_simd.Unbounded.mac_spec

/-- info: rind.x86_64.witness.chachaSealer witnesses rind.x86_64.chacha20_poly1305_sealer; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ a, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok a) ∧
     (∃ b, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok b) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s,
 ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 ∃ o, chacha20.low.x86_64.cpu.HaveIfmaForVgPoly1305.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness chacha20_poly1305_sealer using witness.chachaSealer

/-- info: 'rind.x86_64.chacha20_poly1305_sealer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sysv_x86_64_call.chacha20,
 sysv_x86_64_call.vgchacha20,
 sysv_x86_64_call.vgpoly1305] -/
#guard_msgs in
#print axioms chacha20_poly1305_sealer

/-- info: rind.x86_64.witness.chachaGeneric witnesses rind.x86_64.generic.cipher_spec; outside facts: [] -/
#guard_msgs in
#check_witness generic.cipher_spec using witness.chachaGeneric

/-- info: 'rind.x86_64.generic.cipher_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms generic.cipher_spec

/-- info: rind.x86_64.witness.chachaKey witnesses rind.x86_64.chacha20_poly1305_new; outside facts: [] -/
#guard_msgs in
#check_witness chacha20_poly1305_new using witness.chachaKey

/-- info: 'rind.x86_64.chacha20_poly1305_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_new

/-- info: rind.x86_64.witness.chachaSeal witnesses rind.x86_64.chacha20_poly1305_seal; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ s, chacha20.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s) ∧
     ∃ t,
       chacha20.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal 0#usize =
         Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.x86_64.sysv_x86_64_call.vgchacha20poly1305] -/
#guard_msgs in
#check_witness chacha20_poly1305_seal using witness.chachaSeal
  with [sysv_x86_64_call.vgchacha20poly1305]

/-- info: 'rind.x86_64.chacha20_poly1305_seal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_seal

/-- info: rind.x86_64.witness.chachaSealAppendTag witnesses rind.x86_64.chacha20_poly1305_seal_append_tag; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ s, chacha20.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s) ∧
     ∃ t,
       chacha20.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal 0#usize =
         Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.x86_64.sysv_x86_64_call.vgchacha20poly1305] -/
#guard_msgs in
#check_witness chacha20_poly1305_seal_append_tag using witness.chachaSealAppendTag
  with [sysv_x86_64_call.vgchacha20poly1305]

/-- info: 'rind.x86_64.chacha20_poly1305_seal_append_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_seal_append_tag

/-- info: rind.x86_64.witness.chachaSealVec witnesses rind.x86_64.chacha20_poly1305_seal_append_tag_vec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ s, chacha20.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s) ∧
     ∃ t,
       chacha20.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal 0#usize =
         Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.x86_64.sysv_x86_64_call.vgchacha20poly1305] -/
#guard_msgs in
#check_witness chacha20_poly1305_seal_append_tag_vec using witness.chachaSealVec
  with [sysv_x86_64_call.vgchacha20poly1305]

/-- info: 'rind.x86_64.chacha20_poly1305_seal_append_tag_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_seal_append_tag_vec

/-- info: rind.x86_64.witness.chachaOpenTag witnesses rind.x86_64.chacha20_poly1305_open_separate_tag; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ s, chacha20.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s) ∧
     ∃ t,
       chacha20.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open 0#usize =
         Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.x86_64.sysv_x86_64_call.vgchacha20poly1305] -/
#guard_msgs in
#check_witness chacha20_poly1305_open_separate_tag using witness.chachaOpenTag
  with [sysv_x86_64_call.vgchacha20poly1305]

/-- info: 'rind.x86_64.chacha20_poly1305_open_separate_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_open_separate_tag

/-- info: rind.x86_64.witness.chachaOpen witnesses rind.x86_64.chacha20_poly1305_open; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ s, chacha20.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s) ∧
     ∃ t,
       chacha20.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open 0#usize =
         Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.x86_64.sysv_x86_64_call.vgchacha20poly1305] -/
#guard_msgs in
#check_witness chacha20_poly1305_open using witness.chachaOpen
  with [sysv_x86_64_call.vgchacha20poly1305]

/-- info: 'rind.x86_64.chacha20_poly1305_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_open

/-- info: rind.x86_64.witness.bytes32 witnesses rind.x86_64.randomized_nonce_key_new; outside facts: [] -/
#guard_msgs in
#check_witness randomized_nonce_key_new using witness.bytes32

/-- info: 'rind.x86_64.randomized_nonce_key_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms randomized_nonce_key_new

open Aeneas Aeneas.Std Result rind.x86_64.chacha20 in
theorem rind.x86_64.witness.randomNonceSeal
    (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hc : ∃ t, low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal 0#usize = ok (some t))
    (hs : ∃ s, low.x86_64.cpu.HaveSse41.check = ok s) (hf : getrandom.Returns 24#usize) :
    hypotheses_of% randomized_nonce_key_seal_append_tag_vec := by
  have h := witness.sealsZero ⟨he, hs, hc⟩
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  have room : 16 ≤ Usize.max := by
    rcases Usize.bounds_eq with w | w <;> simp [w, U32.max_eq, U64.max_eq]
  exact ⟨⟨⟨Array.repeat 32#usize 0#u8⟩⟩, witness.emptyBytes, ⟨witness.emptyBytes⟩, h,
    by decide, room, r, out, hr, trivial⟩

/-- info: rind.x86_64.witness.randomNonceSeal witnesses rind.x86_64.randomized_nonce_key_seal_append_tag_vec; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ t, chacha20.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal 0#usize = Aeneas.Std.Result.ok (some t),
 ∃ s, chacha20.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 24#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok p]; additional axioms: [rind.x86_64.sysv_x86_64_call.vgchacha20poly1305] -/
#guard_msgs in
#check_witness randomized_nonce_key_seal_append_tag_vec using witness.randomNonceSeal
  with [sysv_x86_64_call.vgchacha20poly1305]

/-- info: 'rind.x86_64.randomized_nonce_key_seal_append_tag_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms randomized_nonce_key_seal_append_tag_vec

/-- info: rind.x86_64.witness.randomNonceOpen witnesses rind.x86_64.randomized_nonce_key_open; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ s, chacha20.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s) ∧
     ∃ t,
       chacha20.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open 0#usize =
         Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.x86_64.sysv_x86_64_call.vgchacha20poly1305] -/
#guard_msgs in
#check_witness randomized_nonce_key_open using witness.randomNonceOpen
  with [sysv_x86_64_call.vgchacha20poly1305]

/-- info: 'rind.x86_64.randomized_nonce_key_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms randomized_nonce_key_open

/-- info: rind.x86_64.witness.onePass witnesses rind.x86_64.one_pass; outside facts: [∃ s,
   chacha20.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok (some s)] -/
#guard_msgs in
#check_witness one_pass using witness.onePass

/-- info: 'rind.x86_64.one_pass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sysv_x86_64_call.chacha20poly1305,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr12_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr4_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr8_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12a._native.bv_decide.ax_1_47,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12b._native.bv_decide.ax_1_47,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7a._native.bv_decide.ax_1_47,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7b._native.bv_decide.ax_1_47] -/
#guard_msgs in
#print axioms one_pass

/-- info: rind.x86_64.witness.sealIfma witnesses rind.x86_64.seal_ifma_spec; outside facts: [∃ t,
   chacha20.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal 0#usize = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs (whitespace := lax) in
#check_witness seal_ifma_spec using witness.sealIfma

/-- info: 'rind.x86_64.seal_ifma_spec' depends on axioms: [propext, Classical.choice, Quot.sound, sysv_x86_64_call.vgchacha20poly1305] -/
#guard_msgs (whitespace := lax) in
#print axioms seal_ifma_spec

/-- info: rind.x86_64.witness.openIfma witnesses rind.x86_64.open_ifma_spec; outside facts: [∃ t,
   chacha20.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open 0#usize = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs (whitespace := lax) in
#check_witness open_ifma_spec using witness.openIfma

/-- info: 'rind.x86_64.open_ifma_spec' depends on axioms: [propext, Classical.choice, Quot.sound, sysv_x86_64_call.vgchacha20poly1305] -/
#guard_msgs (whitespace := lax) in
#print axioms open_ifma_spec

/-- info: rind.x86_64.witness.sealsDispatch witnesses rind.x86_64.seals; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ s, chacha20.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s,
 ∃ t, chacha20.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal 0#usize = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness seals using witness.sealsDispatch

/-- info: 'rind.x86_64.seals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sysv_x86_64_call.chacha20poly1305,
 sysv_x86_64_call.vgchacha20poly1305,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr12_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr4_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr8_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12a._native.bv_decide.ax_1_47,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12b._native.bv_decide.ax_1_47,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7a._native.bv_decide.ax_1_47,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7b._native.bv_decide.ax_1_47] -/
#guard_msgs in
#print axioms seals

/-- info: rind.x86_64.witness.opensDispatch witnesses rind.x86_64.opens; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ s, chacha20.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s,
 ∃ t, chacha20.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open 0#usize = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness opens using witness.opensDispatch

/-- info: 'rind.x86_64.opens' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 sysv_x86_64_call.chacha20poly1305,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.vgchacha20poly1305,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr12_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr4_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr8_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12a._native.bv_decide.ax_1_47,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12b._native.bv_decide.ax_1_47,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7a._native.bv_decide.ax_1_47,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7b._native.bv_decide.ax_1_47] -/
#guard_msgs in
#print axioms opens

/-- info: rind.x86_64.witness.sealSeparate witnesses rind.x86_64.seals_separate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ a, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok a) ∧
     (∃ b, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok b) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s,
 low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none,
 chacha20.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok none,
 chacha20.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal 0#usize = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness seals_separate using witness.sealSeparate

/-- info: 'rind.x86_64.seals_separate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sysv_x86_64_call.chacha20,
 sysv_x86_64_call.vgchacha20] -/
#guard_msgs in
#print axioms seals_separate

/-- info: rind.x86_64.witness.openSeparate witnesses rind.x86_64.opens_separate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ a, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok a) ∧
     (∃ b, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok b) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none,
 chacha20.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok none,
 chacha20.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open 0#usize = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness opens_separate using witness.openSeparate

/-- info: 'rind.x86_64.opens_separate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 sysv_x86_64_call.chacha20,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.vgchacha20] -/
#guard_msgs in
#print axioms opens_separate

/-- info: rind.x86_64.witness.aesNew witnesses rind.x86_64.aes_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none ∨
       aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         ∃ ss, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok (some ss))] -/
#guard_msgs in
#check_witness aes_new using witness.aesNew
#bv_axioms aes_new sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.aesEncrypt witnesses rind.x86_64.aes_encrypt_block; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness aes_encrypt_block using witness.aesEncrypt
#bv_axioms aes_encrypt_block sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.aesHeaderNew witnesses rind.x86_64.aes_header_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none ∨
       aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         ∃ ss, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok (some ss))] -/
#guard_msgs in
#check_witness aes_header_new using witness.aesHeaderNew
#bv_axioms aes_header_new sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.aesHeaderMask witnesses rind.x86_64.aes_header_mask; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness aes_header_mask using witness.aesHeaderMask
#bv_axioms aes_header_mask sysv_x86_64_call.vpaes

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_hkdfAesHeader witnesses rind.x86_64.kdf.expand_aes_header_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none ∨
       aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         ∃ ss,
           low.x86_64.cpu.HaveSsse3.check =
             Aeneas.Std.Result.ok (some ss))]; additional axioms: [rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs in
#check_witness kdf.expand_aes_header_spec using discharge_witness_hkdfAesHeader with [sysv_x86_64_call.vghmac]
#bv_axioms kdf.expand_aes_header_spec compress_avx_spec sha256_block_data_order_avx2_generated
  sha256_block_data_order_avx_spec_generated sha256_block_data_order_nohw_spec_generated
  sha256_block_data_order_ssse3_spec_generated sha256_compress_blocks_shaext_generated
  sha256_finish_shaext_generated sha512_block_data_order_avx2_generated
  sha512_block_data_order_nohw_spec_generated sysv_x86_64_call.sha1 sysv_x86_64_call.vpaes

-- Pin the translated VAES constructor and both table views independently of dispatch.
/-- info: rind.x86_64.witness.vaesNew witnesses rind.x86_64.vaes_new_eq; outside facts: [∃ t,
   aes.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness vaes_new_eq using witness.vaesNew
/-- info: 'rind.x86_64.vaes_new_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vaes_new_eq

/-- info: rind.x86_64.witness.vaesPowers witnesses rind.x86_64.low_powers_eq; outside facts: [∃ t,
   aes.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness low_powers_eq using witness.vaesPowers
/-- info: 'rind.x86_64.low_powers_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms low_powers_eq

/-- info: rind.x86_64.witness.vaesPowers witnesses rind.x86_64.decoded_powers_eq; outside facts: [∃ t,
   aes.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness decoded_powers_eq using witness.vaesPowers
/-- info: 'rind.x86_64.decoded_powers_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decoded_powers_eq

/-- info: rind.x86_64.witness.aesGcmNew witnesses rind.x86_64.aes_gcm_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       aes.low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         aes.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           aes.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_new using witness.aesGcmNew
#bv_axioms aes_gcm_new sysv_x86_64_call.ghash sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.aesGcmSealer witnesses rind.x86_64.aes_gcm_sealer; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       aes.low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         aes.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           aes.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_sealer using witness.aesGcmSealer
#bv_axioms aes_gcm_sealer aes_hw_ctr32_encrypt_blocks_generated vg_aes_ctr_vaes_ffi sysv_x86_64_call.ghash sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.aesGcmSeal witnesses rind.x86_64.aes_gcm_seal; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       aes.low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         aes.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           aes.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_seal using witness.aesGcmSeal
#bv_axioms aes_gcm_seal avx2_update_spec avx512_update_spec counter_block_spec gcm128_encrypt_opt_spec
  gcm256_encrypt_opt_spec vg_aes_gcm_prepare_vpclmul_avx512_ffi
  vg_aes_gcm_seal_contiguous_prepared_vaes_vpclmul_avx512_ffi sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.aesGcmAppend witnesses rind.x86_64.aes_gcm_seal_append_tag; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       aes.low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         aes.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           aes.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_seal_append_tag using witness.aesGcmAppend
#bv_axioms aes_gcm_seal_append_tag avx2_update_spec avx512_update_spec counter_block_spec
  gcm128_encrypt_opt_spec gcm256_encrypt_opt_spec vg_aes_gcm_prepare_vpclmul_avx512_ffi
  vg_aes_gcm_seal_contiguous_prepared_vaes_vpclmul_avx512_ffi sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.aesGcmSealVec witnesses rind.x86_64.aes_gcm_seal_append_tag_vec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       aes.low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         aes.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           aes.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_seal_append_tag_vec using witness.aesGcmSealVec
#bv_axioms aes_gcm_seal_append_tag_vec avx2_update_spec avx512_update_spec counter_block_spec
  gcm128_encrypt_opt_spec gcm256_encrypt_opt_spec vg_aes_gcm_prepare_vpclmul_avx512_ffi
  vg_aes_gcm_seal_contiguous_prepared_vaes_vpclmul_avx512_ffi sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.aesGcmOpenTag witnesses rind.x86_64.aes_gcm_open_separate_tag; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       aes.low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         aes.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           aes.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_open_separate_tag using witness.aesGcmOpenTag
#bv_axioms aes_gcm_open_separate_tag avx2_update_spec avx512_update_spec counter_block_spec
  sysv_x86_64_call.compare sysv_x86_64_call.vpaes ct_compare_bytes_generated gcm128_decrypt_opt_spec gcm256_decrypt_opt_spec
  vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_ffi vg_aes_gcm_prepare_vpclmul_avx512_ffi

/-- info: rind.x86_64.witness.aesGcmOpen witnesses rind.x86_64.aes_gcm_open; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       aes.low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         aes.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           aes.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_open using witness.aesGcmOpen
#bv_axioms aes_gcm_open avx2_update_spec avx512_update_spec counter_block_spec sysv_x86_64_call.compare sysv_x86_64_call.vpaes
  ct_compare_bytes_generated gcm128_decrypt_opt_spec gcm256_decrypt_opt_spec
  vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_ffi vg_aes_gcm_prepare_vpclmul_avx512_ffi

/-- info: rind.x86_64.witness.gcmNew witnesses rind.x86_64.gcm_key_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       aes.low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         aes.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           aes.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness gcm_key_new using witness.gcmNew
#bv_axioms gcm_key_new sysv_x86_64_call.ghash sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.gcmSeal witnesses rind.x86_64.gcm_key_seal; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       aes.low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         aes.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           aes.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness gcm_key_seal using witness.gcmSeal
#bv_axioms gcm_key_seal avx2_update_spec avx512_update_spec counter_block_spec gcm128_encrypt_opt_spec
  gcm256_encrypt_opt_spec vg_aes_gcm_prepare_vpclmul_avx512_ffi
  vg_aes_gcm_seal_contiguous_prepared_vaes_vpclmul_avx512_ffi sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.gcmAppend witnesses rind.x86_64.gcm_key_seal_append_tag; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       aes.low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         aes.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           aes.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness gcm_key_seal_append_tag using witness.gcmAppend
#bv_axioms gcm_key_seal_append_tag avx2_update_spec avx512_update_spec counter_block_spec
  gcm128_encrypt_opt_spec gcm256_encrypt_opt_spec vg_aes_gcm_prepare_vpclmul_avx512_ffi
  vg_aes_gcm_seal_contiguous_prepared_vaes_vpclmul_avx512_ffi sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.gcmOpenTag witnesses rind.x86_64.gcm_key_open_separate_tag; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       aes.low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         aes.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           aes.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness gcm_key_open_separate_tag using witness.gcmOpenTag
#bv_axioms gcm_key_open_separate_tag avx2_update_spec avx512_update_spec counter_block_spec
  sysv_x86_64_call.compare sysv_x86_64_call.vpaes ct_compare_bytes_generated gcm128_decrypt_opt_spec gcm256_decrypt_opt_spec
  vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_ffi vg_aes_gcm_prepare_vpclmul_avx512_ffi

/-- info: rind.x86_64.witness.gcmOpen witnesses rind.x86_64.gcm_key_open; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       aes.low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         aes.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           aes.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness gcm_key_open using witness.gcmOpen
#bv_axioms gcm_key_open avx2_update_spec avx512_update_spec counter_block_spec sysv_x86_64_call.compare sysv_x86_64_call.vpaes
  ct_compare_bytes_generated gcm128_decrypt_opt_spec gcm256_decrypt_opt_spec
  vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_ffi vg_aes_gcm_prepare_vpclmul_avx512_ffi

/-- info: rind.x86_64.witness.ed25519Generate witnesses rind.x86_64.ed25519_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p,
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness ed25519_generate using witness.ed25519Generate

/-- info: 'rind.x86_64.ed25519_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms ed25519_generate

/-- info: rind.x86_64.witness.ed25519Load witnesses rind.x86_64.ed25519_from_seed_and_public_key; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p,
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness ed25519_from_seed_and_public_key using witness.ed25519Load

/-- info: 'rind.x86_64.ed25519_from_seed_and_public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms ed25519_from_seed_and_public_key

/-- info: rind.x86_64.witness.ed25519Pkcs8 witnesses rind.x86_64.ed25519_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p,
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs (whitespace := lax) in
#check_witness ed25519_pkcs8_panic_free using witness.ed25519Pkcs8

/-- info: 'rind.x86_64.ed25519_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs (whitespace := lax) in
#print axioms ed25519_pkcs8_panic_free

/-- info: rind.x86_64.witness.edSign witnesses rind.x86_64.ed25519_sign; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness ed25519_sign using witness.edSign

/-- info: 'rind.x86_64.ed25519_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 compress_avx_spec,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms ed25519_sign

/-- info: rind.x86_64.witness.edPublic witnesses rind.x86_64.ed25519_key_pair_public_key; outside facts: [] -/
#guard_msgs in
#check_witness ed25519_key_pair_public_key using witness.edPublic

/-- info: 'rind.x86_64.ed25519_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ed25519_key_pair_public_key

/-- info: rind.x86_64.witness.edVerify witnesses rind.x86_64.ed25519_key_pair_verify; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness ed25519_key_pair_verify using witness.edVerify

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
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms ed25519_key_pair_verify

/-- info: rind.x86_64.witness.ed25519Parse witnesses rind.x86_64.ed25519_public_key_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p,
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness ed25519_public_key_new using witness.ed25519Parse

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
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms ed25519_public_key_new

/-- info: rind.x86_64.witness.ed25519Parse witnesses rind.x86_64.ed25519_spki_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p,
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs (whitespace := lax) in
#check_witness ed25519_spki_panic_free using witness.ed25519Parse

/-- info: 'rind.x86_64.ed25519_spki_panic_free' depends on axioms: [propext,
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
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs (whitespace := lax) in
#print axioms ed25519_spki_panic_free

open Aeneas Aeneas.Std in
theorem rind.x86_64.witness.ed25519GenerateIfma (h : Runs) (hc : ∃ t, CurveIfma (some t))
    (hf : getrandom.Returns 32#usize) : hypotheses_of% ed25519_generate_ifma := by
  obtain ⟨t, ht⟩ := hc
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨h, t, ht, r, out, hr, trivial⟩

/-- info: rind.x86_64.witness.ed25519GenerateIfma witnesses rind.x86_64.ed25519_generate_ifma; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 ∃ t, low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok (some t),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness ed25519_generate_ifma using witness.ed25519GenerateIfma

/-- info: 'rind.x86_64.ed25519_generate_ifma' depends on axioms: [propext, Classical.choice, Quot.sound, vg_ed25519_key_pair_ffi] -/
#guard_msgs in
#print axioms ed25519_generate_ifma

/-- info: rind.x86_64.witness.ed25519LoadIfma witnesses rind.x86_64.ed25519_from_seed_and_public_key_ifma; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 ∃ t, low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness ed25519_from_seed_and_public_key_ifma using witness.ed25519LoadIfma

/-- info: 'rind.x86_64.ed25519_from_seed_and_public_key_ifma' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_ed25519_key_pair_ffi] -/
#guard_msgs in
#print axioms ed25519_from_seed_and_public_key_ifma

/-- info: rind.x86_64.witness.ed25519Pkcs8Ifma witnesses rind.x86_64.ed25519_pkcs8_ifma_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 ∃ t, low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs (whitespace := lax) in
#check_witness ed25519_pkcs8_ifma_panic_free using witness.ed25519Pkcs8Ifma

/-- info: 'rind.x86_64.ed25519_pkcs8_ifma_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_ed25519_key_pair_ffi] -/
#guard_msgs (whitespace := lax) in
#print axioms ed25519_pkcs8_ifma_panic_free

/-- info: rind.x86_64.witness.edSignIfma witnesses rind.x86_64.ed25519_sign_ifma; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 ∃ t, low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness ed25519_sign_ifma using witness.edSignIfma

/-- info: 'rind.x86_64.ed25519_sign_ifma' depends on axioms: [propext, Classical.choice, Quot.sound, vg_ed25519_sign_ffi] -/
#guard_msgs in
#print axioms ed25519_sign_ifma

/-- info: rind.x86_64.witness.edPublicIfma witnesses rind.x86_64.ed25519_key_pair_public_key_ifma; outside facts: [∃ t,
   low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness ed25519_key_pair_public_key_ifma using witness.edPublicIfma

/-- info: 'rind.x86_64.ed25519_key_pair_public_key_ifma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ed25519_key_pair_public_key_ifma

/-- info: rind.x86_64.witness.edVerifyIfma witnesses rind.x86_64.ed25519_key_pair_verify_ifma; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 ∃ t, low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness ed25519_key_pair_verify_ifma using witness.edVerifyIfma

/-- info: 'rind.x86_64.ed25519_key_pair_verify_ifma' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_ed25519_verify_ffi] -/
#guard_msgs in
#print axioms ed25519_key_pair_verify_ifma

/-- info: rind.x86_64.witness.ed25519ParseIfma witnesses rind.x86_64.ed25519_public_key_new_ifma; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness ed25519_public_key_new_ifma using witness.ed25519ParseIfma

/-- info: 'rind.x86_64.ed25519_public_key_new_ifma' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_eq_spec_generated,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 vg_ed25519_verify_ffi] -/
#guard_msgs in
#print axioms ed25519_public_key_new_ifma

/-- info: rind.x86_64.witness.ed25519ParseIfma witnesses rind.x86_64.ed25519_spki_ifma_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs (whitespace := lax) in
#check_witness ed25519_spki_ifma_panic_free using witness.ed25519ParseIfma

/-- info: 'rind.x86_64.ed25519_spki_ifma_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_eq_spec_generated,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 vg_ed25519_verify_ffi] -/
#guard_msgs (whitespace := lax) in
#print axioms ed25519_spki_ifma_panic_free

/-- info: rind.x86_64.witness.ed25519ParseAvxIfma witnesses rind.x86_64.ed25519_public_key_new_avx_ifma; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 ∃ t, low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness ed25519_public_key_new_avx_ifma using witness.ed25519ParseAvxIfma

/-- info: 'rind.x86_64.ed25519_public_key_new_avx_ifma' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_ed25519_verify_ffi,
 bignum_eq_spec_generated,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated] -/
#guard_msgs in
#print axioms ed25519_public_key_new_avx_ifma

/-- info: rind.x86_64.witness.ed25519ParseAvxIfma witnesses rind.x86_64.ed25519_spki_avx_ifma_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 ∃ t, low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs (whitespace := lax) in
#check_witness ed25519_spki_avx_ifma_panic_free using witness.ed25519ParseAvxIfma

/-- info: 'rind.x86_64.ed25519_spki_avx_ifma_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_ed25519_verify_ffi,
 bignum_eq_spec_generated,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated] -/
#guard_msgs (whitespace := lax) in
#print axioms ed25519_spki_avx_ifma_panic_free

/-- info: rind.x86_64.witness.p256EcdsaGenerate witnesses rind.x86_64.p256_ecdsa_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p256_ecdsa_generate using witness.p256EcdsaGenerate

/-- info: 'rind.x86_64.p256_ecdsa_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 vg_p256_public_key_ffi,
 sysv_x86_64_call.affine,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms p256_ecdsa_generate

/-- info: rind.x86_64.witness.p256EcdsaFromScalar witnesses rind.x86_64.p256_ecdsa_from_scalar_and_public_key; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p256_ecdsa_from_scalar_and_public_key using witness.p256EcdsaFromScalar

/-- info: 'rind.x86_64.p256_ecdsa_from_scalar_and_public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 vg_p256_public_key_ffi,
 sysv_x86_64_call.affine,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms p256_ecdsa_from_scalar_and_public_key

/-- info: rind.x86_64.witness.p256EcdsaFromScalar witnesses rind.x86_64.p256_ecdsa_from_scalar_and_public_key_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness p256_ecdsa_from_scalar_and_public_key_panic_free using witness.p256EcdsaFromScalar

/-- info: 'rind.x86_64.p256_ecdsa_from_scalar_and_public_key_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 vg_p256_public_key_ffi,
 sysv_x86_64_call.affine,
 sysv_x86_64_call.copyrow] -/
#guard_msgs (whitespace := lax) in
#print axioms p256_ecdsa_from_scalar_and_public_key_panic_free

/-- info: rind.x86_64.witness.p256EcdsaLoad witnesses rind.x86_64.p256_ecdsa_from_pkcs8; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p256_ecdsa_from_pkcs8 using witness.p256EcdsaLoad

/-- info: 'rind.x86_64.p256_ecdsa_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 vg_p256_public_key_ffi,
 sysv_x86_64_call.affine,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms p256_ecdsa_from_pkcs8

/-- info: rind.x86_64.witness.p256EcdsaLoad witnesses rind.x86_64.p256_ecdsa_from_sec1; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p256_ecdsa_from_sec1 using witness.p256EcdsaLoad

/-- info: 'rind.x86_64.p256_ecdsa_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 vg_p256_public_key_ffi,
 sysv_x86_64_call.affine,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms p256_ecdsa_from_sec1

/-- info: rind.x86_64.witness.p256EcdsaSign witnesses rind.x86_64.p256_ecdsa_sign; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 16#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p256_ecdsa_sign using witness.p256EcdsaSign

/-- info: 'rind.x86_64.p256_ecdsa_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 vg_p256_public_key_ffi,
 sysv_x86_64_call.affine,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms p256_ecdsa_sign

/-- info: rind.x86_64.witness.p256EcdsaPublic witnesses rind.x86_64.p256_ecdsa_key_pair_public_key; outside facts: [] -/
#guard_msgs in
#check_witness p256_ecdsa_key_pair_public_key using witness.p256EcdsaPublic

/-- info: 'rind.x86_64.p256_ecdsa_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p256_ecdsa_key_pair_public_key

/-- info: rind.x86_64.witness.p256EcdsaVerify witnesses rind.x86_64.p256_ecdsa_key_pair_verify; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p256_ecdsa_key_pair_verify using witness.p256EcdsaVerify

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
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 vg_p256_verify_ffi,
 sysv_x86_64_call.mixadd] -/
#guard_msgs in
#print axioms p256_ecdsa_key_pair_verify

/-- info: rind.x86_64.witness.p256EcdsaNew witnesses rind.x86_64.p256_ecdsa_public_key_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p256_ecdsa_public_key_new using witness.p256EcdsaNew

/-- info: 'rind.x86_64.p256_ecdsa_public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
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
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 vg_p256_verify_ffi,
 sysv_x86_64_call.mixadd] -/
#guard_msgs in
#print axioms p256_ecdsa_public_key_new

/-- info: rind.x86_64.witness.p256EcdsaNew witnesses rind.x86_64.p256_ecdsa_spki_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p] -/
#guard_msgs (whitespace := lax) in
#check_witness p256_ecdsa_spki_panic_free using witness.p256EcdsaNew

/-- info: 'rind.x86_64.p256_ecdsa_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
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
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 vg_p256_verify_ffi,
 sysv_x86_64_call.mixadd] -/
#guard_msgs (whitespace := lax) in
#print axioms p256_ecdsa_spki_panic_free

/-- info: rind.witness.derToFixed witnesses rind.der.der_to_fixed_correct; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.der_to_fixed_correct using rind.witness.derToFixed

/-- info: 'rind.der.der_to_fixed_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.der_to_fixed_correct

/-- info: rind.witness.derDecodeSec1 witnesses rind.der.decodeSec1_der; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.decodeSec1_der using rind.witness.derDecodeSec1

/-- info: 'rind.der.decodeSec1_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.decodeSec1_der

/-- info: rind.witness.derDecodeSec1Pkcs8 witnesses rind.der.decodeSec1Pkcs8_der; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.decodeSec1Pkcs8_der using rind.witness.derDecodeSec1Pkcs8

/-- info: 'rind.der.decodeSec1Pkcs8_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.decodeSec1Pkcs8_der

/-- info: rind.witness.derPkcs1Components witnesses rind.der.pkcs1Components_der; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.pkcs1Components_der using rind.witness.derPkcs1Components

/-- info: 'rind.der.pkcs1Components_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.pkcs1Components_der

/-- info: rind.witness.derPrivate witnesses rind.der.privateComponents_der; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.privateComponents_der using rind.witness.derPrivate

/-- info: 'rind.der.privateComponents_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.privateComponents_der

/-- info: rind.witness.derPkcs8Private witnesses rind.der.pkcs8PrivateComponents_der; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.pkcs8PrivateComponents_der using rind.witness.derPkcs8Private

/-- info: 'rind.der.pkcs8PrivateComponents_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.pkcs8PrivateComponents_der

/-- info: rind.witness.derReadSpki witnesses rind.der.readSpki_der; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.readSpki_der using rind.witness.derReadSpki

/-- info: 'rind.der.readSpki_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.readSpki_der

/-- info: rind.x86_64.witness.p256EcdsaNewAsn1 witnesses rind.x86_64.p256_ecdsa_public_key_new_asn1; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p256_ecdsa_public_key_new_asn1 using witness.p256EcdsaNewAsn1

/-- info: 'rind.x86_64.p256_ecdsa_public_key_new_asn1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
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
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 vg_p256_verify_ffi,
 sysv_x86_64_call.mixadd] -/
#guard_msgs in
#print axioms p256_ecdsa_public_key_new_asn1

/-- info: rind.x86_64.witness.p384EcdsaGenerate witnesses rind.x86_64.p384_ecdsa_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 48#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p384_ecdsa_generate using witness.p384EcdsaGenerate

/-- info: 'rind.x86_64.p384_ecdsa_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_ffi,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.mixadd] -/
#guard_msgs in
#print axioms p384_ecdsa_generate

/-- info: rind.x86_64.witness.p384EcdsaFromScalar witnesses rind.x86_64.p384_ecdsa_from_scalar_and_public_key; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p384_ecdsa_from_scalar_and_public_key using witness.p384EcdsaFromScalar

/-- info: 'rind.x86_64.p384_ecdsa_from_scalar_and_public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_ffi,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.mixadd] -/
#guard_msgs in
#print axioms p384_ecdsa_from_scalar_and_public_key

/-- info: rind.x86_64.witness.p384EcdsaFromScalar witnesses rind.x86_64.p384_ecdsa_from_scalar_and_public_key_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness p384_ecdsa_from_scalar_and_public_key_panic_free using witness.p384EcdsaFromScalar

/-- info: 'rind.x86_64.p384_ecdsa_from_scalar_and_public_key_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_ffi,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.mixadd] -/
#guard_msgs (whitespace := lax) in
#print axioms p384_ecdsa_from_scalar_and_public_key_panic_free

/-- info: rind.x86_64.witness.p384EcdsaLoad witnesses rind.x86_64.p384_ecdsa_from_pkcs8; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p384_ecdsa_from_pkcs8 using witness.p384EcdsaLoad

/-- info: 'rind.x86_64.p384_ecdsa_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_ffi,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.mixadd] -/
#guard_msgs in
#print axioms p384_ecdsa_from_pkcs8

/-- info: rind.x86_64.witness.p384EcdsaLoad witnesses rind.x86_64.p384_ecdsa_from_sec1; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p384_ecdsa_from_sec1 using witness.p384EcdsaLoad

/-- info: 'rind.x86_64.p384_ecdsa_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_ffi,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.mixadd] -/
#guard_msgs in
#print axioms p384_ecdsa_from_sec1

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_p384EcdsaSign witnesses rind.x86_64.p384_ecdsa_sign; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 16#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok p]; additional axioms: [rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs in
#check_witness p384_ecdsa_sign using discharge_witness_p384EcdsaSign with [sysv_x86_64_call.vghmac]

/-- info: 'rind.x86_64.p384_ecdsa_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 vg_p384_public_key_ffi,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.mixadd] -/
#guard_msgs in
#print axioms p384_ecdsa_sign

/-- info: rind.x86_64.witness.p384EcdsaSignClosed witnesses rind.x86_64.p384_ecdsa_sign_closed; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 16#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p384_ecdsa_sign_closed using witness.p384EcdsaSignClosed

/-- info: 'rind.x86_64.p384_ecdsa_sign_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 vg_p384_public_key_ffi,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.mixadd,
 sysv_x86_64_call.vghmac] -/
#guard_msgs in
#print axioms p384_ecdsa_sign_closed

/-- info: rind.x86_64.witness.p384EcdsaPublic witnesses rind.x86_64.p384_ecdsa_key_pair_public_key; outside facts: [] -/
#guard_msgs in
#check_witness p384_ecdsa_key_pair_public_key using witness.p384EcdsaPublic

/-- info: 'rind.x86_64.p384_ecdsa_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p384_ecdsa_key_pair_public_key

/-- info: rind.x86_64.witness.p384EcdsaVerify witnesses rind.x86_64.p384_ecdsa_key_pair_verify; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p384_ecdsa_key_pair_verify using witness.p384EcdsaVerify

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
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 vg_p384_verify_ffi,
 sysv_x86_64_call.mixadd] -/
#guard_msgs in
#print axioms p384_ecdsa_key_pair_verify

/-- info: rind.x86_64.witness.p384EcdsaNew witnesses rind.x86_64.p384_ecdsa_public_key_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p384_ecdsa_public_key_new using witness.p384EcdsaNew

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
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 vg_p384_verify_ffi,
 sysv_x86_64_call.mixadd] -/
#guard_msgs in
#print axioms p384_ecdsa_public_key_new

/-- info: rind.x86_64.witness.p384EcdsaNew witnesses rind.x86_64.p384_ecdsa_spki_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs (whitespace := lax) in
#check_witness p384_ecdsa_spki_panic_free using witness.p384EcdsaNew

/-- info: 'rind.x86_64.p384_ecdsa_spki_panic_free' depends on axioms: [propext,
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
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 vg_p384_verify_ffi,
 sysv_x86_64_call.mixadd] -/
#guard_msgs (whitespace := lax) in
#print axioms p384_ecdsa_spki_panic_free

/-- info: rind.x86_64.witness.p384EcdsaNewAsn1 witnesses rind.x86_64.p384_ecdsa_public_key_new_asn1; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p384_ecdsa_public_key_new_asn1 using witness.p384EcdsaNewAsn1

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
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 vg_p384_verify_ffi,
 sysv_x86_64_call.mixadd] -/
#guard_msgs in
#print axioms p384_ecdsa_public_key_new_asn1

/-- info: rind.x86_64.witness.assembly.bisim witnesses rind.x86_64.bignum_mul_p521_bisim; outside facts: [] -/
#guard_msgs in
#check_witness bignum_mul_p521_bisim using witness.assembly.bisim

/-- info: 'rind.x86_64.bignum_mul_p521_bisim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignum_mul_p521_bisim

/-- info: rind.witness.noArguments witnesses rind.x86_64.bignum_mul_p521_verified; outside facts: [] -/
#guard_msgs in
#check_witness bignum_mul_p521_verified using rind.witness.noArguments

/-- info: 'rind.x86_64.bignum_mul_p521_verified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mul_p521_hol,
 bignum_mul_p521_models] -/
#guard_msgs in
#print axioms bignum_mul_p521_verified

/-- info: rind.x86_64.witness.p521EcdsaGenerate witnesses rind.x86_64.p521_ecdsa_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 66#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p521_ecdsa_generate using witness.p521EcdsaGenerate

/-- info: 'rind.x86_64.p521_ecdsa_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p521_jmixadd_spec_generated,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms p521_ecdsa_generate

/-- info: rind.x86_64.witness.p521EcdsaFromScalar witnesses rind.x86_64.p521_ecdsa_from_scalar_and_public_key; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p521_ecdsa_from_scalar_and_public_key using witness.p521EcdsaFromScalar

/-- info: 'rind.x86_64.p521_ecdsa_from_scalar_and_public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p521_jmixadd_spec_generated,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms p521_ecdsa_from_scalar_and_public_key

/-- info: rind.x86_64.witness.p521EcdsaFromScalar witnesses rind.x86_64.p521_ecdsa_from_scalar_and_public_key_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness p521_ecdsa_from_scalar_and_public_key_panic_free using witness.p521EcdsaFromScalar

/-- info: 'rind.x86_64.p521_ecdsa_from_scalar_and_public_key_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p521_jmixadd_spec_generated,
 sysv_x86_64_call.copyrow] -/
#guard_msgs (whitespace := lax) in
#print axioms p521_ecdsa_from_scalar_and_public_key_panic_free

/-- info: rind.x86_64.witness.p521EcdsaLoad witnesses rind.x86_64.p521_ecdsa_from_pkcs8; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p521_ecdsa_from_pkcs8 using witness.p521EcdsaLoad

/-- info: 'rind.x86_64.p521_ecdsa_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p521_jmixadd_spec_generated,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms p521_ecdsa_from_pkcs8

/-- info: rind.x86_64.witness.p521EcdsaLoad witnesses rind.x86_64.p521_ecdsa_from_sec1; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p521_ecdsa_from_sec1 using witness.p521EcdsaLoad

/-- info: 'rind.x86_64.p521_ecdsa_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p521_jmixadd_spec_generated,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms p521_ecdsa_from_sec1

/-- info: _private.Rind.X86_64.Axioms.0.discharge_witness_p521EcdsaSign witnesses rind.x86_64.p521_ecdsa_sign; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 16#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok p]; additional axioms: [rind.x86_64.sysv_x86_64_call.vghmac] -/
#guard_msgs in
#check_witness p521_ecdsa_sign using discharge_witness_p521EcdsaSign with [sysv_x86_64_call.vghmac]

/-- info: 'rind.x86_64.p521_ecdsa_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms p521_ecdsa_sign

/-- info: rind.x86_64.witness.p521EcdsaPublic witnesses rind.x86_64.p521_ecdsa_key_pair_public_key; outside facts: [] -/
#guard_msgs in
#check_witness p521_ecdsa_key_pair_public_key using witness.p521EcdsaPublic

/-- info: 'rind.x86_64.p521_ecdsa_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p521_ecdsa_key_pair_public_key

/-- info: rind.x86_64.witness.p521EcdsaVerify witnesses rind.x86_64.p521_ecdsa_key_pair_verify; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p521_ecdsa_key_pair_verify using witness.p521EcdsaVerify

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
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_key_pair_verify

/-- info: rind.x86_64.witness.p521EcdsaNew witnesses rind.x86_64.p521_ecdsa_public_key_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p521_ecdsa_public_key_new using witness.p521EcdsaNew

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
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_public_key_new

/-- info: rind.x86_64.witness.p521EcdsaNew witnesses rind.x86_64.p521_ecdsa_spki_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs (whitespace := lax) in
#check_witness p521_ecdsa_spki_panic_free using witness.p521EcdsaNew

/-- info: 'rind.x86_64.p521_ecdsa_spki_panic_free' depends on axioms: [propext,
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
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs (whitespace := lax) in
#print axioms p521_ecdsa_spki_panic_free

/-- info: rind.x86_64.witness.p521EcdsaNew witnesses rind.x86_64.p521_ecdsa_public_key_new_asn1; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p521_ecdsa_public_key_new_asn1 using witness.p521EcdsaNew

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
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_public_key_new_asn1

/-- info: rind.x86_64.witness.rsaFromPkcs1 witnesses rind.x86_64.rsa_signature_from_pkcs1_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_pkcs1_spec using witness.rsaFromPkcs1

/-- info: 'rind.x86_64.rsa_signature_from_pkcs1_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_ffi] -/
#guard_msgs in
#print axioms rsa_signature_from_pkcs1_spec

/-- info: rind.x86_64.witness.rsaSpki witnesses rind.x86_64.rsa_signature_from_spki_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_spki_spec using witness.rsaSpki

/-- info: 'rind.x86_64.rsa_signature_from_spki_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_ffi] -/
#guard_msgs in
#print axioms rsa_signature_from_spki_spec

/-- info: rind.x86_64.witness.rsaLoad witnesses rind.x86_64.rsa_signature_from_pkcs1_load_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_pkcs1_load_spec using witness.rsaLoad

/-- info: 'rind.x86_64.rsa_signature_from_pkcs1_load_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_ffi] -/
#guard_msgs in
#print axioms rsa_signature_from_pkcs1_load_spec

/-- info: rind.x86_64.witness.rsaLoad witnesses rind.x86_64.rsa_signature_from_spki_load_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_spki_load_spec using witness.rsaLoad

/-- info: 'rind.x86_64.rsa_signature_from_spki_load_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_ffi] -/
#guard_msgs in
#print axioms rsa_signature_from_spki_load_spec

/-- info: rind.x86_64.witness.rsaComponents witnesses rind.x86_64.rsa_signature_from_components_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_components_spec using witness.rsaComponents

/-- info: 'rind.x86_64.rsa_signature_from_components_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_ffi] -/
#guard_msgs in
#print axioms rsa_signature_from_components_spec

/-- info: rind.x86_64.witness.rsaComponentsSafe witnesses rind.x86_64.rsa_signature_from_components_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness rsa_signature_from_components_panic_free using witness.rsaComponentsSafe

/-- info: 'rind.x86_64.rsa_signature_from_components_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_ffi] -/
#guard_msgs (whitespace := lax) in
#print axioms rsa_signature_from_components_panic_free

/-- info: rind.x86_64.witness.rsaPkcs1 witnesses rind.x86_64.rsa_pkcs1_sha256_verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t,
   low.x86_64.cpu.HaveAvx512ForRsa.check =
     Aeneas.Std.Result.ok
       t]; additional axioms: [rind.x86_64.bignum_emontredc_8n_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_optsub_unchecked_spec_generated] -/
#guard_msgs in
#check_witness rsa_pkcs1_sha256_verify_spec using witness.rsaPkcs1
  with [bignum_emontredc_8n_unchecked_spec_generated, bignum_kmul_16_32_unchecked_spec_generated, bignum_kmul_32_64_unchecked_spec_generated,
    bignum_ksqr_16_32_unchecked_spec_generated, bignum_ksqr_32_64_unchecked_spec_generated, bignum_optsub_unchecked_spec_generated]

/-- info: 'rind.x86_64.rsa_pkcs1_sha256_verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_ifma_public_ffi,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms rsa_pkcs1_sha256_verify_spec

/-- info: rind.x86_64.witness.rsaPss witnesses rind.x86_64.rsa_pss_sha256_verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t,
   low.x86_64.cpu.HaveAvx512ForRsa.check =
     Aeneas.Std.Result.ok
       t]; additional axioms: [rind.x86_64.bignum_emontredc_8n_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_optsub_unchecked_spec_generated] -/
#guard_msgs in
#check_witness rsa_pss_sha256_verify_spec using witness.rsaPss
  with [bignum_emontredc_8n_unchecked_spec_generated, bignum_kmul_16_32_unchecked_spec_generated, bignum_kmul_32_64_unchecked_spec_generated,
    bignum_ksqr_16_32_unchecked_spec_generated, bignum_ksqr_32_64_unchecked_spec_generated, bignum_optsub_unchecked_spec_generated]

/-- info: 'rind.x86_64.rsa_pss_sha256_verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 ct_compare_bytes_generated,
 rsa_ifma_public_ffi,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sysv_x86_64_call.compare] -/
#guard_msgs in
#print axioms rsa_pss_sha256_verify_spec

/-- info: rind.x86_64.witness.verify2048 witnesses rind.x86_64.rsa2048_pkcs1_sha256_verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p,
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness rsa2048_pkcs1_sha256_verify_spec using witness.verify2048

/-- info: 'rind.x86_64.rsa2048_pkcs1_sha256_verify_spec' depends on axioms: [propext,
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
 rsa_ifma_public_ffi,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sysv_x86_64_call.rsamont] -/
#guard_msgs in
#print axioms rsa2048_pkcs1_sha256_verify_spec

/-- info: rind.x86_64.witness.verifyPss2048 witnesses rind.x86_64.rsa2048_pss_sha256_verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p,
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness rsa2048_pss_sha256_verify_spec using witness.verifyPss2048

/-- info: 'rind.x86_64.rsa2048_pss_sha256_verify_spec' depends on axioms: [propext,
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
 ct_compare_bytes_generated,
 rsa_ifma_public_ffi,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.rsamont] -/
#guard_msgs in
#print axioms rsa2048_pss_sha256_verify_spec

/-- info: rind.x86_64.witness.rsa2048Mont witnesses rind.x86_64.rsa2048_mont_products; outside facts: [∃ o,
   low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness rsa2048_mont_products using witness.rsa2048Mont

/-- info: 'rind.x86_64.rsa2048_mont_products' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_emontredc_8n_unchecked_spec_generated,
 bignum_kmul_16_32_unchecked_spec_generated,
 bignum_kmul_32_64_unchecked_spec_generated,
 bignum_ksqr_16_32_unchecked_spec_generated,
 bignum_ksqr_32_64_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 sysv_x86_64_call.rsamont] -/
#guard_msgs in
#print axioms rsa2048_mont_products

/-- info: rind.x86_64.witness.mont witnesses rind.x86_64.mont_products; outside facts: [build.isLinuxGnu =
   Aeneas.Std.Result.ok true,
 ∃ o, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness mont_products using witness.mont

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
 sysv_x86_64_call.rsamont] -/
#guard_msgs in
#print axioms mont_products

/-- info: rind.x86_64.witness.rsaPrivateRsaz witnesses rind.x86_64.private_op_rsaz_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok none,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness private_op_rsaz_spec using witness.rsaPrivateRsaz

/-- info: 'rind.x86_64.private_op_rsaz_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_spec_generated,
 bignum_cmp_lt_spec_generated,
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
 ifma_crt_ffi,
 rsa_ifma_public_ffi,
 sysv_x86_64_call.rsamont] -/
#guard_msgs in
#print axioms private_op_rsaz_spec

/-- info: rind.x86_64.witness.rsa2048Private witnesses rind.x86_64.private_op_rsa2048_spec; outside facts: [∃ o,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok o,
 ∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness private_op_rsa2048_spec using witness.rsa2048Private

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
 ifma_crt_ffi,
 rsa_ifma_public_ffi,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms private_op_rsa2048_spec

/-- info: rind.x86_64.witness.rsaPrivateNew witnesses rind.x86_64.rsa_private_key_new_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 low.x86_64.cpu.HaveAvx512ForRsa.check =
   Aeneas.Std.Result.ok
     none]; additional axioms: [rind.x86_64.bignum_emontredc_8n_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_32_64_unchecked_spec_generated] -/
#guard_msgs in
#check_witness rsa_private_key_new_spec using witness.rsaPrivateNew with [
  rind.x86_64.bignum_emontredc_8n_unchecked_spec_generated, rind.x86_64.bignum_kmul_16_32_unchecked_spec_generated,
  rind.x86_64.bignum_kmul_32_64_unchecked_spec_generated, rind.x86_64.bignum_ksqr_16_32_unchecked_spec_generated,
  rind.x86_64.bignum_ksqr_32_64_unchecked_spec_generated]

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
 rsa_vg_precompute_ffi,
 word_recip_spec_generated] -/
#guard_msgs in
#print axioms rsa_private_key_new_spec

/-- info: rind.x86_64.witness.signGeneric witnesses rind.x86_64.rsa_pkcs1_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t,
   low.x86_64.cpu.HaveAvx512ForRsa.check =
     Aeneas.Std.Result.ok
       t]; additional axioms: [rind.x86_64.bignum_emontredc_8n_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_32_64_unchecked_spec_generated,
 rind.x86_64.sha256_block_data_order_avx2_generated,
 rind.x86_64.sha256_block_data_order_avx_spec_generated,
 rind.x86_64.sha256_block_data_order_nohw_spec_generated,
 rind.x86_64.sha256_block_data_order_ssse3_spec_generated,
 rind.x86_64.sha256_compress_blocks_shaext_generated,
 rind.x86_64.sha256_finish_shaext_generated] -/
#guard_msgs in
#check_witness rsa_pkcs1_sign_spec using witness.signGeneric with [
  bignum_emontredc_8n_unchecked_spec_generated, bignum_kmul_16_32_unchecked_spec_generated,
  bignum_kmul_32_64_unchecked_spec_generated, bignum_ksqr_16_32_unchecked_spec_generated,
  bignum_ksqr_32_64_unchecked_spec_generated,
  sha256_block_data_order_avx2_generated,
  sha256_block_data_order_avx_spec_generated,
  sha256_block_data_order_nohw_spec_generated,
  sha256_block_data_order_ssse3_spec_generated,
  sha256_compress_blocks_shaext_generated,
  sha256_finish_shaext_generated]

/-- info: 'rind.x86_64.rsa_pkcs1_sign_spec' depends on axioms: [propext,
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
 bignum_optsub_unchecked_spec_generated,
 ifma_crt_ffi,
 rsa_ifma_public_ffi,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms rsa_pkcs1_sign_spec

/-- info: rind.x86_64.witness.rsaSign witnesses rind.x86_64.rsa_pkcs1_sha256_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t,
   low.x86_64.cpu.HaveAvx512ForRsa.check =
     Aeneas.Std.Result.ok
       t]; additional axioms: [rind.x86_64.bignum_emontredc_8n_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_32_64_unchecked_spec_generated] -/
#guard_msgs in
#check_witness rsa_pkcs1_sha256_sign_spec using witness.rsaSign with [
  bignum_emontredc_8n_unchecked_spec_generated, bignum_kmul_16_32_unchecked_spec_generated,
  bignum_kmul_32_64_unchecked_spec_generated, bignum_ksqr_16_32_unchecked_spec_generated,
  bignum_ksqr_32_64_unchecked_spec_generated]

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
 bignum_optsub_unchecked_spec_generated,
 ifma_crt_ffi,
 rsa_ifma_public_ffi,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms rsa_pkcs1_sha256_sign_spec

/-- info: rind.x86_64.witness.signLong witnesses rind.x86_64.rsa_pkcs1_sha384_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p,
       low.x86_64.sha512.path =
         Aeneas.Std.Result.ok
           p]; additional axioms: [rind.x86_64.bignum_emontredc_8n_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_32_64_unchecked_spec_generated] -/
#guard_msgs in
#check_witness rsa_pkcs1_sha384_sign_spec using witness.signLong with [
  bignum_emontredc_8n_unchecked_spec_generated, bignum_kmul_16_32_unchecked_spec_generated,
  bignum_kmul_32_64_unchecked_spec_generated, bignum_ksqr_16_32_unchecked_spec_generated,
  bignum_ksqr_32_64_unchecked_spec_generated]

/-- info: 'rind.x86_64.rsa_pkcs1_sha384_sign_spec' depends on axioms: [propext,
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
 bignum_optsub_unchecked_spec_generated,
 compress_avx_spec,
 ifma_crt_ffi,
 rsa_ifma_public_ffi,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms rsa_pkcs1_sha384_sign_spec

/-- info: rind.x86_64.witness.signLong witnesses rind.x86_64.rsa_pkcs1_sha512_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p,
       low.x86_64.sha512.path =
         Aeneas.Std.Result.ok
           p]; additional axioms: [rind.x86_64.bignum_emontredc_8n_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_32_64_unchecked_spec_generated] -/
#guard_msgs in
#check_witness rsa_pkcs1_sha512_sign_spec using witness.signLong with [
  bignum_emontredc_8n_unchecked_spec_generated, bignum_kmul_16_32_unchecked_spec_generated,
  bignum_kmul_32_64_unchecked_spec_generated, bignum_ksqr_16_32_unchecked_spec_generated,
  bignum_ksqr_32_64_unchecked_spec_generated]

/-- info: 'rind.x86_64.rsa_pkcs1_sha512_sign_spec' depends on axioms: [propext,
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
 bignum_optsub_unchecked_spec_generated,
 compress_avx_spec,
 ifma_crt_ffi,
 rsa_ifma_public_ffi,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms rsa_pkcs1_sha512_sign_spec

/-- info: rind.x86_64.witness.signGenericPss witnesses rind.x86_64.rsa_pss_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.x86_64.bignum_emontredc_8n_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_32_64_unchecked_spec_generated,
 rind.x86_64.sha256_block_data_order_avx2_generated,
 rind.x86_64.sha256_block_data_order_avx_spec_generated,
 rind.x86_64.sha256_block_data_order_nohw_spec_generated,
 rind.x86_64.sha256_block_data_order_ssse3_spec_generated,
 rind.x86_64.sha256_compress_blocks_shaext_generated,
 rind.x86_64.sha256_finish_shaext_generated] -/
#guard_msgs in
#check_witness rsa_pss_sign_spec using witness.signGenericPss with [
  bignum_emontredc_8n_unchecked_spec_generated, bignum_kmul_16_32_unchecked_spec_generated,
  bignum_kmul_32_64_unchecked_spec_generated, bignum_ksqr_16_32_unchecked_spec_generated,
  bignum_ksqr_32_64_unchecked_spec_generated,
  sha256_block_data_order_avx2_generated,
  sha256_block_data_order_avx_spec_generated,
  sha256_block_data_order_nohw_spec_generated,
  sha256_block_data_order_ssse3_spec_generated,
  sha256_compress_blocks_shaext_generated,
  sha256_finish_shaext_generated]

/-- info: 'rind.x86_64.rsa_pss_sign_spec' depends on axioms: [propext,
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
 bignum_optsub_unchecked_spec_generated,
 ifma_crt_ffi,
 rsa_ifma_public_ffi,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms rsa_pss_sign_spec

/-- info: rind.x86_64.witness.rsaSignPss witnesses rind.x86_64.rsa_pss_sha256_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.x86_64.bignum_emontredc_8n_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_32_64_unchecked_spec_generated] -/
#guard_msgs in
#check_witness rsa_pss_sha256_sign_spec using witness.rsaSignPss with [
  bignum_emontredc_8n_unchecked_spec_generated, bignum_kmul_16_32_unchecked_spec_generated,
  bignum_kmul_32_64_unchecked_spec_generated, bignum_ksqr_16_32_unchecked_spec_generated,
  bignum_ksqr_32_64_unchecked_spec_generated]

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
 bignum_optsub_unchecked_spec_generated,
 ifma_crt_ffi,
 rsa_ifma_public_ffi,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms rsa_pss_sha256_sign_spec

/-- info: rind.x86_64.witness.signPssSha384 witnesses rind.x86_64.rsa_pss_sha384_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 48#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.x86_64.bignum_emontredc_8n_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_32_64_unchecked_spec_generated] -/
#guard_msgs in
#check_witness rsa_pss_sha384_sign_spec using witness.signPssSha384 with [
  bignum_emontredc_8n_unchecked_spec_generated, bignum_kmul_16_32_unchecked_spec_generated,
  bignum_kmul_32_64_unchecked_spec_generated, bignum_ksqr_16_32_unchecked_spec_generated,
  bignum_ksqr_32_64_unchecked_spec_generated]

/-- info: 'rind.x86_64.rsa_pss_sha384_sign_spec' depends on axioms: [propext,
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
 bignum_optsub_unchecked_spec_generated,
 compress_avx_spec,
 ifma_crt_ffi,
 rsa_ifma_public_ffi,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms rsa_pss_sha384_sign_spec

/-- info: rind.x86_64.witness.signPssSha512 witnesses rind.x86_64.rsa_pss_sha512_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 64#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.x86_64.bignum_emontredc_8n_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_32_64_unchecked_spec_generated] -/
#guard_msgs in
#check_witness rsa_pss_sha512_sign_spec using witness.signPssSha512 with [
  bignum_emontredc_8n_unchecked_spec_generated, bignum_kmul_16_32_unchecked_spec_generated,
  bignum_kmul_32_64_unchecked_spec_generated, bignum_ksqr_16_32_unchecked_spec_generated,
  bignum_ksqr_32_64_unchecked_spec_generated]

/-- info: 'rind.x86_64.rsa_pss_sha512_sign_spec' depends on axioms: [propext,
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
 bignum_optsub_unchecked_spec_generated,
 compress_avx_spec,
 ifma_crt_ffi,
 rsa_ifma_public_ffi,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms rsa_pss_sha512_sign_spec

/-- info: rind.x86_64.witness.pssEncode witnesses rind.x86_64.encode_pss_sig_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.x86_64.sha256_block_data_order_avx2_generated,
 rind.x86_64.sha256_block_data_order_avx_spec_generated,
 rind.x86_64.sha256_block_data_order_nohw_spec_generated,
 rind.x86_64.sha256_block_data_order_ssse3_spec_generated,
 rind.x86_64.sha256_compress_blocks_shaext_generated,
 rind.x86_64.sha256_finish_shaext_generated] -/
#guard_msgs in
#check_witness encode_pss_sig_spec using witness.pssEncode with [
  sha256_block_data_order_avx2_generated, sha256_block_data_order_avx_spec_generated,
  sha256_block_data_order_nohw_spec_generated, sha256_block_data_order_ssse3_spec_generated,
  sha256_compress_blocks_shaext_generated, sha256_finish_shaext_generated]

/-- info: 'rind.x86_64.encode_pss_sig_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms encode_pss_sig_spec

/-- info: rind.x86_64.witness.oaepEncode witnesses rind.x86_64.encode_oaep_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.x86_64.sha256_block_data_order_avx2_generated,
 rind.x86_64.sha256_block_data_order_avx_spec_generated,
 rind.x86_64.sha256_block_data_order_nohw_spec_generated,
 rind.x86_64.sha256_block_data_order_ssse3_spec_generated,
 rind.x86_64.sha256_compress_blocks_shaext_generated,
 rind.x86_64.sha256_finish_shaext_generated] -/
#guard_msgs in
#check_witness encode_oaep_spec using witness.oaepEncode with [
  sha256_block_data_order_avx2_generated, sha256_block_data_order_avx_spec_generated,
  sha256_block_data_order_nohw_spec_generated, sha256_block_data_order_ssse3_spec_generated,
  sha256_compress_blocks_shaext_generated, sha256_finish_shaext_generated]

/-- info: 'rind.x86_64.encode_oaep_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms encode_oaep_spec

/-- info: rind.x86_64.witness.oaepDecode witnesses rind.x86_64.decode_oaep_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p,
       low.x86_64.sha256_mux.path =
         Aeneas.Std.Result.ok
           p]; additional axioms: [rind.x86_64.sha256_block_data_order_avx2_generated,
 rind.x86_64.sha256_block_data_order_avx_spec_generated,
 rind.x86_64.sha256_block_data_order_nohw_spec_generated,
 rind.x86_64.sha256_block_data_order_ssse3_spec_generated,
 rind.x86_64.sha256_compress_blocks_shaext_generated,
 rind.x86_64.sha256_finish_shaext_generated] -/
#guard_msgs in
#check_witness decode_oaep_spec using witness.oaepDecode with [
  sha256_block_data_order_avx2_generated, sha256_block_data_order_avx_spec_generated,
  sha256_block_data_order_nohw_spec_generated, sha256_block_data_order_ssse3_spec_generated,
  sha256_compress_blocks_shaext_generated, sha256_finish_shaext_generated]

/-- info: 'rind.x86_64.decode_oaep_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 sysv_x86_64_call.compare] -/
#guard_msgs in
#print axioms decode_oaep_spec

/-- info: rind.x86_64.witness.oaepEncrypt witnesses rind.x86_64.rsa_oaep_encrypt_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.x86_64.bignum_emontredc_8n_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_optsub_unchecked_spec_generated,
 rind.x86_64.sha256_block_data_order_avx2_generated,
 rind.x86_64.sha256_block_data_order_avx_spec_generated,
 rind.x86_64.sha256_block_data_order_nohw_spec_generated,
 rind.x86_64.sha256_block_data_order_ssse3_spec_generated,
 rind.x86_64.sha256_compress_blocks_shaext_generated,
 rind.x86_64.sha256_finish_shaext_generated] -/
#guard_msgs in
#check_witness rsa_oaep_encrypt_spec using witness.oaepEncrypt with [
  bignum_emontredc_8n_unchecked_spec_generated, bignum_kmul_16_32_unchecked_spec_generated,
  bignum_kmul_32_64_unchecked_spec_generated, bignum_ksqr_16_32_unchecked_spec_generated,
  bignum_ksqr_32_64_unchecked_spec_generated, bignum_optsub_unchecked_spec_generated,
  sha256_block_data_order_avx2_generated, sha256_block_data_order_avx_spec_generated,
  sha256_block_data_order_nohw_spec_generated, sha256_block_data_order_ssse3_spec_generated,
  sha256_compress_blocks_shaext_generated, sha256_finish_shaext_generated]

/-- info: 'rind.x86_64.rsa_oaep_encrypt_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_ifma_public_ffi] -/
#guard_msgs in
#print axioms rsa_oaep_encrypt_spec

/-- info: rind.x86_64.witness.oaepEncrypt witnesses rind.x86_64.rsa_oaep_encrypt_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.x86_64.bignum_emontredc_8n_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_optsub_unchecked_spec_generated,
 rind.x86_64.sha256_block_data_order_avx2_generated,
 rind.x86_64.sha256_block_data_order_avx_spec_generated,
 rind.x86_64.sha256_block_data_order_nohw_spec_generated,
 rind.x86_64.sha256_block_data_order_ssse3_spec_generated,
 rind.x86_64.sha256_compress_blocks_shaext_generated,
 rind.x86_64.sha256_finish_shaext_generated] -/
#guard_msgs (whitespace := lax) in
#check_witness rsa_oaep_encrypt_panic_free using witness.oaepEncrypt with [
  bignum_emontredc_8n_unchecked_spec_generated, bignum_kmul_16_32_unchecked_spec_generated,
  bignum_kmul_32_64_unchecked_spec_generated, bignum_ksqr_16_32_unchecked_spec_generated,
  bignum_ksqr_32_64_unchecked_spec_generated, bignum_optsub_unchecked_spec_generated,
  sha256_block_data_order_avx2_generated, sha256_block_data_order_avx_spec_generated,
  sha256_block_data_order_nohw_spec_generated, sha256_block_data_order_ssse3_spec_generated,
  sha256_compress_blocks_shaext_generated, sha256_finish_shaext_generated]

/-- info: 'rind.x86_64.rsa_oaep_encrypt_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_ifma_public_ffi] -/
#guard_msgs (whitespace := lax) in
#print axioms rsa_oaep_encrypt_panic_free

/-- info: rind.x86_64.witness.oaepDecrypt witnesses rind.x86_64.rsa_oaep_decrypt_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t,
   low.x86_64.cpu.HaveAvx512ForRsa.check =
     Aeneas.Std.Result.ok
       t]; additional axioms: [rind.x86_64.bignum_emontredc_8n_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_32_64_unchecked_spec_generated,
 rind.x86_64.sha256_block_data_order_avx2_generated,
 rind.x86_64.sha256_block_data_order_avx_spec_generated,
 rind.x86_64.sha256_block_data_order_nohw_spec_generated,
 rind.x86_64.sha256_block_data_order_ssse3_spec_generated,
 rind.x86_64.sha256_compress_blocks_shaext_generated,
 rind.x86_64.sha256_finish_shaext_generated] -/
#guard_msgs in
#check_witness rsa_oaep_decrypt_spec using witness.oaepDecrypt with [
  bignum_emontredc_8n_unchecked_spec_generated, bignum_kmul_16_32_unchecked_spec_generated,
  bignum_kmul_32_64_unchecked_spec_generated, bignum_ksqr_16_32_unchecked_spec_generated,
  bignum_ksqr_32_64_unchecked_spec_generated,
  sha256_block_data_order_avx2_generated, sha256_block_data_order_avx_spec_generated,
  sha256_block_data_order_nohw_spec_generated, sha256_block_data_order_ssse3_spec_generated,
  sha256_compress_blocks_shaext_generated, sha256_finish_shaext_generated]

/-- info: 'rind.x86_64.rsa_oaep_decrypt_spec' depends on axioms: [propext,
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
 bignum_optsub_unchecked_spec_generated,
 ct_compare_bytes_generated,
 ifma_crt_ffi,
 rsa_ifma_public_ffi,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms rsa_oaep_decrypt_spec

/-- info: rind.x86_64.witness.oaepDecryptValid witnesses rind.x86_64.rsa_oaep_decrypt_valid_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t,
   low.x86_64.cpu.HaveAvx512ForRsa.check =
     Aeneas.Std.Result.ok
       t]; additional axioms: [rind.x86_64.bignum_emontredc_8n_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_32_64_unchecked_spec_generated,
 rind.x86_64.sha256_block_data_order_avx2_generated,
 rind.x86_64.sha256_block_data_order_avx_spec_generated,
 rind.x86_64.sha256_block_data_order_nohw_spec_generated,
 rind.x86_64.sha256_block_data_order_ssse3_spec_generated,
 rind.x86_64.sha256_compress_blocks_shaext_generated,
 rind.x86_64.sha256_finish_shaext_generated] -/
#guard_msgs in
#check_witness rsa_oaep_decrypt_valid_spec using witness.oaepDecryptValid with [
  bignum_emontredc_8n_unchecked_spec_generated, bignum_kmul_16_32_unchecked_spec_generated,
  bignum_kmul_32_64_unchecked_spec_generated, bignum_ksqr_16_32_unchecked_spec_generated,
  bignum_ksqr_32_64_unchecked_spec_generated,
  sha256_block_data_order_avx2_generated, sha256_block_data_order_avx_spec_generated,
  sha256_block_data_order_nohw_spec_generated, sha256_block_data_order_ssse3_spec_generated,
  sha256_compress_blocks_shaext_generated, sha256_finish_shaext_generated]

/-- info: 'rind.x86_64.rsa_oaep_decrypt_valid_spec' depends on axioms: [propext,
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
 bignum_optsub_unchecked_spec_generated,
 ct_compare_bytes_generated,
 ifma_crt_ffi,
 rsa_ifma_public_ffi,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms rsa_oaep_decrypt_valid_spec

/-- info: rind.x86_64.witness.oaepDecrypt witnesses rind.x86_64.rsa_oaep_decrypt_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t,
   low.x86_64.cpu.HaveAvx512ForRsa.check =
     Aeneas.Std.Result.ok
       t]; additional axioms: [rind.x86_64.bignum_emontredc_8n_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_32_64_unchecked_spec_generated,
 rind.x86_64.sha256_block_data_order_avx2_generated,
 rind.x86_64.sha256_block_data_order_avx_spec_generated,
 rind.x86_64.sha256_block_data_order_nohw_spec_generated,
 rind.x86_64.sha256_block_data_order_ssse3_spec_generated,
 rind.x86_64.sha256_compress_blocks_shaext_generated,
 rind.x86_64.sha256_finish_shaext_generated] -/
#guard_msgs (whitespace := lax) in
#check_witness rsa_oaep_decrypt_panic_free using witness.oaepDecrypt with [
  bignum_emontredc_8n_unchecked_spec_generated, bignum_kmul_16_32_unchecked_spec_generated,
  bignum_kmul_32_64_unchecked_spec_generated, bignum_ksqr_16_32_unchecked_spec_generated,
  bignum_ksqr_32_64_unchecked_spec_generated,
  sha256_block_data_order_avx2_generated, sha256_block_data_order_avx_spec_generated,
  sha256_block_data_order_nohw_spec_generated, sha256_block_data_order_ssse3_spec_generated,
  sha256_compress_blocks_shaext_generated, sha256_finish_shaext_generated]

/-- info: 'rind.x86_64.rsa_oaep_decrypt_panic_free' depends on axioms: [propext,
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
 bignum_optsub_unchecked_spec_generated,
 ct_compare_bytes_generated,
 ifma_crt_ffi,
 rsa_ifma_public_ffi,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.copyrow] -/
#guard_msgs (whitespace := lax) in
#print axioms rsa_oaep_decrypt_panic_free

/-- info: rind.x86_64.witness.sign2048 witnesses rind.x86_64.rsa2048_pkcs1_sha256_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness rsa2048_pkcs1_sha256_sign_spec using witness.sign2048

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
 ifma_crt_ffi,
 rsa_ifma_public_ffi,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms rsa2048_pkcs1_sha256_sign_spec

/-- info: rind.x86_64.witness.signLong2048 witnesses rind.x86_64.rsa2048_pkcs1_sha384_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness rsa2048_pkcs1_sha384_sign_spec using witness.signLong2048

/-- info: 'rind.x86_64.rsa2048_pkcs1_sha384_sign_spec' depends on axioms: [propext,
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
 compress_avx_spec,
 ifma_crt_ffi,
 rsa_ifma_public_ffi,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms rsa2048_pkcs1_sha384_sign_spec

/-- info: rind.x86_64.witness.signLong2048 witnesses rind.x86_64.rsa2048_pkcs1_sha512_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness rsa2048_pkcs1_sha512_sign_spec using witness.signLong2048

/-- info: 'rind.x86_64.rsa2048_pkcs1_sha512_sign_spec' depends on axioms: [propext,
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
 compress_avx_spec,
 ifma_crt_ffi,
 rsa_ifma_public_ffi,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms rsa2048_pkcs1_sha512_sign_spec

/-- info: rind.x86_64.witness.signPss2048 witnesses rind.x86_64.rsa2048_pss_sha256_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness rsa2048_pss_sha256_sign_spec using witness.signPss2048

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
 ifma_crt_ffi,
 rsa_ifma_public_ffi,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms rsa2048_pss_sha256_sign_spec

/-- info: rind.x86_64.witness.signPss2048Sha384 witnesses rind.x86_64.rsa2048_pss_sha384_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 48#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness rsa2048_pss_sha384_sign_spec using witness.signPss2048Sha384

/-- info: 'rind.x86_64.rsa2048_pss_sha384_sign_spec' depends on axioms: [propext,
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
 compress_avx_spec,
 ifma_crt_ffi,
 rsa_ifma_public_ffi,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms rsa2048_pss_sha384_sign_spec

/-- info: rind.x86_64.witness.signPss2048Sha512 witnesses rind.x86_64.rsa2048_pss_sha512_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 64#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness rsa2048_pss_sha512_sign_spec using witness.signPss2048Sha512

/-- info: 'rind.x86_64.rsa2048_pss_sha512_sign_spec' depends on axioms: [propext,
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
 compress_avx_spec,
 ifma_crt_ffi,
 rsa_ifma_public_ffi,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms rsa2048_pss_sha512_sign_spec

/-- info: rind.x86_64.witness.rsaVerifyLong witnesses rind.x86_64.rsa_pkcs1_sha384_verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p,
       low.x86_64.sha512.path =
         Aeneas.Std.Result.ok
           p]; additional axioms: [rind.x86_64.bignum_emontredc_8n_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_optsub_unchecked_spec_generated] -/
#guard_msgs in
#check_witness rsa_pkcs1_sha384_verify_spec using witness.rsaVerifyLong with [
  bignum_emontredc_8n_unchecked_spec_generated, bignum_kmul_16_32_unchecked_spec_generated,
  bignum_kmul_32_64_unchecked_spec_generated, bignum_ksqr_16_32_unchecked_spec_generated,
  bignum_ksqr_32_64_unchecked_spec_generated, bignum_optsub_unchecked_spec_generated]

/-- info: 'rind.x86_64.rsa_pkcs1_sha384_verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 compress_avx_spec,
 rsa_ifma_public_ffi,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms rsa_pkcs1_sha384_verify_spec

/-- info: rind.x86_64.witness.rsaVerifyLong witnesses rind.x86_64.rsa_pkcs1_sha512_verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p,
       low.x86_64.sha512.path =
         Aeneas.Std.Result.ok
           p]; additional axioms: [rind.x86_64.bignum_emontredc_8n_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_optsub_unchecked_spec_generated] -/
#guard_msgs in
#check_witness rsa_pkcs1_sha512_verify_spec using witness.rsaVerifyLong with [
  bignum_emontredc_8n_unchecked_spec_generated, bignum_kmul_16_32_unchecked_spec_generated,
  bignum_kmul_32_64_unchecked_spec_generated, bignum_ksqr_16_32_unchecked_spec_generated,
  bignum_ksqr_32_64_unchecked_spec_generated, bignum_optsub_unchecked_spec_generated]

/-- info: 'rind.x86_64.rsa_pkcs1_sha512_verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 compress_avx_spec,
 rsa_ifma_public_ffi,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms rsa_pkcs1_sha512_verify_spec

/-- info: rind.x86_64.witness.rsaVerifyLong witnesses rind.x86_64.rsa_pss_sha384_verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p,
       low.x86_64.sha512.path =
         Aeneas.Std.Result.ok
           p]; additional axioms: [rind.x86_64.bignum_emontredc_8n_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_optsub_unchecked_spec_generated] -/
#guard_msgs in
#check_witness rsa_pss_sha384_verify_spec using witness.rsaVerifyLong with [
  bignum_emontredc_8n_unchecked_spec_generated, bignum_kmul_16_32_unchecked_spec_generated,
  bignum_kmul_32_64_unchecked_spec_generated, bignum_ksqr_16_32_unchecked_spec_generated,
  bignum_ksqr_32_64_unchecked_spec_generated, bignum_optsub_unchecked_spec_generated]

/-- info: 'rind.x86_64.rsa_pss_sha384_verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 compress_avx_spec,
 ct_compare_bytes_generated,
 rsa_ifma_public_ffi,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.compare] -/
#guard_msgs in
#print axioms rsa_pss_sha384_verify_spec

/-- info: rind.x86_64.witness.rsaVerifyLong witnesses rind.x86_64.rsa_pss_sha512_verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p,
       low.x86_64.sha512.path =
         Aeneas.Std.Result.ok
           p]; additional axioms: [rind.x86_64.bignum_emontredc_8n_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_optsub_unchecked_spec_generated] -/
#guard_msgs in
#check_witness rsa_pss_sha512_verify_spec using witness.rsaVerifyLong with [
  bignum_emontredc_8n_unchecked_spec_generated, bignum_kmul_16_32_unchecked_spec_generated,
  bignum_kmul_32_64_unchecked_spec_generated, bignum_ksqr_16_32_unchecked_spec_generated,
  bignum_ksqr_32_64_unchecked_spec_generated, bignum_optsub_unchecked_spec_generated]

/-- info: 'rind.x86_64.rsa_pss_sha512_verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 compress_avx_spec,
 ct_compare_bytes_generated,
 rsa_ifma_public_ffi,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.compare] -/
#guard_msgs in
#print axioms rsa_pss_sha512_verify_spec

/-- info: rind.x86_64.witness.rsa3072Private witnesses rind.x86_64.private_op_rsa3072_spec; outside facts: [∃ o,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok o,
 ∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t),
 build.isLinuxGnu = Aeneas.Std.Result.ok true,
 ∃ o, low.x86_64.cpu.HaveBmi1Bmi2Adx.check = Aeneas.Std.Result.ok o,
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness private_op_rsa3072_spec using witness.rsa3072Private

/-- info: 'rind.x86_64.private_op_rsa3072_spec' depends on axioms: [propext,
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
 ifma_crt_ffi,
 rsa_ifma_public_ffi,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.rsamont] -/
#guard_msgs in
#print axioms private_op_rsa3072_spec

/-- info: rind.x86_64.witness.rsaFallback witnesses rind.x86_64.private_op_fallback_spec; outside facts: [∃ o,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok o,
 low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok none,
 ∃ o, low.x86_64.cpu.HaveBmi1Bmi2Adx.check = Aeneas.Std.Result.ok o,
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness private_op_fallback_spec using witness.rsaFallback

/-- info: 'rind.x86_64.private_op_fallback_spec' depends on axioms: [propext,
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
 ifma_crt_ffi,
 rsa_ifma_public_ffi,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.rsamont] -/
#guard_msgs in
#print axioms private_op_fallback_spec

/-- info: rind.x86_64.witness.rsaPadded witnesses rind.x86_64.private_op_padded_spec; outside facts: [∃ o,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok o,
 low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok none,
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness private_op_padded_spec using witness.rsaPadded

/-- info: 'rind.x86_64.private_op_padded_spec' depends on axioms: [propext,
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
 ifma_crt_ffi,
 rsa_ifma_public_ffi,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.rsamont] -/
#guard_msgs in
#print axioms private_op_padded_spec

/-- info: rind.x86_64.witness.rsa4096Private witnesses rind.x86_64.private_op_rsa4096_spec; outside facts: [∃ o,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok o,
 ∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t),
 build.isLinuxGnu = Aeneas.Std.Result.ok true,
 low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness private_op_rsa4096_spec using witness.rsa4096Private

/-- info: 'rind.x86_64.private_op_rsa4096_spec' depends on axioms: [propext,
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
 ifma_crt_ffi,
 rsa_ifma_public_ffi,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.rsamont] -/
#guard_msgs in
#print axioms private_op_rsa4096_spec

/-- info: rind.x86_64.witness.sign4096 witnesses rind.x86_64.rsa4096_pkcs1_sha256_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 build.isLinuxGnu = Aeneas.Std.Result.ok true,
 low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness rsa4096_pkcs1_sha256_sign_spec using witness.sign4096

/-- info: 'rind.x86_64.rsa4096_pkcs1_sha256_sign_spec' depends on axioms: [propext,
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
 ifma_crt_ffi,
 rsa_ifma_public_ffi,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.rsamont] -/
#guard_msgs in
#print axioms rsa4096_pkcs1_sha256_sign_spec

/-- info: rind.x86_64.witness.signLong4096 witnesses rind.x86_64.rsa4096_pkcs1_sha384_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 build.isLinuxGnu = Aeneas.Std.Result.ok true,
 low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok none,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness rsa4096_pkcs1_sha384_sign_spec using witness.signLong4096

/-- info: 'rind.x86_64.rsa4096_pkcs1_sha384_sign_spec' depends on axioms: [propext,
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
 compress_avx_spec,
 ifma_crt_ffi,
 rsa_ifma_public_ffi,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.rsamont] -/
#guard_msgs in
#print axioms rsa4096_pkcs1_sha384_sign_spec

/-- info: rind.x86_64.witness.signLong4096 witnesses rind.x86_64.rsa4096_pkcs1_sha512_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 build.isLinuxGnu = Aeneas.Std.Result.ok true,
 low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok none,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness rsa4096_pkcs1_sha512_sign_spec using witness.signLong4096

/-- info: 'rind.x86_64.rsa4096_pkcs1_sha512_sign_spec' depends on axioms: [propext,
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
 compress_avx_spec,
 ifma_crt_ffi,
 rsa_ifma_public_ffi,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.rsamont] -/
#guard_msgs in
#print axioms rsa4096_pkcs1_sha512_sign_spec

/-- info: rind.x86_64.witness.signPss4096Sha256 witnesses rind.x86_64.rsa4096_pss_sha256_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 build.isLinuxGnu = Aeneas.Std.Result.ok true,
 low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok none,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness rsa4096_pss_sha256_sign_spec using witness.signPss4096Sha256

/-- info: 'rind.x86_64.rsa4096_pss_sha256_sign_spec' depends on axioms: [propext,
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
 ifma_crt_ffi,
 rsa_ifma_public_ffi,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.rsamont] -/
#guard_msgs in
#print axioms rsa4096_pss_sha256_sign_spec

/-- info: rind.x86_64.witness.signPss4096Sha384 witnesses rind.x86_64.rsa4096_pss_sha384_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 build.isLinuxGnu = Aeneas.Std.Result.ok true,
 low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok none,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 48#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness rsa4096_pss_sha384_sign_spec using witness.signPss4096Sha384

/-- info: 'rind.x86_64.rsa4096_pss_sha384_sign_spec' depends on axioms: [propext,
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
 compress_avx_spec,
 ifma_crt_ffi,
 rsa_ifma_public_ffi,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.rsamont] -/
#guard_msgs in
#print axioms rsa4096_pss_sha384_sign_spec

/-- info: rind.x86_64.witness.signPss4096Sha512 witnesses rind.x86_64.rsa4096_pss_sha512_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 build.isLinuxGnu = Aeneas.Std.Result.ok true,
 low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok none,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 64#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness rsa4096_pss_sha512_sign_spec using witness.signPss4096Sha512

/-- info: 'rind.x86_64.rsa4096_pss_sha512_sign_spec' depends on axioms: [propext,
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
 compress_avx_spec,
 ifma_crt_ffi,
 rsa_ifma_public_ffi,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.rsamont] -/
#guard_msgs in
#print axioms rsa4096_pss_sha512_sign_spec

/-- info: rind.x86_64.witness.oaepLoadPublic witnesses rind.x86_64.rsa_oaep_encrypting_from_pkcs1_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_oaep_encrypting_from_pkcs1_spec using witness.oaepLoadPublic

/-- info: 'rind.x86_64.rsa_oaep_encrypting_from_pkcs1_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_ffi] -/
#guard_msgs in
#print axioms rsa_oaep_encrypting_from_pkcs1_spec

/-- info: rind.x86_64.witness.oaepLoadPublic witnesses rind.x86_64.rsa_oaep_encrypting_from_pkcs1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness rsa_oaep_encrypting_from_pkcs1_panic_free using witness.oaepLoadPublic

/-- info: 'rind.x86_64.rsa_oaep_encrypting_from_pkcs1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_ffi] -/
#guard_msgs (whitespace := lax) in
#print axioms rsa_oaep_encrypting_from_pkcs1_panic_free

/-- info: rind.x86_64.witness.oaepLoadPublic witnesses rind.x86_64.rsa_oaep_encrypting_from_spki_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_oaep_encrypting_from_spki_spec using witness.oaepLoadPublic

/-- info: 'rind.x86_64.rsa_oaep_encrypting_from_spki_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_ffi] -/
#guard_msgs in
#print axioms rsa_oaep_encrypting_from_spki_spec

/-- info: rind.x86_64.witness.oaepLoadPublic witnesses rind.x86_64.rsa_oaep_encrypting_from_spki_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness rsa_oaep_encrypting_from_spki_panic_free using witness.oaepLoadPublic

/-- info: 'rind.x86_64.rsa_oaep_encrypting_from_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_ffi] -/
#guard_msgs (whitespace := lax) in
#print axioms rsa_oaep_encrypting_from_spki_panic_free

/-- info: rind.x86_64.witness.oaepLoadComponents witnesses rind.x86_64.rsa_oaep_encrypting_from_components_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_oaep_encrypting_from_components_spec using witness.oaepLoadComponents

/-- info: 'rind.x86_64.rsa_oaep_encrypting_from_components_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_ffi] -/
#guard_msgs in
#print axioms rsa_oaep_encrypting_from_components_spec

/-- info: rind.x86_64.witness.oaepLoadComponents witnesses rind.x86_64.rsa_oaep_encrypting_from_components_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness rsa_oaep_encrypting_from_components_panic_free using witness.oaepLoadComponents

/-- info: 'rind.x86_64.rsa_oaep_encrypting_from_components_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_ffi] -/
#guard_msgs (whitespace := lax) in
#print axioms rsa_oaep_encrypting_from_components_panic_free

/-- info: rind.x86_64.witness.oaepLoadPrivate witnesses rind.x86_64.rsa_oaep_decrypting_from_pkcs1_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 build.isLinuxGnu = Aeneas.Std.Result.ok true] -/
#guard_msgs in
#check_witness rsa_oaep_decrypting_from_pkcs1_spec using witness.oaepLoadPrivate

/-- info: 'rind.x86_64.rsa_oaep_decrypting_from_pkcs1_spec' depends on axioms: [propext,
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
 rsa_vg_precompute_ffi,
 word_recip_spec_generated,
 sysv_x86_64_call.rsamont] -/
#guard_msgs in
#print axioms rsa_oaep_decrypting_from_pkcs1_spec

/-- info: rind.x86_64.witness.oaepLoadPrivate witnesses rind.x86_64.rsa_oaep_decrypting_from_pkcs1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 build.isLinuxGnu = Aeneas.Std.Result.ok true] -/
#guard_msgs (whitespace := lax) in
#check_witness rsa_oaep_decrypting_from_pkcs1_panic_free using witness.oaepLoadPrivate

/-- info: 'rind.x86_64.rsa_oaep_decrypting_from_pkcs1_panic_free' depends on axioms: [propext,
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
 rsa_vg_precompute_ffi,
 word_recip_spec_generated,
 sysv_x86_64_call.rsamont] -/
#guard_msgs (whitespace := lax) in
#print axioms rsa_oaep_decrypting_from_pkcs1_panic_free

/-- info: rind.x86_64.witness.oaepLoadPrivate witnesses rind.x86_64.rsa_oaep_decrypting_from_pkcs8_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 build.isLinuxGnu = Aeneas.Std.Result.ok true] -/
#guard_msgs in
#check_witness rsa_oaep_decrypting_from_pkcs8_spec using witness.oaepLoadPrivate

/-- info: 'rind.x86_64.rsa_oaep_decrypting_from_pkcs8_spec' depends on axioms: [propext,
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
 rsa_vg_precompute_ffi,
 word_recip_spec_generated,
 sysv_x86_64_call.rsamont] -/
#guard_msgs in
#print axioms rsa_oaep_decrypting_from_pkcs8_spec

/-- info: rind.x86_64.witness.oaepLoadPrivate witnesses rind.x86_64.rsa_oaep_decrypting_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 build.isLinuxGnu = Aeneas.Std.Result.ok true] -/
#guard_msgs (whitespace := lax) in
#check_witness rsa_oaep_decrypting_from_pkcs8_panic_free using witness.oaepLoadPrivate

/-- info: 'rind.x86_64.rsa_oaep_decrypting_from_pkcs8_panic_free' depends on axioms: [propext,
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
 rsa_vg_precompute_ffi,
 word_recip_spec_generated,
 sysv_x86_64_call.rsamont] -/
#guard_msgs (whitespace := lax) in
#print axioms rsa_oaep_decrypting_from_pkcs8_panic_free

/-- info: rind.x86_64.witness.rsaGenerate witnesses rind.x86_64.rsa_generate_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 build.isLinuxGnu = Aeneas.Std.Result.ok true] -/
#guard_msgs in
#check_witness rsa_generate_spec using witness.rsaGenerate

/-- info: 'rind.x86_64.rsa_generate_spec' depends on axioms: [propext,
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
 bignum_mux_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 rsa_vg_precompute_ffi,
 word_recip_spec_generated,
 sysv_x86_64_call.rsamont] -/
#guard_msgs in
#print axioms rsa_generate_spec

/-- info: rind.x86_64.witness.rsaGenerate witnesses rind.x86_64.rsa_key_pair_generate_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 build.isLinuxGnu = Aeneas.Std.Result.ok true] -/
#guard_msgs in
#check_witness rsa_key_pair_generate_spec using witness.rsaGenerate

/-- info: 'rind.x86_64.rsa_key_pair_generate_spec' depends on axioms: [propext,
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
 bignum_mux_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 rsa_vg_precompute_ffi,
 word_recip_spec_generated,
 sysv_x86_64_call.rsamont] -/
#guard_msgs in
#print axioms rsa_key_pair_generate_spec

/-- info: rind.x86_64.witness.oaepGenerate witnesses rind.x86_64.rsa_oaep_generate_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 build.isLinuxGnu = Aeneas.Std.Result.ok true] -/
#guard_msgs in
#check_witness rsa_oaep_generate_spec using witness.oaepGenerate

/-- info: 'rind.x86_64.rsa_oaep_generate_spec' depends on axioms: [propext,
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
 bignum_mux_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 rsa_vg_precompute_ffi,
 word_recip_spec_generated,
 sysv_x86_64_call.rsamont] -/
#guard_msgs in
#print axioms rsa_oaep_generate_spec

/-- info: rind.x86_64.witness.rsaLoadComponents witnesses rind.x86_64.rsa_key_pair_from_components_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 ∃ t,
   low.x86_64.cpu.HaveBmi2Adx.check =
     Aeneas.Std.Result.ok
       (some
         t)]; additional axioms: [rind.x86_64.bignum_emontredc_8n_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_32_64_unchecked_spec_generated] -/
#guard_msgs in
#check_witness rsa_key_pair_from_components_spec using witness.rsaLoadComponents with [
  rind.x86_64.bignum_emontredc_8n_unchecked_spec_generated, rind.x86_64.bignum_kmul_16_32_unchecked_spec_generated,
  rind.x86_64.bignum_kmul_32_64_unchecked_spec_generated, rind.x86_64.bignum_ksqr_16_32_unchecked_spec_generated,
  rind.x86_64.bignum_ksqr_32_64_unchecked_spec_generated]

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
 rsa_vg_precompute_ffi,
 word_recip_spec_generated] -/
#guard_msgs in
#print axioms rsa_key_pair_from_components_spec

/-- info: rind.x86_64.witness.rsaLoadPrivate witnesses rind.x86_64.rsa_key_pair_from_pkcs1_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 build.isLinuxGnu = Aeneas.Std.Result.ok true] -/
#guard_msgs in
#check_witness rsa_key_pair_from_pkcs1_spec using witness.rsaLoadPrivate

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
 rsa_vg_precompute_ffi,
 word_recip_spec_generated,
 sysv_x86_64_call.rsamont] -/
#guard_msgs in
#print axioms rsa_key_pair_from_pkcs1_spec

/-- info: rind.x86_64.witness.rsaLoadPrivate witnesses rind.x86_64.rsa_key_pair_from_pkcs8_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 build.isLinuxGnu = Aeneas.Std.Result.ok true] -/
#guard_msgs in
#check_witness rsa_key_pair_from_pkcs8_spec using witness.rsaLoadPrivate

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
 rsa_vg_precompute_ffi,
 word_recip_spec_generated,
 sysv_x86_64_call.rsamont] -/
#guard_msgs in
#print axioms rsa_key_pair_from_pkcs8_spec

/-- info: rind.x86_64.witness.rsaLoad2048 witnesses rind.x86_64.rsa2048_key_pair_from_pkcs1_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 ∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness rsa2048_key_pair_from_pkcs1_spec using witness.rsaLoad2048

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
 rsa_vg_precompute_ffi,
 word_recip_spec_generated] -/
#guard_msgs in
#print axioms rsa2048_key_pair_from_pkcs1_spec

/-- info: rind.x86_64.witness.rsaLoad2048Pkcs8 witnesses rind.x86_64.rsa2048_key_pair_from_pkcs8_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 ∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness rsa2048_key_pair_from_pkcs8_spec using witness.rsaLoad2048Pkcs8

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
 rsa_vg_precompute_ffi,
 word_recip_spec_generated] -/
#guard_msgs in
#print axioms rsa2048_key_pair_from_pkcs8_spec

/-- info: rind.x86_64.witness.sha3Digest witnesses rind.x86_64.sha3_family_digest; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness sha3_family_digest using witness.sha3Digest

/-- info: 'rind.x86_64.sha3_family_digest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms sha3_family_digest

/-- info: rind.x86_64.witness.sha3Context witnesses rind.x86_64.sha3_family_context; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness sha3_family_context using witness.sha3Context

/-- info: 'rind.x86_64.sha3_family_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms sha3_family_context

/-- info: rind.x86_64.witness.sha3FinishReset witnesses rind.x86_64.sha3_family_finish_reset; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness sha3_family_finish_reset using witness.sha3FinishReset

/-- info: 'rind.x86_64.sha3_family_finish_reset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms sha3_family_finish_reset

/-- info: rind.witness.noArguments witnesses rind.x86_64.sha3Family_fips202; outside facts: [] -/
#guard_msgs in
#check_witness sha3Family_fips202 using rind.witness.noArguments

/-- info: 'rind.x86_64.sha3Family_fips202' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha3Family_fips202

/-- info: rind.x86_64.witness.spongeNew witnesses rind.x86_64.sponge_new_spec; outside facts: [] -/
#guard_msgs in
#check_witness sponge_new_spec using witness.spongeNew

/-- info: 'rind.x86_64.sponge_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sponge_new_spec

/-- info: rind.x86_64.witness.absorb witnesses rind.x86_64.sponge_absorb_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness sponge_absorb_spec using witness.absorb

/-- info: 'rind.x86_64.sponge_absorb_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms sponge_absorb_spec

/-- info: rind.x86_64.witness.spongeFinish witnesses rind.x86_64.sponge_finish_spec; outside facts: [] -/
#guard_msgs in
#check_witness sponge_finish_spec using witness.spongeFinish

/-- info: 'rind.x86_64.sponge_finish_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sponge_finish_spec

/-- info: rind.x86_64.witness.squeeze witnesses rind.x86_64.squeezing_squeeze_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness squeezing_squeeze_spec using witness.squeeze

/-- info: 'rind.x86_64.squeezing_squeeze_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms squeezing_squeeze_spec

/-- info: rind.x86_64.witness.shake128New witnesses rind.x86_64.shake128x4_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness shake128x4_new_spec using witness.shake128New

/-- info: 'rind.x86_64.shake128x4_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms shake128x4_new_spec

/-- info: rind.x86_64.witness.shake128Squeeze witnesses rind.x86_64.shake128x4_squeeze_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness shake128x4_squeeze_spec using witness.shake128Squeeze

/-- info: 'rind.x86_64.shake128x4_squeeze_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms shake128x4_squeeze_spec

/-- info: rind.x86_64.witness.shake256Batch witnesses rind.x86_64.shake256_batch_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness shake256_batch_spec using witness.shake256Batch

/-- info: 'rind.x86_64.shake256_batch_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms shake256_batch_spec

/-- info: rind.x86_64.witness.shake256x4 witnesses rind.x86_64.keccak4x.shake256_spec; outside facts: [] -/
#guard_msgs in
#check_witness keccak4x.shake256_spec using witness.shake256x4

/-- info: 'rind.x86_64.keccak4x.shake256_spec' depends on axioms: [propext, Classical.choice, Quot.sound, sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms keccak4x.shake256_spec

/-- info: rind.x86_64.witness.shake256x4Vl witnesses rind.x86_64.keccak4x.shake256_vl_spec; outside facts: [] -/
#guard_msgs in
#check_witness keccak4x.shake256_vl_spec using witness.shake256x4Vl

/-- info: 'rind.x86_64.keccak4x.shake256_vl_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms keccak4x.shake256_vl_spec

/-- info: rind.x86_64.witness.shake256x8 witnesses rind.x86_64.keccak8.shake256_spec; outside facts: [] -/
#guard_msgs in
#check_witness keccak8.shake256_spec using witness.shake256x8

/-- info: 'rind.x86_64.keccak8.shake256_spec' depends on axioms: [propext, Classical.choice, Quot.sound, sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms keccak8.shake256_spec

/-- info: rind.x86_64.witness.kekNew witnesses rind.x86_64.kek_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none ∨
       aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         ∃ ss, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok (some ss))] -/
#guard_msgs in
#check_witness kek_new_spec using witness.kekNew

/-- info: 'rind.x86_64.kek_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kek_new_spec

/-- info: rind.x86_64.witness.kekWrap witnesses rind.x86_64.kek_wrap_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none ∨
       aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         ∃ ss, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok (some ss))] -/
#guard_msgs in
#check_witness kek_wrap_spec using witness.kekWrap
#bv_axioms kek_wrap_spec sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.kekUnwrap witnesses rind.x86_64.kek_unwrap_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none ∨
       aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         ∃ ss, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok (some ss)),
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness kek_unwrap_spec using witness.kekUnwrap
#bv_axioms kek_unwrap_spec sysv_x86_64_call.compare sysv_x86_64_call.vpaes ct_compare_bytes_generated

/-- info: rind.x86_64.witness.kekWrapPadded witnesses rind.x86_64.kek_wrap_padded_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none ∨
       aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         ∃ ss, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok (some ss))] -/
#guard_msgs in
#check_witness kek_wrap_padded_spec using witness.kekWrapPadded
#bv_axioms kek_wrap_padded_spec sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.kekUnwrapPadded witnesses rind.x86_64.kek_unwrap_padded_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none ∨
       aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         ∃ ss, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok (some ss)),
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness kek_unwrap_padded_spec using witness.kekUnwrapPadded
#bv_axioms kek_unwrap_padded_spec sysv_x86_64_call.compare sysv_x86_64_call.vpaes ct_compare_bytes_generated

/-- info: rind.x86_64.witness.kekWrapKey witnesses rind.x86_64.kek_wrap_key_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none ∨
       aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         ∃ ss, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok (some ss))] -/
#guard_msgs in
#check_witness kek_wrap_key_spec using witness.kekWrapKey
#bv_axioms kek_wrap_key_spec sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.kekUnwrapKey witnesses rind.x86_64.kek_unwrap_key_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none ∨
       aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         ∃ ss, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok (some ss)),
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness kek_unwrap_key_spec using witness.kekUnwrapKey
#bv_axioms kek_unwrap_key_spec sysv_x86_64_call.compare sysv_x86_64_call.vpaes ct_compare_bytes_generated

/-- info: rind.x86_64.witness.aesModeNew witnesses rind.x86_64.expand_key_mode_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none ∨
       aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         ∃ ss, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok (some ss))] -/
#guard_msgs in
#check_witness expand_key_mode_spec using witness.aesModeNew
#bv_axioms expand_key_mode_spec sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.aesModeDecNew witnesses rind.x86_64.dec_key_new_mode_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none ∨
       aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         ∃ ss, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok (some ss))] -/
#guard_msgs in
#check_witness dec_key_new_mode_spec using witness.aesModeDecNew
#bv_axioms dec_key_new_mode_spec sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.aesCtr witnesses rind.x86_64.aes_ctr_apply_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes_ctr_apply_spec using witness.aesCtr
#bv_axioms aes_ctr_apply_spec aes_hw_ctr32_encrypt_blocks_generated vg_aes_ctr_vaes_ffi sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.aesCbcEncrypt witnesses rind.x86_64.aes_cbc_encrypt_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes_cbc_encrypt_spec using witness.aesCbcEncrypt
#bv_axioms aes_cbc_encrypt_spec hw_encrypt_generated sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.aesCbcDecrypt witnesses rind.x86_64.aes_cbc_decrypt_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes_cbc_decrypt_spec using witness.aesCbcDecrypt
#bv_axioms aes_cbc_decrypt_spec hw_decrypt_generated sysv_x86_64_call.vaescbc sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.aesCtrNew witnesses rind.x86_64.aes_ctr_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none ∨
       aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         ∃ ss, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok (some ss))] -/
#guard_msgs in
#check_witness aes_ctr_new_spec using witness.aesCtrNew
#bv_axioms aes_ctr_new_spec sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.aesCtrApi witnesses rind.x86_64.aes_ctr_apply_keystream_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none ∨
       aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         ∃ ss, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok (some ss))] -/
#guard_msgs in
#check_witness aes_ctr_apply_keystream_spec using witness.aesCtrApi
#bv_axioms aes_ctr_apply_keystream_spec aes_hw_ctr32_encrypt_blocks_generated vg_aes_ctr_vaes_ffi
  sysv_x86_64_call.vpaes

/-- info: rind.x86_64.vg_aes_ctr_vaes_ct.witness witnesses rind.x86_64.vg_aes_ctr_vaes_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_aes_ctr_vaes_ct using vg_aes_ctr_vaes_ct.witness
/-- info: 'rind.x86_64.vg_aes_ctr_vaes_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_aes_ctr_vaes_ct

/-- info: rind.x86_64.witness.aesCbcNew witnesses rind.x86_64.aes_cbc_encrypting_key_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none ∨
       aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         ∃ ss, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok (some ss))] -/
#guard_msgs in
#check_witness aes_cbc_encrypting_key_new_spec using witness.aesCbcNew
#bv_axioms aes_cbc_encrypting_key_new_spec sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.aesCbcDecNew witnesses rind.x86_64.aes_cbc_decrypting_key_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none ∨
       aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         ∃ ss, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok (some ss))] -/
#guard_msgs in
#check_witness aes_cbc_decrypting_key_new_spec using witness.aesCbcDecNew
#bv_axioms aes_cbc_decrypting_key_new_spec sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.aesCbcEncryptBlocks witnesses rind.x86_64.aes_cbc_encrypt_blocks_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none ∨
       aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         ∃ ss, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok (some ss))] -/
#guard_msgs in
#check_witness aes_cbc_encrypt_blocks_spec using witness.aesCbcEncryptBlocks
#bv_axioms aes_cbc_encrypt_blocks_spec hw_encrypt_generated sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.aesCbcDecryptBlocks witnesses rind.x86_64.aes_cbc_decrypt_blocks_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none ∨
       aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         ∃ ss, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok (some ss))] -/
#guard_msgs in
#check_witness aes_cbc_decrypt_blocks_spec using witness.aesCbcDecryptBlocks
#bv_axioms aes_cbc_decrypt_blocks_spec hw_decrypt_generated sysv_x86_64_call.vaescbc sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.aesCbcEncryptVec witnesses rind.x86_64.aes_cbc_encrypt_vec_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none ∨
       aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         ∃ ss, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok (some ss))] -/
#guard_msgs in
#check_witness aes_cbc_encrypt_vec_spec using witness.aesCbcEncryptVec
#bv_axioms aes_cbc_encrypt_vec_spec hw_encrypt_generated sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.aesCbcDecryptApi witnesses rind.x86_64.aes_cbc_decrypting_key_decrypt_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none ∨
       aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         ∃ ss, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok (some ss))] -/
#guard_msgs in
#check_witness aes_cbc_decrypting_key_decrypt_spec using witness.aesCbcDecryptApi
#bv_axioms aes_cbc_decrypting_key_decrypt_spec hw_decrypt_generated sysv_x86_64_call.vaescbc sysv_x86_64_call.vpaes

/-- info: rind.x86_64.witness.rowCopy witnesses Rind.X86_64.CopyRow.correct; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.CopyRow.correct using witness.rowCopy

/-- info: 'Rind.X86_64.CopyRow.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.X86_64.CopyRow.correct

/-- info: rind.x86_64.witness.rowCopyCt witnesses Rind.X86_64.CopyRow.constantTime; outside facts: [] -/
#guard_msgs in
#check_witness Rind.X86_64.CopyRow.constantTime using witness.rowCopyCt

/-- info: 'Rind.X86_64.CopyRow.constantTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.X86_64.CopyRow.constantTime

/-- info: rind.x86_64.witness.p256Select witnesses rind.x86_64.bignum_aff_point_select_p256_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness bignum_aff_point_select_p256_spec using witness.p256Select

/-- info: 'rind.x86_64.bignum_aff_point_select_p256_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_copy_row_from_table_unchecked_spec_generated,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms bignum_aff_point_select_p256_spec

/-- info: rind.x86_64.witness.p384Select witnesses rind.x86_64.bignum_aff_point_select_p384_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness bignum_aff_point_select_p384_spec using witness.p384Select

/-- info: 'rind.x86_64.bignum_aff_point_select_p384_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_copy_row_from_table_unchecked_spec_generated,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms bignum_aff_point_select_p384_spec

/-- info: rind.x86_64.witness.p521Select witnesses rind.x86_64.bignum_aff_point_select_p521_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness bignum_aff_point_select_p521_spec using witness.p521Select

/-- info: 'rind.x86_64.bignum_aff_point_select_p521_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_copy_row_from_table_unchecked_spec_generated,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms bignum_aff_point_select_p521_spec

/-- info: rind.x86_64.witness.p384Select16 witnesses rind.x86_64.bignum_aff_point_select_p384_rows16; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness bignum_aff_point_select_p384_rows16 using witness.p384Select16

/-- info: 'rind.x86_64.bignum_aff_point_select_p384_rows16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_copy_row_from_table_unchecked_spec_generated,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms bignum_aff_point_select_p384_rows16

/-- info: rind.x86_64.witness.assembly.tabulated witnesses rind.x86_64.P256Base.tabulated; outside facts: [] -/
#guard_msgs in
#check_witness P256Base.tabulated using witness.assembly.tabulated

/-- info: 'rind.x86_64.P256Base.tabulated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms P256Base.tabulated

/-- info: rind.x86_64.witness.p256FirstRow witnesses rind.x86_64.P256Base.first_row; outside facts: [] -/
#guard_msgs in
#check_witness P256Base.first_row using witness.p256FirstRow

/-- info: 'rind.x86_64.P256Base.first_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms P256Base.first_row

/-- info: rind.x86_64.witness.p256JacBase witnesses rind.x86_64.P256Base.jac_base_multiply_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness P256Base.jac_base_multiply_spec using witness.p256JacBase

/-- info: 'rind.x86_64.P256Base.jac_base_multiply_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_copy_row_from_table_unchecked_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 sysv_x86_64_call.affine,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms P256Base.jac_base_multiply_spec

/-- info: rind.x86_64.witness.p256Base witnesses rind.x86_64.P256Base.base_multiply_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness P256Base.base_multiply_spec using witness.p256Base

/-- info: 'rind.x86_64.P256Base.base_multiply_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 sysv_x86_64_call.affine,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms P256Base.base_multiply_spec

/-- info: rind.x86_64.vg_ecdh_p256_ifma_ct.witness witnesses rind.x86_64.vg_ecdh_p256_ifma_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_ecdh_p256_ifma_ct using vg_ecdh_p256_ifma_ct.witness
/-- info: 'rind.x86_64.vg_ecdh_p256_ifma_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_ecdh_p256_ifma_ct

/-- info: rind.x86_64.witness.ssse3.ghash_ct witnesses rind.x86_64.ssse3.ghash_ct; outside facts: [] -/
#guard_msgs in
#check_witness ssse3.ghash_ct using witness.ssse3.ghash_ct

/-- info: 'rind.x86_64.ssse3.ghash_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ssse3.ghash_ct

/-- info: rind.x86_64.witness.ssse3.preheat_ct witnesses rind.x86_64.ssse3.preheat_ct; outside facts: [] -/
#guard_msgs in
#check_witness ssse3.preheat_ct using witness.ssse3.preheat_ct

/-- info: 'rind.x86_64.ssse3.preheat_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ssse3.preheat_ct

/-- info: rind.x86_64.witness.ssse3.transform_ct witnesses rind.x86_64.ssse3.transform_ct; outside facts: [] -/
#guard_msgs in
#check_witness ssse3.transform_ct using witness.ssse3.transform_ct

/-- info: 'rind.x86_64.ssse3.transform_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ssse3.transform_ct

/-- info: rind.x86_64.witness.ssse3.smear_ct witnesses rind.x86_64.ssse3.smear_ct; outside facts: [] -/
#guard_msgs in
#check_witness ssse3.smear_ct using witness.ssse3.smear_ct

/-- info: 'rind.x86_64.ssse3.smear_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ssse3.smear_ct

/-- info: rind.x86_64.witness.ssse3.low_round_ct witnesses rind.x86_64.ssse3.low_round_ct; outside facts: [] -/
#guard_msgs in
#check_witness ssse3.low_round_ct using witness.ssse3.low_round_ct

/-- info: 'rind.x86_64.ssse3.low_round_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ssse3.low_round_ct

/-- info: rind.x86_64.witness.ssse3.round_ct witnesses rind.x86_64.ssse3.round_ct; outside facts: [] -/
#guard_msgs in
#check_witness ssse3.round_ct using witness.ssse3.round_ct

/-- info: 'rind.x86_64.ssse3.round_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ssse3.round_ct

/-- info: rind.x86_64.witness.ssse3.mangle_ct witnesses rind.x86_64.ssse3.mangle_ct; outside facts: [] -/
#guard_msgs in
#check_witness ssse3.mangle_ct using witness.ssse3.mangle_ct

/-- info: 'rind.x86_64.ssse3.mangle_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ssse3.mangle_ct

/-- info: rind.x86_64.witness.ssse3.schedule_ct witnesses rind.x86_64.ssse3.schedule_ct; outside facts: [] -/
#guard_msgs in
#check_witness ssse3.schedule_ct using witness.ssse3.schedule_ct

/-- info: 'rind.x86_64.ssse3.schedule_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ssse3.schedule_ct

/-- info: rind.x86_64.witness.ssse3.set_encrypt_key_ct witnesses rind.x86_64.ssse3.set_encrypt_key_ct; outside facts: [] -/
#guard_msgs in
#check_witness ssse3.set_encrypt_key_ct using witness.ssse3.set_encrypt_key_ct

/-- info: 'rind.x86_64.ssse3.set_encrypt_key_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ssse3.set_encrypt_key_ct

/-- info: rind.x86_64.witness.ssse3.set_decrypt_key_ct witnesses rind.x86_64.ssse3.set_decrypt_key_ct; outside facts: [] -/
#guard_msgs in
#check_witness ssse3.set_decrypt_key_ct using witness.ssse3.set_decrypt_key_ct

/-- info: 'rind.x86_64.ssse3.set_decrypt_key_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ssse3.set_decrypt_key_ct

/-- info: rind.x86_64.witness.ssse3.encrypt_core_ct witnesses rind.x86_64.ssse3.encrypt_core_ct; outside facts: [] -/
#guard_msgs in
#check_witness ssse3.encrypt_core_ct using witness.ssse3.encrypt_core_ct

/-- info: 'rind.x86_64.ssse3.encrypt_core_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ssse3.encrypt_core_ct

/-- info: rind.x86_64.witness.ssse3.encrypt_core_2x_ct witnesses rind.x86_64.ssse3.encrypt_core_2x_ct; outside facts: [] -/
#guard_msgs in
#check_witness ssse3.encrypt_core_2x_ct using witness.ssse3.encrypt_core_2x_ct

/-- info: 'rind.x86_64.ssse3.encrypt_core_2x_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ssse3.encrypt_core_2x_ct

/-- info: rind.x86_64.witness.ssse3.decrypt_core_ct witnesses rind.x86_64.ssse3.decrypt_core_ct; outside facts: [] -/
#guard_msgs in
#check_witness ssse3.decrypt_core_ct using witness.ssse3.decrypt_core_ct

/-- info: 'rind.x86_64.ssse3.decrypt_core_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ssse3.decrypt_core_ct

/-- info: rind.x86_64.witness.ssse3.encrypt_ct witnesses rind.x86_64.ssse3.encrypt_ct; outside facts: [] -/
#guard_msgs in
#check_witness ssse3.encrypt_ct using witness.ssse3.encrypt_ct

/-- info: 'rind.x86_64.ssse3.encrypt_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ssse3.encrypt_ct

/-- info: rind.x86_64.witness.ssse3.decrypt_ct witnesses rind.x86_64.ssse3.decrypt_ct; outside facts: [] -/
#guard_msgs in
#check_witness ssse3.decrypt_ct using witness.ssse3.decrypt_ct

/-- info: 'rind.x86_64.ssse3.decrypt_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ssse3.decrypt_ct

/-- info: rind.x86_64.witness.ssse3.ctr_ct witnesses rind.x86_64.ssse3.ctr_ct; outside facts: [] -/
#guard_msgs in
#check_witness ssse3.ctr_ct using witness.ssse3.ctr_ct

/-- info: 'rind.x86_64.ssse3.ctr_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ssse3.ctr_ct

/-- info: rind.x86_64.witness.ssse3.cbc_ct witnesses rind.x86_64.ssse3.cbc_ct; outside facts: [] -/
#guard_msgs in
#check_witness ssse3.cbc_ct using witness.ssse3.cbc_ct

/-- info: 'rind.x86_64.ssse3.cbc_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ssse3.cbc_ct

/-- info: rind.x86_64.witness.assembly.d4_constant_time witnesses rind.x86_64.MlKemCompress.d4_constant_time; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCompress.d4_constant_time using witness.assembly.d4_constant_time

/-- info: 'rind.x86_64.MlKemCompress.d4_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCompress.d4_constant_time

/-- info: rind.x86_64.witness.assembly.d5_constant_time witnesses rind.x86_64.MlKemCompress.d5_constant_time; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCompress.d5_constant_time using witness.assembly.d5_constant_time

/-- info: 'rind.x86_64.MlKemCompress.d5_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCompress.d5_constant_time

/-- info: rind.x86_64.witness.assembly.d10_constant_time witnesses rind.x86_64.MlKemCompress.d10_constant_time; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCompress.d10_constant_time using witness.assembly.d10_constant_time

/-- info: 'rind.x86_64.MlKemCompress.d10_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCompress.d10_constant_time

/-- info: rind.x86_64.witness.assembly.d11_constant_time witnesses rind.x86_64.MlKemCompress.d11_constant_time; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCompress.d11_constant_time using witness.assembly.d11_constant_time

/-- info: 'rind.x86_64.MlKemCompress.d11_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCompress.d11_constant_time

/-- info: rind.x86_64.witness.mlkemDecompress witnesses rind.x86_64.MlKemCoding.decompress_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCoding.decompress_spec using witness.mlkemDecompress

/-- info: 'rind.x86_64.MlKemCoding.decompress_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCoding.decompress_spec

/-- info: rind.x86_64.witness.bytes32 witnesses rind.x86_64.MlKemCoding.from_message_bits_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCoding.from_message_bits_spec using witness.bytes32

/-- info: 'rind.x86_64.MlKemCoding.from_message_bits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCoding.from_message_bits_spec

/-- info: rind.x86_64.witness.mlkemToMessage witnesses rind.x86_64.MlKemCoding.to_message_bits_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCoding.to_message_bits_spec using witness.mlkemToMessage

/-- info: 'rind.x86_64.MlKemCoding.to_message_bits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCoding.to_message_bits_spec

/-- info: rind.x86_64.witness.mlkemCbd2 witnesses rind.x86_64.MlKemCoding.sample_cbd2_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCoding.sample_cbd2_spec using witness.mlkemCbd2

/-- info: 'rind.x86_64.MlKemCoding.sample_cbd2_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCoding.sample_cbd2_spec

/-- info: rind.x86_64.witness.mlkemCbd3 witnesses rind.x86_64.MlKemCoding.sample_cbd3_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCoding.sample_cbd3_spec using witness.mlkemCbd3

/-- info: 'rind.x86_64.MlKemCoding.sample_cbd3_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCoding.sample_cbd3_spec

/-- info: rind.x86_64.witness.mlkemCompress witnesses rind.x86_64.MlKemGeneric.compress_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemGeneric.compress_spec using witness.mlkemCompress

/-- info: 'rind.x86_64.MlKemGeneric.compress_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemGeneric.compress_spec

/-- info: rind.x86_64.witness.mlkemCompress4 witnesses rind.x86_64.MlKemGeneric.mlkem_compress_d4_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemGeneric.mlkem_compress_d4_spec using witness.mlkemCompress4

/-- info: 'rind.x86_64.MlKemGeneric.mlkem_compress_d4_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemGeneric.mlkem_compress_d4_spec

/-- info: rind.x86_64.witness.mlkemCompress5 witnesses rind.x86_64.MlKemGeneric.mlkem_compress_d5_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemGeneric.mlkem_compress_d5_spec using witness.mlkemCompress5

/-- info: 'rind.x86_64.MlKemGeneric.mlkem_compress_d5_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemGeneric.mlkem_compress_d5_spec

/-- info: rind.x86_64.witness.mlkemCompress10 witnesses rind.x86_64.MlKemGeneric.mlkem_compress_d10_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemGeneric.mlkem_compress_d10_spec using witness.mlkemCompress10

/-- info: 'rind.x86_64.MlKemGeneric.mlkem_compress_d10_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemGeneric.mlkem_compress_d10_spec

/-- info: rind.x86_64.witness.mlkemCompress11 witnesses rind.x86_64.MlKemGeneric.mlkem_compress_d11_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemGeneric.mlkem_compress_d11_spec using witness.mlkemCompress11

/-- info: 'rind.x86_64.MlKemGeneric.mlkem_compress_d11_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemGeneric.mlkem_compress_d11_spec

/-- info: rind.x86_64.witness.mlKemAvx2.reduceFallback witnesses rind.x86_64.MlKemPortable.mlkem_reduce_fallback_spec; outside facts: [low.x86_64.cpu.HaveAvx2.check =
   Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness MlKemPortable.mlkem_reduce_fallback_spec using witness.mlKemAvx2.reduceFallback

/-- info: 'rind.x86_64.MlKemPortable.mlkem_reduce_fallback_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemPortable.mlkem_reduce_fallback_spec

/-- info: rind.x86_64.witness.mlKemAvx2.tomontFallback witnesses rind.x86_64.MlKemPortable.mlkem_tomont_fallback_spec; outside facts: [low.x86_64.cpu.HaveAvx2.check =
   Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness MlKemPortable.mlkem_tomont_fallback_spec using witness.mlKemAvx2.tomontFallback

/-- info: 'rind.x86_64.MlKemPortable.mlkem_tomont_fallback_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemPortable.mlkem_tomont_fallback_spec

/-- info: rind.x86_64.witness.mlKemAvx2.portableNtt witnesses rind.x86_64.MlKemPortable.mlkem_ntt_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemPortable.mlkem_ntt_spec using witness.mlKemAvx2.portableNtt

/-- info: 'rind.x86_64.MlKemPortable.mlkem_ntt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemPortable.mlkem_ntt_spec

/-- info: rind.x86_64.witness.mlKemAvx2.portableIntt witnesses rind.x86_64.MlKemPortable.mlkem_intt_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemPortable.mlkem_intt_spec using witness.mlKemAvx2.portableIntt

/-- info: 'rind.x86_64.MlKemPortable.mlkem_intt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemPortable.mlkem_intt_spec

/-- info: rind.x86_64.witness.mlKemAvx2.portableCache witnesses rind.x86_64.MlKemPortable.mlkem_mulcache_compute_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemPortable.mlkem_mulcache_compute_spec using witness.mlKemAvx2.portableCache

/-- info: 'rind.x86_64.MlKemPortable.mlkem_mulcache_compute_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemPortable.mlkem_mulcache_compute_spec

/-- info: rind.x86_64.witness.mlKemAvx2.portableBase2 witnesses rind.x86_64.MlKemPortable.mlkem_basemul_k2_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemPortable.mlkem_basemul_k2_spec using witness.mlKemAvx2.portableBase2

/-- info: 'rind.x86_64.MlKemPortable.mlkem_basemul_k2_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemPortable.mlkem_basemul_k2_spec

/-- info: rind.x86_64.witness.mlKemAvx2.portableBase3 witnesses rind.x86_64.MlKemPortable.mlkem_basemul_k3_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemPortable.mlkem_basemul_k3_spec using witness.mlKemAvx2.portableBase3

/-- info: 'rind.x86_64.MlKemPortable.mlkem_basemul_k3_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemPortable.mlkem_basemul_k3_spec

/-- info: rind.x86_64.witness.mlKemAvx2.portableBase4 witnesses rind.x86_64.MlKemPortable.mlkem_basemul_k4_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemPortable.mlkem_basemul_k4_spec using witness.mlKemAvx2.portableBase4

/-- info: 'rind.x86_64.MlKemPortable.mlkem_basemul_k4_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemPortable.mlkem_basemul_k4_spec

/-- info: rind.x86_64.witness.mlKemAvx2.portableBytes witnesses rind.x86_64.MlKemPortable.mlkem_tobytes_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemPortable.mlkem_tobytes_spec using witness.mlKemAvx2.portableBytes

/-- info: 'rind.x86_64.MlKemPortable.mlkem_tobytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemPortable.mlkem_tobytes_spec

/-- info: rind.x86_64.witness.mlKemAvx2.portableReject witnesses rind.x86_64.MlKemPortable.mlkem_rej_uniform_vartime_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemPortable.mlkem_rej_uniform_vartime_spec using witness.mlKemAvx2.portableReject

/-- info: 'rind.x86_64.MlKemPortable.mlkem_rej_uniform_vartime_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemPortable.mlkem_rej_uniform_vartime_spec

/-- info: rind.x86_64.witness.mlDsa.portableMontgomery witnesses rind.x86_64.MlDsaPortable.montgomery_reduce_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaPortable.montgomery_reduce_spec using witness.mlDsa.portableMontgomery

/-- info: 'rind.x86_64.MlDsaPortable.montgomery_reduce_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaPortable.montgomery_reduce_spec

/-- info: rind.x86_64.witness.mlDsa.portableCaddq witnesses rind.x86_64.MlDsaPortable.mldsa_caddq_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaPortable.mldsa_caddq_spec using witness.mlDsa.portableCaddq

/-- info: 'rind.x86_64.MlDsaPortable.mldsa_caddq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaPortable.mldsa_caddq_spec

/-- info: rind.x86_64.witness.mlDsa.portableReduce witnesses rind.x86_64.MlDsaPortable.mldsa_reduce_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaPortable.mldsa_reduce_spec using witness.mlDsa.portableReduce

/-- info: 'rind.x86_64.MlDsaPortable.mldsa_reduce_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaPortable.mldsa_reduce_spec

/-- info: rind.x86_64.witness.mlDsa.portableCheckNorm witnesses rind.x86_64.MlDsaPortable.mldsa_chknorm_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaPortable.mldsa_chknorm_spec using witness.mlDsa.portableCheckNorm

/-- info: 'rind.x86_64.MlDsaPortable.mldsa_chknorm_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaPortable.mldsa_chknorm_spec

/-- info: rind.x86_64.witness.mlDsa.portableDecompose32 witnesses rind.x86_64.MlDsaPortable.mldsa_decompose_32_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaPortable.mldsa_decompose_32_spec using witness.mlDsa.portableDecompose32

/-- info: 'rind.x86_64.MlDsaPortable.mldsa_decompose_32_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaPortable.mldsa_decompose_32_spec

/-- info: rind.x86_64.witness.mlDsa.portableDecompose88 witnesses rind.x86_64.MlDsaPortable.mldsa_decompose_88_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaPortable.mldsa_decompose_88_spec using witness.mlDsa.portableDecompose88

/-- info: 'rind.x86_64.MlDsaPortable.mldsa_decompose_88_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaPortable.mldsa_decompose_88_spec

/-- info: rind.x86_64.witness.mlDsa.portableUseHint32 witnesses rind.x86_64.MlDsaPortable.mldsa_poly_use_hint_32_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaPortable.mldsa_poly_use_hint_32_spec using witness.mlDsa.portableUseHint32

/-- info: 'rind.x86_64.MlDsaPortable.mldsa_poly_use_hint_32_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaPortable.mldsa_poly_use_hint_32_spec

/-- info: rind.x86_64.witness.mlDsa.portableUseHint88 witnesses rind.x86_64.MlDsaPortable.mldsa_poly_use_hint_88_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaPortable.mldsa_poly_use_hint_88_spec using witness.mlDsa.portableUseHint88

/-- info: 'rind.x86_64.MlDsaPortable.mldsa_poly_use_hint_88_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaPortable.mldsa_poly_use_hint_88_spec

/-- info: rind.x86_64.witness.mlDsa.portableUnpack17 witnesses rind.x86_64.MlDsaPortable.mldsa_polyz_unpack_17_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaPortable.mldsa_polyz_unpack_17_spec using witness.mlDsa.portableUnpack17

/-- info: 'rind.x86_64.MlDsaPortable.mldsa_polyz_unpack_17_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaPortable.mldsa_polyz_unpack_17_spec

/-- info: rind.x86_64.witness.mlDsa.portableUnpack19 witnesses rind.x86_64.MlDsaPortable.mldsa_polyz_unpack_19_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaPortable.mldsa_polyz_unpack_19_spec using witness.mlDsa.portableUnpack19

/-- info: 'rind.x86_64.MlDsaPortable.mldsa_polyz_unpack_19_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaPortable.mldsa_polyz_unpack_19_spec

/-- info: rind.x86_64.witness.mlDsa.portableNtt witnesses rind.x86_64.MlDsaPortable.mldsa_ntt_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaPortable.mldsa_ntt_spec using witness.mlDsa.portableNtt

/-- info: 'rind.x86_64.MlDsaPortable.mldsa_ntt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaPortable.mldsa_ntt_spec

/-- info: rind.x86_64.witness.mlDsa.portableIntt witnesses rind.x86_64.MlDsaPortable.mldsa_intt_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaPortable.mldsa_intt_spec using witness.mlDsa.portableIntt

/-- info: 'rind.x86_64.MlDsaPortable.mldsa_intt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaPortable.mldsa_intt_spec

/-- info: rind.x86_64.witness.mlDsa.portableNttUnpack witnesses rind.x86_64.MlDsaPortable.mldsa_nttunpack_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaPortable.mldsa_nttunpack_spec using witness.mlDsa.portableNttUnpack

/-- info: 'rind.x86_64.MlDsaPortable.mldsa_nttunpack_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaPortable.mldsa_nttunpack_spec

/-- info: rind.x86_64.witness.mlDsa.portablePointwise witnesses rind.x86_64.MlDsaPortable.mldsa_pointwise_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaPortable.mldsa_pointwise_spec using witness.mlDsa.portablePointwise

/-- info: 'rind.x86_64.MlDsaPortable.mldsa_pointwise_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaPortable.mldsa_pointwise_spec

/-- info: rind.x86_64.witness.mlDsa.portablePointwiseAcc witnesses rind.x86_64.MlDsaPortable.mldsa_pointwise_acc_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaPortable.mldsa_pointwise_acc_spec using witness.mlDsa.portablePointwiseAcc

/-- info: 'rind.x86_64.MlDsaPortable.mldsa_pointwise_acc_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaPortable.mldsa_pointwise_acc_spec

/-- info: rind.x86_64.witness.mlkemFromBytes witnesses rind.x86_64.MlKemGeneric.mlkem_frombytes_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemGeneric.mlkem_frombytes_spec using witness.mlkemFromBytes

/-- info: 'rind.x86_64.MlKemGeneric.mlkem_frombytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemGeneric.mlkem_frombytes_spec

/-- info: rind.x86_64.witness.mlKemAvx2.reject witnesses rind.x86_64.MlKemRoutines.mlkem_rej_uniform_vartime_spec; outside facts: [∃
   t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_rej_uniform_vartime_spec using witness.mlKemAvx2.reject

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_rej_uniform_vartime_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_rej_uniform_vartime_unchecked_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_rej_uniform_vartime_spec

/-- info: rind.x86_64.vg_mlkem768_keygen_avx512_ct.witness witnesses rind.x86_64.vg_mlkem768_keygen_avx512_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_mlkem768_keygen_avx512_ct using vg_mlkem768_keygen_avx512_ct.witness
/-- info: 'rind.x86_64.vg_mlkem768_keygen_avx512_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_mlkem768_keygen_avx512_ct

/-- info: rind.x86_64.vg_mlkem768_encaps_h_avx512_ct.witness witnesses rind.x86_64.vg_mlkem768_encaps_h_avx512_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_mlkem768_encaps_h_avx512_ct using vg_mlkem768_encaps_h_avx512_ct.witness
/-- info: 'rind.x86_64.vg_mlkem768_encaps_h_avx512_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_h_avx512_ct

/-- info: rind.x86_64.vg_mlkem768_encaps_avx512_ct.witness witnesses rind.x86_64.vg_mlkem768_encaps_avx512_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_mlkem768_encaps_avx512_ct using vg_mlkem768_encaps_avx512_ct.witness
/-- info: 'rind.x86_64.vg_mlkem768_encaps_avx512_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_avx512_ct

/-- info: rind.x86_64.vg_mlkem768_decaps_avx512_ct.witness witnesses rind.x86_64.vg_mlkem768_decaps_avx512_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_mlkem768_decaps_avx512_ct using vg_mlkem768_decaps_avx512_ct.witness
/-- info: 'rind.x86_64.vg_mlkem768_decaps_avx512_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_mlkem768_decaps_avx512_ct

/-- info: rind.x86_64.vg_mlkem768_encaps_h_avx2_ct.witness witnesses rind.x86_64.vg_mlkem768_encaps_h_avx2_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_mlkem768_encaps_h_avx2_ct using vg_mlkem768_encaps_h_avx2_ct.witness
/-- info: 'rind.x86_64.vg_mlkem768_encaps_h_avx2_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_h_avx2_ct

/-- info: rind.x86_64.vg_mlkem768_encaps_avx2_ct.witness witnesses rind.x86_64.vg_mlkem768_encaps_avx2_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_mlkem768_encaps_avx2_ct using vg_mlkem768_encaps_avx2_ct.witness
/-- info: 'rind.x86_64.vg_mlkem768_encaps_avx2_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_avx2_ct

/-- info: rind.x86_64.vg_mlkem768_encaps_h_avx_ct.witness witnesses rind.x86_64.vg_mlkem768_encaps_h_avx_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_mlkem768_encaps_h_avx_ct using vg_mlkem768_encaps_h_avx_ct.witness
/-- info: 'rind.x86_64.vg_mlkem768_encaps_h_avx_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_h_avx_ct

/-- info: rind.x86_64.vg_mlkem768_encaps_avx_ct.witness witnesses rind.x86_64.vg_mlkem768_encaps_avx_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_mlkem768_encaps_avx_ct using vg_mlkem768_encaps_avx_ct.witness
/-- info: 'rind.x86_64.vg_mlkem768_encaps_avx_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_avx_ct

/-- info: rind.x86_64.vg_mlkem768_encaps_h_ct.witness witnesses rind.x86_64.vg_mlkem768_encaps_h_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_mlkem768_encaps_h_ct using vg_mlkem768_encaps_h_ct.witness
/-- info: 'rind.x86_64.vg_mlkem768_encaps_h_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_h_ct

/-- info: rind.x86_64.vg_mlkem768_encaps_ct.witness witnesses rind.x86_64.vg_mlkem768_encaps_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_mlkem768_encaps_ct using vg_mlkem768_encaps_ct.witness
/-- info: 'rind.x86_64.vg_mlkem768_encaps_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_ct

/-- info: rind.x86_64.vg_aes_gcm_prepare_vpclmul_avx512_ct.witness witnesses rind.x86_64.vg_aes_gcm_prepare_vpclmul_avx512_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_aes_gcm_prepare_vpclmul_avx512_ct using vg_aes_gcm_prepare_vpclmul_avx512_ct.witness
/-- info: 'rind.x86_64.vg_aes_gcm_prepare_vpclmul_avx512_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_aes_gcm_prepare_vpclmul_avx512_ct

/-- info: rind.x86_64.vg_aes_gcm_seal_contiguous_prepared_vaes_vpclmul_avx512_ct.witness witnesses rind.x86_64.vg_aes_gcm_seal_contiguous_prepared_vaes_vpclmul_avx512_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_aes_gcm_seal_contiguous_prepared_vaes_vpclmul_avx512_ct using vg_aes_gcm_seal_contiguous_prepared_vaes_vpclmul_avx512_ct.witness
/-- info: 'rind.x86_64.vg_aes_gcm_seal_contiguous_prepared_vaes_vpclmul_avx512_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms vg_aes_gcm_seal_contiguous_prepared_vaes_vpclmul_avx512_ct

/-- info: rind.x86_64.vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_ct.witness witnesses rind.x86_64.vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_ct using vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_ct.witness
/-- info: 'rind.x86_64.vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_ct

/-- info: rind.x86_64.vg_chacha20_init_ct.witness witnesses rind.x86_64.vg_chacha20_init_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_chacha20_init_ct using vg_chacha20_init_ct.witness
/-- info: 'rind.x86_64.vg_chacha20_init_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_chacha20_init_ct

/-- info: rind.x86_64.vg_chacha20_apply_avx2_ct.witness witnesses rind.x86_64.vg_chacha20_apply_avx2_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_chacha20_apply_avx2_ct using vg_chacha20_apply_avx2_ct.witness
/-- info: 'rind.x86_64.vg_chacha20_apply_avx2_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_chacha20_apply_avx2_ct

/-- info: rind.x86_64.vg_chacha20_apply_avx512vl_ct.witness witnesses rind.x86_64.vg_chacha20_apply_avx512vl_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_chacha20_apply_avx512vl_ct using vg_chacha20_apply_avx512vl_ct.witness
/-- info: 'rind.x86_64.vg_chacha20_apply_avx512vl_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_chacha20_apply_avx512vl_ct

/-- info: rind.x86_64.vg_poly1305_update_avx2_ct.witness witnesses rind.x86_64.vg_poly1305_update_avx2_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_poly1305_update_avx2_ct using vg_poly1305_update_avx2_ct.witness
/-- info: 'rind.x86_64.vg_poly1305_update_avx2_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_poly1305_update_avx2_ct

/-- info: rind.x86_64.vg_poly1305_update_ifma_ct.witness witnesses rind.x86_64.vg_poly1305_update_ifma_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_poly1305_update_ifma_ct using vg_poly1305_update_ifma_ct.witness
/-- info: 'rind.x86_64.vg_poly1305_update_ifma_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_poly1305_update_ifma_ct

/-- info: rind.x86_64.vg_chacha20_poly1305_seal_ifma_ct.witness witnesses rind.x86_64.vg_chacha20_poly1305_seal_ifma_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_chacha20_poly1305_seal_ifma_ct using vg_chacha20_poly1305_seal_ifma_ct.witness
/-- info: 'rind.x86_64.vg_chacha20_poly1305_seal_ifma_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_chacha20_poly1305_seal_ifma_ct

/-- info: rind.x86_64.vg_chacha20_poly1305_open_ifma_ct.witness witnesses rind.x86_64.vg_chacha20_poly1305_open_ifma_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_chacha20_poly1305_open_ifma_ct using vg_chacha20_poly1305_open_ifma_ct.witness
/-- info: 'rind.x86_64.vg_chacha20_poly1305_open_ifma_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_chacha20_poly1305_open_ifma_ct

/-- info: rind.x86_64.vg_x25519_exchange_ifma_ct.witness witnesses rind.x86_64.vg_x25519_exchange_ifma_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_x25519_exchange_ifma_ct using vg_x25519_exchange_ifma_ct.witness
/-- info: 'rind.x86_64.vg_x25519_exchange_ifma_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_x25519_exchange_ifma_ct

/-- info: rind.x86_64.vg_x25519_base_ifma_ct.witness witnesses rind.x86_64.vg_x25519_base_ifma_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_x25519_base_ifma_ct using vg_x25519_base_ifma_ct.witness
/-- info: 'rind.x86_64.vg_x25519_base_ifma_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_x25519_base_ifma_ct

/-- info: rind.x86_64.vg_ed25519_key_pair_avx2_ifma_ct.witness witnesses rind.x86_64.vg_ed25519_key_pair_avx2_ifma_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_ed25519_key_pair_avx2_ifma_ct using vg_ed25519_key_pair_avx2_ifma_ct.witness
/-- info: 'rind.x86_64.vg_ed25519_key_pair_avx2_ifma_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_ed25519_key_pair_avx2_ifma_ct

/-- info: rind.x86_64.vg_ed25519_sign_expanded_avx2_ifma_ct.witness witnesses rind.x86_64.vg_ed25519_sign_expanded_avx2_ifma_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_ed25519_sign_expanded_avx2_ifma_ct using vg_ed25519_sign_expanded_avx2_ifma_ct.witness
/-- info: 'rind.x86_64.vg_ed25519_sign_expanded_avx2_ifma_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_ed25519_sign_expanded_avx2_ifma_ct

/-- info: rind.x86_64.vg_ed25519_verify_avx2_ifma_ct.witness witnesses rind.x86_64.vg_ed25519_verify_avx2_ifma_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_ed25519_verify_avx2_ifma_ct using vg_ed25519_verify_avx2_ifma_ct.witness
/-- info: 'rind.x86_64.vg_ed25519_verify_avx2_ifma_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_ed25519_verify_avx2_ifma_ct

/-- info: rind.x86_64.vg_hmac_sha384_init_avx512_ct.witness witnesses rind.x86_64.vg_hmac_sha384_init_avx512_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_hmac_sha384_init_avx512_ct using vg_hmac_sha384_init_avx512_ct.witness
/-- info: 'rind.x86_64.vg_hmac_sha384_init_avx512_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_hmac_sha384_init_avx512_ct

/-- info: rind.x86_64.vg_hmac_sha512_init_avx512_ct.witness witnesses rind.x86_64.vg_hmac_sha512_init_avx512_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_hmac_sha512_init_avx512_ct using vg_hmac_sha512_init_avx512_ct.witness
/-- info: 'rind.x86_64.vg_hmac_sha512_init_avx512_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_hmac_sha512_init_avx512_ct

/-- info: rind.x86_64.vg_mlkem768_check_ek_ct.witness witnesses rind.x86_64.vg_mlkem768_check_ek_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_mlkem768_check_ek_ct using vg_mlkem768_check_ek_ct.witness
/-- info: 'rind.x86_64.vg_mlkem768_check_ek_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_mlkem768_check_ek_ct

/-- info: rind.x86_64.vg_mlkem768_check_ek_avx2_ct.witness witnesses rind.x86_64.vg_mlkem768_check_ek_avx2_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_mlkem768_check_ek_avx2_ct using vg_mlkem768_check_ek_avx2_ct.witness
/-- info: 'rind.x86_64.vg_mlkem768_check_ek_avx2_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_mlkem768_check_ek_avx2_ct

/-- info: rind.x86_64.vg_ecdh_p256_adx_ct.witness witnesses rind.x86_64.vg_ecdh_p256_adx_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_ecdh_p256_adx_ct using vg_ecdh_p256_adx_ct.witness
/-- info: 'rind.x86_64.vg_ecdh_p256_adx_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_ecdh_p256_adx_ct

/-- info: rind.x86_64.vg_ec_p256_public_key_adx_ct.witness witnesses rind.x86_64.vg_ec_p256_public_key_adx_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_ec_p256_public_key_adx_ct using vg_ec_p256_public_key_adx_ct.witness
/-- info: 'rind.x86_64.vg_ec_p256_public_key_adx_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_ec_p256_public_key_adx_ct

/-- info: rind.x86_64.vg_ecdsa_p256_verify_adx_ct.witness witnesses rind.x86_64.vg_ecdsa_p256_verify_adx_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_ecdsa_p256_verify_adx_ct using vg_ecdsa_p256_verify_adx_ct.witness
/-- info: 'rind.x86_64.vg_ecdsa_p256_verify_adx_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_ecdsa_p256_verify_adx_ct

/-- info: rind.x86_64.vg_ecdsa_p256_verify_ifma_ct.witness witnesses rind.x86_64.vg_ecdsa_p256_verify_ifma_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_ecdsa_p256_verify_ifma_ct using vg_ecdsa_p256_verify_ifma_ct.witness
/-- info: 'rind.x86_64.vg_ecdsa_p256_verify_ifma_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_ecdsa_p256_verify_ifma_ct

/-- info: rind.x86_64.vg_ec_p384_public_key_ct.witness witnesses rind.x86_64.vg_ec_p384_public_key_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_ec_p384_public_key_ct using vg_ec_p384_public_key_ct.witness
/-- info: 'rind.x86_64.vg_ec_p384_public_key_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_ec_p384_public_key_ct

/-- info: rind.x86_64.vg_ec_p384_public_key_avx2_ct.witness witnesses rind.x86_64.vg_ec_p384_public_key_avx2_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_ec_p384_public_key_avx2_ct using vg_ec_p384_public_key_avx2_ct.witness
/-- info: 'rind.x86_64.vg_ec_p384_public_key_avx2_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_ec_p384_public_key_avx2_ct

/-- info: rind.x86_64.vg_ecdsa_p384_verify_avx2_ct.witness witnesses rind.x86_64.vg_ecdsa_p384_verify_avx2_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_ecdsa_p384_verify_avx2_ct using vg_ecdsa_p384_verify_avx2_ct.witness
/-- info: 'rind.x86_64.vg_ecdsa_p384_verify_avx2_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_ecdsa_p384_verify_avx2_ct

/-- info: rind.x86_64.vg_rsa_public_precompute_adx_ct.witness witnesses rind.x86_64.vg_rsa_public_precompute_adx_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_rsa_public_precompute_adx_ct using vg_rsa_public_precompute_adx_ct.witness
/-- info: 'rind.x86_64.vg_rsa_public_precompute_adx_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_rsa_public_precompute_adx_ct

/-- info: rind.x86_64.vg_rsa_public_precomputed_checked_ifma_ct.witness witnesses rind.x86_64.vg_rsa_public_precomputed_checked_ifma_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_rsa_public_precomputed_checked_ifma_ct using vg_rsa_public_precomputed_checked_ifma_ct.witness
/-- info: 'rind.x86_64.vg_rsa_public_precomputed_checked_ifma_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_rsa_public_precomputed_checked_ifma_ct

/-- info: rind.x86_64.vg_rsa_private_crt_precomputed_ifma_ct.witness witnesses rind.x86_64.vg_rsa_private_crt_precomputed_ifma_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_rsa_private_crt_precomputed_ifma_ct using vg_rsa_private_crt_precomputed_ifma_ct.witness
/-- info: 'rind.x86_64.vg_rsa_private_crt_precomputed_ifma_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_rsa_private_crt_precomputed_ifma_ct

/-- info: rind.x86_64.vg_rsa_private_crt_precomputed_ifma512_ct.witness witnesses rind.x86_64.vg_rsa_private_crt_precomputed_ifma512_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_rsa_private_crt_precomputed_ifma512_ct using vg_rsa_private_crt_precomputed_ifma512_ct.witness
/-- info: 'rind.x86_64.vg_rsa_private_crt_precomputed_ifma512_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_rsa_private_crt_precomputed_ifma512_ct

/-- info: rind.witness.noArguments witnesses rind.x86_64.vg_mlkem768_keygen_avx512_scrubbed; outside facts: [] -/
#guard_msgs in
#check_witness vg_mlkem768_keygen_avx512_scrubbed using rind.witness.noArguments
/-- info: 'rind.x86_64.vg_mlkem768_keygen_avx512_scrubbed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_mlkem768_keygen_avx512_scrubbed

/-- info: rind.witness.noArguments witnesses rind.x86_64.vg_mlkem768_encaps_h_avx512_scrubbed; outside facts: [] -/
#guard_msgs in
#check_witness vg_mlkem768_encaps_h_avx512_scrubbed using rind.witness.noArguments
/-- info: 'rind.x86_64.vg_mlkem768_encaps_h_avx512_scrubbed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_h_avx512_scrubbed

/-- info: rind.witness.noArguments witnesses rind.x86_64.vg_mlkem768_encaps_avx512_scrubbed; outside facts: [] -/
#guard_msgs in
#check_witness vg_mlkem768_encaps_avx512_scrubbed using rind.witness.noArguments
/-- info: 'rind.x86_64.vg_mlkem768_encaps_avx512_scrubbed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_avx512_scrubbed

/-- info: rind.witness.noArguments witnesses rind.x86_64.vg_mlkem768_decaps_avx512_scrubbed; outside facts: [] -/
#guard_msgs in
#check_witness vg_mlkem768_decaps_avx512_scrubbed using rind.witness.noArguments
/-- info: 'rind.x86_64.vg_mlkem768_decaps_avx512_scrubbed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_mlkem768_decaps_avx512_scrubbed

/-- info: rind.witness.noArguments witnesses rind.x86_64.vg_mlkem768_encaps_h_avx2_scrubbed; outside facts: [] -/
#guard_msgs in
#check_witness vg_mlkem768_encaps_h_avx2_scrubbed using rind.witness.noArguments
/-- info: 'rind.x86_64.vg_mlkem768_encaps_h_avx2_scrubbed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_h_avx2_scrubbed

/-- info: rind.witness.noArguments witnesses rind.x86_64.vg_mlkem768_encaps_avx2_scrubbed; outside facts: [] -/
#guard_msgs in
#check_witness vg_mlkem768_encaps_avx2_scrubbed using rind.witness.noArguments
/-- info: 'rind.x86_64.vg_mlkem768_encaps_avx2_scrubbed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_avx2_scrubbed

/-- info: rind.witness.noArguments witnesses rind.x86_64.vg_mlkem768_encaps_h_avx_scrubbed; outside facts: [] -/
#guard_msgs in
#check_witness vg_mlkem768_encaps_h_avx_scrubbed using rind.witness.noArguments
/-- info: 'rind.x86_64.vg_mlkem768_encaps_h_avx_scrubbed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_h_avx_scrubbed

/-- info: rind.witness.noArguments witnesses rind.x86_64.vg_mlkem768_encaps_avx_scrubbed; outside facts: [] -/
#guard_msgs in
#check_witness vg_mlkem768_encaps_avx_scrubbed using rind.witness.noArguments
/-- info: 'rind.x86_64.vg_mlkem768_encaps_avx_scrubbed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_avx_scrubbed

/-- info: rind.witness.noArguments witnesses rind.x86_64.vg_mlkem768_encaps_h_scrubbed; outside facts: [] -/
#guard_msgs in
#check_witness vg_mlkem768_encaps_h_scrubbed using rind.witness.noArguments
/-- info: 'rind.x86_64.vg_mlkem768_encaps_h_scrubbed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_h_scrubbed

/-- info: rind.witness.noArguments witnesses rind.x86_64.vg_mlkem768_encaps_scrubbed; outside facts: [] -/
#guard_msgs in
#check_witness vg_mlkem768_encaps_scrubbed using rind.witness.noArguments
/-- info: 'rind.x86_64.vg_mlkem768_encaps_scrubbed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_scrubbed

/-- info: rind.x86_64.witness.mlkemSample witnesses rind.x86_64.MlKemCbd.sample_poly_cbd_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemCbd.sample_poly_cbd_spec using witness.mlkemSample

/-- info: 'rind.x86_64.MlKemCbd.sample_poly_cbd_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms MlKemCbd.sample_poly_cbd_spec

/-- info: rind.x86_64.witness.mlKemAvx2.qData witnesses rind.x86_64.MlKemRoutines.q_data_eq; outside facts: [] -/
#guard_msgs in
#check_witness MlKemRoutines.q_data_eq using witness.mlKemAvx2.qData

/-- info: 'rind.x86_64.MlKemRoutines.q_data_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemRoutines.q_data_eq

/-- info: rind.x86_64.witness.assembly.mlkem_ntt_ct witnesses rind.x86_64.s2n.mlkem_ntt_ct; outside facts: [] -/
#guard_msgs in
#check_witness s2n.mlkem_ntt_ct using witness.assembly.mlkem_ntt_ct

/-- info: 'rind.x86_64.s2n.mlkem_ntt_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.mlkem_ntt_ct

/-- info: rind.x86_64.witness.assembly.mlkem_intt_ct witnesses rind.x86_64.s2n.mlkem_intt_ct; outside facts: [] -/
#guard_msgs in
#check_witness s2n.mlkem_intt_ct using witness.assembly.mlkem_intt_ct

/-- info: 'rind.x86_64.s2n.mlkem_intt_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.mlkem_intt_ct

/-- info: rind.x86_64.witness.assembly.mlkem_basemul_k2_ct witnesses rind.x86_64.s2n.mlkem_basemul_k2_ct; outside facts: [] -/
#guard_msgs in
#check_witness s2n.mlkem_basemul_k2_ct using witness.assembly.mlkem_basemul_k2_ct

/-- info: 'rind.x86_64.s2n.mlkem_basemul_k2_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.mlkem_basemul_k2_ct

/-- info: rind.x86_64.witness.assembly.mlkem_basemul_k3_ct witnesses rind.x86_64.s2n.mlkem_basemul_k3_ct; outside facts: [] -/
#guard_msgs in
#check_witness s2n.mlkem_basemul_k3_ct using witness.assembly.mlkem_basemul_k3_ct

/-- info: 'rind.x86_64.s2n.mlkem_basemul_k3_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.mlkem_basemul_k3_ct

/-- info: rind.x86_64.witness.assembly.mlkem_basemul_k4_ct witnesses rind.x86_64.s2n.mlkem_basemul_k4_ct; outside facts: [] -/
#guard_msgs in
#check_witness s2n.mlkem_basemul_k4_ct using witness.assembly.mlkem_basemul_k4_ct

/-- info: 'rind.x86_64.s2n.mlkem_basemul_k4_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.mlkem_basemul_k4_ct

/-- info: rind.x86_64.witness.assembly.mlkem_mulcache_compute_ct witnesses rind.x86_64.s2n.mlkem_mulcache_compute_ct; outside facts: [] -/
#guard_msgs in
#check_witness s2n.mlkem_mulcache_compute_ct using witness.assembly.mlkem_mulcache_compute_ct

/-- info: 'rind.x86_64.s2n.mlkem_mulcache_compute_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.mlkem_mulcache_compute_ct

/-- info: rind.x86_64.witness.assembly.mlkem_tomont_ct witnesses rind.x86_64.s2n.mlkem_tomont_ct; outside facts: [] -/
#guard_msgs in
#check_witness s2n.mlkem_tomont_ct using witness.assembly.mlkem_tomont_ct

/-- info: 'rind.x86_64.s2n.mlkem_tomont_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.mlkem_tomont_ct

/-- info: rind.x86_64.witness.assembly.mlkem_frombytes_ct witnesses rind.x86_64.s2n.mlkem_frombytes_ct; outside facts: [] -/
#guard_msgs in
#check_witness s2n.mlkem_frombytes_ct using witness.assembly.mlkem_frombytes_ct

/-- info: 'rind.x86_64.s2n.mlkem_frombytes_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.mlkem_frombytes_ct

/-- info: rind.x86_64.witness.assembly.mlkem_tobytes_ct witnesses rind.x86_64.s2n.mlkem_tobytes_ct; outside facts: [] -/
#guard_msgs in
#check_witness s2n.mlkem_tobytes_ct using witness.assembly.mlkem_tobytes_ct

/-- info: 'rind.x86_64.s2n.mlkem_tobytes_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.mlkem_tobytes_ct

/-- info: rind.x86_64.witness.assembly.mlkem_unpack_ct witnesses rind.x86_64.s2n.mlkem_unpack_ct; outside facts: [] -/
#guard_msgs in
#check_witness s2n.mlkem_unpack_ct using witness.assembly.mlkem_unpack_ct

/-- info: 'rind.x86_64.s2n.mlkem_unpack_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.mlkem_unpack_ct

/-- info: rind.x86_64.witness.assembly.sha3_keccak4_f1600_alt_ct witnesses rind.x86_64.s2n.sha3_keccak4_f1600_alt_ct; outside facts: [] -/
#guard_msgs in
#check_witness s2n.sha3_keccak4_f1600_alt_ct using witness.assembly.sha3_keccak4_f1600_alt_ct

/-- info: 'rind.x86_64.s2n.sha3_keccak4_f1600_alt_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.sha3_keccak4_f1600_alt_ct

/-- info: rind.x86_64.witness.assembly.sha3_keccak_f1600_ct witnesses rind.x86_64.s2n.sha3_keccak_f1600_ct; outside facts: [] -/
#guard_msgs in
#check_witness s2n.sha3_keccak_f1600_ct using witness.assembly.sha3_keccak_f1600_ct

/-- info: 'rind.x86_64.s2n.sha3_keccak_f1600_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.sha3_keccak_f1600_ct

/-- info: rind.x86_64.witness.mlKemAvx2.ntt witnesses rind.x86_64.MlKemRoutines.mlkem_ntt_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_ntt_spec using witness.mlKemAvx2.ntt

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_ntt_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_ntt_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_ntt_spec

/-- info: rind.x86_64.witness.mlKemAvx2.intt witnesses rind.x86_64.MlKemRoutines.mlkem_intt_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_intt_spec using witness.mlKemAvx2.intt

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_intt_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_intt_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_intt_spec

/-- info: rind.x86_64.witness.mlKemAvx2.mulcacheCompute witnesses rind.x86_64.MlKemRoutines.mlkem_mulcache_compute_spec; outside facts: [∃
   t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_mulcache_compute_spec using witness.mlKemAvx2.mulcacheCompute

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_mulcache_compute_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_mulcache_compute_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_mulcache_compute_spec

/-- info: rind.x86_64.witness.mlKemAvx2.basemulK3 witnesses rind.x86_64.MlKemRoutines.mlkem_basemul_k3_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_basemul_k3_spec using witness.mlKemAvx2.basemulK3

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_basemul_k3_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k3_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_basemul_k3_spec

/-- info: rind.x86_64.witness.mlKemAvx2.reduce witnesses rind.x86_64.MlKemRoutines.mlkem_reduce_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_reduce_spec using witness.mlKemAvx2.reduce

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_reduce_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_reduce_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_reduce_spec

/-- info: rind.x86_64.witness.mlKemAvx2.unpack witnesses rind.x86_64.MlKemRoutines.mlkem_unpack_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_unpack_spec using witness.mlKemAvx2.unpack

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_unpack_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_unpack_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_unpack_spec

/-- info: rind.x86_64.witness.mlKemAvx2.frombytes witnesses rind.x86_64.MlKemRoutines.mlkem_frombytes_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_frombytes_spec using witness.mlKemAvx2.frombytes

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_frombytes_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_frombytes_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_frombytes_spec

/-- info: rind.x86_64.witness.mlKemAvx2.tobytes witnesses rind.x86_64.MlKemRoutines.mlkem_tobytes_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_tobytes_spec using witness.mlKemAvx2.tobytes

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_tobytes_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_tobytes_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_tobytes_spec

/-- info: rind.x86_64.witness.mlKemAvx2.compressD10 witnesses rind.x86_64.MlKemRoutines.mlkem_compress_d10_spec; outside facts: [∃
   t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_compress_d10_spec using witness.mlKemAvx2.compressD10

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_compress_d10_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_compress_d10_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_compress_d10_spec

/-- info: rind.x86_64.witness.mlKemAvx2.compressD4 witnesses rind.x86_64.MlKemRoutines.mlkem_compress_d4_spec; outside facts: [∃
   t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_compress_d4_spec using witness.mlKemAvx2.compressD4

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_compress_d4_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_compress_d4_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_compress_d4_spec

/-- info: rind.x86_64.witness.mlKemAvx2.tomont witnesses rind.x86_64.MlKemRoutines.mlkem_tomont_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_tomont_spec using witness.mlKemAvx2.tomont

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_tomont_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_tomont_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_tomont_spec

/-- info: rind.x86_64.witness.kem.decrypt witnesses rind.x86_64.MlKemPke.kpke_decrypt_fips; outside facts: [∃ o,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness MlKemPke.kpke_decrypt_fips using witness.kem.decrypt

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

/-- info: rind.x86_64.witness.kem.encrypt witnesses rind.x86_64.MlKemEncrypt.kpke_encrypt_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t,
         low.x86_64.cpu.HaveAvx512Vl.check =
           Aeneas.Std.Result.ok
             t]; additional axioms: [rind.x86_64.mlkem_frombytes_generated,
 rind.x86_64.mlkem_rej_uniform_vartime_unchecked_generated,
 rind.x86_64.mlkem_unpack_generated] -/
#guard_msgs in
#check_witness MlKemEncrypt.kpke_encrypt_fips using witness.kem.encrypt with [
  rind.x86_64.mlkem_frombytes_generated, rind.x86_64.mlkem_rej_uniform_vartime_unchecked_generated,
  rind.x86_64.mlkem_unpack_generated]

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
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms MlKemEncrypt.kpke_encrypt_fips

/-- info: rind.x86_64.witness.kem.decoded witnesses rind.x86_64.MlKemSample.decoded_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemSample.decoded_new_spec using witness.kem.decoded

/-- info: 'rind.x86_64.MlKemSample.decoded_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_frombytes_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms MlKemSample.decoded_new_spec

/-- info: rind.x86_64.witness.kem.kpke witnesses rind.x86_64.MlKemKeygen.kpke_keygen_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemKeygen.kpke_keygen_fips using witness.kem.kpke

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
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms MlKemKeygen.kpke_keygen_fips

/-- info: rind.x86_64.witness.kem.encapsRind witnesses rind.x86_64.MlKemKem.encaps_rind_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t,
         low.x86_64.cpu.HaveAvx512Vl.check =
           Aeneas.Std.Result.ok
             t]; additional axioms: [rind.x86_64.mlkem_frombytes_generated,
 rind.x86_64.mlkem_rej_uniform_vartime_unchecked_generated,
 rind.x86_64.mlkem_unpack_generated] -/
#guard_msgs in
#check_witness MlKemKem.encaps_rind_fips using witness.kem.encapsRind with [
  rind.x86_64.mlkem_frombytes_generated, rind.x86_64.mlkem_rej_uniform_vartime_unchecked_generated,
  rind.x86_64.mlkem_unpack_generated]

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
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms MlKemKem.encaps_rind_fips

/-- info: rind.x86_64.witness.kem.decapsRind witnesses rind.x86_64.MlKemKem.decaps_rind_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t,
         low.x86_64.cpu.HaveAvx512Vl.check =
           Aeneas.Std.Result.ok
             t]; additional axioms: [rind.x86_64.mlkem_rej_uniform_vartime_unchecked_generated,
 rind.x86_64.mlkem_unpack_generated] -/
#guard_msgs in
#check_witness MlKemKem.decaps_rind_fips using witness.kem.decapsRind with [
  rind.x86_64.mlkem_rej_uniform_vartime_unchecked_generated, rind.x86_64.mlkem_unpack_generated]

/-- info: 'rind.x86_64.MlKemKem.decaps_rind_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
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
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms MlKemKem.decaps_rind_fips

/-- info: rind.x86_64.witness.kem.decaps witnesses rind.x86_64.MlKemKem.decaps_mitigated_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t,
         low.x86_64.cpu.HaveAvx512Vl.check =
           Aeneas.Std.Result.ok
             t]; additional axioms: [rind.x86_64.mlkem_rej_uniform_vartime_unchecked_generated,
 rind.x86_64.mlkem_unpack_generated] -/
#guard_msgs in
#check_witness MlKemKem.decaps_mitigated_fips using witness.kem.decaps with [
  rind.x86_64.mlkem_rej_uniform_vartime_unchecked_generated, rind.x86_64.mlkem_unpack_generated]

/-- info: 'rind.x86_64.MlKemKem.decaps_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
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
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms MlKemKem.decaps_mitigated_fips

/-- info: rind.x86_64.witness.kem.encap witnesses rind.x86_64.MlKemKem.encaps_mitigated_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemKem.encaps_mitigated_fips using witness.kem.encap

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
 vg_mlkem768_encaps_ffi,
 vg_mlkem768_encaps_h_ffi,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms MlKemKem.encaps_mitigated_fips

/-- info: rind.x86_64.witness.kem.parse witnesses rind.x86_64.MlKemKem.parse_mitigated_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemKem.parse_mitigated_fips using witness.kem.parse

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
 vg_mlkem768_check_ek_ffi,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms MlKemKem.parse_mitigated_fips

/-- info: rind.x86_64.witness.kem.load witnesses rind.x86_64.MlKemDecapKey.from_bytes_mitigated_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemDecapKey.from_bytes_mitigated_fips using witness.kem.load

/-- info: 'rind.x86_64.MlKemDecapKey.from_bytes_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_frombytes_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms MlKemDecapKey.from_bytes_mitigated_fips

/-- info: rind.x86_64.witness.kem.parseDk witnesses rind.x86_64.MlKemDecapKey.parse_mitigated_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemDecapKey.parse_mitigated_fips using witness.kem.parseDk

/-- info: 'rind.x86_64.MlKemDecapKey.parse_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mlkem_frombytes_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms MlKemDecapKey.parse_mitigated_fips

/-- info: rind.x86_64.witness.kem.keygen witnesses rind.x86_64.MlKemDecapKey.keygen_mitigated_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemDecapKey.keygen_mitigated_fips using witness.kem.keygen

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
 vg_mlkem768_keygen_ffi,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms MlKemDecapKey.keygen_mitigated_fips

/-- info: rind.x86_64.witness.kem.undecoded witnesses rind.x86_64.MlKemDecapKey.decaps_undecoded_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemDecapKey.decaps_undecoded_fips using witness.kem.undecoded

/-- info: 'rind.x86_64.MlKemDecapKey.decaps_undecoded_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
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
 vg_mlkem768_decaps_ffi,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms MlKemDecapKey.decaps_undecoded_fips

/-- info: rind.x86_64.witness.kem.parsed witnesses rind.x86_64.MlKemDecapKey.decaps_parsed_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemDecapKey.decaps_parsed_fips using witness.kem.parsed

/-- info: 'rind.x86_64.MlKemDecapKey.decaps_parsed_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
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
 vg_mlkem768_decaps_ffi,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms MlKemDecapKey.decaps_parsed_fips

/-- info: rind.x86_64.witness.kem.encode witnesses rind.x86_64.MlKemDecapKey.encode_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemDecapKey.encode_spec using witness.kem.encode

/-- info: 'rind.x86_64.MlKemDecapKey.encode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemDecapKey.encode_spec

/-- info: rind.x86_64.witness.kem.fromSeed witnesses rind.x86_64.MlKemApi.from_seed_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemApi.from_seed_fips using witness.kem.fromSeed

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
 vg_mlkem768_keygen_ffi,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms MlKemApi.from_seed_fips

/-- info: rind.x86_64.witness.kem.generate witnesses rind.x86_64.MlKemApi.generate_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 64#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlKemApi.generate_fips using witness.kem.generate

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
 vg_mlkem768_keygen_ffi,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms MlKemApi.generate_fips

/-- info: rind.x86_64.witness.kem.decapsulate witnesses rind.x86_64.MlKemApi.decapsulate_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemApi.decapsulate_fips using witness.kem.decapsulate

/-- info: 'rind.x86_64.MlKemApi.decapsulate_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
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
 vg_mlkem768_decaps_ffi,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms MlKemApi.decapsulate_fips

/-- info: rind.x86_64.witness.kem.newKey witnesses rind.x86_64.MlKemApi.new_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemApi.new_fips using witness.kem.newKey

/-- info: 'rind.x86_64.MlKemApi.new_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mlkem_frombytes_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms MlKemApi.new_fips

/-- info: rind.x86_64.witness.kem.newKey witnesses rind.x86_64.MlKemApi.encapsulation_key_new_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemApi.encapsulation_key_new_fips using witness.kem.newKey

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
 vg_mlkem768_check_ek_ffi,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms MlKemApi.encapsulation_key_new_fips

/-- info: rind.x86_64.witness.kem.encapsulate witnesses rind.x86_64.MlKemApi.encapsulate_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlKemApi.encapsulate_fips using witness.kem.encapsulate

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
 vg_mlkem768_encaps_ffi,
 vg_mlkem768_encaps_h_ffi,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms MlKemApi.encapsulate_fips

/-- info: rind.x86_64.witness.kem.message witnesses rind.x86_64.MlKemApi.message_encapsulate_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemApi.message_encapsulate_fips using witness.kem.message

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
 vg_mlkem768_encaps_ffi,
 vg_mlkem768_encaps_h_ffi,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms MlKemApi.message_encapsulate_fips

/-- info: rind.x86_64.witness.mlKemAvx2.sample witnesses rind.x86_64.MlKemSample8x.sample_ntt_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ t, low.x86_64.cpu.HaveAvx512ForMlKem.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemSample8x.sample_ntt_fips using witness.mlKemAvx2.sample

/-- info: 'rind.x86_64.MlKemSample8x.sample_ntt_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms MlKemSample8x.sample_ntt_fips

/-- info: rind.x86_64.witness.p521AffineOfJacobian witnesses rind.x86_64.P521.Field.as_affine_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness P521.Field.as_affine_spec using witness.p521AffineOfJacobian

/-- info: 'rind.x86_64.P521.Field.as_affine_spec' depends on axioms: [propext,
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
#print axioms P521.Field.as_affine_spec

/-- info: rind.x86_64.witness.p521Agree witnesses rind.x86_64.p521_agree; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p521_agree using witness.p521Agree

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

/-- info: rind.x86_64.witness.p521Secret witnesses rind.x86_64.p521_shared_secret; outside facts: [] -/
#guard_msgs in
#check_witness p521_shared_secret using witness.p521Secret

/-- info: 'rind.x86_64.p521_shared_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p521_shared_secret

/-- info: rind.x86_64.witness.p521Generate witnesses rind.x86_64.p521_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 ∀ (i : ℕ), ∃ p, mid.p521.PrivateKey.draw i (Aeneas.Std.Array.repeat 66#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p521_generate using witness.p521Generate

/-- info: 'rind.x86_64.p521_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p521_jmixadd_spec_generated,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms p521_generate

/-- info: rind.x86_64.witness.p521FromScalar witnesses rind.x86_64.p521_from_scalar; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p521_from_scalar using witness.p521FromScalar

/-- info: 'rind.x86_64.p521_from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p521_jmixadd_spec_generated,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms p521_from_scalar

/-- info: rind.x86_64.witness.p521FromScalar witnesses rind.x86_64.p521_from_scalar_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs (whitespace := lax) in
#check_witness p521_from_scalar_panic_free using witness.p521FromScalar

/-- info: 'rind.x86_64.p521_from_scalar_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p521_jmixadd_spec_generated,
 sysv_x86_64_call.copyrow] -/
#guard_msgs (whitespace := lax) in
#print axioms p521_from_scalar_panic_free

/-- info: rind.x86_64.witness.p521FromScalar witnesses rind.x86_64.p521_from_pkcs8; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p521_from_pkcs8 using witness.p521FromScalar

/-- info: 'rind.x86_64.p521_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p521_jmixadd_spec_generated,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms p521_from_pkcs8

/-- info: rind.x86_64.witness.p521FromScalar witnesses rind.x86_64.p521_from_sec1; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p521_from_sec1 using witness.p521FromScalar

/-- info: 'rind.x86_64.p521_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p521_jmixadd_spec_generated,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms p521_from_sec1

/-- info: rind.x86_64.witness.p521Public witnesses rind.x86_64.p521_public_key; outside facts: [] -/
#guard_msgs in
#check_witness p521_public_key using witness.p521Public

/-- info: 'rind.x86_64.p521_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p521_public_key

/-- info: rind.x86_64.witness.xwingCombiner witnesses rind.x86_64.XWing.combiner_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness XWing.combiner_spec using witness.xwingCombiner

/-- info: 'rind.x86_64.XWing.combiner_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms XWing.combiner_spec

/-- info: rind.x86_64.witness.xwingExpand witnesses rind.x86_64.XWing.expand_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness XWing.expand_spec using witness.xwingExpand

/-- info: 'rind.x86_64.XWing.expand_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms XWing.expand_spec

/-- info: rind.x86_64.witness.xwingGenerate witnesses rind.x86_64.XWing.xwing_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ o, low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok o,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness XWing.xwing_generate using witness.xwingGenerate

/-- info: 'rind.x86_64.XWing.xwing_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_alt_spec_generated,
 curve25519_x25519base_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_x25519_base_ffi] -/
#guard_msgs in
#print axioms XWing.xwing_generate

/-- info: rind.x86_64.witness.xwingFromSeed witnesses rind.x86_64.XWing.xwing_from_seed; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ o, low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness XWing.xwing_from_seed using witness.xwingFromSeed

/-- info: 'rind.x86_64.XWing.xwing_from_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_alt_spec_generated,
 curve25519_x25519base_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_x25519_base_ffi] -/
#guard_msgs in
#print axioms XWing.xwing_from_seed

/-- info: rind.x86_64.witness.xwingPublicKey witnesses rind.x86_64.XWing.xwing_public_key; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness XWing.xwing_public_key using witness.xwingPublicKey

/-- info: 'rind.x86_64.XWing.xwing_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XWing.xwing_public_key

/-- info: rind.x86_64.witness.xwingKeyBytes witnesses rind.x86_64.XWing.xwing_encapsulation_key_bytes; outside facts: [] -/
#guard_msgs in
#check_witness XWing.xwing_encapsulation_key_bytes using witness.xwingKeyBytes

/-- info: 'rind.x86_64.XWing.xwing_encapsulation_key_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XWing.xwing_encapsulation_key_bytes

/-- info: rind.x86_64.witness.xwingParseKey witnesses rind.x86_64.XWing.xwing_parse_encapsulation_key; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness XWing.xwing_parse_encapsulation_key using witness.xwingParseKey

/-- info: 'rind.x86_64.XWing.xwing_parse_encapsulation_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XWing.xwing_parse_encapsulation_key

theorem rind.x86_64.witness.xwingEncapsulate (h : Runs) (h3 : RunsSha3)
    (hc : NoCurveIfma) (ha : NoAvxIfma) (hf : getrandom.Returns 64#usize) :
    hypotheses_of% XWing.xwing_encapsulate :=
  xwingEncapsulateOf (o := none) h h3 hc ⟨hc, fun _ => ⟨none, ha⟩⟩ hf

/-- info: rind.x86_64.witness.xwingEncapsulate witnesses rind.x86_64.XWing.xwing_encapsulate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check = Aeneas.Std.Result.ok none,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 64#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness XWing.xwing_encapsulate using witness.xwingEncapsulate

/-- info: 'rind.x86_64.XWing.xwing_encapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_x25519_ffi,
 curve25519_x25519_alt_spec_generated,
 curve25519_x25519_spec_generated,
 curve25519_x25519base_alt_spec_generated,
 curve25519_x25519base_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_x25519_base_ffi,
 vg_x25519_exchange_ffi] -/
#guard_msgs in
#print axioms XWing.xwing_encapsulate

/-- info: rind.x86_64.witness.chachaKey witnesses rind.x86_64.XWing.xwing_parse_ciphertext; outside facts: [] -/
#guard_msgs in
#check_witness XWing.xwing_parse_ciphertext using witness.chachaKey

/-- info: 'rind.x86_64.XWing.xwing_parse_ciphertext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XWing.xwing_parse_ciphertext

/-- info: rind.x86_64.witness.xwingDecapsulate witnesses rind.x86_64.XWing.xwing_decapsulate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness XWing.xwing_decapsulate using witness.xwingDecapsulate

/-- info: 'rind.x86_64.XWing.xwing_decapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_x25519_ffi,
 curve25519_x25519_alt_spec_generated,
 curve25519_x25519_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_x25519_exchange_ffi] -/
#guard_msgs in
#print axioms XWing.xwing_decapsulate

/-- info: rind.x86_64.witness.xwingApi.generate witnesses rind.x86_64.XWingApi.keygen; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ o, low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok o,
 ∃ o, low.x86_64.mlkem768_vg.KeyPair.check = Aeneas.Std.Result.ok o,
 ∃ o, low.x86_64.mlkem768_vg.Encaps.check = Aeneas.Std.Result.ok o,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness XWingApi.keygen using witness.xwingApi.generate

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
 vg_mlkem768_keygen_ffi,
 vg_x25519_base_ffi,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms XWingApi.keygen

/-- info: rind.x86_64.witness.xwingApi.encapsulate witnesses rind.x86_64.XWingApi.encapsulate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check = Aeneas.Std.Result.ok none,
 ∃ o, low.x86_64.mlkem768_vg.KeyPair.check = Aeneas.Std.Result.ok o,
 ∃ o, low.x86_64.mlkem768_vg.Encaps.check = Aeneas.Std.Result.ok o,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 64#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.x86_64.mlkem_tomont_generated, rind.x86_64.vg_mlkem768_keygen_ffi] -/
#guard_msgs in
#check_witness XWingApi.encapsulate using witness.xwingApi.encapsulate with [
  rind.x86_64.mlkem_tomont_generated, rind.x86_64.vg_mlkem768_keygen_ffi]

/-- info: 'rind.x86_64.XWingApi.encapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_x25519_ffi,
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
 vg_mlkem768_check_ek_ffi,
 vg_mlkem768_encaps_ffi,
 vg_mlkem768_encaps_h_ffi,
 vg_x25519_base_ffi,
 vg_x25519_exchange_ffi,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms XWingApi.encapsulate

/-- info: rind.x86_64.witness.xwingApi.decapsulate witnesses rind.x86_64.XWingApi.decapsulate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check = Aeneas.Std.Result.ok none,
 ∃ o, low.x86_64.mlkem768_vg.KeyPair.check = Aeneas.Std.Result.ok o,
 ∃ o,
   low.x86_64.mlkem768_vg.Encaps.check =
     Aeneas.Std.Result.ok
       o]; additional axioms: [rind.x86_64.curve25519_x25519base_alt_spec_generated,
 rind.x86_64.curve25519_x25519base_spec_generated,
 rind.x86_64.mlkem_tobytes_generated,
 rind.x86_64.mlkem_tomont_generated,
 rind.x86_64.vg_mlkem768_keygen_ffi,
 rind.x86_64.vg_x25519_base_ffi] -/
#guard_msgs in
#check_witness XWingApi.decapsulate using witness.xwingApi.decapsulate with [
  rind.x86_64.curve25519_x25519base_alt_spec_generated, rind.x86_64.curve25519_x25519base_spec_generated,
  rind.x86_64.mlkem_tobytes_generated, rind.x86_64.mlkem_tomont_generated, rind.x86_64.vg_mlkem768_keygen_ffi,
  rind.x86_64.vg_x25519_base_ffi]

/-- info: 'rind.x86_64.XWingApi.decapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_x25519_ffi,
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
 vg_mlkem768_decaps_ffi,
 vg_x25519_exchange_ffi,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms XWingApi.decapsulate

/-- info: rind.x86_64.witness.xwingApi.fromSeed witnesses rind.x86_64.XWingApi.from_seed; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ o, low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok o,
 ∃ o, low.x86_64.mlkem768_vg.KeyPair.check = Aeneas.Std.Result.ok o,
 ∃ o, low.x86_64.mlkem768_vg.Encaps.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness XWingApi.from_seed using witness.xwingApi.fromSeed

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
 vg_mlkem768_keygen_ffi,
 vg_x25519_base_ffi,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms XWingApi.from_seed

/-- info: rind.x86_64.witness.xwingApi.parse witnesses rind.x86_64.XWingApi.parse_encapsulation_key; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ o, low.x86_64.mlkem768_vg.Encaps.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness XWingApi.parse_encapsulation_key using witness.xwingApi.parse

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
 vg_mlkem768_check_ek_ffi,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms XWingApi.parse_encapsulation_key

/-- info: rind.x86_64.witness.xwingApi.fromSeed witnesses rind.x86_64.XWingApi.from_seed_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ o, low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok o,
 ∃ o, low.x86_64.mlkem768_vg.KeyPair.check = Aeneas.Std.Result.ok o,
 ∃ o, low.x86_64.mlkem768_vg.Encaps.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness XWingApi.from_seed_panic_free using witness.xwingApi.fromSeed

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
 vg_mlkem768_keygen_ffi,
 vg_x25519_base_ffi,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms XWingApi.from_seed_panic_free

/-- info: rind.x86_64.witness.xwingApi.parse witnesses rind.x86_64.XWingApi.encapsulation_key_new_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ o, low.x86_64.mlkem768_vg.Encaps.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness XWingApi.encapsulation_key_new_panic_free using witness.xwingApi.parse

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
 vg_mlkem768_check_ek_ffi,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms XWingApi.encapsulation_key_new_panic_free

/-- info: rind.x86_64.witness.xwingApi.decapsulate witnesses rind.x86_64.XWingApi.decapsulate_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check = Aeneas.Std.Result.ok none,
 ∃ o, low.x86_64.mlkem768_vg.KeyPair.check = Aeneas.Std.Result.ok o,
 ∃ o,
   low.x86_64.mlkem768_vg.Encaps.check =
     Aeneas.Std.Result.ok
       o]; additional axioms: [rind.x86_64.curve25519_x25519base_alt_spec_generated,
 rind.x86_64.curve25519_x25519base_spec_generated,
 rind.x86_64.mlkem_tobytes_generated,
 rind.x86_64.mlkem_tomont_generated,
 rind.x86_64.vg_mlkem768_keygen_ffi,
 rind.x86_64.vg_x25519_base_ffi] -/
#guard_msgs in
#check_witness XWingApi.decapsulate_panic_free using witness.xwingApi.decapsulate with [
  rind.x86_64.curve25519_x25519base_alt_spec_generated, rind.x86_64.curve25519_x25519base_spec_generated,
  rind.x86_64.mlkem_tobytes_generated, rind.x86_64.mlkem_tomont_generated, rind.x86_64.vg_mlkem768_keygen_ffi,
  rind.x86_64.vg_x25519_base_ffi]

/-- info: 'rind.x86_64.XWingApi.decapsulate_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_x25519_ffi,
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
 vg_mlkem768_decaps_ffi,
 vg_x25519_exchange_ffi,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms XWingApi.decapsulate_panic_free

/-- info: rind.x86_64.witness.assembly.ntt_ct witnesses rind.x86_64.MlDsaCt.ntt_ct; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaCt.ntt_ct using witness.assembly.ntt_ct

/-- info: 'rind.x86_64.MlDsaCt.ntt_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaCt.ntt_ct

/-- info: rind.x86_64.witness.assembly.intt_ct witnesses rind.x86_64.MlDsaCt.intt_ct; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaCt.intt_ct using witness.assembly.intt_ct

/-- info: 'rind.x86_64.MlDsaCt.intt_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaCt.intt_ct

/-- info: rind.x86_64.witness.assembly.reduce_ct witnesses rind.x86_64.MlDsaCt.reduce_ct; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaCt.reduce_ct using witness.assembly.reduce_ct

/-- info: 'rind.x86_64.MlDsaCt.reduce_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaCt.reduce_ct

/-- info: rind.x86_64.witness.assembly.pointwise_ct witnesses rind.x86_64.MlDsaCt.pointwise_ct; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaCt.pointwise_ct using witness.assembly.pointwise_ct

/-- info: 'rind.x86_64.MlDsaCt.pointwise_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaCt.pointwise_ct

/-- info: rind.x86_64.witness.assembly.pointwise_acc_l4_ct witnesses rind.x86_64.MlDsaCt.pointwise_acc_l4_ct; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaCt.pointwise_acc_l4_ct using witness.assembly.pointwise_acc_l4_ct

/-- info: 'rind.x86_64.MlDsaCt.pointwise_acc_l4_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaCt.pointwise_acc_l4_ct

/-- info: rind.x86_64.witness.assembly.pointwise_acc_l5_ct witnesses rind.x86_64.MlDsaCt.pointwise_acc_l5_ct; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaCt.pointwise_acc_l5_ct using witness.assembly.pointwise_acc_l5_ct

/-- info: 'rind.x86_64.MlDsaCt.pointwise_acc_l5_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaCt.pointwise_acc_l5_ct

/-- info: rind.x86_64.witness.assembly.pointwise_acc_l7_ct witnesses rind.x86_64.MlDsaCt.pointwise_acc_l7_ct; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaCt.pointwise_acc_l7_ct using witness.assembly.pointwise_acc_l7_ct

/-- info: 'rind.x86_64.MlDsaCt.pointwise_acc_l7_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaCt.pointwise_acc_l7_ct

/-- info: rind.x86_64.witness.mlDsa.decompose32 witnesses rind.x86_64.MlDsaRoutines.decompose32_spec; outside facts: [∃ o,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness MlDsaRoutines.decompose32_spec using witness.mlDsa.decompose32

/-- info: 'rind.x86_64.MlDsaRoutines.decompose32_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_decompose_32_generated] -/
#guard_msgs in
#print axioms MlDsaRoutines.decompose32_spec

/-- info: rind.x86_64.witness.mlDsa.decompose88 witnesses rind.x86_64.MlDsaRoutines.decompose88_spec; outside facts: [∃ o,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness MlDsaRoutines.decompose88_spec using witness.mlDsa.decompose88

/-- info: 'rind.x86_64.MlDsaRoutines.decompose88_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_decompose_88_generated] -/
#guard_msgs in
#print axioms MlDsaRoutines.decompose88_spec

/-- info: rind.x86_64.witness.mlDsa.useHint32 witnesses rind.x86_64.MlDsaRoutines.useHint32_spec; outside facts: [∃ o,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness MlDsaRoutines.useHint32_spec using witness.mlDsa.useHint32

/-- info: 'rind.x86_64.MlDsaRoutines.useHint32_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_poly_use_hint_32_generated] -/
#guard_msgs in
#print axioms MlDsaRoutines.useHint32_spec

/-- info: rind.x86_64.witness.mlDsa.useHint88 witnesses rind.x86_64.MlDsaRoutines.useHint88_spec; outside facts: [∃ o,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness MlDsaRoutines.useHint88_spec using witness.mlDsa.useHint88

/-- info: 'rind.x86_64.MlDsaRoutines.useHint88_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_poly_use_hint_88_generated] -/
#guard_msgs in
#print axioms MlDsaRoutines.useHint88_spec

/-- info: rind.x86_64.witness.mlDsa.pointwiseAcc witnesses rind.x86_64.MlDsaRoutines.pointwiseAcc_spec; outside facts: [∃ o,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness MlDsaRoutines.pointwiseAcc_spec using witness.mlDsa.pointwiseAcc

/-- info: 'rind.x86_64.MlDsaRoutines.pointwiseAcc_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaRoutines.pointwiseAcc_spec

/-- info: rind.x86_64.witness.mlDsa.rejUniformTable witnesses rind.x86_64.MlDsaRoutines.rej_uniform_table_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaRoutines.rej_uniform_table_spec using witness.mlDsa.rejUniformTable

/-- info: 'rind.x86_64.MlDsaRoutines.rej_uniform_table_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaRoutines.rej_uniform_table_spec

/-- info: rind.x86_64.witness.dsa.keygen44 witnesses rind.x86_64.MlDsaKeygen.keygen_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaKeygen.keygen_44 using witness.dsa.keygen44

/-- info: 'rind.x86_64.MlDsaKeygen.keygen_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaKeygen.keygen_44

/-- info: rind.x86_64.witness.dsa.keygen65 witnesses rind.x86_64.MlDsaKeygen.keygen_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaKeygen.keygen_65 using witness.dsa.keygen65

/-- info: 'rind.x86_64.MlDsaKeygen.keygen_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaKeygen.keygen_65

/-- info: rind.x86_64.witness.dsa.keygen87 witnesses rind.x86_64.MlDsaKeygen.keygen_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaKeygen.keygen_87 using witness.dsa.keygen87

/-- info: 'rind.x86_64.MlDsaKeygen.keygen_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaKeygen.keygen_87

/-- info: rind.x86_64.witness.dsa.seeded44 witnesses rind.x86_64.MlDsaKeyPair.from_seed_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_44 using witness.dsa.seeded44

/-- info: 'rind.x86_64.MlDsaKeyPair.from_seed_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_44

/-- info: rind.x86_64.witness.dsa.seeded65 witnesses rind.x86_64.MlDsaKeyPair.from_seed_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_65 using witness.dsa.seeded65

/-- info: 'rind.x86_64.MlDsaKeyPair.from_seed_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_65

/-- info: rind.x86_64.witness.dsa.seeded87 witnesses rind.x86_64.MlDsaKeyPair.from_seed_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_87 using witness.dsa.seeded87

/-- info: 'rind.x86_64.MlDsaKeyPair.from_seed_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_87

/-- info: rind.x86_64.witness.dsa.generateExact44 witnesses rind.x86_64.MlDsaKeyPair.generate_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_44 using witness.dsa.generateExact44

/-- info: 'rind.x86_64.MlDsaKeyPair.generate_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_44

/-- info: rind.x86_64.witness.dsa.generateExact65 witnesses rind.x86_64.MlDsaKeyPair.generate_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_65 using witness.dsa.generateExact65

/-- info: 'rind.x86_64.MlDsaKeyPair.generate_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_65

/-- info: rind.x86_64.witness.dsa.generateExact87 witnesses rind.x86_64.MlDsaKeyPair.generate_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_87 using witness.dsa.generateExact87

/-- info: 'rind.x86_64.MlDsaKeyPair.generate_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_87

/-- info: rind.x86_64.witness.dsa.fromSeed44 witnesses rind.x86_64.MlDsaKeyPair.from_seed_44_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_44_returns using witness.dsa.fromSeed44

/-- info: 'rind.x86_64.MlDsaKeyPair.from_seed_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_44_returns

/-- info: rind.x86_64.witness.dsa.fromSeed65 witnesses rind.x86_64.MlDsaKeyPair.from_seed_65_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_65_returns using witness.dsa.fromSeed65

/-- info: 'rind.x86_64.MlDsaKeyPair.from_seed_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_65_returns

/-- info: rind.x86_64.witness.dsa.fromSeed87 witnesses rind.x86_64.MlDsaKeyPair.from_seed_87_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_87_returns using witness.dsa.fromSeed87

/-- info: 'rind.x86_64.MlDsaKeyPair.from_seed_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_87_returns

/-- info: rind.x86_64.witness.dsa.generate44 witnesses rind.x86_64.MlDsaKeyPair.generate_44_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_44_returns using witness.dsa.generate44

/-- info: 'rind.x86_64.MlDsaKeyPair.generate_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_44_returns

/-- info: rind.x86_64.witness.dsa.generate65 witnesses rind.x86_64.MlDsaKeyPair.generate_65_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_65_returns using witness.dsa.generate65

/-- info: 'rind.x86_64.MlDsaKeyPair.generate_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_65_returns

/-- info: rind.x86_64.witness.dsa.generate87 witnesses rind.x86_64.MlDsaKeyPair.generate_87_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_87_returns using witness.dsa.generate87

/-- info: 'rind.x86_64.MlDsaKeyPair.generate_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_87_returns

/-- info: rind.x86_64.witness.dsa.loadSecret44 witnesses rind.x86_64.MlDsaLoad.from_secret_key_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_44 using witness.dsa.loadSecret44

/-- info: 'rind.x86_64.MlDsaLoad.from_secret_key_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_44

/-- info: rind.x86_64.witness.dsa.loadSecret65 witnesses rind.x86_64.MlDsaLoad.from_secret_key_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_65 using witness.dsa.loadSecret65

/-- info: 'rind.x86_64.MlDsaLoad.from_secret_key_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_65

/-- info: rind.x86_64.witness.dsa.loadSecret87 witnesses rind.x86_64.MlDsaLoad.from_secret_key_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_87 using witness.dsa.loadSecret87

/-- info: 'rind.x86_64.MlDsaLoad.from_secret_key_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_87

/-- info: rind.x86_64.witness.dsa.fromSecret44 witnesses rind.x86_64.MlDsaLoad.from_secret_key_44_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_44_returns using witness.dsa.fromSecret44

/-- info: 'rind.x86_64.MlDsaLoad.from_secret_key_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_44_returns

/-- info: rind.x86_64.witness.dsa.fromSecret65 witnesses rind.x86_64.MlDsaLoad.from_secret_key_65_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_65_returns using witness.dsa.fromSecret65

/-- info: 'rind.x86_64.MlDsaLoad.from_secret_key_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_65_returns

/-- info: rind.x86_64.witness.dsa.fromSecret87 witnesses rind.x86_64.MlDsaLoad.from_secret_key_87_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_87_returns using witness.dsa.fromSecret87

/-- info: 'rind.x86_64.MlDsaLoad.from_secret_key_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_87_returns

/-- info: rind.x86_64.witness.dsa.loadsKey witnesses rind.x86_64.MlDsaLoad.keyGen_loads; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaLoad.keyGen_loads using witness.dsa.loadsKey

/-- info: 'rind.x86_64.MlDsaLoad.keyGen_loads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaLoad.keyGen_loads

/-- info: rind.witness.derMlDsa witnesses rind.der.decodeMlDsa_der; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.decodeMlDsa_der using rind.witness.derMlDsa

/-- info: 'rind.der.decodeMlDsa_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.decodeMlDsa_der

/-- info: rind.witness.derWithOid witnesses rind.der.ml_dsa_decode_pkcs8_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.ml_dsa_decode_pkcs8_spec using rind.witness.derWithOid

/-- info: 'rind.der.ml_dsa_decode_pkcs8_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.ml_dsa_decode_pkcs8_spec

/-- info: rind.x86_64.witness.dsa.wrongLength witnesses rind.x86_64.MlDsaStream.wrong_length; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlDsaStream.wrong_length using witness.dsa.wrongLength

/-- info: 'rind.x86_64.MlDsaStream.wrong_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaStream.wrong_length

/-- info: rind.x86_64.witness.dsa.streamSign witnesses rind.x86_64.MlDsaStream.sign_mu; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaStream.sign_mu using witness.dsa.streamSign

/-- info: 'rind.x86_64.MlDsaStream.sign_mu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaStream.sign_mu

/-- info: rind.x86_64.witness.dsa.streamVerify witnesses rind.x86_64.MlDsaStream.verify_mu; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaStream.verify_mu using witness.dsa.streamVerify

/-- info: 'rind.x86_64.MlDsaStream.verify_mu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaStream.verify_mu

/-- info: rind.x86_64.witness.dsa.streamSignEq witnesses rind.x86_64.MlDsaStream.sign_eq; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaStream.sign_eq using witness.dsa.streamSignEq

/-- info: 'rind.x86_64.MlDsaStream.sign_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaStream.sign_eq

/-- info: rind.x86_64.witness.dsa.streamEq witnesses rind.x86_64.MlDsaStream.verify_eq; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaStream.verify_eq using witness.dsa.streamEq

/-- info: 'rind.x86_64.MlDsaStream.verify_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaStream.verify_eq

/-- info: rind.x86_64.witness.dsa.pkcs44 witnesses rind.x86_64.MlDsaPkcs8.from_pkcs8_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaPkcs8.from_pkcs8_44 using witness.dsa.pkcs44

/-- info: 'rind.x86_64.MlDsaPkcs8.from_pkcs8_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaPkcs8.from_pkcs8_44

/-- info: rind.x86_64.witness.dsa.pkcs65 witnesses rind.x86_64.MlDsaPkcs8.from_pkcs8_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaPkcs8.from_pkcs8_65 using witness.dsa.pkcs65

/-- info: 'rind.x86_64.MlDsaPkcs8.from_pkcs8_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaPkcs8.from_pkcs8_65

/-- info: rind.x86_64.witness.dsa.pkcs87 witnesses rind.x86_64.MlDsaPkcs8.from_pkcs8_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaPkcs8.from_pkcs8_87 using witness.dsa.pkcs87

/-- info: 'rind.x86_64.MlDsaPkcs8.from_pkcs8_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaPkcs8.from_pkcs8_87

/-- info: rind.witness.derWithOid witnesses rind.der.ml_dsa_decode_spki_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.ml_dsa_decode_spki_spec using rind.witness.derWithOid

/-- info: 'rind.der.ml_dsa_decode_spki_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.ml_dsa_decode_spki_spec

/-- info: rind.witness.derDecodeSpki witnesses rind.der.decodeSpki_der; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.decodeSpki_der using rind.witness.derDecodeSpki

/-- info: 'rind.der.decodeSpki_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.decodeSpki_der

/-- info: rind.x86_64.witness.dsa.spki44 witnesses rind.x86_64.MlDsaSpki.from_spki_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaSpki.from_spki_44 using witness.dsa.spki44

/-- info: 'rind.x86_64.MlDsaSpki.from_spki_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSpki.from_spki_44

/-- info: rind.x86_64.witness.dsa.spki65 witnesses rind.x86_64.MlDsaSpki.from_spki_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaSpki.from_spki_65 using witness.dsa.spki65

/-- info: 'rind.x86_64.MlDsaSpki.from_spki_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSpki.from_spki_65

/-- info: rind.x86_64.witness.dsa.spki87 witnesses rind.x86_64.MlDsaSpki.from_spki_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaSpki.from_spki_87 using witness.dsa.spki87

/-- info: 'rind.x86_64.MlDsaSpki.from_spki_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSpki.from_spki_87

/-- info: rind.x86_64.witness.dsa.loadsDer witnesses rind.x86_64.MlDsaSpki.loads_der; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaSpki.loads_der using witness.dsa.loadsDer

/-- info: 'rind.x86_64.MlDsaSpki.loads_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaSpki.loads_der

/-- info: rind.x86_64.witness.dsa.holdsVerifies witnesses rind.x86_64.MlDsaSpki.holds_verifies; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaSpki.holds_verifies using witness.dsa.holdsVerifies

/-- info: 'rind.x86_64.MlDsaSpki.holds_verifies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaSpki.holds_verifies

/-- info: rind.x86_64.witness.dsa.signMuExact44 witnesses rind.x86_64.MlDsaSignFips.sign_mu_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_44 using witness.dsa.signMuExact44

/-- info: 'rind.x86_64.MlDsaSignFips.sign_mu_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_44

/-- info: rind.x86_64.witness.dsa.signMuExact65 witnesses rind.x86_64.MlDsaSignFips.sign_mu_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_65 using witness.dsa.signMuExact65

/-- info: 'rind.x86_64.MlDsaSignFips.sign_mu_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_65

/-- info: rind.x86_64.witness.dsa.signMuExact87 witnesses rind.x86_64.MlDsaSignFips.sign_mu_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_87 using witness.dsa.signMuExact87

/-- info: 'rind.x86_64.MlDsaSignFips.sign_mu_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_87

/-- info: rind.x86_64.witness.dsa.signMuReturns44 witnesses rind.x86_64.MlDsaSignFips.sign_mu_44_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_44_returns using witness.dsa.signMuReturns44

/-- info: 'rind.x86_64.MlDsaSignFips.sign_mu_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_44_returns

/-- info: rind.x86_64.witness.dsa.signMuReturns65 witnesses rind.x86_64.MlDsaSignFips.sign_mu_65_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_65_returns using witness.dsa.signMuReturns65

/-- info: 'rind.x86_64.MlDsaSignFips.sign_mu_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_65_returns

/-- info: rind.x86_64.witness.dsa.signMuReturns87 witnesses rind.x86_64.MlDsaSignFips.sign_mu_87_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_87_returns using witness.dsa.signMuReturns87

/-- info: 'rind.x86_64.MlDsaSignFips.sign_mu_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_87_returns

/-- info: rind.x86_64.witness.dsa.signContext44 witnesses rind.x86_64.MlDsaSignApi.sign_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_44 using witness.dsa.signContext44

/-- info: 'rind.x86_64.MlDsaSignApi.sign_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_44

/-- info: rind.x86_64.witness.dsa.signContext65 witnesses rind.x86_64.MlDsaSignApi.sign_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_65 using witness.dsa.signContext65

/-- info: 'rind.x86_64.MlDsaSignApi.sign_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_65

/-- info: rind.x86_64.witness.dsa.signContext87 witnesses rind.x86_64.MlDsaSignApi.sign_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_87 using witness.dsa.signContext87

/-- info: 'rind.x86_64.MlDsaSignApi.sign_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_87

/-- info: rind.x86_64.witness.dsa.signReturns44 witnesses rind.x86_64.MlDsaSignApi.sign_44_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_44_returns using witness.dsa.signReturns44

/-- info: 'rind.x86_64.MlDsaSignApi.sign_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_44_returns

/-- info: rind.x86_64.witness.dsa.signReturns65 witnesses rind.x86_64.MlDsaSignApi.sign_65_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_65_returns using witness.dsa.signReturns65

/-- info: 'rind.x86_64.MlDsaSignApi.sign_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_65_returns

/-- info: rind.x86_64.witness.dsa.signReturns87 witnesses rind.x86_64.MlDsaSignApi.sign_87_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_87_returns using witness.dsa.signReturns87

/-- info: 'rind.x86_64.MlDsaSignApi.sign_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_87_returns

/-- info: rind.x86_64.witness.dsa.verifyMu44 witnesses rind.x86_64.MlDsaVerifyFips.verify_mu_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_mu_44 using witness.dsa.verifyMu44

/-- info: 'rind.x86_64.MlDsaVerifyFips.verify_mu_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_mu_44

/-- info: rind.x86_64.witness.dsa.verifyMu65 witnesses rind.x86_64.MlDsaVerifyFips.verify_mu_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_mu_65 using witness.dsa.verifyMu65

/-- info: 'rind.x86_64.MlDsaVerifyFips.verify_mu_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_mu_65

/-- info: rind.x86_64.witness.dsa.verifyMu87 witnesses rind.x86_64.MlDsaVerifyFips.verify_mu_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_mu_87 using witness.dsa.verifyMu87

/-- info: 'rind.x86_64.MlDsaVerifyFips.verify_mu_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_mu_87

/-- info: rind.x86_64.witness.dsa.internal44 witnesses rind.x86_64.MlDsaVerifyFips.verify_internal_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_44 using witness.dsa.internal44

/-- info: 'rind.x86_64.MlDsaVerifyFips.verify_internal_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_44

/-- info: rind.x86_64.witness.dsa.internalReturns44 witnesses rind.x86_64.MlDsaVerifyFips.verify_internal_44_returns; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_44_returns using witness.dsa.internalReturns44

/-- info: 'rind.x86_64.MlDsaVerifyFips.verify_internal_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_44_returns

/-- info: rind.x86_64.witness.dsa.internal65 witnesses rind.x86_64.MlDsaVerifyFips.verify_internal_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_65 using witness.dsa.internal65

/-- info: 'rind.x86_64.MlDsaVerifyFips.verify_internal_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_65

/-- info: rind.x86_64.witness.dsa.internalReturns65 witnesses rind.x86_64.MlDsaVerifyFips.verify_internal_65_returns; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_65_returns using witness.dsa.internalReturns65

/-- info: 'rind.x86_64.MlDsaVerifyFips.verify_internal_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_65_returns

/-- info: rind.x86_64.witness.dsa.internal87 witnesses rind.x86_64.MlDsaVerifyFips.verify_internal_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_87 using witness.dsa.internal87

/-- info: 'rind.x86_64.MlDsaVerifyFips.verify_internal_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_87

/-- info: rind.x86_64.witness.dsa.internalReturns87 witnesses rind.x86_64.MlDsaVerifyFips.verify_internal_87_returns; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_87_returns using witness.dsa.internalReturns87

/-- info: 'rind.x86_64.MlDsaVerifyFips.verify_internal_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_87_returns

/-- info: rind.x86_64.witness.dsa.verify44 witnesses rind.x86_64.MlDsaApi.verify_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_44 using witness.dsa.verify44

/-- info: 'rind.x86_64.MlDsaApi.verify_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaApi.verify_44

/-- info: rind.x86_64.witness.dsa.verifyReturns44 witnesses rind.x86_64.MlDsaApi.verify_44_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_44_returns using witness.dsa.verifyReturns44

/-- info: 'rind.x86_64.MlDsaApi.verify_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaApi.verify_44_returns

/-- info: rind.x86_64.witness.dsa.verify65 witnesses rind.x86_64.MlDsaApi.verify_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_65 using witness.dsa.verify65

/-- info: 'rind.x86_64.MlDsaApi.verify_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaApi.verify_65

/-- info: rind.x86_64.witness.dsa.verifyReturns65 witnesses rind.x86_64.MlDsaApi.verify_65_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_65_returns using witness.dsa.verifyReturns65

/-- info: 'rind.x86_64.MlDsaApi.verify_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaApi.verify_65_returns

/-- info: rind.x86_64.witness.dsa.verify87 witnesses rind.x86_64.MlDsaApi.verify_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_87 using witness.dsa.verify87

/-- info: 'rind.x86_64.MlDsaApi.verify_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaApi.verify_87

/-- info: rind.x86_64.witness.dsa.verifyReturns87 witnesses rind.x86_64.MlDsaApi.verify_87_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_87_returns using witness.dsa.verifyReturns87

/-- info: 'rind.x86_64.MlDsaApi.verify_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms MlDsaApi.verify_87_returns

/-- info: rind.x86_64.witness.dsa.newKey witnesses rind.x86_64.MlDsaApi.new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.new_spec using witness.dsa.newKey

/-- info: 'rind.x86_64.MlDsaApi.new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaApi.new_spec

/-- info: rind.x86_64.witness.slh.verify witnesses rind.x86_64.SlhDsaApi.api_verify_spec; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p) ∧
   ∃ t, low.x86_64.cpu.HaveSha256.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness SlhDsaApi.api_verify_spec using witness.slh.verify

/-- info: 'rind.x86_64.SlhDsaApi.api_verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.sha256x8] -/
#guard_msgs in
#print axioms SlhDsaApi.api_verify_spec

/-- info: rind.x86_64.witness.slh.sign witnesses rind.x86_64.SlhDsaSign.api_sign_spec; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p) ∧
   ∃ t, low.x86_64.cpu.HaveSha256.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 16#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness SlhDsaSign.api_sign_spec using witness.slh.sign

/-- info: 'rind.x86_64.SlhDsaSign.api_sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.sha256x8] -/
#guard_msgs in
#print axioms SlhDsaSign.api_sign_spec

/-- info: rind.x86_64.witness.slh.generate witnesses rind.x86_64.SlhDsaSign.api_generate_spec; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p) ∧
   ∃ t, low.x86_64.cpu.HaveSha256.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 48#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness SlhDsaSign.api_generate_spec using witness.slh.generate

/-- info: 'rind.x86_64.SlhDsaSign.api_generate_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.sha256x8] -/
#guard_msgs in
#print axioms SlhDsaSign.api_generate_spec

/-- info: rind.x86_64.witness.slh.load witnesses rind.x86_64.SlhDsaSign.from_secret_key_spec; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p) ∧
   ∃ t, low.x86_64.cpu.HaveSha256.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness SlhDsaSign.from_secret_key_spec using witness.slh.load

/-- info: 'rind.x86_64.SlhDsaSign.from_secret_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.sha256x8] -/
#guard_msgs in
#print axioms SlhDsaSign.from_secret_key_spec

/-- info: rind.x86_64.witness.slh.pkcs8 witnesses rind.x86_64.SlhDsaSign.pkcs8_panic_free; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p) ∧
   ∃ t, low.x86_64.cpu.HaveSha256.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs (whitespace := lax) in
#check_witness SlhDsaSign.pkcs8_panic_free using witness.slh.pkcs8

/-- info: 'rind.x86_64.SlhDsaSign.pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.sha256x8] -/
#guard_msgs (whitespace := lax) in
#print axioms SlhDsaSign.pkcs8_panic_free

/-- info: rind.x86_64.witness.slh.spki witnesses rind.x86_64.SlhDsaSign.spki_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness SlhDsaSign.spki_panic_free using witness.slh.spki

/-- info: 'rind.x86_64.SlhDsaSign.spki_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SlhDsaSign.spki_panic_free

/-- info: rind.x86_64.witness.slh.newKey witnesses rind.x86_64.SlhDsaSign.new_panic_free; outside facts: [] -/
#guard_msgs (whitespace := lax) in
#check_witness SlhDsaSign.new_panic_free using witness.slh.newKey

/-- info: 'rind.x86_64.SlhDsaSign.new_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SlhDsaSign.new_panic_free

/-! Panic freedom: each hostile-input entry point's `PanicFree` corollary,
which rests on its total-correctness theorem's axioms and nothing more. -/

/-- info: rind.x86_64.witness.p256FromScalar witnesses rind.x86_64.p256_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p256_from_pkcs8_panic_free using witness.p256FromScalar

/-- info: 'rind.x86_64.p256_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 vg_p256_public_key_ffi,
 sysv_x86_64_call.affine,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms p256_from_pkcs8_panic_free

/-- info: rind.x86_64.witness.p256FromScalar witnesses rind.x86_64.p256_from_sec1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p256_from_sec1_panic_free using witness.p256FromScalar

/-- info: 'rind.x86_64.p256_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 vg_p256_public_key_ffi,
 sysv_x86_64_call.affine,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms p256_from_sec1_panic_free

/-- info: rind.x86_64.witness.p384FromScalar witnesses rind.x86_64.p384_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p384_from_pkcs8_panic_free using witness.p384FromScalar

/-- info: 'rind.x86_64.p384_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_ffi,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.mixadd] -/
#guard_msgs in
#print axioms p384_from_pkcs8_panic_free

/-- info: rind.x86_64.witness.p384FromScalar witnesses rind.x86_64.p384_from_sec1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p384_from_sec1_panic_free using witness.p384FromScalar

/-- info: 'rind.x86_64.p384_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_ffi,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.mixadd] -/
#guard_msgs in
#print axioms p384_from_sec1_panic_free

/-- info: rind.x86_64.witness.p521FromScalar witnesses rind.x86_64.p521_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p521_from_pkcs8_panic_free using witness.p521FromScalar

/-- info: 'rind.x86_64.p521_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p521_jmixadd_spec_generated,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms p521_from_pkcs8_panic_free

/-- info: rind.x86_64.witness.p521FromScalar witnesses rind.x86_64.p521_from_sec1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p521_from_sec1_panic_free using witness.p521FromScalar

/-- info: 'rind.x86_64.p521_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p521_jmixadd_spec_generated,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms p521_from_sec1_panic_free

/-- info: rind.x86_64.witness.anyKeyLoad witnesses rind.x86_64.anyKey.from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 build.isLinuxGnu = Aeneas.Std.Result.ok true,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p) ∧
   ∃ t, low.x86_64.cpu.HaveSha256.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ p,
       low.x86_64.sha512.path =
         Aeneas.Std.Result.ok
           p] -/
#guard_msgs (whitespace := lax) in
#check_witness anyKey.from_pkcs8_panic_free using witness.anyKeyLoad

/-- info: 'rind.x86_64.anyKey.from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_add_p384_spec_generated,
 bignum_add_p521_spec_generated,
 bignum_bitsize_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_emontredc_8n_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_kmul_16_32_unchecked_spec_generated,
 bignum_kmul_32_64_unchecked_spec_generated,
 bignum_ksqr_16_32_unchecked_spec_generated,
 bignum_ksqr_32_64_unchecked_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_montifier_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montredc_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mul_unchecked_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 ct_compare_bytes_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated,
 rsa_vg_precompute_ffi,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 vg_ed25519_key_pair_ffi,
 vg_p256_public_key_ffi,
 vg_p384_public_key_ffi,
 word_recip_spec_generated,
 sysv_x86_64_call.affine,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mixadd,
 sysv_x86_64_call.mldsa,
 sysv_x86_64_call.rsamont,
 sysv_x86_64_call.sha256x8] -/
#guard_msgs (whitespace := lax) in
#print axioms anyKey.from_pkcs8_panic_free

/-- info: rind.x86_64.witness.p256EcdsaLoad witnesses rind.x86_64.p256_ecdsa_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p256_ecdsa_from_pkcs8_panic_free using witness.p256EcdsaLoad

/-- info: 'rind.x86_64.p256_ecdsa_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 vg_p256_public_key_ffi,
 sysv_x86_64_call.affine,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms p256_ecdsa_from_pkcs8_panic_free

/-- info: rind.x86_64.witness.p256EcdsaLoad witnesses rind.x86_64.p256_ecdsa_from_sec1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p256_ecdsa_from_sec1_panic_free using witness.p256EcdsaLoad

/-- info: 'rind.x86_64.p256_ecdsa_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 vg_p256_public_key_ffi,
 sysv_x86_64_call.affine,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms p256_ecdsa_from_sec1_panic_free

/-- info: rind.x86_64.witness.p384EcdsaLoad witnesses rind.x86_64.p384_ecdsa_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p384_ecdsa_from_pkcs8_panic_free using witness.p384EcdsaLoad

/-- info: 'rind.x86_64.p384_ecdsa_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_ffi,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.mixadd] -/
#guard_msgs in
#print axioms p384_ecdsa_from_pkcs8_panic_free

/-- info: rind.x86_64.witness.p384EcdsaLoad witnesses rind.x86_64.p384_ecdsa_from_sec1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p384_ecdsa_from_sec1_panic_free using witness.p384EcdsaLoad

/-- info: 'rind.x86_64.p384_ecdsa_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_ffi,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.mixadd] -/
#guard_msgs in
#print axioms p384_ecdsa_from_sec1_panic_free

/-- info: rind.x86_64.witness.p521EcdsaLoad witnesses rind.x86_64.p521_ecdsa_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p521_ecdsa_from_pkcs8_panic_free using witness.p521EcdsaLoad

/-- info: 'rind.x86_64.p521_ecdsa_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p521_jmixadd_spec_generated,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms p521_ecdsa_from_pkcs8_panic_free

/-- info: rind.x86_64.witness.p521EcdsaLoad witnesses rind.x86_64.p521_ecdsa_from_sec1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p521_ecdsa_from_sec1_panic_free using witness.p521EcdsaLoad

/-- info: 'rind.x86_64.p521_ecdsa_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p521_jmixadd_spec_generated,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms p521_ecdsa_from_sec1_panic_free

/-- info: rind.x86_64.witness.p256EcdsaNew witnesses rind.x86_64.p256_ecdsa_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p256_ecdsa_verify_panic_free using witness.p256EcdsaNew

/-- info: 'rind.x86_64.p256_ecdsa_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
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
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 vg_p256_verify_ffi,
 sysv_x86_64_call.mixadd] -/
#guard_msgs in
#print axioms p256_ecdsa_verify_panic_free

/-- info: rind.x86_64.witness.p256EcdsaNew witnesses rind.x86_64.p256_ecdsa_verify_asn1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p256_ecdsa_verify_asn1_panic_free using witness.p256EcdsaNew

/-- info: 'rind.x86_64.p256_ecdsa_verify_asn1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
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
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 vg_p256_verify_ffi,
 sysv_x86_64_call.mixadd] -/
#guard_msgs in
#print axioms p256_ecdsa_verify_asn1_panic_free

/-- info: rind.x86_64.witness.p384EcdsaNew witnesses rind.x86_64.p384_ecdsa_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p384_ecdsa_verify_panic_free using witness.p384EcdsaNew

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
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 vg_p384_verify_ffi,
 sysv_x86_64_call.mixadd] -/
#guard_msgs in
#print axioms p384_ecdsa_verify_panic_free

/-- info: rind.x86_64.witness.p384EcdsaNew witnesses rind.x86_64.p384_ecdsa_verify_asn1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p384_ecdsa_verify_asn1_panic_free using witness.p384EcdsaNew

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
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 vg_p384_verify_ffi,
 sysv_x86_64_call.mixadd] -/
#guard_msgs in
#print axioms p384_ecdsa_verify_asn1_panic_free

/-- info: rind.x86_64.witness.p521EcdsaNew witnesses rind.x86_64.p521_ecdsa_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p521_ecdsa_verify_panic_free using witness.p521EcdsaNew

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
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_verify_panic_free

/-- info: rind.x86_64.witness.p521EcdsaNew witnesses rind.x86_64.p521_ecdsa_verify_asn1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p521_ecdsa_verify_asn1_panic_free using witness.p521EcdsaNew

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
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_verify_asn1_panic_free

/-- info: rind.x86_64.witness.p256EcdsaSha512Safe witnesses rind.x86_64.p256_ecdsa_sha512_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p256_ecdsa_sha512_verify_panic_free using witness.p256EcdsaSha512Safe

/-- info: 'rind.x86_64.p256_ecdsa_sha512_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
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
 compress_avx_spec,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_spec_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 vg_p256_verify_ffi,
 sysv_x86_64_call.mixadd] -/
#guard_msgs in
#print axioms p256_ecdsa_sha512_verify_panic_free

/-- info: rind.x86_64.witness.p256EcdsaSha512Safe witnesses rind.x86_64.p256_ecdsa_sha512_spki_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs (whitespace := lax) in
#check_witness p256_ecdsa_sha512_spki_panic_free using witness.p256EcdsaSha512Safe

/-- info: 'rind.x86_64.p256_ecdsa_sha512_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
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
 compress_avx_spec,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_spec_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 vg_p256_verify_ffi,
 sysv_x86_64_call.mixadd] -/
#guard_msgs (whitespace := lax) in
#print axioms p256_ecdsa_sha512_spki_panic_free

/-- info: rind.x86_64.witness.p384EcdsaSha256Safe witnesses rind.x86_64.p384_ecdsa_sha256_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p384_ecdsa_sha256_verify_panic_free using witness.p384EcdsaSha256Safe

/-- info: 'rind.x86_64.p384_ecdsa_sha256_verify_panic_free' depends on axioms: [propext,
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
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 vg_p384_verify_ffi,
 sysv_x86_64_call.mixadd] -/
#guard_msgs in
#print axioms p384_ecdsa_sha256_verify_panic_free

/-- info: rind.x86_64.witness.p384EcdsaSha256Safe witnesses rind.x86_64.p384_ecdsa_sha256_spki_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p] -/
#guard_msgs (whitespace := lax) in
#check_witness p384_ecdsa_sha256_spki_panic_free using witness.p384EcdsaSha256Safe

/-- info: 'rind.x86_64.p384_ecdsa_sha256_spki_panic_free' depends on axioms: [propext,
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
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 vg_p384_verify_ffi,
 sysv_x86_64_call.mixadd] -/
#guard_msgs (whitespace := lax) in
#print axioms p384_ecdsa_sha256_spki_panic_free

/-- info: rind.x86_64.witness.p384EcdsaNew witnesses rind.x86_64.p384_ecdsa_sha512_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p384_ecdsa_sha512_verify_panic_free using witness.p384EcdsaNew

/-- info: 'rind.x86_64.p384_ecdsa_sha512_verify_panic_free' depends on axioms: [propext,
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
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 vg_p384_verify_ffi,
 sysv_x86_64_call.mixadd] -/
#guard_msgs in
#print axioms p384_ecdsa_sha512_verify_panic_free

/-- info: rind.x86_64.witness.p384EcdsaNew witnesses rind.x86_64.p384_ecdsa_sha512_spki_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs (whitespace := lax) in
#check_witness p384_ecdsa_sha512_spki_panic_free using witness.p384EcdsaNew

/-- info: 'rind.x86_64.p384_ecdsa_sha512_spki_panic_free' depends on axioms: [propext,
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
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 vg_p384_verify_ffi,
 sysv_x86_64_call.mixadd] -/
#guard_msgs (whitespace := lax) in
#print axioms p384_ecdsa_sha512_spki_panic_free

/-- info: rind.x86_64.witness.p521EcdsaSha256Safe witnesses rind.x86_64.p521_ecdsa_sha256_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p521_ecdsa_sha256_verify_panic_free using witness.p521EcdsaSha256Safe

/-- info: 'rind.x86_64.p521_ecdsa_sha256_verify_panic_free' depends on axioms: [propext,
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
 p521_jadd_alt_spec_generated,
 p521_jadd_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_sha256_verify_panic_free

/-- info: rind.x86_64.witness.p521EcdsaSha256Safe witnesses rind.x86_64.p521_ecdsa_sha256_spki_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p] -/
#guard_msgs (whitespace := lax) in
#check_witness p521_ecdsa_sha256_spki_panic_free using witness.p521EcdsaSha256Safe

/-- info: 'rind.x86_64.p521_ecdsa_sha256_spki_panic_free' depends on axioms: [propext,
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
 p521_jadd_alt_spec_generated,
 p521_jadd_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs (whitespace := lax) in
#print axioms p521_ecdsa_sha256_spki_panic_free

/-- info: rind.x86_64.witness.p521EcdsaNew witnesses rind.x86_64.p521_ecdsa_sha384_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p521_ecdsa_sha384_verify_panic_free using witness.p521EcdsaNew

/-- info: 'rind.x86_64.p521_ecdsa_sha384_verify_panic_free' depends on axioms: [propext,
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
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_sha384_verify_panic_free

/-- info: rind.x86_64.witness.p521EcdsaNew witnesses rind.x86_64.p521_ecdsa_sha384_spki_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p] -/
#guard_msgs (whitespace := lax) in
#check_witness p521_ecdsa_sha384_spki_panic_free using witness.p521EcdsaNew

/-- info: 'rind.x86_64.p521_ecdsa_sha384_spki_panic_free' depends on axioms: [propext,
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
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs (whitespace := lax) in
#print axioms p521_ecdsa_sha384_spki_panic_free

/-- info: rind.x86_64.witness.ed25519Parse witnesses rind.x86_64.ed25519_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p,
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness ed25519_verify_panic_free using witness.ed25519Parse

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
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms ed25519_verify_panic_free

/-- info: rind.x86_64.witness.ed25519ParseIfma witnesses rind.x86_64.ed25519_verify_ifma_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness ed25519_verify_ifma_panic_free using witness.ed25519ParseIfma

/-- info: 'rind.x86_64.ed25519_verify_ifma_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_eq_spec_generated,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 vg_ed25519_verify_ffi] -/
#guard_msgs in
#print axioms ed25519_verify_ifma_panic_free

/-- info: rind.x86_64.witness.ed25519ParseAvxIfma witnesses rind.x86_64.ed25519_verify_avx_ifma_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 ∃ t, low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness ed25519_verify_avx_ifma_panic_free using witness.ed25519ParseAvxIfma

/-- info: 'rind.x86_64.ed25519_verify_avx_ifma_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_ed25519_verify_ffi,
 bignum_eq_spec_generated,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated] -/
#guard_msgs in
#print axioms ed25519_verify_avx_ifma_panic_free

/-- info: rind.x86_64.witness.x25519Agree witnesses rind.x86_64.x25519_agree_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness x25519_agree_panic_free using witness.x25519Agree

/-- info: 'rind.x86_64.x25519_agree_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_x25519_ffi,
 bignum_eq_spec_generated,
 curve25519_x25519_alt_spec_generated,
 curve25519_x25519_spec_generated,
 vg_x25519_exchange_ffi] -/
#guard_msgs in
#print axioms x25519_agree_panic_free

/-- info: rind.x86_64.witness.p256Agree witnesses rind.x86_64.p256_agree_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p256_agree_panic_free using witness.p256Agree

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
 vg_p256_ecdh_ffi] -/
#guard_msgs in
#print axioms p256_agree_panic_free

/-- info: rind.x86_64.witness.p384Agree witnesses rind.x86_64.p384_agree_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p384_agree_panic_free using witness.p384Agree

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

/-- info: rind.x86_64.witness.p521Agree witnesses rind.x86_64.p521_agree_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p521_agree_panic_free using witness.p521Agree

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

/-- info: rind.x86_64.witness.rsaLoad witnesses rind.x86_64.rsa_signature_from_pkcs1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_pkcs1_panic_free using witness.rsaLoad

/-- info: 'rind.x86_64.rsa_signature_from_pkcs1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_ffi] -/
#guard_msgs in
#print axioms rsa_signature_from_pkcs1_panic_free

/-- info: rind.x86_64.witness.rsaLoad witnesses rind.x86_64.rsa_signature_from_spki_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_spki_panic_free using witness.rsaLoad

/-- info: 'rind.x86_64.rsa_signature_from_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_ffi] -/
#guard_msgs in
#print axioms rsa_signature_from_spki_panic_free

/-- info: rind.x86_64.witness.rsaLoadPrivate witnesses rind.x86_64.rsa_key_pair_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 build.isLinuxGnu = Aeneas.Std.Result.ok true] -/
#guard_msgs in
#check_witness rsa_key_pair_from_pkcs8_panic_free using witness.rsaLoadPrivate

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
 rsa_vg_precompute_ffi,
 word_recip_spec_generated,
 sysv_x86_64_call.rsamont] -/
#guard_msgs in
#print axioms rsa_key_pair_from_pkcs8_panic_free

/-- info: rind.x86_64.witness.rsaLoadPrivate witnesses rind.x86_64.rsa_key_pair_from_pkcs1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 build.isLinuxGnu = Aeneas.Std.Result.ok true] -/
#guard_msgs in
#check_witness rsa_key_pair_from_pkcs1_panic_free using witness.rsaLoadPrivate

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
 rsa_vg_precompute_ffi,
 word_recip_spec_generated,
 sysv_x86_64_call.rsamont] -/
#guard_msgs in
#print axioms rsa_key_pair_from_pkcs1_panic_free

/-- info: rind.x86_64.witness.rsaVerifySafe witnesses rind.x86_64.rsa_sha256_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 build.isLinuxGnu = Aeneas.Std.Result.ok true] -/
#guard_msgs in
#check_witness rsa_sha256_verify_panic_free using witness.rsaVerifySafe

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
 ct_compare_bytes_generated,
 rsa_ifma_public_ffi,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.rsamont] -/
#guard_msgs in
#print axioms rsa_sha256_verify_panic_free

/-- info: rind.x86_64.witness.rsaVerifySafe witnesses rind.x86_64.rsa_sha256_any_salt_1024_verify_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 build.isLinuxGnu = Aeneas.Std.Result.ok true] -/
#guard_msgs in
#check_witness rsa_sha256_any_salt_1024_verify_panic_free using witness.rsaVerifySafe

/-- info: 'rind.x86_64.rsa_sha256_any_salt_1024_verify_panic_free' depends on axioms: [propext,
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
 ct_compare_bytes_generated,
 rsa_ifma_public_ffi,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.rsamont] -/
#guard_msgs in
#print axioms rsa_sha256_any_salt_1024_verify_panic_free

/-- info: rind.x86_64.witness.rsaSha1VerifySafe witnesses rind.x86_64.rsa_sha1_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ p, low.x86_64.sha1_mux.path = Aeneas.Std.Result.ok p) ∧
       low.x86_64.sha1.sha1_compress_blocks_shaext = witness.sha1Model ∧
         low.x86_64.sha1.sha1_compress_blocks_avx2 = witness.sha1Model ∧
           low.x86_64.sha1.sha1_compress_blocks_avx = witness.sha1Model ∧
             low.x86_64.sha1.sha1_compress_blocks_ssse3 = witness.sha1Model ∧
               low.x86_64.sha1.sha1_compress_padded_shaext = witness.sha1PaddedModel,
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 build.isLinuxGnu = Aeneas.Std.Result.ok true] -/
#guard_msgs in
#check_witness rsa_sha1_verify_panic_free using witness.rsaSha1VerifySafe

/-- info: 'rind.x86_64.rsa_sha1_verify_panic_free' depends on axioms: [propext,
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
 rsa_ifma_public_ffi,
 sysv_x86_64_call.rsamont,
 sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms rsa_sha1_verify_panic_free

/-- info: rind.x86_64.witness.rsaSha512VerifySafe witnesses rind.x86_64.rsa_sha512_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p,
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 build.isLinuxGnu = Aeneas.Std.Result.ok true] -/
#guard_msgs in
#check_witness rsa_sha512_verify_panic_free using witness.rsaSha512VerifySafe

/-- info: 'rind.x86_64.rsa_sha512_verify_panic_free' depends on axioms: [propext,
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
 compress_avx_spec,
 ct_compare_bytes_generated,
 rsa_ifma_public_ffi,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.rsamont] -/
#guard_msgs in
#print axioms rsa_sha512_verify_panic_free

/-- info: rind.x86_64.witness.rsaLoadVerifySafe witnesses rind.x86_64.rsa_spki_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 build.isLinuxGnu = Aeneas.Std.Result.ok true] -/
#guard_msgs in
#check_witness rsa_spki_verify_panic_free using witness.rsaLoadVerifySafe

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
 ct_compare_bytes_generated,
 rsa_ifma_public_ffi,
 rsa_vg_precompute_ffi,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.rsamont] -/
#guard_msgs in
#print axioms rsa_spki_verify_panic_free

/-- info: rind.x86_64.witness.rsaLoadVerifySafe witnesses rind.x86_64.rsa_pkcs1_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 build.isLinuxGnu = Aeneas.Std.Result.ok true] -/
#guard_msgs in
#check_witness rsa_pkcs1_verify_panic_free using witness.rsaLoadVerifySafe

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
 ct_compare_bytes_generated,
 rsa_ifma_public_ffi,
 rsa_vg_precompute_ffi,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.rsamont] -/
#guard_msgs in
#print axioms rsa_pkcs1_verify_panic_free

/-- info: rind.x86_64.witness.aesGcmOpen witnesses rind.x86_64.aes_gcm_open_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       aes.low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         aes.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           aes.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_open_panic_free using witness.aesGcmOpen
#bv_axioms aes_gcm_open_panic_free avx2_update_spec avx512_update_spec counter_block_spec sysv_x86_64_call.compare sysv_x86_64_call.vpaes
  ct_compare_bytes_generated gcm128_decrypt_opt_spec gcm256_decrypt_opt_spec
  vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_ffi vg_aes_gcm_prepare_vpclmul_avx512_ffi

/-- info: rind.x86_64.witness.aesGcmOpenTag witnesses rind.x86_64.aes_gcm_open_separate_tag_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       aes.low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         aes.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           aes.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_open_separate_tag_panic_free using witness.aesGcmOpenTag
#bv_axioms aes_gcm_open_separate_tag_panic_free avx2_update_spec avx512_update_spec counter_block_spec
  sysv_x86_64_call.compare sysv_x86_64_call.vpaes ct_compare_bytes_generated gcm128_decrypt_opt_spec gcm256_decrypt_opt_spec
  vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_ffi vg_aes_gcm_prepare_vpclmul_avx512_ffi

/-- info: rind.x86_64.witness.gcmOpen witnesses rind.x86_64.gcm_key_open_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       aes.low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         aes.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           aes.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness gcm_key_open_panic_free using witness.gcmOpen
#bv_axioms gcm_key_open_panic_free avx2_update_spec avx512_update_spec counter_block_spec sysv_x86_64_call.compare sysv_x86_64_call.vpaes
  ct_compare_bytes_generated gcm128_decrypt_opt_spec gcm256_decrypt_opt_spec
  vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_ffi vg_aes_gcm_prepare_vpclmul_avx512_ffi

/-- info: rind.x86_64.witness.gcmOpenTag witnesses rind.x86_64.gcm_key_open_separate_tag_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       aes.low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         aes.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           aes.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness gcm_key_open_separate_tag_panic_free using witness.gcmOpenTag
#bv_axioms gcm_key_open_separate_tag_panic_free avx2_update_spec avx512_update_spec counter_block_spec
  sysv_x86_64_call.compare sysv_x86_64_call.vpaes ct_compare_bytes_generated gcm128_decrypt_opt_spec gcm256_decrypt_opt_spec
  vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_ffi vg_aes_gcm_prepare_vpclmul_avx512_ffi

/-- info: rind.x86_64.witness.chachaOpen witnesses rind.x86_64.chacha20_poly1305_open_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ s, chacha20.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s) ∧
     ∃ t,
       chacha20.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open 0#usize =
         Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.x86_64.sysv_x86_64_call.vgchacha20poly1305] -/
#guard_msgs in
#check_witness chacha20_poly1305_open_panic_free using witness.chachaOpen
  with [sysv_x86_64_call.vgchacha20poly1305]

/-- info: 'rind.x86_64.chacha20_poly1305_open_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_open_panic_free

/-- info: rind.x86_64.witness.chachaOpenTag witnesses rind.x86_64.chacha20_poly1305_open_separate_tag_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ s, chacha20.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s) ∧
     ∃ t,
       chacha20.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open 0#usize =
         Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.x86_64.sysv_x86_64_call.vgchacha20poly1305] -/
#guard_msgs in
#check_witness chacha20_poly1305_open_separate_tag_panic_free using witness.chachaOpenTag
  with [sysv_x86_64_call.vgchacha20poly1305]

/-- info: 'rind.x86_64.chacha20_poly1305_open_separate_tag_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_open_separate_tag_panic_free

/-- info: rind.x86_64.witness.randomNonceOpen witnesses rind.x86_64.randomized_nonce_key_open_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ s, chacha20.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s) ∧
     ∃ t,
       chacha20.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open 0#usize =
         Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.x86_64.sysv_x86_64_call.vgchacha20poly1305] -/
#guard_msgs in
#check_witness randomized_nonce_key_open_panic_free using witness.randomNonceOpen
  with [sysv_x86_64_call.vgchacha20poly1305]

/-- info: 'rind.x86_64.randomized_nonce_key_open_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms randomized_nonce_key_open_panic_free

/-- info: rind.x86_64.witness.kekUnwrapKey witnesses rind.x86_64.kek_unwrap_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none ∨
       aes.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
         ∃ ss, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok (some ss)),
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness kek_unwrap_panic_free using witness.kekUnwrapKey
#bv_axioms kek_unwrap_panic_free sysv_x86_64_call.compare sysv_x86_64_call.vpaes ct_compare_bytes_generated

/-- info: rind.x86_64.witness.kem.ciphertextNew witnesses rind.x86_64.mlkem_ciphertext_new_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness mlkem_ciphertext_new_panic_free using witness.kem.ciphertextNew

/-- info: 'rind.x86_64.mlkem_ciphertext_new_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mlkem_ciphertext_new_panic_free

/-- info: rind.x86_64.witness.kem.newKey witnesses rind.x86_64.mlkem_encapsulation_key_new_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness mlkem_encapsulation_key_new_panic_free using witness.kem.newKey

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
 vg_mlkem768_check_ek_ffi,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms mlkem_encapsulation_key_new_panic_free

/-- info: rind.x86_64.witness.kem.newKey witnesses rind.x86_64.mlkem_decapsulation_key_new_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness mlkem_decapsulation_key_new_panic_free using witness.kem.newKey

/-- info: 'rind.x86_64.mlkem_decapsulation_key_new_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mlkem_frombytes_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms mlkem_decapsulation_key_new_panic_free

/-- info: rind.x86_64.witness.mlkemDecapPanicFree witnesses rind.x86_64.mlkem_decapsulate_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness mlkem_decapsulate_panic_free using witness.mlkemDecapPanicFree

/-- info: 'rind.x86_64.mlkem_decapsulate_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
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
 vg_mlkem768_decaps_ffi,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak] -/
#guard_msgs in
#print axioms mlkem_decapsulate_panic_free

/-- info: rind.x86_64.witness.xwingCiphertext witnesses rind.x86_64.xwing_ciphertext_new_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness xwing_ciphertext_new_panic_free using witness.xwingCiphertext

/-- info: 'rind.x86_64.xwing_ciphertext_new_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms xwing_ciphertext_new_panic_free

/-- info: rind.x86_64.witness.xwingParseKey witnesses rind.x86_64.xwing_encapsulation_key_new_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness xwing_encapsulation_key_new_panic_free using witness.xwingParseKey

/-- info: 'rind.x86_64.xwing_encapsulation_key_new_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms xwing_encapsulation_key_new_panic_free

/-- info: rind.x86_64.witness.xwingDecapsulate witnesses rind.x86_64.xwing_decapsulate_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness xwing_decapsulate_panic_free using witness.xwingDecapsulate

/-- info: 'rind.x86_64.xwing_decapsulate_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_x25519_ffi,
 curve25519_x25519_alt_spec_generated,
 curve25519_x25519_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_x25519_exchange_ffi] -/
#guard_msgs in
#print axioms xwing_decapsulate_panic_free

/-- info: rind.x86_64.witness.dsa.newKey witnesses rind.x86_64.mldsa_public_key_new_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa_public_key_new_panic_free using witness.dsa.newKey

/-- info: 'rind.x86_64.mldsa_public_key_new_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mldsa_public_key_new_panic_free

/-- info: rind.x86_64.witness.dsa.spkiPanicFree witnesses rind.x86_64.mldsa_public_key_from_spki_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa_public_key_from_spki_panic_free using witness.dsa.spkiPanicFree

/-- info: 'rind.x86_64.mldsa_public_key_from_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mldsa_public_key_from_spki_panic_free

/-- info: rind.x86_64.witness.dsa.verifyReturns44 witnesses rind.x86_64.mldsa44_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa44_verify_panic_free using witness.dsa.verifyReturns44

/-- info: 'rind.x86_64.mldsa44_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms mldsa44_verify_panic_free

/-- info: rind.x86_64.witness.dsa.verifyReturns65 witnesses rind.x86_64.mldsa65_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa65_verify_panic_free using witness.dsa.verifyReturns65

/-- info: 'rind.x86_64.mldsa65_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms mldsa65_verify_panic_free

/-- info: rind.x86_64.witness.dsa.verifyReturns87 witnesses rind.x86_64.mldsa87_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa87_verify_panic_free using witness.dsa.verifyReturns87

/-- info: 'rind.x86_64.mldsa87_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms mldsa87_verify_panic_free

/-- info: rind.x86_64.witness.dsa.streamSafe44 witnesses rind.x86_64.mldsa44_stream_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa44_stream_verify_panic_free using witness.dsa.streamSafe44

/-- info: 'rind.x86_64.mldsa44_stream_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms mldsa44_stream_verify_panic_free

/-- info: rind.x86_64.witness.dsa.streamSafe65 witnesses rind.x86_64.mldsa65_stream_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa65_stream_verify_panic_free using witness.dsa.streamSafe65

/-- info: 'rind.x86_64.mldsa65_stream_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms mldsa65_stream_verify_panic_free

/-- info: rind.x86_64.witness.dsa.streamSafe87 witnesses rind.x86_64.mldsa87_stream_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa87_stream_verify_panic_free using witness.dsa.streamSafe87

/-- info: 'rind.x86_64.mldsa87_stream_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms mldsa87_stream_verify_panic_free

/-- info: rind.x86_64.witness.dsa.fromSecret44 witnesses rind.x86_64.mldsa44_from_secret_key_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa44_from_secret_key_panic_free using witness.dsa.fromSecret44

/-- info: 'rind.x86_64.mldsa44_from_secret_key_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms mldsa44_from_secret_key_panic_free

/-- info: rind.x86_64.witness.dsa.fromSecret65 witnesses rind.x86_64.mldsa65_from_secret_key_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa65_from_secret_key_panic_free using witness.dsa.fromSecret65

/-- info: 'rind.x86_64.mldsa65_from_secret_key_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms mldsa65_from_secret_key_panic_free

/-- info: rind.x86_64.witness.dsa.fromSecret87 witnesses rind.x86_64.mldsa87_from_secret_key_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa87_from_secret_key_panic_free using witness.dsa.fromSecret87

/-- info: 'rind.x86_64.mldsa87_from_secret_key_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms mldsa87_from_secret_key_panic_free

/-- info: rind.x86_64.witness.dsa.pkcs44 witnesses rind.x86_64.mldsa44_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa44_from_pkcs8_panic_free using witness.dsa.pkcs44

/-- info: 'rind.x86_64.mldsa44_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms mldsa44_from_pkcs8_panic_free

/-- info: rind.x86_64.witness.dsa.pkcs65 witnesses rind.x86_64.mldsa65_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa65_from_pkcs8_panic_free using witness.dsa.pkcs65

/-- info: 'rind.x86_64.mldsa65_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms mldsa65_from_pkcs8_panic_free

/-- info: rind.x86_64.witness.dsa.pkcs87 witnesses rind.x86_64.mldsa87_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa87_from_pkcs8_panic_free using witness.dsa.pkcs87

/-- info: 'rind.x86_64.mldsa87_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sysv_x86_64_call.compare,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.mldsa] -/
#guard_msgs in
#print axioms mldsa87_from_pkcs8_panic_free

/-- info: rind.x86_64.witness.slh.verify witnesses rind.x86_64.slhdsa_verify_panic_free; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p) ∧
   ∃ t, low.x86_64.cpu.HaveSha256.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha512.path = Aeneas.Std.Result.ok p,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness slhdsa_verify_panic_free using witness.slh.verify

/-- info: 'rind.x86_64.slhdsa_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sha512_block_data_order_avx2_generated,
 sha512_block_data_order_nohw_spec_generated,
 sysv_x86_64_call.keccak,
 sysv_x86_64_call.sha256x8] -/
#guard_msgs in
#print axioms slhdsa_verify_panic_free

/-- info: rind.witness.derBytesInput witnesses rind.der.ecdsa_sig_from_bytes_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.ecdsa_sig_from_bytes_panic_free using rind.witness.derBytesInput

/-- info: 'rind.der.ecdsa_sig_from_bytes_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.ecdsa_sig_from_bytes_panic_free

/-- info: rind.witness.derFixedBuffer witnesses rind.der.der_to_fixed_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.der_to_fixed_panic_free using rind.witness.derFixedBuffer

/-- info: 'rind.der.der_to_fixed_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.der_to_fixed_panic_free

/-- info: rind.witness.derBytesInput witnesses rind.der.decode_rsa_public_key_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.decode_rsa_public_key_panic_free using rind.witness.derBytesInput

/-- info: 'rind.der.decode_rsa_public_key_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.decode_rsa_public_key_panic_free

/-- info: rind.witness.derWithAlgorithms witnesses rind.der.pkcs8_decode_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.pkcs8_decode_panic_free using rind.witness.derWithAlgorithms

/-- info: 'rind.der.pkcs8_decode_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.pkcs8_decode_panic_free

/-- info: rind.witness.derWithOid witnesses rind.der.sec1_decode_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.sec1_decode_panic_free using rind.witness.derWithOid

/-- info: 'rind.der.sec1_decode_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.sec1_decode_panic_free

/-- info: rind.witness.derWithOid witnesses rind.der.sec1_decode_pkcs8_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.sec1_decode_pkcs8_panic_free using rind.witness.derWithOid

/-- info: 'rind.der.sec1_decode_pkcs8_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.sec1_decode_pkcs8_panic_free

/-- info: rind.witness.derWithAlgorithms witnesses rind.der.spki_decode_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.spki_decode_panic_free using rind.witness.derWithAlgorithms

/-- info: 'rind.der.spki_decode_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.spki_decode_panic_free

/-- info: rind.witness.derBytesInput witnesses rind.der.pkcs1_components_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.pkcs1_components_panic_free using rind.witness.derBytesInput

/-- info: 'rind.der.pkcs1_components_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.pkcs1_components_panic_free

/-- info: rind.witness.derBytesInput witnesses rind.der.spki_components_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.spki_components_panic_free using rind.witness.derBytesInput

/-- info: 'rind.der.spki_components_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.spki_components_panic_free

/-- info: rind.witness.derBytesInput witnesses rind.der.private_components_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.private_components_panic_free using rind.witness.derBytesInput

/-- info: 'rind.der.private_components_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.private_components_panic_free

/-- info: rind.witness.derBytesInput witnesses rind.der.pkcs8_private_components_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.pkcs8_private_components_panic_free using rind.witness.derBytesInput

/-- info: 'rind.der.pkcs8_private_components_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.pkcs8_private_components_panic_free

/-- info: rind.x86_64.witness.md5Digest witnesses rind.x86_64.md5_digest_api_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness md5_digest_api_spec using witness.md5Digest

/-- info: 'rind.x86_64.md5_digest_api_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms md5_digest_api_spec

/-- info: rind.x86_64.witness.md5Context witnesses rind.x86_64.md5_context_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness md5_context_spec using witness.md5Context

/-- info: 'rind.x86_64.md5_context_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms md5_context_spec

/-- info: rind.witness.noArguments witnesses Rind.Argon2.X86_64.dispatch_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.X86_64.dispatch_spec using rind.witness.noArguments

#bv_axioms Rind.Argon2.X86_64.dispatch_spec sysv_x86_64_call.argon2

/-- info: Rind.Argon2.apiWitness witnesses Rind.Argon2.X86_64.derive_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.X86_64.derive_spec using Rind.Argon2.apiWitness

#bv_axioms Rind.Argon2.X86_64.derive_spec sysv_x86_64_call.argon2

/-- info: Rind.Argon2.apiWitness witnesses Rind.Argon2.X86_64.verify_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.X86_64.verify_spec using Rind.Argon2.apiWitness

#bv_axioms Rind.Argon2.X86_64.verify_spec ct_compare_bytes_generated sysv_x86_64_call.argon2 sysv_x86_64_call.compare

/- ECDSA signing loader panic-freedom pins. -/
/-- info: rind.x86_64.witness.p256SigningPkcs8 witnesses rind.x86_64.p256_signing_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p256_signing_pkcs8_panic_free using witness.p256SigningPkcs8
/-- info: 'rind.x86_64.p256_signing_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 vg_p256_public_key_ffi,
 sysv_x86_64_call.affine,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms p256_signing_pkcs8_panic_free
/-- info: rind.x86_64.witness.p256SigningSec1 witnesses rind.x86_64.p256_signing_sec1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p256_signing_sec1_panic_free using witness.p256SigningSec1
/-- info: 'rind.x86_64.p256_signing_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 vg_p256_public_key_ffi,
 sysv_x86_64_call.affine,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms p256_signing_sec1_panic_free
/-- info: rind.x86_64.witness.p256SigningScalar witnesses rind.x86_64.p256_signing_scalar_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p256_signing_scalar_panic_free using witness.p256SigningScalar
/-- info: 'rind.x86_64.p256_signing_scalar_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 vg_p256_public_key_ffi,
 sysv_x86_64_call.affine,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms p256_signing_scalar_panic_free
/-- info: rind.x86_64.witness.p384SigningPkcs8 witnesses rind.x86_64.p384_signing_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p384_signing_pkcs8_panic_free using witness.p384SigningPkcs8
/-- info: 'rind.x86_64.p384_signing_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_ffi,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.mixadd] -/
#guard_msgs in
#print axioms p384_signing_pkcs8_panic_free
/-- info: rind.x86_64.witness.p384SigningSec1 witnesses rind.x86_64.p384_signing_sec1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p384_signing_sec1_panic_free using witness.p384SigningSec1
/-- info: 'rind.x86_64.p384_signing_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_ffi,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.mixadd] -/
#guard_msgs in
#print axioms p384_signing_sec1_panic_free
/-- info: rind.x86_64.witness.p384SigningScalar witnesses rind.x86_64.p384_signing_scalar_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p384_signing_scalar_panic_free using witness.p384SigningScalar
/-- info: 'rind.x86_64.p384_signing_scalar_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_ffi,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.mixadd] -/
#guard_msgs in
#print axioms p384_signing_scalar_panic_free
/-- info: rind.x86_64.witness.p521SigningPkcs8 witnesses rind.x86_64.p521_signing_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p521_signing_pkcs8_panic_free using witness.p521SigningPkcs8
/-- info: 'rind.x86_64.p521_signing_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p521_jmixadd_spec_generated,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms p521_signing_pkcs8_panic_free
/-- info: rind.x86_64.witness.p521SigningSec1 witnesses rind.x86_64.p521_signing_sec1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p521_signing_sec1_panic_free using witness.p521SigningSec1
/-- info: 'rind.x86_64.p521_signing_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p521_jmixadd_spec_generated,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms p521_signing_sec1_panic_free
/-- info: rind.x86_64.witness.p521SigningScalar witnesses rind.x86_64.p521_signing_scalar_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p521_signing_scalar_panic_free using witness.p521SigningScalar
/-- info: 'rind.x86_64.p521_signing_scalar_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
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
 p521_jmixadd_spec_generated,
 sysv_x86_64_call.copyrow] -/
#guard_msgs in
#print axioms p521_signing_scalar_panic_free
/-- info: rind.x86_64.witness.ecdsaSigningPkcs8 witnesses rind.x86_64.ecdsa_signing_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness ecdsa_signing_pkcs8_panic_free using witness.ecdsaSigningPkcs8
/-- info: 'rind.x86_64.ecdsa_signing_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_add_p384_spec_generated,
 bignum_add_p521_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated,
 vg_p256_public_key_ffi,
 vg_p384_public_key_ffi,
 sysv_x86_64_call.affine,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.mixadd] -/
#guard_msgs in
#print axioms ecdsa_signing_pkcs8_panic_free
/-- info: rind.x86_64.witness.ecdsaSigningSec1 witnesses rind.x86_64.ecdsa_signing_sec1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness ecdsa_signing_sec1_panic_free using witness.ecdsaSigningSec1
/-- info: 'rind.x86_64.ecdsa_signing_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_add_p384_spec_generated,
 bignum_add_p521_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated,
 vg_p256_public_key_ffi,
 vg_p384_public_key_ffi,
 sysv_x86_64_call.affine,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.mixadd] -/
#guard_msgs in
#print axioms ecdsa_signing_sec1_panic_free
/-- info: rind.x86_64.witness.ecdsaSigningScalar witnesses rind.x86_64.ecdsa_signing_scalar_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness ecdsa_signing_scalar_panic_free using witness.ecdsaSigningScalar
/-- info: 'rind.x86_64.ecdsa_signing_scalar_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_add_p384_spec_generated,
 bignum_add_p521_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated,
 vg_p256_public_key_ffi,
 vg_p384_public_key_ffi,
 sysv_x86_64_call.affine,
 sysv_x86_64_call.copyrow,
 sysv_x86_64_call.mixadd] -/
#guard_msgs in
#print axioms ecdsa_signing_scalar_panic_free
