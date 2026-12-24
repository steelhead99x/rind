module
import Rind.BvWitness
-- `#bv_axioms` reads the Sail lift's and SHA-1 routine proofs' `bv_decide` certificates in these modules.
import all ArmPilot.Bignum
import all ArmPilot.Branch
import all ArmPilot.Carry
import all ArmPilot.Copy
import all ArmPilot.CopyWords
import all ArmPilot.Data
import all ArmPilot.DataWords
import all ArmPilot.Encode
import all ArmPilot.FallbackWords
import all ArmPilot.Frame
import all ArmPilot.Group
import all ArmPilot.GroupWords
import all ArmPilot.ImmediateWords
import all ArmPilot.Lanes
import all ArmPilot.Link
import all ArmPilot.Masks
import all ArmPilot.Mix
import all ArmPilot.MixedWords
import all ArmPilot.MontWords
import all ArmPilot.PairWords
import all ArmPilot.Permute
import all ArmPilot.Rust
import all ArmPilot.Sha
import all ArmPilot.Shift
import all ArmPilot.Simd
import all ArmPilot.Symbol
import all ArmPilot.Tables
import all ArmPilot.Transfer
import all ArmPilot.TransferWords
import all ArmPilot.Vector
import all ArmPilot.VectorWords
import all Rind.Aarch64.Sha1HwBlock
import all Rind.Aarch64.Sha1HwRoutine
import all Rind.Aarch64.Sha1HwVector
import all Rind.Aarch64.Sha1NohwContract
import all Rind.Aarch64.Sha1NohwEarly
import all Rind.Aarch64.Sha1NohwInput
import all Rind.Aarch64.Sha1NohwMemory
import all Rind.Aarch64.Sha1NohwRounds
import all Rind.Aarch64.Sha1NohwSteps
import Rind.HypothesisWitness
public import Rind.Aarch64.ChaCha20Poly1305Audit
public import Rind.Aarch64.ChaCha20Audit
public import Rind.Aarch64.VgSha512Audit
public import Rind.Aarch64.VgCurveAudit
public import Rind.Aarch64.VgRsaAudit
public import Rind.Aarch64.VgPbkdf2Audit
import all Rind.FunsExternal
import all Rind.Aarch64.FunsExternal
public import Rind.Aarch64.AssemblyWitnesses
public import Rind.Aarch64.ChaChaApiWitnesses
public import Rind.Aarch64.EcdsaPublicWitnesses
public import Rind.Aarch64.GcmWitnesses
public import Rind.Aarch64.AgreementWitnesses
public import Rind.Aarch64.ChaChaDispatchWitnesses
public import Rind.Aarch64.Ed25519Witnesses
public import Rind.Aarch64.KwWitnesses
public import Rind.Aarch64.Pbkdf2Witnesses
public import Rind.Aarch64.MlKemPolyWitnesses
public import Rind.Aarch64.MlDsaWitnesses
public import Rind.Aarch64.MlDsaApiWitnesses
public import Rind.Aarch64.SlhDsaWitnesses
public import Rind.Aarch64.AesWitnesses
public import Rind.Aarch64.DispatchWitnesses
public import Rind.Aarch64.MlKemWitnesses
public import Rind.SpecWitnesses
public import Rind.Aarch64.RsaWitnesses
public import Rind.Aarch64.RsaApiWitnesses
public import Rind.Aarch64.RngWitnesses
public import Rind.Aarch64.ChaChaWitnesses
public import Rind.Aarch64.HashWitnesses
public import Rind.Aarch64.KdfWitnesses
public import Rind.Aarch64.HpkeWitnesses
public import Rind.Aarch64.MlKemApiWitnesses
public import Rind.Aarch64.Sha3Witnesses
public import Rind.Aarch64.XWingWitnesses
import all Rind.Aarch64.Aes.FunsExternal
import all Rind.Aarch64.ChaCha20.FunsExternal
public import Rind.Argon2Neon.Axioms
public import Rind.Aarch64.Md5
public import Rind.Aarch64.PanicFree
import Rind.Aarch64.Generated.CompareBytes
import Rind.Aarch64.Generated.CompareFixed
import Rind.Aarch64.Generated.MixAddP256
import Rind.Aarch64.Generated.MixAddP384
public import Rind.Aarch64.Generated.S2nBignum
public import Rind.Aarch64.Generated.S2nCurve25519
public import Rind.Aarch64.Generated.S2nNist
public import Rind.Aarch64.X25519Agreement
public import Rind.Aarch64.P384
public import Rind.Aarch64.P384Keygen
public import Rind.Aarch64.P521
public import Rind.Aarch64.P521Keygen
public import Rind.Aarch64.P256AgreementKeyLoad
public import Rind.Aarch64.P384AgreementKeyLoad
public import Rind.Aarch64.P521AgreementKeyLoad
public import Rind.Aarch64.Sha512
public import Rind.Aarch64.Pbkdf2
public import Rind.Aarch64.Pbkdf2Vg
public import Rind.Aarch64.P256
public import Rind.Aarch64.ChaCha20
public import Rind.Aarch64.Ed25519
public import Rind.Aarch64.Ed25519Verify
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
public import Rind.Aarch64.BignumEqCt
public import Rind.Aarch64.BignumCmpLtCt
public import Rind.Aarch64.BignumMuxCt
public import Rind.Aarch64.BignumModAddCt
public import Rind.Aarch64.BignumModSubCt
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
public import Rind.Aarch64.HpkeConstructors
public import Rind.Aarch64.ChaCha20Poly1305
public import Rind.Aarch64.VgChaCha20Poly1305
public import Rind.Aarch64.RsaMont
public import Rind.Aarch64.VgChaCha20Poly1305Ct
public import Rind.Aarch64.VgMlKem768Ct
public import Rind.Aarch64.VgAesGcmCt
public import Rind.Aarch64.VgChaCha20Ct
public import Rind.Aarch64.VgP256Ct
public import Rind.Aarch64.VgP384Ct
public import Rind.Aarch64.VgPbkdf2Ct
public import Rind.Aarch64.VgRsaCt
public import Rind.Aarch64.VgSha512Ct
public import Rind.Aarch64.VgAesGcm
public import Rind.Aarch64.XWingDispatch
public import Rind.Aarch64.Sha256x4Asm
public import Rind.Aarch64.SlhDsaSign
@[expose] public section
set_option rind.requireWitness true
open rind.aarch64

/-!
The axioms each theorem rests on, beyond Lean's own: s2n-bignum's contracts
in `Rind.Aarch64.S2nBignum` for X25519, P-256, P-384, Ed25519, the
Keccak-f of SHA-3 and ML-KEM's SHAKE, and AES-GCM with AES-128 and AES-256
keys past the short path; in `Rind.Aarch64.MlDsaRoutines` for ML-DSA's
NTTs, decomposition, hint use, norm check, `z` unpacking, and uniform
sampling, plus `aapcs64_call.mldsa`, which reads runs on Arm's Sail model, for
rind's Lean multiply-accumulate proofs in `Rind.Aarch64.MlDsaAccAsm`; for the
SHA-512 family, for HMAC, HKDF, and PBKDF2, which cover SHA-384 and SHA-512, and
for Ed25519's hashes,
aws-lc's scalar routine's in `Rind.Aarch64.AwsLc` and, on the SHA-512
instructions, the `aapcs64_call.vgsha512` ABI rule and VG's proof, carried
to Arm's Sail model in `Rind.Aarch64.VgSha512Audit`; both generated SHA-256 wrapper
axioms in `Rind.Aarch64.Generated.Sha256Hw` and `Rind.Aarch64.Generated.Sha256Scalar`,
which `admin/prove lean` derives from the assembly proofs, for the theorems
over every HMAC algorithm; the generated contracts of the Lean comparison proofs
in `Rind.Aarch64.CompareAsm`, used by `Rind.Aarch64.CtEqualBindings` for HMAC's and PBKDF2's
`verify`, key wrap's `unwrap` and `unwrap_padded`, AES-GCM's open, ML-KEM-768's
decapsulation and decapsulation key parsing, and ML-DSA's verification; for P-256's public
key, ECDH, and ECDSA verification, and for P-384's `d·G`, which key
generation and each ECDSA signature's nonce point take, and its ECDSA
verification, the `aapcs64_call.vgp256` and `aapcs64_call.vgp384` ABI rules and pyca/verified-garbage's
proofs, carried to Arm's Sail model in `Rind.Aarch64.VgCurveAudit`, which the
theorems take as `RunsP256` and `RunsP384`; for PBKDF2 on
pyca/verified-garbage's routines, the `aapcs64_call.vgpbkdf2` ABI rule and
the checked dispatch in `Rind.Aarch64.VgPbkdf2Audit`;
for ML-KEM-768, s2n-bignum's and mlkem-native's contracts for its routines in
`Rind.Aarch64.MlKemRoutines`, SHA-3's for its hashes, and VG's contracts in
`Rind.Aarch64.VgMlKem` for the key check and encapsulation with SHA-3
instructions. `Rind.VgMlKemSpec` proves that a successful matrix sample
witnesses termination on every entry, so the fallback needs no termination
assumption.
For mixed addition, `Rind.Aarch64.S2nNist` combines the unequal-point
contracts with `Generated.MixAddP256` and `Generated.MixAddP384`, derived
from the Lean proofs in `Rind.Aarch64.MixAsm` through `aapcs64_call.mixadd`,
which reads runs on Arm's Sail model, to cover equal and opposite inputs too.
P-384's comb table select rests on s2n-bignum's contract for
`bignum_copy_row_from_table`, and P-521's on `aapcs64_call.pointselect`, which reads
runs on Arm's Sail model, for the Lean proof of its naked NEON routine in
`Rind.Aarch64.PointSelectAsm`.
Both GHASHes' tables and `Ghash::add` rest on `aapcs64_call.ghashpmull` and
`aapcs64_call.ghashneon`, which read runs on Arm's Sail model. AES-GCM's counter
blocks rest on no axiom, and its `tagged_from` and `tagged` on short messages
with the crypto extension's key on `aapcs64_call.aesgcmshort`, which reads
runs of `Rind.Aarch64.AesGcmShortAsm`'s routine on Arm's Sail model. The
all-length `tagged_from` and `tagged` proofs,
and the AEAD API and `gcm::Key` above them, rest also on s2n-bignum's
stitched kernels' contracts for AES-128 and AES-256 keys, the `_alt` ones'
taking their address bound from the compare `stitched` makes before running
one, which the opaque `KernelBuffersLow` stands for, and on `aapcs64_call.aesgcm` in
`Rind.Aarch64.AesGcm192`, which reads runs of rind's copies of aws-lc's
eight-way AES-192 kernels on Arm's Sail model. `stitched` runs those on cores
with SHA3.
AES-192 past the short path on cores without SHA3 runs pyca/verified-garbage's
routines, whose three axioms in `Rind.Aarch64.VgAesGcm` the `seal` and `open`
proofs, and the AEAD API above them, rest on; `composed`, the AES-CTR and
GHASH it replaced there, rests on both GHASH rules, `aapcs64_call.vpaes`, and,
for blocks, key schedules, CTR and CBC on the AES instructions,
`aapcs64_call.aes`, which all read runs on Arm's Sail model.
Those three axioms state VG's
contracts over VG's own spec, which `Rind.VgGcm` proves is `Rind.Vale`'s `gcmEncrypt` and `gcmDecrypt`
for AES-192. Beyond VG's proofs they trust a hand model of `VgKey::new`
(`VgCtxOf`), from which the key context's `KeyRepr` is proven, and that
`LazyVgKey::get` returns that context on a cell empty or holding that key's
(`VgCellFor`). The quote-checked constructor leaves the cell empty.
`aes_gcm_clone_spec` assumes cloning preserves that invariant.
ML-KEM's decompression, message coding, CBD sampling, and 12-bit unpacking
rest on no axiom; its noise sampling, `sample_poly_cbd`, rests on SHAKE256's.
ChaCha20-Poly1305's one pass uses `aapcs64_call.chacha20poly1305` for aws-lc and
`aapcs64_call.vgchacha20poly1305` for VG.
`Rind.Aarch64.ChaCha20Poly1305Audit` supplies its SVE2 and NEON runs on Arm's
Sail model. Where aws-lc's routines run, `Rind.Aarch64.ChaCha20Poly1305`
uses `seal_sail` and `open_sail` and the constant-time compare proofs.
The Rust object bound
on the AAD and the message counter bound imply both length premises.
`admin/prove lean` checks the program bytes in the Linux build and
`admin/apple-bytes` in Apple's. The AEAD API above
it rests on none, taking the one pass as the hypotheses `Seals` and `Opens`.
The assembly leakage theorems in the `Vg*Ct` modules cover every VG routine
rind runs and follow directly from VG's checked proofs. No theorem about
rind's wrappers uses them.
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
hand model of the key's expansion cache, requires any cached expansion
to match the key (`Owned`), which loading the key establishes, and takes as hypotheses,
which no axiom states, that the entry guard and
`Mcdt::enter`, which does nothing on aarch64, return, and, since Aeneas cannot
translate a parameter set's `Params` impl, what the impl is (`IsSet`,
`IsImpl`), a hand model of the macro `Rind.Aarch64.MlDsaApi` quotes, which
`admin/prove` fails on when the macro changes.
ChaCha20's `apply_keystream` rests on runs, on Arm's Sail model, of
pyca/verified-garbage's routines, which `Rind.Aarch64.ChaCha20Audit` applies
through `aapcs64_call.vgchacha20` to the wrappers in `Rind.Aarch64.VgChaCha20`.
`Rind.Aarch64.ChaCha20Scalar` proves cifra's short-input loop through Aeneas.
Four-way SHA-256 has a separate interleaved assembly loop. Its checked
wrapper uses the same round and schedule lemmas as the aws-lc hardware
routine, with a separate execution and trace proof.
RSA's Montgomery products rest on `Rind.Aarch64.RsaMont`'s Lean proof of the
joined `bn_mul_mont` dispatch on Arm's Sail model, whose assembly call uses the
`aapcs64_call.rsamont` ABI rule. `admin/apple-bytes` checks that Apple's build
holds the same bytes. The proof requires that Linux and macOS user-space
addresses leave room for the 4x path's `x + 32` and `m + 32` additions. RSA
verification in `Rind.Aarch64.Rsa` also rests on the
generated axiom restating s2n-bignum's HOL Light proof of
`bignum_negmodinv`, and RSA public key loading on pyca/verified-garbage's
Lean proof of its `R² mod n` routine, which `Rind.Aarch64.VgRsaAudit` applies
through `aapcs64_call.vgrsa`.
SLH-DSA's key generation, signing, private key loading, and verification,
for every parameter set, rest on SHA-256's, the SHA-512 family's, and SHA-3's
axioms above. They take as hypotheses, which no axiom states, that each
hash's dispatch runs those routines (`Sha256Blocks`, `RunsSha512`,
`RunsSha3`), that the entry guard returns, what the parameter set's `Params`
impl is (`Consts`, `IsBytes`), since Aeneas cannot translate it. Aeneas
translates the SHAKE dispatch, both batch adapters and their kernels, and the
eight-way SHA-256 finish. The random draws
`KeyPair::generate` and `KeyPair::sign` take are hypotheses, outside the
functional spec.
MD5's digest API rests on no axiom, only on `Rind.Hide`'s hand model of
the optimiser barrier its steps run; `RunsMd5`, its hypothesis, states only
its entry checks.
A change here is a change to the trust base.
-/

private theorem discharge_rsaFromPkcs1 (h : Runs) (held : low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()) :
    hypotheses_of% rsa_signature_from_pkcs1_spec := witness.rsaFromPkcs1 h ⟨held, rsaPrecomputeRuns⟩

private theorem discharge_rsaSpki (h : Runs) (held : low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()) :
    hypotheses_of% rsa_signature_from_spki_spec := witness.rsaSpki h ⟨held, rsaPrecomputeRuns⟩

private theorem discharge_rsaComponentsSafe (h : Runs) (held : low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()) :
    hypotheses_of% rsa_signature_from_components_panic_free := witness.rsaComponentsSafe h ⟨held, rsaPrecomputeRuns⟩

private theorem discharge_rsaComponents (h : Runs) (held : low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()) :
    hypotheses_of% rsa_signature_from_components_spec := witness.rsaComponents h ⟨held, rsaPrecomputeRuns⟩

private theorem discharge_rsaLoad (h : Runs) (held : low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()) :
    hypotheses_of% rsa_signature_from_pkcs1_load_spec := witness.rsaLoad h ⟨held, rsaPrecomputeRuns⟩

private theorem discharge_signingComponents (h : Runs) (held : low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()) :
    hypotheses_of% signing_key_from_components_spec := witness.signingComponents h ⟨held, rsaPrecomputeRuns⟩

private theorem discharge_rsaLoadComponents (h : Runs) (held : low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()) :
    hypotheses_of% rsa_key_pair_from_components_spec := witness.rsaLoadComponents h ⟨held, rsaPrecomputeRuns⟩

private theorem discharge_rsaPrivateNew (h : Runs) (held : low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()) :
    hypotheses_of% rsa_private_key_new_spec := witness.rsaPrivateNew h ⟨held, rsaPrecomputeRuns⟩

private theorem discharge_oaepLoadPublic (h : Runs) (held : low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()) :
    hypotheses_of% rsa_oaep_encrypting_from_pkcs1_spec := witness.oaepLoadPublic h ⟨held, rsaPrecomputeRuns⟩

private theorem discharge_oaepLoadPrivate (h : Runs) (held : low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()) :
    hypotheses_of% rsa_oaep_decrypting_from_pkcs1_spec := witness.oaepLoadPrivate h ⟨held, rsaPrecomputeRuns⟩

private theorem discharge_oaepLoadComponents (h : Runs) (held : low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()) :
    hypotheses_of% rsa_oaep_encrypting_from_components_spec := witness.oaepLoadComponents h ⟨held, rsaPrecomputeRuns⟩

/-- info: rind.aarch64.witness.rsaPrecompute witnesses rind.aarch64.rsaPrecomputeClosed; outside facts: [] -/
#guard_msgs in
#check_witness rsaPrecomputeClosed using witness.rsaPrecompute

#bv_axioms rsaPrecomputeClosed aapcs64_call.vgrsa

/-- info: rind.aarch64.witness.pubPrecompute witnesses rind.aarch64.pubPrecomputeClosed; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness pubPrecomputeClosed using witness.pubPrecompute

#bv_axioms pubPrecomputeClosed aapcs64_call.vgrsa

/-- info: rind.aarch64.witness.rsaLoadClosed witnesses rind.aarch64.rsa_signature_from_pkcs1_closed; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_pkcs1_closed using witness.rsaLoadClosed

#bv_axioms rsa_signature_from_pkcs1_closed bignum_negmodinv_unchecked_spec_generated aapcs64_call.vgrsa

/-- info: rind.aarch64.witness.rsaLoadClosed witnesses rind.aarch64.rsa_signature_from_spki_closed; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_spki_closed using witness.rsaLoadClosed

#bv_axioms rsa_signature_from_spki_closed bignum_negmodinv_unchecked_spec_generated aapcs64_call.vgrsa

/-- info: rind.aarch64.witness.rsaLoadClosed witnesses rind.aarch64.rsa_key_pair_from_pkcs1_closed; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_key_pair_from_pkcs1_closed using witness.rsaLoadClosed

#bv_axioms rsa_key_pair_from_pkcs1_closed bignum_bitsize_spec_generated bignum_cmp_lt_spec_generated
  bignum_eq_spec_generated bignum_montifier_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated bignum_optsub_unchecked_spec_generated
  word_recip_spec_generated aapcs64_call.rsamont aapcs64_call.vgrsa

/-- info: rind.aarch64.witness.rsaLoadClosed witnesses rind.aarch64.rsa_key_pair_from_pkcs8_closed; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_key_pair_from_pkcs8_closed using witness.rsaLoadClosed

#bv_axioms rsa_key_pair_from_pkcs8_closed bignum_bitsize_spec_generated bignum_cmp_lt_spec_generated
  bignum_eq_spec_generated bignum_montifier_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated bignum_optsub_unchecked_spec_generated
  word_recip_spec_generated aapcs64_call.rsamont aapcs64_call.vgrsa

/-- info: rind.aarch64.witness.sign2048 witnesses rind.aarch64.rsa2048_pkcs1_sha256_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness rsa2048_pkcs1_sha256_sign_spec using witness.sign2048

#bv_axioms rsa2048_pkcs1_sha256_sign_spec bignum_add_spec_generated bignum_cmp_lt_spec_generated
  bignum_copy_row_from_table_16_unchecked_spec_generated
  bignum_copy_row_from_table_32_unchecked_spec_generated
  bignum_copy_row_from_table_8n_unchecked_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_unchecked_spec_generated
  bignum_digitsize_spec_generated bignum_eq_spec_generated bignum_modsub_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.rsamont

/-- info: rind.aarch64.witness.signPss2048 witnesses rind.aarch64.rsa2048_pss_sha256_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness rsa2048_pss_sha256_sign_spec using witness.signPss2048

#bv_axioms rsa2048_pss_sha256_sign_spec bignum_add_spec_generated bignum_cmp_lt_spec_generated
  bignum_copy_row_from_table_16_unchecked_spec_generated
  bignum_copy_row_from_table_32_unchecked_spec_generated
  bignum_copy_row_from_table_8n_unchecked_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_unchecked_spec_generated
  bignum_digitsize_spec_generated bignum_eq_spec_generated bignum_modsub_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.rsamont

/-- info: rind.aarch64.witness.sha512Hardware witnesses rind.aarch64.sha512Hw; outside facts: [∃ c,
   low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok (some c)] -/
#guard_msgs in
#check_witness sha512Hw using witness.sha512Hardware

#bv_axioms sha512Hw aapcs64_call.vgsha512

/-- info: rind.aarch64.witness.sha512Checks witnesses rind.aarch64.runsSha512; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness runsSha512 using witness.sha512Checks

#bv_axioms runsSha512 aapcs64_call.vgsha512

/-- info: rind.aarch64.witness.sha512Dispatch witnesses rind.aarch64.sha512_compress_blocks_closed; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness sha512_compress_blocks_closed using witness.sha512Dispatch

#bv_axioms sha512_compress_blocks_closed compress_aligned_spec aapcs64_call.vgsha512

/-- info: rind.aarch64.witness.p256Routines witnesses rind.aarch64.p256Vg; outside facts: [] -/
#guard_msgs in
#check_witness p256Vg using witness.p256Routines

#bv_axioms p256Vg bignum_add_p256_spec_generated bignum_demont_p256_spec_generated
  bignum_eq_spec_generated bignum_montmul_p256_spec_generated bignum_montsqr_p256_spec_generated
  bignum_tomont_p256_spec_generated aapcs64_call.vgp256

/-- info: rind.aarch64.witness.p256Checks witnesses rind.aarch64.runsP256; outside facts: [(∃ t,
     low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness runsP256 using witness.p256Checks

#bv_axioms runsP256 bignum_add_p256_spec_generated bignum_demont_p256_spec_generated
  bignum_eq_spec_generated bignum_montmul_p256_spec_generated bignum_montsqr_p256_spec_generated
  bignum_tomont_p256_spec_generated aapcs64_call.vgp256

/-- info: rind.aarch64.witness.p384Routines witnesses rind.aarch64.p384Vg; outside facts: [] -/
#guard_msgs in
#check_witness p384Vg using witness.p384Routines

#bv_axioms p384Vg bignum_add_p384_spec_generated bignum_demont_p384_spec_generated
  bignum_eq_spec_generated bignum_montmul_p384_spec_generated bignum_montsqr_p384_spec_generated
  bignum_tomont_p384_spec_generated aapcs64_call.vgp384

/-- info: rind.aarch64.witness.p384Checks witnesses rind.aarch64.runsP384; outside facts: [(∃ t,
     low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness runsP384 using witness.p384Checks

#bv_axioms runsP384 bignum_add_p384_spec_generated bignum_demont_p384_spec_generated
  bignum_eq_spec_generated bignum_montmul_p384_spec_generated bignum_montsqr_p384_spec_generated
  bignum_tomont_p384_spec_generated aapcs64_call.vgp384

private theorem discharge_witness_digest (h : Sha512Checks) :
    hypotheses_of% sha512_family_digest := witness.digest (runsSha512 h)

private theorem discharge_witness_digestContext (h : Sha512Checks) :
    hypotheses_of% sha512_family_context := witness.digestContext (runsSha512 h)

private theorem discharge_witness_newKey (h : Sha512Checks) :
    hypotheses_of% key_new_spec := witness.newKey (runsSha512 h)

private theorem discharge_witness_sign (h : Sha512Checks) :
    hypotheses_of% sign_spec := witness.sign (runsSha512 h)

private theorem discharge_witness_verify (h : Sha512Checks) :
    hypotheses_of% verify_spec := witness.verify (runsSha512 h)

private theorem discharge_witness_withKey (h : Sha512Checks) :
    hypotheses_of% context_with_key_spec := witness.withKey (runsSha512 h)

private theorem discharge_witness_update (h : Sha512Checks) :
    hypotheses_of% context_update_spec' := witness.update (runsSha512 h)

private theorem discharge_witness_finish (h : Sha512Checks) :
    hypotheses_of% context_sign_spec := witness.finish (runsSha512 h)

private theorem discharge_witness_prk (h : Sha512Checks) :
    hypotheses_of% kdf.prk_fill_spec := witness.prk (runsSha512 h)

private theorem discharge_witness_expand (h : Sha512Checks) :
    hypotheses_of% kdf.hkdf_fill := witness.expand (runsSha512 h)

private theorem discharge_witness_expandHmac (h : Sha512Checks) :
    hypotheses_of% kdf.expand_hmac_spec := witness.expandHmac (runsSha512 h)

private theorem discharge_witness_newPrk (h : Sha512Checks) :
    hypotheses_of% kdf.prk_new_fill := witness.newPrk (runsSha512 h)

private theorem discharge_witness_hkdfAesGcm (h : Sha512Checks) (hg : witness.GcmChecks) :
    hypotheses_of% kdf.expand_aes_gcm_spec := witness.hkdfAesGcm (runsSha512 h) hg

private theorem discharge_witness_hkdfChaCha (h : Sha512Checks) :
    hypotheses_of% kdf.expand_chacha20_poly1305_spec := witness.hkdfChaCha (runsSha512 h)

private theorem discharge_witness_derive (h : Sha512Checks) :
    hypotheses_of% kdf.derive_spec := witness.derive (runsSha512 h)

private theorem discharge_witness_hpkeDh (h : Sha512Checks) :
    hypotheses_of% kdf.shared_secret_dh_spec := witness.hpkeDh (runsSha512 h)

private theorem discharge_witness_hpkeExport (h : Sha512Checks) :
    hypotheses_of% kdf.exporter_export_spec := witness.hpkeExport (runsSha512 h)

private theorem discharge_witness_hpke_context_export_spec (h : Sha512Checks) :
    hypotheses_of% kdf.context_export_spec := witness.hpke.context_export_spec (runsSha512 h)

private theorem discharge_witness_hpke_sender_seal_spec (h : Sha512Checks)
    (hs : witness.SealFacts) :
    hypotheses_of% kdf.sender_seal_spec := witness.hpke.sender_seal_spec (runsSha512 h) hs

private theorem discharge_witness_hpke_recipient_open_spec (h : Sha512Checks)
    (hs : witness.OpenFacts) :
    hypotheses_of% kdf.recipient_open_spec := witness.hpke.recipient_open_spec (runsSha512 h) hs

private theorem discharge_witness_hpkeExporterSchedule (h : Sha512Checks) :
    hypotheses_of% kdf.exporter_schedule_spec := witness.hpkeExporterSchedule (runsSha512 h)

private theorem discharge_witness_hpkeSchedule (h : Sha512Checks) :
    hypotheses_of% kdf.schedule_spec := witness.hpkeSchedule (runsSha512 h)

private theorem discharge_witness_hpke_sender_result (h : Runs) (h3 : RunsSha3)
    (h5 : Sha512Checks) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% setup.sender_result := witness.hpke.sender_result h h3 (runsSha512 h5) hf

private theorem discharge_witness_hpke_recipient_result (h : Runs) (h5 : Sha512Checks) :
    hypotheses_of% setup.recipient_result := witness.hpke.recipient_result h (runsSha512 h5)

private theorem discharge_witness_hpke_dh_derive_p384 (h : Runs) (hv : P384Checks)
    (h5 : Sha512Checks) :
    hypotheses_of% setup.dh_derive_p384 := witness.hpke.dh_derive_p384 h (runsP384 hv) (runsSha512 h5)

private theorem discharge_witness_hpke_dh_derive_p521 (h : Runs) (h5 : Sha512Checks) :
    hypotheses_of% setup.dh_derive_p521 := witness.hpke.dh_derive_p521 h (runsSha512 h5)

private theorem discharge_witness_hpke_dh_decap_result (h : Runs) (h5 : Sha512Checks) :
    hypotheses_of% setup.dh_decap_result := witness.hpke.dh_decap_result h (runsSha512 h5)

private theorem discharge_witness_hpke_first_seal (h : Sha512Checks) (hs : witness.SealFacts) :
    hypotheses_of% setup.first_seal := witness.hpke.first_seal (runsSha512 h) hs

private theorem discharge_witness_hpke_first_open (h : Sha512Checks) (hs : witness.OpenFacts) :
    hypotheses_of% setup.first_open := witness.hpke.first_open (runsSha512 h) hs

private theorem discharge_witness_hpke_export_context (h : Sha512Checks) :
    hypotheses_of% setup.export_context := witness.hpke.export_context (runsSha512 h)

private theorem discharge_witness_hpke_export_only (h : Sha512Checks) :
    hypotheses_of% setup.export_only := witness.hpke.export_only (runsSha512 h)

private theorem discharge_witness_hpke_decapDh (h : Runs) (hh : Held) (h5 : Sha512Checks) :
    hypotheses_of% constructors.decap_dh_panic_free := witness.hpke.decapDh h hh (runsSha512 h5)

private theorem discharge_witness_hpke_load_nist (h : Runs) (hv : P256Checks) :
    hypotheses_of% constructors.load_nist := witness.hpke.load_nist h (runsP256 hv)

private theorem discharge_witness_hpke_derive_p384 (h : Runs) (hv : P384Checks) (h5 : Sha512Checks) :
    hypotheses_of% constructors.derive_p384 := witness.hpke.derive_p384 h (runsP384 hv) (runsSha512 h5)

private theorem discharge_witness_hpke_derive_p521 (h : Runs) (h5 : Sha512Checks) :
    hypotheses_of% constructors.derive_p521 := witness.hpke.derive_p521 h (runsSha512 h5)

private theorem discharge_witness_hpke_decap_dh (h : Runs) (hh : Held) (h5 : Sha512Checks) :
    hypotheses_of% constructors.decap_dh := witness.hpke.decap_dh h hh (runsSha512 h5)

private theorem discharge_witness_pbkdf2SecretNew (h : Sha512Checks)
    (hc : ∃ o, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok o) :
    hypotheses_of% kdf.secret_new_spec := witness.pbkdf2SecretNew (runsSha512 h) hc

private theorem discharge_witness_pbkdf2SecretDerive (h : Sha512Checks) :
    hypotheses_of% kdf.secret_derive_spec := witness.pbkdf2SecretDerive pbkdf2Runs (runsSha512 h)

private theorem discharge_witness_pbkdf2SecretVerify (h : Sha512Checks) :
    hypotheses_of% kdf.secret_verify_spec := witness.pbkdf2SecretVerify pbkdf2Runs (runsSha512 h)

private theorem discharge_witness_ed25519Generate (h : Runs) (hs : Sha512Checks)
    (hi : NoCurveIfma) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% ed25519_generate := witness.ed25519Generate h (runsSha512 hs) hi hf

private theorem discharge_witness_ed25519Load (h : Runs) (hs : Sha512Checks) (hi : NoCurveIfma) :
    hypotheses_of% ed25519_from_seed_and_public_key := witness.ed25519Load h (runsSha512 hs) hi

private theorem discharge_witness_ed25519Pkcs8 (h : Runs) (hs : Sha512Checks) (hi : NoCurveIfma) :
    hypotheses_of% ed25519_pkcs8_panic_free := witness.ed25519Pkcs8 h (runsSha512 hs) hi

private theorem discharge_witness_edSign (h : Runs) (hs : Sha512Checks) :
    hypotheses_of% ed25519_sign := witness.edSign h (runsSha512 hs)

private theorem discharge_witness_edVerify (h : Runs) (hs : Sha512Checks) :
    hypotheses_of% ed25519_key_pair_verify := witness.edVerify h (runsSha512 hs)

private theorem discharge_witness_ed25519Parse (h : Runs) (hs : Sha512Checks)
    (hc : NoCurveIfma) (ha : NoAvxIfma) :
    hypotheses_of% ed25519_public_key_new := witness.ed25519Parse h (runsSha512 hs) hc ha

private theorem discharge_witness_p384EcdsaSign (h : Runs) (hv : P384Checks) (hs : Sha512Checks)
    (hf : getrandom.Returns 16#usize) :
    hypotheses_of% p384_ecdsa_sign := witness.p384EcdsaSign h (runsP384 hv) (runsSha512 hs) hf

private theorem discharge_witness_p384EcdsaVerify (h : Runs) (hv : P384Checks) (hs : Sha512Checks) :
    hypotheses_of% p384_ecdsa_key_pair_verify := witness.p384EcdsaVerify h (runsP384 hv) (runsSha512 hs)

private theorem discharge_witness_p384EcdsaNew (h : Runs) (hv : P384Checks) (hs : Sha512Checks) :
    hypotheses_of% p384_ecdsa_public_key_new := witness.p384EcdsaNew h (runsP384 hv) (runsSha512 hs)

private theorem discharge_witness_p384EcdsaNewAsn1 (h : Runs) (hv : P384Checks) (hs : Sha512Checks) :
    hypotheses_of% p384_ecdsa_public_key_new_asn1 := witness.p384EcdsaNewAsn1 h (runsP384 hv) (runsSha512 hs)

private theorem discharge_witness_p521EcdsaSign (h : Runs) (hs : Sha512Checks)
    (hf : getrandom.Returns 16#usize) :
    hypotheses_of% p521_ecdsa_sign := witness.p521EcdsaSign h (runsSha512 hs) hf

private theorem discharge_witness_p521EcdsaVerify (h : Runs) (hs : Sha512Checks) :
    hypotheses_of% p521_ecdsa_key_pair_verify := witness.p521EcdsaVerify h (runsSha512 hs)

private theorem discharge_witness_p521EcdsaNew (h : Runs) (hs : Sha512Checks) :
    hypotheses_of% p521_ecdsa_public_key_new := witness.p521EcdsaNew h (runsSha512 hs)

private theorem discharge_witness_rsaSha512VerifySafe (h : Runs) (hs : Sha512Checks) :
    hypotheses_of% rsa_sha512_verify_panic_free := witness.rsaSha512VerifySafe h (runsSha512 hs)

private theorem discharge_witness_rsaSignLong (h : Runs) (hs : Sha512Checks) :
    hypotheses_of% rsa_pkcs1_sha384_sign_spec := witness.rsaSignLong h (runsSha512 hs)

private theorem discharge_witness_rsaSignLongSafe (h : Runs) (hs : Sha512Checks) :
    hypotheses_of% rsa_pkcs1_sha384_sign_panic_free := witness.rsaSignLongSafe h (runsSha512 hs)

private theorem discharge_witness_rsaPss384 (h : Runs) (hs : Sha512Checks)
    (hf : getrandom.Returns 48#usize) : hypotheses_of% rsa_pss_sha384_sign_spec := by
  obtain ⟨_, hb, rest⟩ := discharge_witness_rsaSignLong h hs
  exact ⟨h, hb, hf, rest⟩

private theorem discharge_witness_rsaPss384Safe (h : Runs) (hs : Sha512Checks)
    (hf : getrandom.Returns 48#usize) : hypotheses_of% rsa_pss_sha384_sign_panic_free := by
  obtain ⟨_, hb, rest⟩ := discharge_witness_rsaSignLongSafe h hs
  exact ⟨h, hb, hf, rest⟩

private theorem discharge_witness_rsaPss512 (h : Runs) (hs : Sha512Checks)
    (hf : getrandom.Returns 64#usize) : hypotheses_of% rsa_pss_sha512_sign_spec := by
  obtain ⟨_, hb, rest⟩ := discharge_witness_rsaSignLong h hs
  exact ⟨h, hb, hf, rest⟩

private theorem discharge_witness_rsaPss512Safe (h : Runs) (hs : Sha512Checks)
    (hf : getrandom.Returns 64#usize) : hypotheses_of% rsa_pss_sha512_sign_panic_free := by
  obtain ⟨_, hb, rest⟩ := discharge_witness_rsaSignLongSafe h hs
  exact ⟨h, hb, hf, rest⟩

private theorem discharge_witness_rsaGeneric (h : Runs) (hc : witness.Sha256Checks) :
    hypotheses_of% rsa_pkcs1_sign_spec := by
  obtain ⟨_, hb, rest⟩ := witness.rsaSignSafe h hc
  exact ⟨h, .sha256, RsaHash.pkcs1Spec256 hb, rest⟩

private theorem discharge_witness_rsaGenericPss (h : Runs) (hc : witness.Sha256Checks)
    (hf : getrandom.Returns 32#usize) : hypotheses_of% rsa_pss_sign_spec := by
  obtain ⟨_, hb, rest⟩ := witness.rsaSignSafe h hc
  exact ⟨h, .sha256, RsaHash.pssSpec256 hb, hf, rest⟩

private theorem discharge_witness_slh_verify (h : witness.slh.Checks) (h5 : Sha512Checks)
    (h3 : RunsSha3) (he : ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) :
    hypotheses_of% SlhDsaApi.api_verify_spec := witness.slh.verify h (runsSha512 h5) h3 he

private theorem discharge_witness_slh_sign (h : witness.slh.Checks) (h5 : Sha512Checks)
    (h3 : RunsSha3) (hf : getrandom.Returns 16#usize) :
    hypotheses_of% SlhDsaSign.api_sign_spec := witness.slh.sign h (runsSha512 h5) h3 hf

private theorem discharge_witness_slh_generate (h : witness.slh.Checks) (h5 : Sha512Checks)
    (h3 : RunsSha3) (hf : getrandom.Returns 48#usize) :
    hypotheses_of% SlhDsaSign.api_generate_spec := witness.slh.generate h (runsSha512 h5) h3 hf

private theorem discharge_witness_slh_load (h : witness.slh.Checks) (h5 : Sha512Checks)
    (h3 : RunsSha3) :
    hypotheses_of% SlhDsaSign.from_secret_key_spec := witness.slh.load h (runsSha512 h5) h3

private theorem discharge_witness_slh_pkcs8 (h : witness.slh.Checks) (h5 : Sha512Checks)
    (h3 : RunsSha3) :
    hypotheses_of% SlhDsaSign.pkcs8_panic_free := witness.slh.pkcs8 h (runsSha512 h5) h3

private theorem discharge_witness_p256EcdsaSha512Safe (h : Runs) (hv : P256Checks)
    (hs : Sha512Checks) :
    hypotheses_of% p256_ecdsa_sha512_verify_panic_free :=
  witness.p256EcdsaSha512Safe h (runsP256 hv) (runsSha512 hs)

private theorem discharge_witness_p256Generate (h : Runs) (hc : P256Checks)
    (hd : ∀ i, ∃ p, mid.p256.PrivateKey.draw i (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p) :
    hypotheses_of% p256_generate := witness.p256Generate h (runsP256 hc) hd

private theorem discharge_witness_p256FromScalar (h : Runs) (hc : P256Checks) :
    hypotheses_of% p256_from_scalar := witness.p256FromScalar h (runsP256 hc)

private theorem discharge_witness_p256Agree (h : Runs) (hc : P256Checks) :
    hypotheses_of% p256_agree := witness.p256Agree h (runsP256 hc)

private theorem discharge_witness_p384Generate (h : Runs) (hc : P384Checks)
    (hd : ∀ i, ∃ p, mid.p384.PrivateKey.draw i (Aeneas.Std.Array.repeat 48#usize 0#u8).to_slice = Aeneas.Std.Result.ok p) :
    hypotheses_of% p384_generate := witness.p384Generate h (runsP384 hc) hd

private theorem discharge_witness_p384FromScalar (h : Runs) (hc : P384Checks) :
    hypotheses_of% p384_from_scalar := witness.p384FromScalar h (runsP384 hc)

private theorem discharge_witness_hpke_dh_derive_p256 (h : Runs) (hv : P256Checks)
    (h2 : witness.Sha256Checks) :
    hypotheses_of% setup.dh_derive_p256 := witness.hpke.dh_derive_p256 h (runsP256 hv) h2

private theorem discharge_witness_hpke_derive_p256 (h : Runs) (hv : P256Checks) (h2 : witness.Sha256Checks) :
    hypotheses_of% constructors.derive_p256 := witness.hpke.derive_p256 h (runsP256 hv) h2

private theorem discharge_witness_p256EcdsaGenerate (h : Runs) (hv : P256Checks) (held : Held)
    (hf : getrandom.Returns 32#usize) :
    hypotheses_of% p256_ecdsa_generate := witness.p256EcdsaGenerate h (runsP256 hv) held hf

private theorem discharge_witness_p256EcdsaFromScalar (h : Runs) (hv : P256Checks) (held : Held) :
    hypotheses_of% p256_ecdsa_from_scalar_and_public_key :=
  witness.p256EcdsaFromScalar h (runsP256 hv) held

private theorem discharge_witness_p256EcdsaLoad (h : Runs) (hv : P256Checks) (held : Held) :
    hypotheses_of% p256_ecdsa_from_pkcs8 := witness.p256EcdsaLoad h (runsP256 hv) held

private theorem discharge_witness_p256EcdsaSign (h : Runs) (hv : P256Checks) (hs : witness.Sha256Checks)
    (hf : getrandom.Returns 16#usize) :
    hypotheses_of% p256_ecdsa_sign := witness.p256EcdsaSign h (runsP256 hv) hs hf

private theorem discharge_witness_p256EcdsaVerify (h : Runs) (hv : P256Checks) (hs : witness.Sha256Checks) :
    hypotheses_of% p256_ecdsa_key_pair_verify := witness.p256EcdsaVerify h (runsP256 hv) hs

private theorem discharge_witness_p256EcdsaNew (h : Runs) (hv : P256Checks) (hs : witness.Sha256Checks) :
    hypotheses_of% p256_ecdsa_public_key_new := witness.p256EcdsaNew h (runsP256 hv) hs

private theorem discharge_witness_p256EcdsaNewAsn1 (h : Runs) (hv : P256Checks) (hs : witness.Sha256Checks) :
    hypotheses_of% p256_ecdsa_public_key_new_asn1 := witness.p256EcdsaNewAsn1 h (runsP256 hv) hs

private theorem discharge_witness_p384EcdsaGenerate (h : Runs) (hv : P384Checks) (held : Held)
    (hf : getrandom.Returns 48#usize) :
    hypotheses_of% p384_ecdsa_generate := witness.p384EcdsaGenerate h (runsP384 hv) held hf

private theorem discharge_witness_p384EcdsaFromScalar (h : Runs) (hv : P384Checks) (held : Held) :
    hypotheses_of% p384_ecdsa_from_scalar_and_public_key :=
  witness.p384EcdsaFromScalar h (runsP384 hv) held

private theorem discharge_witness_p384EcdsaLoad (h : Runs) (hv : P384Checks) (held : Held) :
    hypotheses_of% p384_ecdsa_from_pkcs8 := witness.p384EcdsaLoad h (runsP384 hv) held

private theorem discharge_witness_p384EcdsaSha256Safe (h : Runs) (hv : P384Checks)
    (hs : witness.Sha256Checks) :
    hypotheses_of% p384_ecdsa_sha256_verify_panic_free :=
  witness.p384EcdsaSha256Safe h (runsP384 hv) hs

private theorem discharge_witness_p256SigningPkcs8 (h : Runs) (hv : P256Checks) (held : Held) :
    hypotheses_of% p256_signing_pkcs8_panic_free := witness.p256SigningPkcs8 h (runsP256 hv) held

private theorem discharge_witness_p256SigningSec1 (h : Runs) (hv : P256Checks) (held : Held) :
    hypotheses_of% p256_signing_sec1_panic_free := witness.p256SigningSec1 h (runsP256 hv) held

private theorem discharge_witness_p256SigningScalar (h : Runs) (hv : P256Checks) (held : Held) :
    hypotheses_of% p256_signing_scalar_panic_free := witness.p256SigningScalar h (runsP256 hv) held

private theorem discharge_witness_p384SigningPkcs8 (h : Runs) (hv : P384Checks) (held : Held) :
    hypotheses_of% p384_signing_pkcs8_panic_free := witness.p384SigningPkcs8 h (runsP384 hv) held

private theorem discharge_witness_p384SigningSec1 (h : Runs) (hv : P384Checks) (held : Held) :
    hypotheses_of% p384_signing_sec1_panic_free := witness.p384SigningSec1 h (runsP384 hv) held

private theorem discharge_witness_p384SigningScalar (h : Runs) (hv : P384Checks) (held : Held) :
    hypotheses_of% p384_signing_scalar_panic_free := witness.p384SigningScalar h (runsP384 hv) held

private theorem discharge_witness_ecdsaSigningPkcs8 (h : Runs) (hv256 : P256Checks)
    (hv384 : P384Checks) (held : Held) :
    hypotheses_of% ecdsa_signing_pkcs8_panic_free :=
  witness.ecdsaSigningPkcs8 h (runsP256 hv256) (runsP384 hv384) held

private theorem discharge_witness_ecdsaSigningSec1 (h : Runs) (hv256 : P256Checks)
    (hv384 : P384Checks) (held : Held) :
    hypotheses_of% ecdsa_signing_sec1_panic_free :=
  witness.ecdsaSigningSec1 h (runsP256 hv256) (runsP384 hv384) held

private theorem discharge_witness_ecdsaSigningScalar (h : Runs) (hv256 : P256Checks)
    (hv384 : P384Checks) (held : Held) :
    hypotheses_of% ecdsa_signing_scalar_panic_free :=
  witness.ecdsaSigningScalar h (runsP256 hv256) (runsP384 hv384) held

/-- info: rind.aarch64.witness.x25519Generate witnesses rind.aarch64.x25519_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 ∃ o, low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok o,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness x25519_generate using witness.x25519Generate

/-- info: 'rind.aarch64.x25519_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_spec_generated] -/
#guard_msgs in
#print axioms x25519_generate

/-- info: rind.aarch64.witness.x25519FromScalar witnesses rind.aarch64.x25519_from_scalar; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness x25519_from_scalar using witness.x25519FromScalar

/-- info: 'rind.aarch64.x25519_from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_spec_generated] -/
#guard_msgs in
#print axioms x25519_from_scalar

/-- info: rind.aarch64.witness.x25519FromScalar witnesses rind.aarch64.x25519_from_scalar_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs (whitespace := lax) in
#check_witness x25519_from_scalar_panic_free using witness.x25519FromScalar

/-- info: 'rind.aarch64.x25519_from_scalar_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_spec_generated] -/
#guard_msgs (whitespace := lax) in
#print axioms x25519_from_scalar_panic_free

/-- info: rind.aarch64.witness.x25519FromScalar witnesses rind.aarch64.x25519_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs (whitespace := lax) in
#check_witness x25519_pkcs8_panic_free using witness.x25519FromScalar

/-- info: 'rind.aarch64.x25519_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_spec_generated] -/
#guard_msgs (whitespace := lax) in
#print axioms x25519_pkcs8_panic_free

/-- info: rind.aarch64.witness.x25519Public witnesses rind.aarch64.x25519_public_key; outside facts: []; additional axioms: [rind.aarch64.curve25519_x25519base_spec_generated] -/
#guard_msgs in
#check_witness x25519_public_key using witness.x25519Public
  with [curve25519_x25519base_spec_generated]

/-- info: 'rind.aarch64.x25519_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms x25519_public_key

/-- info: rind.aarch64.witness.x25519Agree witnesses rind.aarch64.x25519_agree; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness x25519_agree using witness.x25519Agree

/-- info: 'rind.aarch64.x25519_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_eq_spec_generated,
 curve25519_x25519_spec_generated] -/
#guard_msgs in
#print axioms x25519_agree

/-- info: rind.aarch64.witness.bytes32 witnesses rind.aarch64.x25519_shared_secret; outside facts: [] -/
#guard_msgs in
#check_witness x25519_shared_secret using witness.bytes32

/-- info: 'rind.aarch64.x25519_shared_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms x25519_shared_secret

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p256Generate witnesses rind.aarch64.p256_generate; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 ∀ (i : ℕ),
   ∃ p,
     mid.p256.PrivateKey.draw i (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice =
       Aeneas.Std.Result.ok p]; additional axioms: [rind.aarch64.aapcs64_call.vgp256] and bv_decide's -/
#guard_msgs in
#bv_witness p256_generate using discharge_witness_p256Generate with [rind.aarch64.aapcs64_call.vgp256]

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
 p256_scalarmulbase_spec_generated] -/
#guard_msgs in
#print axioms p256_generate

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p256FromScalar witnesses rind.aarch64.p256_from_scalar; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t,
     low.aarch64.p256_vg.P256.check_public_key =
       Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.aapcs64_call.vgp256] and bv_decide's -/
#guard_msgs in
#bv_witness p256_from_scalar using discharge_witness_p256FromScalar with [rind.aarch64.aapcs64_call.vgp256]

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
 p256_scalarmulbase_spec_generated] -/
#guard_msgs in
#print axioms p256_from_scalar

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p256FromScalar witnesses rind.aarch64.p256_from_scalar_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t,
     low.aarch64.p256_vg.P256.check_public_key =
       Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.aapcs64_call.vgp256] and bv_decide's -/
#guard_msgs in
#bv_witness p256_from_scalar_panic_free using discharge_witness_p256FromScalar with [rind.aarch64.aapcs64_call.vgp256]

/-- info: 'rind.aarch64.p256_from_scalar_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmulbase_spec_generated] -/
#guard_msgs in
#print axioms p256_from_scalar_panic_free

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p256FromScalar witnesses rind.aarch64.p256_from_pkcs8; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t,
     low.aarch64.p256_vg.P256.check_public_key =
       Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.aapcs64_call.vgp256] and bv_decide's -/
#guard_msgs in
#bv_witness p256_from_pkcs8 using discharge_witness_p256FromScalar with [rind.aarch64.aapcs64_call.vgp256]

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
 p256_scalarmulbase_spec_generated] -/
#guard_msgs in
#print axioms p256_from_pkcs8

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p256FromScalar witnesses rind.aarch64.p256_from_sec1; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t,
     low.aarch64.p256_vg.P256.check_public_key =
       Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.aapcs64_call.vgp256] and bv_decide's -/
#guard_msgs in
#bv_witness p256_from_sec1 using discharge_witness_p256FromScalar with [rind.aarch64.aapcs64_call.vgp256]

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
 p256_scalarmulbase_spec_generated] -/
#guard_msgs in
#print axioms p256_from_sec1

/-- info: rind.aarch64.witness.p256Public witnesses rind.aarch64.p256_public_key; outside facts: [] -/
#guard_msgs in
#check_witness p256_public_key using witness.p256Public

/-- info: 'rind.aarch64.p256_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p256_public_key

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p256Agree witnesses rind.aarch64.p256_agree; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t,
     low.aarch64.p256_vg.P256.check_public_key =
       Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.aapcs64_call.vgp256] and bv_decide's -/
#guard_msgs in
#bv_witness p256_agree using discharge_witness_p256Agree with [rind.aarch64.aapcs64_call.vgp256]

/-- info: 'rind.aarch64.p256_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmul_spec_generated] -/
#guard_msgs in
#print axioms p256_agree

/-- info: rind.aarch64.witness.bytes32 witnesses rind.aarch64.p256_shared_secret; outside facts: [] -/
#guard_msgs in
#check_witness p256_shared_secret using witness.bytes32

/-- info: 'rind.aarch64.p256_shared_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p256_shared_secret

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p384Generate witnesses rind.aarch64.p384_generate; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 ∀ (i : ℕ),
   ∃ p,
     mid.p384.PrivateKey.draw i (Aeneas.Std.Array.repeat 48#usize 0#u8).to_slice =
       Aeneas.Std.Result.ok p]; additional axioms: [rind.aarch64.aapcs64_call.vgp384] and bv_decide's -/
#guard_msgs in
#bv_witness p384_generate using discharge_witness_p384Generate with [rind.aarch64.aapcs64_call.vgp384]

#bv_axioms p384_generate bignum_add_p384_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_p384_spec_generated
  bignum_eq_spec_generated bignum_inv_p384_spec_generated bignum_mod_n384_spec_generated
  bignum_montmul_p384_spec_generated bignum_montsqr_p384_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p384_spec_generated
  bignum_tomont_p384_spec_generated p384_montjdouble_spec_generated
  p384_montjmixadd_unequal_spec_generated aapcs64_call.mixadd

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p384FromScalar witnesses rind.aarch64.p384_from_scalar; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t,
     low.aarch64.p384_vg.Verify.check =
       Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.aapcs64_call.vgp384] and bv_decide's -/
#guard_msgs in
#bv_witness p384_from_scalar using discharge_witness_p384FromScalar with [rind.aarch64.aapcs64_call.vgp384]

#bv_axioms p384_from_scalar bignum_add_p384_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_p384_spec_generated
  bignum_eq_spec_generated bignum_inv_p384_spec_generated bignum_mod_n384_spec_generated
  bignum_montmul_p384_spec_generated bignum_montsqr_p384_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p384_spec_generated
  bignum_tomont_p384_spec_generated p384_montjdouble_spec_generated
  p384_montjmixadd_unequal_spec_generated aapcs64_call.mixadd

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p384FromScalar witnesses rind.aarch64.p384_from_scalar_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t,
     low.aarch64.p384_vg.Verify.check =
       Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.aapcs64_call.vgp384] and bv_decide's -/
#guard_msgs in
#bv_witness p384_from_scalar_panic_free using discharge_witness_p384FromScalar with [rind.aarch64.aapcs64_call.vgp384]

#bv_axioms p384_from_scalar_panic_free bignum_add_p384_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_p384_spec_generated
  bignum_eq_spec_generated bignum_inv_p384_spec_generated bignum_mod_n384_spec_generated
  bignum_montmul_p384_spec_generated bignum_montsqr_p384_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p384_spec_generated
  bignum_tomont_p384_spec_generated p384_montjdouble_spec_generated
  p384_montjmixadd_unequal_spec_generated aapcs64_call.mixadd

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p384FromScalar witnesses rind.aarch64.p384_from_pkcs8; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t,
     low.aarch64.p384_vg.Verify.check =
       Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.aapcs64_call.vgp384] and bv_decide's -/
#guard_msgs in
#bv_witness p384_from_pkcs8 using discharge_witness_p384FromScalar with [rind.aarch64.aapcs64_call.vgp384]

#bv_axioms p384_from_pkcs8 bignum_add_p384_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_p384_spec_generated
  bignum_eq_spec_generated bignum_inv_p384_spec_generated bignum_mod_n384_spec_generated
  bignum_montmul_p384_spec_generated bignum_montsqr_p384_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p384_spec_generated
  bignum_tomont_p384_spec_generated p384_montjdouble_spec_generated
  p384_montjmixadd_unequal_spec_generated aapcs64_call.mixadd

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p384FromScalar witnesses rind.aarch64.p384_from_sec1; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t,
     low.aarch64.p384_vg.Verify.check =
       Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.aapcs64_call.vgp384] and bv_decide's -/
#guard_msgs in
#bv_witness p384_from_sec1 using discharge_witness_p384FromScalar with [rind.aarch64.aapcs64_call.vgp384]

#bv_axioms p384_from_sec1 bignum_add_p384_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_p384_spec_generated
  bignum_eq_spec_generated bignum_inv_p384_spec_generated bignum_mod_n384_spec_generated
  bignum_montmul_p384_spec_generated bignum_montsqr_p384_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p384_spec_generated
  bignum_tomont_p384_spec_generated p384_montjdouble_spec_generated
  p384_montjmixadd_unequal_spec_generated aapcs64_call.mixadd

/-- info: rind.aarch64.witness.p384Public witnesses rind.aarch64.p384_public_key; outside facts: [] -/
#guard_msgs in
#check_witness p384_public_key using witness.p384Public

/-- info: 'rind.aarch64.p384_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p384_public_key

/-- info: rind.aarch64.witness.p384Agree witnesses rind.aarch64.p384_agree; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness p384_agree using witness.p384Agree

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

/-- info: rind.aarch64.witness.bytes48 witnesses rind.aarch64.p384_shared_secret; outside facts: [] -/
#guard_msgs in
#check_witness p384_shared_secret using witness.bytes48

/-- info: 'rind.aarch64.p384_shared_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p384_shared_secret

/-- info: rind.aarch64.witness.p384Select witnesses rind.aarch64.bignum_aff_point_select_p384_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_aff_point_select_p384_spec using witness.p384Select

/-- info: 'rind.aarch64.bignum_aff_point_select_p384_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_copy_row_from_table_unchecked_spec_generated] -/
#guard_msgs in
#print axioms bignum_aff_point_select_p384_spec

/-- info: rind.aarch64.witness.p521Select witnesses rind.aarch64.bignum_aff_point_select_p521_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_aff_point_select_p521_spec using witness.p521Select

#bv_axioms bignum_aff_point_select_p521_spec aapcs64_call.pointselect

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_digest witnesses rind.aarch64.sha512_family_digest; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness sha512_family_digest using discharge_witness_digest with [rind.aarch64.aapcs64_call.vgsha512]

/-- info: 'rind.aarch64.sha512_family_digest' depends on axioms: [propext, Classical.choice, Quot.sound, compress_aligned_spec] -/
#guard_msgs in
#print axioms sha512_family_digest

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_digestContext witnesses rind.aarch64.sha512_family_context; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness sha512_family_context using discharge_witness_digestContext with [rind.aarch64.aapcs64_call.vgsha512]

/-- info: 'rind.aarch64.sha512_family_context' depends on axioms: [propext, Classical.choice, Quot.sound, compress_aligned_spec] -/
#guard_msgs in
#print axioms sha512_family_context

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_newKey witnesses rind.aarch64.key_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness key_new_spec using discharge_witness_newKey with [rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms key_new_spec compress_aligned_spec sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.sha1

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_sign witnesses rind.aarch64.sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness sign_spec using discharge_witness_sign with [rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms sign_spec compress_aligned_spec sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.sha1

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_verify witnesses rind.aarch64.verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness verify_spec using discharge_witness_verify with [aapcs64_call.vgsha512]

#bv_axioms verify_spec compress_aligned_spec ct_compare_bytes_spec_generated
  sha256_block_data_order_hw_spec_generated sha256_block_data_order_nohw_spec_generated
  aapcs64_call.compare aapcs64_call.sha1

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_withKey witnesses rind.aarch64.context_with_key_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness context_with_key_spec using discharge_witness_withKey with [rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms context_with_key_spec compress_aligned_spec sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.sha1

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_update witnesses rind.aarch64.context_update_spec'; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness context_update_spec' using discharge_witness_update with [rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms context_update_spec' compress_aligned_spec sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.sha1

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_finish witnesses rind.aarch64.context_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness context_sign_spec using discharge_witness_finish with [rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms context_sign_spec compress_aligned_spec sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.sha1

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_sign witnesses rind.aarch64.kdf.salt_extract_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness kdf.salt_extract_spec using discharge_witness_sign with [rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms kdf.salt_extract_spec compress_aligned_spec sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.sha1

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_prk witnesses rind.aarch64.kdf.prk_fill_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness kdf.prk_fill_spec using discharge_witness_prk with [rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms kdf.prk_fill_spec compress_aligned_spec sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.sha1

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_expand witnesses rind.aarch64.kdf.hkdf_fill; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness kdf.hkdf_fill using discharge_witness_expand with [rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms kdf.hkdf_fill compress_aligned_spec sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.sha1

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_expandHmac witnesses rind.aarch64.kdf.expand_hmac_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness kdf.expand_hmac_spec using discharge_witness_expandHmac with [rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms kdf.expand_hmac_spec compress_aligned_spec sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.sha1

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_newPrk witnesses rind.aarch64.kdf.prk_new_fill; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness kdf.prk_new_fill using discharge_witness_newPrk with [rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms kdf.prk_new_fill compress_aligned_spec sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.sha1

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_hkdfAesGcm witnesses rind.aarch64.kdf.expand_aes_gcm_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt) ∧
   ∃ o,
     low.aarch64.cpu.HaveSha3.check =
       Aeneas.Std.Result.ok o]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness kdf.expand_aes_gcm_spec using discharge_witness_hkdfAesGcm with [rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms kdf.expand_aes_gcm_spec compress_aligned_spec sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.aes aapcs64_call.ghashneon
  aapcs64_call.ghashpmull aapcs64_call.sha1 aapcs64_call.vpaes

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_hkdfChaCha witnesses rind.aarch64.kdf.expand_chacha20_poly1305_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness kdf.expand_chacha20_poly1305_spec using discharge_witness_hkdfChaCha with [
    rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms kdf.expand_chacha20_poly1305_spec compress_aligned_spec
  sha256_block_data_order_hw_spec_generated sha256_block_data_order_nohw_spec_generated
  aapcs64_call.sha1

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_derive witnesses rind.aarch64.kdf.derive_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness kdf.derive_spec using discharge_witness_derive with [rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms kdf.derive_spec compress_aligned_spec sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.sha1

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_derive witnesses rind.aarch64.kdf.verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness kdf.verify_spec using discharge_witness_derive with [aapcs64_call.vgsha512]

#bv_axioms kdf.verify_spec compress_aligned_spec ct_compare_bytes_spec_generated
  sha256_block_data_order_hw_spec_generated sha256_block_data_order_nohw_spec_generated
  aapcs64_call.compare aapcs64_call.sha1

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_hpkeDh witnesses rind.aarch64.kdf.shared_secret_dh_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness kdf.shared_secret_dh_spec using discharge_witness_hpkeDh with [rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms kdf.shared_secret_dh_spec compress_aligned_spec sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.sha1

/-- info: rind.aarch64.witness.hpkeKem witnesses rind.aarch64.kdf.shared_secret_kem_spec; outside facts: [] -/
#guard_msgs in
#check_witness kdf.shared_secret_kem_spec using witness.hpkeKem

/-- info: 'rind.aarch64.kdf.shared_secret_kem_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kdf.shared_secret_kem_spec

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_hpkeExport witnesses rind.aarch64.kdf.exporter_export_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness kdf.exporter_export_spec using discharge_witness_hpkeExport with [rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms kdf.exporter_export_spec compress_aligned_spec sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.sha1

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_hpke_context_export_spec witnesses rind.aarch64.kdf.context_export_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness kdf.context_export_spec using discharge_witness_hpke_context_export_spec with [
    rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms kdf.context_export_spec compress_aligned_spec sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.sha1

/-- info: rind.aarch64.witness.hpke.sealing_step_spec witnesses rind.aarch64.kdf.sealing_step_spec; outside facts: [] -/
#guard_msgs in
#check_witness kdf.sealing_step_spec using witness.hpke.sealing_step_spec

/-- info: 'rind.aarch64.kdf.sealing_step_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kdf.sealing_step_spec

/-- info: rind.aarch64.witness.hpke.labeled_derive_seed_spec witnesses rind.aarch64.kdf.labeled_derive_seed_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness kdf.labeled_derive_seed_spec using witness.hpke.labeled_derive_seed_spec

/-- info: 'rind.aarch64.kdf.labeled_derive_seed_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms kdf.labeled_derive_seed_spec

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_hpke_sender_seal_spec witnesses rind.aarch64.kdf.sender_seal_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     chacha20.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok
         (some
           t)]; additional axioms: [rind.aarch64.compress_aligned_spec,
 rind.aarch64.sha256_block_data_order_hw_spec_generated,
 rind.aarch64.sha256_block_data_order_nohw_spec_generated,
 rind.aarch64.aapcs64_call.sha1,
 rind.aarch64.aapcs64_call.vgchacha20poly1305,
 rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness kdf.sender_seal_spec using discharge_witness_hpke_sender_seal_spec with [
    compress_aligned_spec, sha256_block_data_order_hw_spec_generated,
    sha256_block_data_order_nohw_spec_generated, aapcs64_call.sha1,
    aapcs64_call.vgchacha20poly1305, aapcs64_call.vgsha512]

#bv_axioms kdf.sender_seal_spec aes128_gcm_dec_alt_spec_generated aes128_gcm_dec_spec_generated
  aes128_gcm_enc_alt_spec_generated aes128_gcm_enc_spec_generated aes256_gcm_dec_alt_spec_generated
  aes256_gcm_dec_spec_generated aes256_gcm_enc_alt_spec_generated aes256_gcm_enc_spec_generated
  vg_aes_gcm_prepare_aes_ffi vg_aes_gcm_seal_contiguous_prepared_aes_ffi aapcs64_call.aes
  aapcs64_call.aesgcm aapcs64_call.aesgcmshort aapcs64_call.ghashneon aapcs64_call.ghashpmull
  aapcs64_call.vpaes

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_hpke_recipient_open_spec witnesses rind.aarch64.kdf.recipient_open_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     chacha20.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok
         (some
           t)]; additional axioms: [rind.aarch64.compress_aligned_spec,
 rind.aarch64.sha256_block_data_order_hw_spec_generated,
 rind.aarch64.sha256_block_data_order_nohw_spec_generated,
 rind.aarch64.aapcs64_call.sha1,
 rind.aarch64.aapcs64_call.vgchacha20poly1305,
 rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness kdf.recipient_open_spec using discharge_witness_hpke_recipient_open_spec with [
    compress_aligned_spec, sha256_block_data_order_hw_spec_generated,
    sha256_block_data_order_nohw_spec_generated, aapcs64_call.sha1,
    aapcs64_call.vgchacha20poly1305, aapcs64_call.vgsha512]

#bv_axioms kdf.recipient_open_spec aes128_gcm_dec_alt_spec_generated aes128_gcm_dec_spec_generated
  aes128_gcm_enc_alt_spec_generated aes128_gcm_enc_spec_generated aes256_gcm_dec_alt_spec_generated
  aes256_gcm_dec_spec_generated aes256_gcm_enc_alt_spec_generated aes256_gcm_enc_spec_generated
  ct_compare_bytes_spec_generated vg_aes_gcm_open_prepared_aes_ffi vg_aes_gcm_prepare_aes_ffi
  aapcs64_call.aes aapcs64_call.aesgcm aapcs64_call.aesgcmshort aapcs64_call.compare
  aapcs64_call.ghashneon aapcs64_call.ghashpmull aapcs64_call.vpaes

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_hpke_recipient_open_spec witnesses rind.aarch64.kdf.recipient_open_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     chacha20.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok
         (some
           t)]; additional axioms: [rind.aarch64.compress_aligned_spec,
 rind.aarch64.sha256_block_data_order_hw_spec_generated,
 rind.aarch64.sha256_block_data_order_nohw_spec_generated,
 rind.aarch64.aapcs64_call.sha1,
 rind.aarch64.aapcs64_call.vgchacha20poly1305,
 rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness kdf.recipient_open_panic_free using discharge_witness_hpke_recipient_open_spec with [
    compress_aligned_spec, sha256_block_data_order_hw_spec_generated,
    sha256_block_data_order_nohw_spec_generated, aapcs64_call.sha1,
    aapcs64_call.vgchacha20poly1305, aapcs64_call.vgsha512]

#bv_axioms kdf.recipient_open_panic_free aes128_gcm_dec_alt_spec_generated
  aes128_gcm_dec_spec_generated aes128_gcm_enc_alt_spec_generated aes128_gcm_enc_spec_generated
  aes256_gcm_dec_alt_spec_generated aes256_gcm_dec_spec_generated aes256_gcm_enc_alt_spec_generated
  aes256_gcm_enc_spec_generated ct_compare_bytes_spec_generated vg_aes_gcm_open_prepared_aes_ffi
  vg_aes_gcm_prepare_aes_ffi aapcs64_call.aes aapcs64_call.aesgcm aapcs64_call.aesgcmshort
  aapcs64_call.compare aapcs64_call.ghashneon aapcs64_call.ghashpmull aapcs64_call.vpaes

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_hpkeExporterSchedule witnesses rind.aarch64.kdf.exporter_schedule_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness kdf.exporter_schedule_spec using discharge_witness_hpkeExporterSchedule with [
    rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms kdf.exporter_schedule_spec compress_aligned_spec
  sha256_block_data_order_hw_spec_generated sha256_block_data_order_nohw_spec_generated
  aapcs64_call.sha1

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_hpkeSchedule witnesses rind.aarch64.kdf.schedule_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness kdf.schedule_spec using discharge_witness_hpkeSchedule with [rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms kdf.schedule_spec compress_aligned_spec sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.aes aapcs64_call.ghashneon
  aapcs64_call.ghashpmull aapcs64_call.sha1 aapcs64_call.vpaes

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_hpke_sender_result witnesses rind.aarch64.setup.sender_result; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512,
 rind.aarch64.mlkem_basemul_k2_generated,
 rind.aarch64.mlkem_basemul_k3_generated,
 rind.aarch64.mlkem_basemul_k4_generated,
 rind.aarch64.mlkem_compress_d10_generated,
 rind.aarch64.mlkem_compress_d11_generated,
 rind.aarch64.mlkem_compress_d4_generated,
 rind.aarch64.mlkem_compress_d5_generated,
 rind.aarch64.mlkem_intt_generated,
 rind.aarch64.mlkem_mulcache_compute_generated,
 rind.aarch64.mlkem_ntt_generated,
 rind.aarch64.mlkem_reduce_generated,
 rind.aarch64.mlkem_rej_uniform_vartime_generated,
 rind.aarch64.sha3_keccak2_f1600_spec_generated,
 rind.aarch64.sha3_keccak4_f1600_alt_spec_generated,
 rind.aarch64.sha3_keccak4_f1600_spec_generated,
 rind.aarch64.sha3_keccak_f1600_alt_spec_generated,
 rind.aarch64.sha3_keccak_f1600_spec_generated,
 rind.aarch64.vg_mlkem768_encaps_ffi,
 rind.aarch64.vg_mlkem768_encaps_h_ffi] and bv_decide's -/
#guard_msgs in
#bv_witness setup.sender_result using discharge_witness_hpke_sender_result with [
    rind.aarch64.aapcs64_call.vgsha512, mlkem_basemul_k2_generated, mlkem_basemul_k3_generated,
    mlkem_basemul_k4_generated, mlkem_compress_d10_generated, mlkem_compress_d11_generated,
    mlkem_compress_d4_generated, mlkem_compress_d5_generated, mlkem_intt_generated,
    mlkem_mulcache_compute_generated, mlkem_ntt_generated, mlkem_reduce_generated,
    mlkem_rej_uniform_vartime_generated, sha3_keccak2_f1600_spec_generated,
    sha3_keccak4_f1600_alt_spec_generated, sha3_keccak4_f1600_spec_generated,
    sha3_keccak_f1600_alt_spec_generated, sha3_keccak_f1600_spec_generated,
    vg_mlkem768_encaps_ffi, vg_mlkem768_encaps_h_ffi]

#bv_axioms setup.sender_result compress_aligned_spec sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.aes aapcs64_call.ghashneon
  aapcs64_call.ghashpmull aapcs64_call.sha1 aapcs64_call.vpaes

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_hpke_recipient_result witnesses rind.aarch64.setup.recipient_result; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok
           c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512,
 rind.aarch64.bignum_add_p384_spec_generated,
 rind.aarch64.bignum_demont_p384_spec_generated,
 rind.aarch64.bignum_eq_spec_generated,
 rind.aarch64.bignum_inv_p384_spec_generated,
 rind.aarch64.bignum_montmul_p384_spec_generated,
 rind.aarch64.bignum_montsqr_p384_spec_generated,
 rind.aarch64.bignum_mux_unchecked_spec_generated,
 rind.aarch64.bignum_neg_p384_spec_generated,
 rind.aarch64.bignum_tomont_p384_spec_generated,
 rind.aarch64.p384_montjscalarmul_spec_generated] and bv_decide's -/
#guard_msgs in
#bv_witness setup.recipient_result using discharge_witness_hpke_recipient_result with [
    rind.aarch64.aapcs64_call.vgsha512, bignum_add_p384_spec_generated,
    bignum_demont_p384_spec_generated, bignum_eq_spec_generated, bignum_inv_p384_spec_generated,
    bignum_montmul_p384_spec_generated, bignum_montsqr_p384_spec_generated,
    bignum_mux_unchecked_spec_generated, bignum_neg_p384_spec_generated,
    bignum_tomont_p384_spec_generated, p384_montjscalarmul_spec_generated]

#bv_axioms setup.recipient_result compress_aligned_spec sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.aes aapcs64_call.ghashneon
  aapcs64_call.ghashpmull aapcs64_call.sha1 aapcs64_call.vpaes

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_hpke_recipient_result witnesses rind.aarch64.setup.recipient_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok
           c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512,
 rind.aarch64.bignum_add_p384_spec_generated,
 rind.aarch64.bignum_demont_p384_spec_generated,
 rind.aarch64.bignum_eq_spec_generated,
 rind.aarch64.bignum_inv_p384_spec_generated,
 rind.aarch64.bignum_montmul_p384_spec_generated,
 rind.aarch64.bignum_montsqr_p384_spec_generated,
 rind.aarch64.bignum_mux_unchecked_spec_generated,
 rind.aarch64.bignum_neg_p384_spec_generated,
 rind.aarch64.bignum_tomont_p384_spec_generated,
 rind.aarch64.p384_montjscalarmul_spec_generated] and bv_decide's -/
#guard_msgs in
#bv_witness setup.recipient_panic_free using discharge_witness_hpke_recipient_result with [
    rind.aarch64.aapcs64_call.vgsha512, bignum_add_p384_spec_generated,
    bignum_demont_p384_spec_generated, bignum_eq_spec_generated, bignum_inv_p384_spec_generated,
    bignum_montmul_p384_spec_generated, bignum_montsqr_p384_spec_generated,
    bignum_mux_unchecked_spec_generated, bignum_neg_p384_spec_generated,
    bignum_tomont_p384_spec_generated, p384_montjscalarmul_spec_generated]

#bv_axioms setup.recipient_panic_free compress_aligned_spec
  sha256_block_data_order_hw_spec_generated sha256_block_data_order_nohw_spec_generated
  aapcs64_call.aes aapcs64_call.ghashneon aapcs64_call.ghashpmull aapcs64_call.sha1
  aapcs64_call.vpaes

/-- info: rind.aarch64.witness.hpke.x25519_parse witnesses rind.aarch64.setup.x25519_parse; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness setup.x25519_parse using witness.hpke.x25519_parse

/-- info: 'rind.aarch64.setup.x25519_parse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.x25519_parse

/-- info: rind.aarch64.witness.hpke.p256_parse witnesses rind.aarch64.setup.p256_parse; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness setup.p256_parse using witness.hpke.p256_parse

/-- info: 'rind.aarch64.setup.p256_parse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated] -/
#guard_msgs in
#print axioms setup.p256_parse

/-- info: rind.aarch64.witness.hpke.agreementSpki witnesses rind.aarch64.setup.agreement_spki_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness setup.agreement_spki_panic_free using witness.hpke.agreementSpki

/-- info: 'rind.aarch64.setup.agreement_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_add_p384_spec_generated,
 bignum_add_p521_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 bignum_tomont_p256_spec_generated,
 bignum_tomont_p384_spec_generated] -/
#guard_msgs (whitespace := lax) in
#print axioms setup.agreement_spki_panic_free

/-- info: rind.aarch64.witness.hpke.x25519_parse witnesses rind.aarch64.setup.p384_parse; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness setup.p384_parse using witness.hpke.x25519_parse

/-- info: 'rind.aarch64.setup.p384_parse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated] -/
#guard_msgs in
#print axioms setup.p384_parse

/-- info: rind.aarch64.witness.hpke.x25519_parse witnesses rind.aarch64.setup.p521_parse; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness setup.p521_parse using witness.hpke.x25519_parse

/-- info: 'rind.aarch64.setup.p521_parse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated] -/
#guard_msgs in
#print axioms setup.p521_parse

/-- info: rind.aarch64.witness.hpke.recipient_length witnesses rind.aarch64.setup.recipient_length; outside facts: [] -/
#guard_msgs in
#check_witness setup.recipient_length using witness.hpke.recipient_length

/-- info: 'rind.aarch64.setup.recipient_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.recipient_length

/-- info: rind.aarch64.witness.hpke.recipient_hybrid witnesses rind.aarch64.setup.recipient_hybrid; outside facts: [] -/
#guard_msgs in
#check_witness setup.recipient_hybrid using witness.hpke.recipient_hybrid

/-- info: 'rind.aarch64.setup.recipient_hybrid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.recipient_hybrid

/-- info: rind.aarch64.witness.hpke.dh_pair witnesses rind.aarch64.setup.dh_pair; outside facts: [] -/
#guard_msgs in
#check_witness setup.dh_pair using witness.hpke.dh_pair

/-- info: 'rind.aarch64.setup.dh_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.dh_pair

/-- info: rind.aarch64.witness.hpke.dh_derive_x25519 witnesses rind.aarch64.setup.dh_derive_x25519; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness setup.dh_derive_x25519 using witness.hpke.dh_derive_x25519

#bv_axioms setup.dh_derive_x25519 compress_aligned_spec curve25519_x25519base_spec_generated
  sha256_block_data_order_hw_spec_generated sha256_block_data_order_nohw_spec_generated
  aapcs64_call.sha1

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_hpke_dh_derive_p256 witnesses rind.aarch64.setup.dh_derive_p256; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t,
       low.aarch64.cpu.HaveCryptoExt.check =
         Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.aapcs64_call.vgp256] and bv_decide's -/
#guard_msgs in
#bv_witness setup.dh_derive_p256 using discharge_witness_hpke_dh_derive_p256 with [rind.aarch64.aapcs64_call.vgp256]

#bv_axioms setup.dh_derive_p256 bignum_add_p256_spec_generated bignum_demont_p256_spec_generated
  bignum_eq_spec_generated bignum_mod_n256_spec_generated bignum_montmul_p256_spec_generated
  bignum_montsqr_p256_spec_generated bignum_tomont_p256_spec_generated compress_aligned_spec
  p256_scalarmulbase_spec_generated sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.sha1

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_hpke_dh_derive_p384 witnesses rind.aarch64.setup.dh_derive_p384; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok
           c]; additional axioms: [rind.aarch64.aapcs64_call.vgp384, rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness setup.dh_derive_p384 using discharge_witness_hpke_dh_derive_p384 with [
    rind.aarch64.aapcs64_call.vgp384, rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms setup.dh_derive_p384 bignum_add_p384_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_p384_spec_generated
  bignum_eq_spec_generated bignum_inv_p384_spec_generated bignum_mod_n384_spec_generated
  bignum_montmul_p384_spec_generated bignum_montsqr_p384_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p384_spec_generated
  bignum_tomont_p384_spec_generated compress_aligned_spec p384_montjdouble_spec_generated
  p384_montjmixadd_unequal_spec_generated sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.mixadd aapcs64_call.sha1

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_hpke_dh_derive_p521 witnesses rind.aarch64.setup.dh_derive_p521; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness setup.dh_derive_p521 using discharge_witness_hpke_dh_derive_p521 with [aapcs64_call.vgsha512]

#bv_axioms setup.dh_derive_p521 bignum_add_p521_spec_generated bignum_eq_spec_generated
  bignum_inv_p521_spec_generated bignum_mod_n521_spec_generated bignum_mul_p521_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p521_spec_generated bignum_sqr_p521_spec_generated
  compress_aligned_spec p521_jdouble_spec_generated p521_jmixadd_spec_generated
  sha256_block_data_order_hw_spec_generated sha256_block_data_order_nohw_spec_generated
  aapcs64_call.pointselect aapcs64_call.sha1

/-- info: rind.aarch64.witness.hpke.recipient_parse witnesses rind.aarch64.setup.recipient_parse; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness setup.recipient_parse using witness.hpke.recipient_parse

/-- info: 'rind.aarch64.setup.recipient_parse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.recipient_parse

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_hpke_dh_decap_result witnesses rind.aarch64.setup.dh_decap_result; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok
           c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512,
 rind.aarch64.bignum_add_p384_spec_generated,
 rind.aarch64.bignum_demont_p384_spec_generated,
 rind.aarch64.bignum_eq_spec_generated,
 rind.aarch64.bignum_inv_p384_spec_generated,
 rind.aarch64.bignum_montmul_p384_spec_generated,
 rind.aarch64.bignum_montsqr_p384_spec_generated,
 rind.aarch64.bignum_mux_unchecked_spec_generated,
 rind.aarch64.bignum_neg_p384_spec_generated,
 rind.aarch64.bignum_tomont_p384_spec_generated,
 rind.aarch64.p384_montjscalarmul_spec_generated] and bv_decide's -/
#guard_msgs in
#bv_witness setup.dh_decap_result using discharge_witness_hpke_dh_decap_result with [
    rind.aarch64.aapcs64_call.vgsha512, bignum_add_p384_spec_generated,
    bignum_demont_p384_spec_generated, bignum_eq_spec_generated, bignum_inv_p384_spec_generated,
    bignum_montmul_p384_spec_generated, bignum_montsqr_p384_spec_generated,
    bignum_mux_unchecked_spec_generated, bignum_neg_p384_spec_generated,
    bignum_tomont_p384_spec_generated, p384_montjscalarmul_spec_generated]

#bv_axioms setup.dh_decap_result compress_aligned_spec sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.sha1

/-- info: rind.aarch64.witness.hpke.dh_encap_result witnesses rind.aarch64.setup.dh_encap_result; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness setup.dh_encap_result using witness.hpke.dh_encap_result

#bv_axioms setup.dh_encap_result compress_aligned_spec sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.sha1

/-- info: rind.aarch64.witness.hpke.pq_public witnesses rind.aarch64.setup.pq_public; outside facts: [] -/
#guard_msgs in
#check_witness setup.pq_public using witness.hpke.pq_public

/-- info: 'rind.aarch64.setup.pq_public' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.pq_public

/-- info: rind.aarch64.witness.hpke.pq_ciphertext witnesses rind.aarch64.setup.pq_ciphertext; outside facts: [] -/
#guard_msgs in
#check_witness setup.pq_ciphertext using witness.hpke.pq_ciphertext

/-- info: 'rind.aarch64.setup.pq_ciphertext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.pq_ciphertext

/-- info: rind.aarch64.witness.hpke.pq_public witnesses rind.aarch64.setup.pq_encap_result; outside facts: [] -/
#guard_msgs in
#check_witness setup.pq_encap_result using witness.hpke.pq_public

/-- info: 'rind.aarch64.setup.pq_encap_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.pq_encap_result

/-- info: rind.aarch64.witness.hpke.pq_decap_result witnesses rind.aarch64.setup.pq_decap_result; outside facts: [] -/
#guard_msgs in
#check_witness setup.pq_decap_result using witness.hpke.pq_decap_result

/-- info: 'rind.aarch64.setup.pq_decap_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.pq_decap_result

/-- info: rind.aarch64.witness.hpke.mlkem_seed witnesses rind.aarch64.setup.mlkem_seed; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_secret_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness setup.mlkem_seed using witness.hpke.mlkem_seed

/-- info: 'rind.aarch64.setup.mlkem_seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.mlkem_seed

/-- info: rind.aarch64.witness.hpke.xwing_seed witnesses rind.aarch64.setup.xwing_seed; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_secret_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness setup.xwing_seed using witness.hpke.xwing_seed

/-- info: 'rind.aarch64.setup.xwing_seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.xwing_seed

/-- info: rind.aarch64.witness.hpke.mlkem_bad_length witnesses rind.aarch64.setup.mlkem_bad_length; outside facts: [] -/
#guard_msgs in
#check_witness setup.mlkem_bad_length using witness.hpke.mlkem_bad_length

/-- info: 'rind.aarch64.setup.mlkem_bad_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.mlkem_bad_length

/-- info: rind.aarch64.witness.hpke.xwing_bad_length witnesses rind.aarch64.setup.xwing_bad_length; outside facts: [] -/
#guard_msgs in
#check_witness setup.xwing_bad_length using witness.hpke.xwing_bad_length

/-- info: 'rind.aarch64.setup.xwing_bad_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.xwing_bad_length

/-- info: rind.aarch64.witness.hpke.scalar_bytes witnesses rind.aarch64.setup.scalar_bytes; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_secret_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness setup.scalar_bytes using witness.hpke.scalar_bytes

/-- info: 'rind.aarch64.setup.scalar_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.scalar_bytes

/-- info: rind.aarch64.witness.hpke.dh_private witnesses rind.aarch64.setup.dh_private; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_secret_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness setup.dh_private using witness.hpke.dh_private

/-- info: 'rind.aarch64.setup.dh_private' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.dh_private

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_hpke_first_seal witnesses rind.aarch64.setup.first_seal; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     chacha20.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok
         (some
           t)]; additional axioms: [rind.aarch64.compress_aligned_spec,
 rind.aarch64.sha256_block_data_order_hw_spec_generated,
 rind.aarch64.sha256_block_data_order_nohw_spec_generated,
 rind.aarch64.aapcs64_call.sha1,
 rind.aarch64.aapcs64_call.vgchacha20poly1305,
 rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness setup.first_seal using discharge_witness_hpke_first_seal with [
    compress_aligned_spec, sha256_block_data_order_hw_spec_generated,
    sha256_block_data_order_nohw_spec_generated, aapcs64_call.sha1,
    aapcs64_call.vgchacha20poly1305, aapcs64_call.vgsha512]

#bv_axioms setup.first_seal aes128_gcm_dec_alt_spec_generated aes128_gcm_dec_spec_generated
  aes128_gcm_enc_alt_spec_generated aes128_gcm_enc_spec_generated aes256_gcm_dec_alt_spec_generated
  aes256_gcm_dec_spec_generated aes256_gcm_enc_alt_spec_generated aes256_gcm_enc_spec_generated
  vg_aes_gcm_prepare_aes_ffi vg_aes_gcm_seal_contiguous_prepared_aes_ffi aapcs64_call.aes
  aapcs64_call.aesgcm aapcs64_call.aesgcmshort aapcs64_call.ghashneon aapcs64_call.ghashpmull
  aapcs64_call.vpaes

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_hpke_first_open witnesses rind.aarch64.setup.first_open; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     chacha20.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok
         (some
           t)]; additional axioms: [rind.aarch64.compress_aligned_spec,
 rind.aarch64.sha256_block_data_order_hw_spec_generated,
 rind.aarch64.sha256_block_data_order_nohw_spec_generated,
 rind.aarch64.aapcs64_call.sha1,
 rind.aarch64.aapcs64_call.vgchacha20poly1305,
 rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness setup.first_open using discharge_witness_hpke_first_open with [
    compress_aligned_spec, sha256_block_data_order_hw_spec_generated,
    sha256_block_data_order_nohw_spec_generated, aapcs64_call.sha1,
    aapcs64_call.vgchacha20poly1305, aapcs64_call.vgsha512]

#bv_axioms setup.first_open aes128_gcm_dec_alt_spec_generated aes128_gcm_dec_spec_generated
  aes128_gcm_enc_alt_spec_generated aes128_gcm_enc_spec_generated aes256_gcm_dec_alt_spec_generated
  aes256_gcm_dec_spec_generated aes256_gcm_enc_alt_spec_generated aes256_gcm_enc_spec_generated
  ct_compare_bytes_spec_generated vg_aes_gcm_open_prepared_aes_ffi vg_aes_gcm_prepare_aes_ffi
  aapcs64_call.aes aapcs64_call.aesgcm aapcs64_call.aesgcmshort aapcs64_call.compare
  aapcs64_call.ghashneon aapcs64_call.ghashpmull aapcs64_call.vpaes

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_hpke_export_context witnesses rind.aarch64.setup.export_context; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness setup.export_context using discharge_witness_hpke_export_context with [rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms setup.export_context compress_aligned_spec sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.sha1

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_hpke_export_only witnesses rind.aarch64.setup.export_only; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness setup.export_only using discharge_witness_hpke_export_only with [rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms setup.export_only compress_aligned_spec sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.sha1

/-- info: rind.aarch64.witness.hpke.generate_result witnesses rind.aarch64.constructors.generate_result; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness constructors.generate_result using witness.hpke.generate_result

/-- info: 'rind.aarch64.constructors.generate_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms constructors.generate_result

/-- info: rind.aarch64.witness.hpke.parseDh witnesses rind.aarch64.constructors.parse_dh_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness constructors.parse_dh_panic_free using witness.hpke.parseDh
/-- info: 'rind.aarch64.constructors.parse_dh_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_add_p384_spec_generated,
 bignum_add_p521_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 bignum_tomont_p256_spec_generated,
 bignum_tomont_p384_spec_generated] -/
#guard_msgs (whitespace := lax) in
#print axioms constructors.parse_dh_panic_free

/-- info: rind.aarch64.witness.hpke.mlkemKeys witnesses rind.aarch64.constructors.mlkem_keys_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs (whitespace := lax) in
#check_witness constructors.mlkem_keys_panic_free using witness.hpke.mlkemKeys
/-- info: 'rind.aarch64.constructors.mlkem_keys_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 mlkem_tobytes_generated,
 mlkem_tomont_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_check_ek_ffi] -/
#guard_msgs (whitespace := lax) in
#print axioms constructors.mlkem_keys_panic_free

/-- info: rind.aarch64.witness.hpke.xwingKeys witnesses rind.aarch64.constructors.xwing_keys_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ o, low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok o] -/
#guard_msgs (whitespace := lax) in
#check_witness constructors.xwing_keys_panic_free using witness.hpke.xwingKeys
/-- info: 'rind.aarch64.constructors.xwing_keys_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_spec_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 mlkem_tobytes_generated,
 mlkem_tomont_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_check_ek_ffi] -/
#guard_msgs (whitespace := lax) in
#print axioms constructors.xwing_keys_panic_free

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_hpke_decapDh witnesses rind.aarch64.constructors.decap_dh_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness constructors.decap_dh_panic_free using discharge_witness_hpke_decapDh with [aapcs64_call.vgsha512]
#bv_axioms constructors.decap_dh_panic_free bignum_add_p256_spec_generated
  bignum_add_p384_spec_generated bignum_add_p521_spec_generated bignum_demont_p256_spec_generated
  bignum_demont_p384_spec_generated bignum_eq_spec_generated bignum_inv_p384_spec_generated
  bignum_inv_p521_spec_generated bignum_montmul_p256_spec_generated
  bignum_montmul_p384_spec_generated bignum_montsqr_p256_spec_generated
  bignum_montsqr_p384_spec_generated bignum_mul_p521_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p256_spec_generated bignum_neg_p384_spec_generated
  bignum_neg_p521_spec_generated bignum_sqr_p521_spec_generated bignum_tomont_p256_spec_generated
  bignum_tomont_p384_spec_generated compress_aligned_spec curve25519_x25519_spec_generated
  p256_scalarmul_spec_generated p384_montjscalarmul_spec_generated p521_jscalarmul_spec_generated
  sha256_block_data_order_hw_spec_generated sha256_block_data_order_nohw_spec_generated
  aapcs64_call.aes aapcs64_call.ghashneon aapcs64_call.ghashpmull aapcs64_call.sha1
  aapcs64_call.vpaes

/-- info: rind.aarch64.witness.hpke.mlkem_decap_panic_free witnesses rind.aarch64.constructors.mlkem_decap_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs (whitespace := lax) in
#check_witness constructors.mlkem_decap_panic_free using witness.hpke.mlkem_decap_panic_free
#bv_axioms constructors.mlkem_decap_panic_free compress_aligned_spec ct_compare_bytes_spec_generated
  mlkem_basemul_k2_generated mlkem_basemul_k3_generated mlkem_basemul_k4_generated
  mlkem_compress_d10_generated mlkem_compress_d11_generated mlkem_compress_d4_generated
  mlkem_compress_d5_generated mlkem_intt_generated mlkem_mulcache_compute_generated
  mlkem_ntt_generated mlkem_reduce_generated mlkem_rej_uniform_vartime_generated
  sha256_block_data_order_hw_spec_generated sha256_block_data_order_nohw_spec_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.aes aapcs64_call.compare aapcs64_call.ghashneon
  aapcs64_call.ghashpmull aapcs64_call.sha1 aapcs64_call.vpaes

/-- info: rind.aarch64.witness.hpke.xwing_decap_panic_free witnesses rind.aarch64.constructors.xwing_decap_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check =
   Aeneas.Std.Result.ok
     none]; additional axioms: [rind.aarch64.curve25519_x25519base_spec_generated,
 rind.aarch64.mlkem_tobytes_generated,
 rind.aarch64.mlkem_tomont_generated] -/
#guard_msgs (whitespace := lax) in
#check_witness constructors.xwing_decap_panic_free using witness.hpke.xwing_decap_panic_free with [
  curve25519_x25519base_spec_generated,
  mlkem_tobytes_generated,
  mlkem_tomont_generated]
#bv_axioms constructors.xwing_decap_panic_free compress_aligned_spec ct_compare_bytes_spec_generated
  curve25519_x25519_spec_generated mlkem_basemul_k2_generated mlkem_basemul_k3_generated
  mlkem_basemul_k4_generated mlkem_compress_d10_generated mlkem_compress_d11_generated
  mlkem_compress_d4_generated mlkem_compress_d5_generated mlkem_intt_generated
  mlkem_mulcache_compute_generated mlkem_ntt_generated mlkem_reduce_generated
  mlkem_rej_uniform_vartime_generated sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated sha3_keccak2_f1600_spec_generated
  sha3_keccak4_f1600_alt_spec_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_alt_spec_generated sha3_keccak_f1600_spec_generated aapcs64_call.aes
  aapcs64_call.compare aapcs64_call.ghashneon aapcs64_call.ghashpmull aapcs64_call.sha1
  aapcs64_call.vpaes

/-- info: rind.aarch64.witness.hpke.parse witnesses rind.aarch64.constructors.parse; outside facts: [] -/
#guard_msgs in
#check_witness constructors.parse using witness.hpke.parse

/-- info: 'rind.aarch64.constructors.parse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms constructors.parse

/-- info: rind.aarch64.witness.hpke.from_bytes witnesses rind.aarch64.constructors.from_bytes; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check =
   Aeneas.Std.Result.ok none]; additional axioms: [rind.aarch64.curve25519_x25519base_spec_generated] -/
#guard_msgs (whitespace := lax) in
#check_witness constructors.from_bytes using witness.hpke.from_bytes with [curve25519_x25519base_spec_generated]

/-- info: 'rind.aarch64.constructors.from_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms constructors.from_bytes

/-- info: rind.aarch64.witness.hpke.load_x25519 witnesses rind.aarch64.constructors.load_x25519; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness constructors.load_x25519 using witness.hpke.load_x25519

/-- info: 'rind.aarch64.constructors.load_x25519' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_spec_generated] -/
#guard_msgs in
#print axioms constructors.load_x25519

/-- info: rind.aarch64.witness.hpke.load_x25519 witnesses rind.aarch64.constructors.load_x25519_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs (whitespace := lax) in
#check_witness constructors.load_x25519_panic_free using witness.hpke.load_x25519

/-- info: 'rind.aarch64.constructors.load_x25519_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_spec_generated] -/
#guard_msgs (whitespace := lax) in
#print axioms constructors.load_x25519_panic_free

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_hpke_load_nist witnesses rind.aarch64.constructors.load_nist; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t,
     low.aarch64.p256_vg.P256.check_public_key =
       Aeneas.Std.Result.ok
         t]; additional axioms: [rind.aarch64.aapcs64_call.vgp256,
 rind.aarch64.bignum_add_p256_spec_generated,
 rind.aarch64.bignum_demont_p256_spec_generated,
 rind.aarch64.bignum_eq_spec_generated,
 rind.aarch64.bignum_mod_n256_spec_generated,
 rind.aarch64.bignum_montmul_p256_spec_generated,
 rind.aarch64.bignum_montsqr_p256_spec_generated,
 rind.aarch64.bignum_tomont_p256_spec_generated,
 rind.aarch64.p256_scalarmulbase_spec_generated] and bv_decide's -/
#guard_msgs in
#bv_witness constructors.load_nist using discharge_witness_hpke_load_nist with [
    aapcs64_call.vgp256, bignum_add_p256_spec_generated, bignum_demont_p256_spec_generated,
    bignum_eq_spec_generated, bignum_mod_n256_spec_generated,
    bignum_montmul_p256_spec_generated, bignum_montsqr_p256_spec_generated,
    bignum_tomont_p256_spec_generated, p256_scalarmulbase_spec_generated]

/-- info: 'rind.aarch64.constructors.load_nist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms constructors.load_nist

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_hpke_load_nist witnesses rind.aarch64.constructors.load_nist_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t,
     low.aarch64.p256_vg.P256.check_public_key =
       Aeneas.Std.Result.ok
         t]; additional axioms: [rind.aarch64.aapcs64_call.vgp256,
 rind.aarch64.bignum_add_p256_spec_generated,
 rind.aarch64.bignum_demont_p256_spec_generated,
 rind.aarch64.bignum_eq_spec_generated,
 rind.aarch64.bignum_mod_n256_spec_generated,
 rind.aarch64.bignum_montmul_p256_spec_generated,
 rind.aarch64.bignum_montsqr_p256_spec_generated,
 rind.aarch64.bignum_tomont_p256_spec_generated,
 rind.aarch64.p256_scalarmulbase_spec_generated] and bv_decide's -/
#guard_msgs in
#bv_witness constructors.load_nist_panic_free using discharge_witness_hpke_load_nist with [
    aapcs64_call.vgp256, bignum_add_p256_spec_generated, bignum_demont_p256_spec_generated,
    bignum_eq_spec_generated, bignum_mod_n256_spec_generated,
    bignum_montmul_p256_spec_generated, bignum_montsqr_p256_spec_generated,
    bignum_tomont_p256_spec_generated, p256_scalarmulbase_spec_generated]

/-- info: 'rind.aarch64.constructors.load_nist_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms constructors.load_nist_panic_free

/-- info: rind.aarch64.witness.hpke.load_pq_result witnesses rind.aarch64.constructors.load_pq_result; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness constructors.load_pq_result using witness.hpke.load_pq_result

/-- info: 'rind.aarch64.constructors.load_pq_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms constructors.load_pq_result

/-- info: rind.aarch64.witness.hpke.parse_pq_result witnesses rind.aarch64.constructors.parse_pq_result; outside facts: [] -/
#guard_msgs in
#check_witness constructors.parse_pq_result using witness.hpke.parse_pq_result

/-- info: 'rind.aarch64.constructors.parse_pq_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms constructors.parse_pq_result

/-- info: rind.aarch64.witness.hpke.derive_x25519 witnesses rind.aarch64.constructors.derive_x25519; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness constructors.derive_x25519 using witness.hpke.derive_x25519

#bv_axioms constructors.derive_x25519 compress_aligned_spec curve25519_x25519base_spec_generated
  sha256_block_data_order_hw_spec_generated sha256_block_data_order_nohw_spec_generated
  aapcs64_call.sha1

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_hpke_derive_p256 witnesses rind.aarch64.constructors.derive_p256; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t,
       low.aarch64.cpu.HaveCryptoExt.check =
         Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.aapcs64_call.vgp256] and bv_decide's -/
#guard_msgs in
#bv_witness constructors.derive_p256 using discharge_witness_hpke_derive_p256 with [rind.aarch64.aapcs64_call.vgp256]

#bv_axioms constructors.derive_p256 bignum_add_p256_spec_generated bignum_demont_p256_spec_generated
  bignum_eq_spec_generated bignum_mod_n256_spec_generated bignum_montmul_p256_spec_generated
  bignum_montsqr_p256_spec_generated bignum_tomont_p256_spec_generated compress_aligned_spec
  p256_scalarmulbase_spec_generated sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.sha1

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_hpke_derive_p384 witnesses rind.aarch64.constructors.derive_p384; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok
           c]; additional axioms: [rind.aarch64.aapcs64_call.vgp384, rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness constructors.derive_p384 using discharge_witness_hpke_derive_p384 with [
    rind.aarch64.aapcs64_call.vgp384, rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms constructors.derive_p384 bignum_add_p384_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_p384_spec_generated
  bignum_eq_spec_generated bignum_inv_p384_spec_generated bignum_mod_n384_spec_generated
  bignum_montmul_p384_spec_generated bignum_montsqr_p384_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p384_spec_generated
  bignum_tomont_p384_spec_generated compress_aligned_spec p384_montjdouble_spec_generated
  p384_montjmixadd_unequal_spec_generated sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.mixadd aapcs64_call.sha1

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_hpke_derive_p521 witnesses rind.aarch64.constructors.derive_p521; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness constructors.derive_p521 using discharge_witness_hpke_derive_p521 with [aapcs64_call.vgsha512]

#bv_axioms constructors.derive_p521 bignum_add_p521_spec_generated bignum_eq_spec_generated
  bignum_inv_p521_spec_generated bignum_mod_n521_spec_generated bignum_mul_p521_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p521_spec_generated bignum_sqr_p521_spec_generated
  compress_aligned_spec p521_jdouble_spec_generated p521_jmixadd_spec_generated
  sha256_block_data_order_hw_spec_generated sha256_block_data_order_nohw_spec_generated
  aapcs64_call.pointselect aapcs64_call.sha1

/-- info: rind.aarch64.witness.hpke.derive_mlkem_result witnesses rind.aarch64.constructors.derive_mlkem_result; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness constructors.derive_mlkem_result using witness.hpke.derive_mlkem_result

/-- info: 'rind.aarch64.constructors.derive_mlkem_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 mlkem_tobytes_generated,
 mlkem_tomont_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms constructors.derive_mlkem_result

/-- info: rind.aarch64.witness.hpke.derive_xwing_result witnesses rind.aarch64.constructors.derive_xwing_result; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ o, low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness constructors.derive_xwing_result using witness.hpke.derive_xwing_result

/-- info: 'rind.aarch64.constructors.derive_xwing_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_spec_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 mlkem_tobytes_generated,
 mlkem_tomont_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms constructors.derive_xwing_result

/-- info: rind.aarch64.witness.hpke.encap_dh witnesses rind.aarch64.constructors.encap_dh; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness constructors.encap_dh using witness.hpke.encap_dh

#bv_axioms constructors.encap_dh bignum_add_p256_spec_generated bignum_add_p384_spec_generated
  bignum_add_p521_spec_generated bignum_copy_row_from_table_unchecked_spec_generated
  bignum_demont_p256_spec_generated bignum_demont_p384_spec_generated bignum_eq_spec_generated
  bignum_inv_p384_spec_generated bignum_inv_p521_spec_generated bignum_mod_n256_spec_generated
  bignum_mod_n384_spec_generated bignum_mod_n521_spec_generated bignum_montmul_p256_spec_generated
  bignum_montmul_p384_spec_generated bignum_montsqr_p256_spec_generated
  bignum_montsqr_p384_spec_generated bignum_mul_p521_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p384_spec_generated bignum_neg_p521_spec_generated
  bignum_sqr_p521_spec_generated bignum_tomont_p256_spec_generated bignum_tomont_p384_spec_generated
  compress_aligned_spec curve25519_x25519_spec_generated curve25519_x25519base_spec_generated
  p256_scalarmul_spec_generated p256_scalarmulbase_spec_generated p384_montjdouble_spec_generated
  p384_montjmixadd_unequal_spec_generated p384_montjscalarmul_spec_generated
  p521_jdouble_spec_generated p521_jmixadd_spec_generated p521_jscalarmul_spec_generated
  sha256_block_data_order_hw_spec_generated sha256_block_data_order_nohw_spec_generated
  aapcs64_call.mixadd aapcs64_call.pointselect aapcs64_call.sha1

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_hpke_decap_dh witnesses rind.aarch64.constructors.decap_dh; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness constructors.decap_dh using discharge_witness_hpke_decap_dh with [aapcs64_call.vgsha512]

#bv_axioms constructors.decap_dh bignum_add_p256_spec_generated bignum_add_p384_spec_generated
  bignum_add_p521_spec_generated bignum_demont_p256_spec_generated bignum_demont_p384_spec_generated
  bignum_eq_spec_generated bignum_inv_p384_spec_generated bignum_inv_p521_spec_generated
  bignum_montmul_p256_spec_generated bignum_montmul_p384_spec_generated
  bignum_montsqr_p256_spec_generated bignum_montsqr_p384_spec_generated
  bignum_mul_p521_spec_generated bignum_mux_unchecked_spec_generated bignum_neg_p256_spec_generated
  bignum_neg_p384_spec_generated bignum_neg_p521_spec_generated bignum_sqr_p521_spec_generated
  bignum_tomont_p256_spec_generated bignum_tomont_p384_spec_generated compress_aligned_spec
  curve25519_x25519_spec_generated p256_scalarmul_spec_generated p384_montjscalarmul_spec_generated
  p521_jscalarmul_spec_generated sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.sha1

/-- info: rind.aarch64.witness.hpke.mlkem_encap_result witnesses rind.aarch64.constructors.mlkem_encap_result; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness constructors.mlkem_encap_result using witness.hpke.mlkem_encap_result

/-- info: 'rind.aarch64.constructors.mlkem_encap_result' depends on axioms: [propext,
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
 mlkem_rej_uniform_vartime_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_encaps_ffi,
 vg_mlkem768_encaps_h_ffi] -/
#guard_msgs in
#print axioms constructors.mlkem_encap_result

/-- info: rind.aarch64.witness.hpke.mlkem_decap_result witnesses rind.aarch64.constructors.mlkem_decap_result; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness constructors.mlkem_decap_result using witness.hpke.mlkem_decap_result

#bv_axioms constructors.mlkem_decap_result ct_compare_bytes_spec_generated
  mlkem_basemul_k2_generated mlkem_basemul_k3_generated mlkem_basemul_k4_generated
  mlkem_compress_d10_generated mlkem_compress_d11_generated mlkem_compress_d4_generated
  mlkem_compress_d5_generated mlkem_intt_generated mlkem_mulcache_compute_generated
  mlkem_ntt_generated mlkem_reduce_generated mlkem_rej_uniform_vartime_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.compare

/-- info: rind.aarch64.witness.hpke.xwing_encap_result witnesses rind.aarch64.constructors.xwing_encap_result; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 64#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.aarch64.mlkem_tobytes_generated, rind.aarch64.mlkem_tomont_generated] -/
#guard_msgs in
#check_witness constructors.xwing_encap_result using witness.hpke.xwing_encap_result with [
    mlkem_tobytes_generated,
    mlkem_tomont_generated]

/-- info: 'rind.aarch64.constructors.xwing_encap_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519_spec_generated,
 curve25519_x25519base_spec_generated,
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
 mlkem_rej_uniform_vartime_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_encaps_ffi,
 vg_mlkem768_encaps_h_ffi] -/
#guard_msgs in
#print axioms constructors.xwing_encap_result

/-- info: rind.aarch64.witness.hpke.xwing_decap witnesses rind.aarch64.constructors.xwing_decap; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check =
   Aeneas.Std.Result.ok
     none]; additional axioms: [rind.aarch64.curve25519_x25519base_spec_generated,
 rind.aarch64.mlkem_tobytes_generated,
 rind.aarch64.mlkem_tomont_generated] -/
#guard_msgs in
#check_witness constructors.xwing_decap using witness.hpke.xwing_decap with [
    curve25519_x25519base_spec_generated,
    mlkem_tobytes_generated,
    mlkem_tomont_generated]

#bv_axioms constructors.xwing_decap ct_compare_bytes_spec_generated curve25519_x25519_spec_generated
  mlkem_basemul_k2_generated mlkem_basemul_k3_generated mlkem_basemul_k4_generated
  mlkem_compress_d10_generated mlkem_compress_d11_generated mlkem_compress_d4_generated
  mlkem_compress_d5_generated mlkem_intt_generated mlkem_mulcache_compute_generated
  mlkem_ntt_generated mlkem_reduce_generated mlkem_rej_uniform_vartime_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.compare

/-- info: rind.aarch64.witness.pbkdf2Runs witnesses rind.aarch64.pbkdf2Runs; outside facts: [] -/
#guard_msgs in
#check_witness pbkdf2Runs using witness.pbkdf2Runs

#bv_axioms pbkdf2Runs aapcs64_call.vgpbkdf2

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_pbkdf2SecretNew witnesses rind.aarch64.kdf.secret_new_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 ∃ o,
   low.aarch64.cpu.HaveCryptoExt.check =
     Aeneas.Std.Result.ok o]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness kdf.secret_new_spec using discharge_witness_pbkdf2SecretNew with [rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms kdf.secret_new_spec compress_aligned_spec sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.sha1

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_pbkdf2SecretDerive witnesses rind.aarch64.kdf.secret_derive_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok
           c]; additional axioms: [rind.aarch64.aapcs64_call.vgpbkdf2,
 rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness kdf.secret_derive_spec using discharge_witness_pbkdf2SecretDerive with [
    aapcs64_call.vgpbkdf2, aapcs64_call.vgsha512]

#bv_axioms kdf.secret_derive_spec compress_aligned_spec sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.sha1

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_pbkdf2SecretVerify witnesses rind.aarch64.kdf.secret_verify_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok
           c]; additional axioms: [rind.aarch64.aapcs64_call.vgpbkdf2,
 rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness kdf.secret_verify_spec using discharge_witness_pbkdf2SecretVerify with [
    aapcs64_call.vgpbkdf2, aapcs64_call.vgsha512]

#bv_axioms kdf.secret_verify_spec compress_aligned_spec ct_compare_bytes_spec_generated
  sha256_block_data_order_hw_spec_generated sha256_block_data_order_nohw_spec_generated
  aapcs64_call.compare aapcs64_call.sha1

/-- info: rind.aarch64.witness.chachaKey witnesses rind.aarch64.chacha20_new; outside facts: [] -/
#guard_msgs in
#check_witness chacha20_new using witness.chachaKey

/-- info: 'rind.aarch64.chacha20_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_new

/-- info: rind.aarch64.witness.mask witnesses rind.aarch64.chacha20_mask; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness chacha20_mask using witness.mask

/-- info: 'rind.aarch64.chacha20_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_mask

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_ed25519Generate witnesses rind.aarch64.ed25519_generate; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok p]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness ed25519_generate using discharge_witness_ed25519Generate with [rind.aarch64.aapcs64_call.vgsha512]

/-- info: 'rind.aarch64.ed25519_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 edwards25519_scalarmulbase_spec_generated] -/
#guard_msgs in
#print axioms ed25519_generate

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_ed25519Load witnesses rind.aarch64.ed25519_from_seed_and_public_key; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check =
   Aeneas.Std.Result.ok none]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness ed25519_from_seed_and_public_key using discharge_witness_ed25519Load with [
    rind.aarch64.aapcs64_call.vgsha512]

/-- info: 'rind.aarch64.ed25519_from_seed_and_public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 edwards25519_scalarmulbase_spec_generated] -/
#guard_msgs in
#print axioms ed25519_from_seed_and_public_key

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_ed25519Pkcs8 witnesses rind.aarch64.ed25519_pkcs8_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check =
   Aeneas.Std.Result.ok none]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness ed25519_pkcs8_panic_free using discharge_witness_ed25519Pkcs8 with [rind.aarch64.aapcs64_call.vgsha512]

/-- info: 'rind.aarch64.ed25519_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 edwards25519_scalarmulbase_spec_generated] -/
#guard_msgs in
#print axioms ed25519_pkcs8_panic_free

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_edSign witnesses rind.aarch64.ed25519_sign; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness ed25519_sign using discharge_witness_edSign with [rind.aarch64.aapcs64_call.vgsha512]

/-- info: 'rind.aarch64.ed25519_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 compress_aligned_spec,
 edwards25519_scalarmulbase_spec_generated] -/
#guard_msgs in
#print axioms ed25519_sign

/-- info: rind.aarch64.witness.edPublic witnesses rind.aarch64.ed25519_key_pair_public_key; outside facts: [] -/
#guard_msgs in
#check_witness ed25519_key_pair_public_key using witness.edPublic

/-- info: 'rind.aarch64.ed25519_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ed25519_key_pair_public_key

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_edVerify witnesses rind.aarch64.ed25519_key_pair_verify; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness ed25519_key_pair_verify using discharge_witness_edVerify with [rind.aarch64.aapcs64_call.vgsha512]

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
 edwards25519_pdouble_spec_generated] -/
#guard_msgs in
#print axioms ed25519_key_pair_verify

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_ed25519Parse witnesses rind.aarch64.ed25519_public_key_new; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma.check =
   Aeneas.Std.Result.ok none]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness ed25519_public_key_new using discharge_witness_ed25519Parse with [rind.aarch64.aapcs64_call.vgsha512]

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
 edwards25519_pdouble_spec_generated] -/
#guard_msgs in
#print axioms ed25519_public_key_new

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_ed25519Parse witnesses rind.aarch64.ed25519_spki_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma.check =
   Aeneas.Std.Result.ok none]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness ed25519_spki_panic_free using discharge_witness_ed25519Parse with [rind.aarch64.aapcs64_call.vgsha512]

/-- info: 'rind.aarch64.ed25519_spki_panic_free' depends on axioms: [propext,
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
 edwards25519_pdouble_spec_generated] -/
#guard_msgs in
#print axioms ed25519_spki_panic_free

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p256EcdsaGenerate witnesses rind.aarch64.p256_ecdsa_generate; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok p]; additional axioms: [rind.aarch64.aapcs64_call.vgp256] and bv_decide's -/
#guard_msgs in
#bv_witness p256_ecdsa_generate using discharge_witness_p256EcdsaGenerate with [rind.aarch64.aapcs64_call.vgp256]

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
 p256_scalarmulbase_spec_generated] -/
#guard_msgs in
#print axioms p256_ecdsa_generate

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p256EcdsaFromScalar witnesses rind.aarch64.p256_ecdsa_from_scalar_and_public_key; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok ()]; additional axioms: [rind.aarch64.aapcs64_call.vgp256] and bv_decide's -/
#guard_msgs in
#bv_witness p256_ecdsa_from_scalar_and_public_key using discharge_witness_p256EcdsaFromScalar with [
    rind.aarch64.aapcs64_call.vgp256]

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
 p256_scalarmulbase_spec_generated] -/
#guard_msgs in
#print axioms p256_ecdsa_from_scalar_and_public_key

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p256EcdsaFromScalar witnesses rind.aarch64.p256_ecdsa_from_scalar_and_public_key_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok ()]; additional axioms: [rind.aarch64.aapcs64_call.vgp256] and bv_decide's -/
#guard_msgs in
#bv_witness p256_ecdsa_from_scalar_and_public_key_panic_free using discharge_witness_p256EcdsaFromScalar with [
    rind.aarch64.aapcs64_call.vgp256]

/-- info: 'rind.aarch64.p256_ecdsa_from_scalar_and_public_key_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmulbase_spec_generated] -/
#guard_msgs in
#print axioms p256_ecdsa_from_scalar_and_public_key_panic_free

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p256EcdsaLoad witnesses rind.aarch64.p256_ecdsa_from_pkcs8; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok ()]; additional axioms: [rind.aarch64.aapcs64_call.vgp256] and bv_decide's -/
#guard_msgs in
#bv_witness p256_ecdsa_from_pkcs8 using discharge_witness_p256EcdsaLoad with [rind.aarch64.aapcs64_call.vgp256]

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
 p256_scalarmulbase_spec_generated] -/
#guard_msgs in
#print axioms p256_ecdsa_from_pkcs8

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p256EcdsaLoad witnesses rind.aarch64.p256_ecdsa_from_sec1; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok ()]; additional axioms: [rind.aarch64.aapcs64_call.vgp256] and bv_decide's -/
#guard_msgs in
#bv_witness p256_ecdsa_from_sec1 using discharge_witness_p256EcdsaLoad with [rind.aarch64.aapcs64_call.vgp256]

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
 p256_scalarmulbase_spec_generated] -/
#guard_msgs in
#print axioms p256_ecdsa_from_sec1

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p256EcdsaSign witnesses rind.aarch64.p256_ecdsa_sign; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 16#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok p]; additional axioms: [rind.aarch64.aapcs64_call.vgp256] and bv_decide's -/
#guard_msgs in
#bv_witness p256_ecdsa_sign using discharge_witness_p256EcdsaSign with [rind.aarch64.aapcs64_call.vgp256]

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
 p256_scalarmulbase_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms p256_ecdsa_sign

/-- info: rind.aarch64.witness.p256EcdsaPublic witnesses rind.aarch64.p256_ecdsa_key_pair_public_key; outside facts: [] -/
#guard_msgs in
#check_witness p256_ecdsa_key_pair_public_key using witness.p256EcdsaPublic

/-- info: 'rind.aarch64.p256_ecdsa_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p256_ecdsa_key_pair_public_key

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p256EcdsaVerify witnesses rind.aarch64.p256_ecdsa_key_pair_verify; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t,
       low.aarch64.cpu.HaveCryptoExt.check =
         Aeneas.Std.Result.ok
           t]; additional axioms: [rind.aarch64.bignum_add_p256_spec_generated,
 rind.aarch64.aapcs64_call.vgp256] and bv_decide's -/
#guard_msgs in
#bv_witness p256_ecdsa_key_pair_verify using discharge_witness_p256EcdsaVerify with [
    rind.aarch64.bignum_add_p256_spec_generated, rind.aarch64.aapcs64_call.vgp256]

#bv_axioms p256_ecdsa_key_pair_verify bignum_demont_p256_spec_generated
  bignum_demont_unchecked_spec_generated bignum_eq_spec_generated bignum_inv_p256_spec_generated
  bignum_mod_n256_spec_generated bignum_modinv_unchecked_spec_generated
  bignum_montmul_p256_spec_generated bignum_montmul_unchecked_spec_generated
  bignum_montsqr_p256_spec_generated bignum_neg_p256_spec_generated
  bignum_tomont_p256_spec_generated p256_montjadd_spec_generated p256_montjdouble_spec_generated
  p256_montjmixadd_unequal_spec_generated sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.mixadd

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p256EcdsaNew witnesses rind.aarch64.p256_ecdsa_public_key_new; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t,
       low.aarch64.cpu.HaveCryptoExt.check =
         Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.aapcs64_call.vgp256] and bv_decide's -/
#guard_msgs in
#bv_witness p256_ecdsa_public_key_new using discharge_witness_p256EcdsaNew with [rind.aarch64.aapcs64_call.vgp256]

#bv_axioms p256_ecdsa_public_key_new bignum_add_p256_spec_generated
  bignum_demont_p256_spec_generated bignum_demont_unchecked_spec_generated bignum_eq_spec_generated
  bignum_inv_p256_spec_generated bignum_mod_n256_spec_generated
  bignum_modinv_unchecked_spec_generated bignum_montmul_p256_spec_generated
  bignum_montmul_unchecked_spec_generated bignum_montsqr_p256_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p256_spec_generated
  bignum_tomont_p256_spec_generated p256_montjadd_spec_generated p256_montjdouble_spec_generated
  p256_montjmixadd_unequal_spec_generated sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.mixadd

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p256EcdsaNew witnesses rind.aarch64.p256_ecdsa_spki_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t,
       low.aarch64.cpu.HaveCryptoExt.check =
         Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.aapcs64_call.vgp256] and bv_decide's -/
#guard_msgs in
#bv_witness p256_ecdsa_spki_panic_free using discharge_witness_p256EcdsaNew with [rind.aarch64.aapcs64_call.vgp256]

#bv_axioms p256_ecdsa_spki_panic_free bignum_add_p256_spec_generated
  bignum_demont_p256_spec_generated bignum_demont_unchecked_spec_generated bignum_eq_spec_generated
  bignum_inv_p256_spec_generated bignum_mod_n256_spec_generated
  bignum_modinv_unchecked_spec_generated bignum_montmul_p256_spec_generated
  bignum_montmul_unchecked_spec_generated bignum_montsqr_p256_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p256_spec_generated
  bignum_tomont_p256_spec_generated p256_montjadd_spec_generated p256_montjdouble_spec_generated
  p256_montjmixadd_unequal_spec_generated sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.mixadd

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

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p256EcdsaNewAsn1 witnesses rind.aarch64.p256_ecdsa_public_key_new_asn1; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t,
       low.aarch64.cpu.HaveCryptoExt.check =
         Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.aapcs64_call.vgp256] and bv_decide's -/
#guard_msgs in
#bv_witness p256_ecdsa_public_key_new_asn1 using discharge_witness_p256EcdsaNewAsn1 with [
    rind.aarch64.aapcs64_call.vgp256]

#bv_axioms p256_ecdsa_public_key_new_asn1 bignum_add_p256_spec_generated
  bignum_demont_p256_spec_generated bignum_demont_unchecked_spec_generated bignum_eq_spec_generated
  bignum_inv_p256_spec_generated bignum_mod_n256_spec_generated
  bignum_modinv_unchecked_spec_generated bignum_montmul_p256_spec_generated
  bignum_montmul_unchecked_spec_generated bignum_montsqr_p256_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p256_spec_generated
  bignum_tomont_p256_spec_generated p256_montjadd_spec_generated p256_montjdouble_spec_generated
  p256_montjmixadd_unequal_spec_generated sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.mixadd

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p384EcdsaGenerate witnesses rind.aarch64.p384_ecdsa_generate; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 48#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok p]; additional axioms: [rind.aarch64.aapcs64_call.vgp384] and bv_decide's -/
#guard_msgs in
#bv_witness p384_ecdsa_generate using discharge_witness_p384EcdsaGenerate with [rind.aarch64.aapcs64_call.vgp384]

#bv_axioms p384_ecdsa_generate bignum_add_p384_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_p384_spec_generated
  bignum_eq_spec_generated bignum_inv_p384_spec_generated bignum_mod_n384_spec_generated
  bignum_montmul_p384_spec_generated bignum_montsqr_p384_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p384_spec_generated
  bignum_tomont_p384_spec_generated p384_montjdouble_spec_generated
  p384_montjmixadd_unequal_spec_generated aapcs64_call.mixadd

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p384EcdsaFromScalar witnesses rind.aarch64.p384_ecdsa_from_scalar_and_public_key; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok ()]; additional axioms: [rind.aarch64.aapcs64_call.vgp384] and bv_decide's -/
#guard_msgs in
#bv_witness p384_ecdsa_from_scalar_and_public_key using discharge_witness_p384EcdsaFromScalar with [
    rind.aarch64.aapcs64_call.vgp384]

#bv_axioms p384_ecdsa_from_scalar_and_public_key bignum_add_p384_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_p384_spec_generated
  bignum_eq_spec_generated bignum_inv_p384_spec_generated bignum_mod_n384_spec_generated
  bignum_montmul_p384_spec_generated bignum_montsqr_p384_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p384_spec_generated
  bignum_tomont_p384_spec_generated p384_montjdouble_spec_generated
  p384_montjmixadd_unequal_spec_generated aapcs64_call.mixadd

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p384EcdsaFromScalar witnesses rind.aarch64.p384_ecdsa_from_scalar_and_public_key_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok ()]; additional axioms: [rind.aarch64.aapcs64_call.vgp384] and bv_decide's -/
#guard_msgs in
#bv_witness p384_ecdsa_from_scalar_and_public_key_panic_free using discharge_witness_p384EcdsaFromScalar with [
    rind.aarch64.aapcs64_call.vgp384]

#bv_axioms p384_ecdsa_from_scalar_and_public_key_panic_free bignum_add_p384_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_p384_spec_generated
  bignum_eq_spec_generated bignum_inv_p384_spec_generated bignum_mod_n384_spec_generated
  bignum_montmul_p384_spec_generated bignum_montsqr_p384_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p384_spec_generated
  bignum_tomont_p384_spec_generated p384_montjdouble_spec_generated
  p384_montjmixadd_unequal_spec_generated aapcs64_call.mixadd

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p384EcdsaLoad witnesses rind.aarch64.p384_ecdsa_from_pkcs8; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok ()]; additional axioms: [rind.aarch64.aapcs64_call.vgp384] and bv_decide's -/
#guard_msgs in
#bv_witness p384_ecdsa_from_pkcs8 using discharge_witness_p384EcdsaLoad with [rind.aarch64.aapcs64_call.vgp384]

#bv_axioms p384_ecdsa_from_pkcs8 bignum_add_p384_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_p384_spec_generated
  bignum_eq_spec_generated bignum_inv_p384_spec_generated bignum_mod_n384_spec_generated
  bignum_montmul_p384_spec_generated bignum_montsqr_p384_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p384_spec_generated
  bignum_tomont_p384_spec_generated p384_montjdouble_spec_generated
  p384_montjmixadd_unequal_spec_generated aapcs64_call.mixadd

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p384EcdsaLoad witnesses rind.aarch64.p384_ecdsa_from_sec1; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok ()]; additional axioms: [rind.aarch64.aapcs64_call.vgp384] and bv_decide's -/
#guard_msgs in
#bv_witness p384_ecdsa_from_sec1 using discharge_witness_p384EcdsaLoad with [rind.aarch64.aapcs64_call.vgp384]

#bv_axioms p384_ecdsa_from_sec1 bignum_add_p384_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_p384_spec_generated
  bignum_eq_spec_generated bignum_inv_p384_spec_generated bignum_mod_n384_spec_generated
  bignum_montmul_p384_spec_generated bignum_montsqr_p384_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p384_spec_generated
  bignum_tomont_p384_spec_generated p384_montjdouble_spec_generated
  p384_montjmixadd_unequal_spec_generated aapcs64_call.mixadd

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p384EcdsaSign witnesses rind.aarch64.p384_ecdsa_sign; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 16#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.aarch64.aapcs64_call.vgp384, rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness p384_ecdsa_sign using discharge_witness_p384EcdsaSign with [
    rind.aarch64.aapcs64_call.vgp384, rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms p384_ecdsa_sign bignum_add_p384_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_p384_spec_generated
  bignum_demont_unchecked_spec_generated bignum_eq_spec_generated bignum_inv_p384_spec_generated
  bignum_mod_n384_spec_generated bignum_modadd_unchecked_spec_generated
  bignum_modinv_unchecked_spec_generated bignum_montmul_p384_spec_generated
  bignum_montmul_unchecked_spec_generated bignum_montsqr_p384_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p384_spec_generated
  bignum_tomont_p384_spec_generated compress_aligned_spec p384_montjdouble_spec_generated
  p384_montjmixadd_unequal_spec_generated aapcs64_call.mixadd

/-- info: rind.aarch64.witness.p384EcdsaPublic witnesses rind.aarch64.p384_ecdsa_key_pair_public_key; outside facts: [] -/
#guard_msgs in
#check_witness p384_ecdsa_key_pair_public_key using witness.p384EcdsaPublic

/-- info: 'rind.aarch64.p384_ecdsa_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p384_ecdsa_key_pair_public_key

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p384EcdsaVerify witnesses rind.aarch64.p384_ecdsa_key_pair_verify; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok
           c]; additional axioms: [rind.aarch64.bignum_add_p384_spec_generated,
 rind.aarch64.aapcs64_call.vgp384,
 rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness p384_ecdsa_key_pair_verify using discharge_witness_p384EcdsaVerify with [
    rind.aarch64.bignum_add_p384_spec_generated, rind.aarch64.aapcs64_call.vgp384,
    rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms p384_ecdsa_key_pair_verify bignum_demont_p384_spec_generated
  bignum_demont_unchecked_spec_generated bignum_eq_spec_generated bignum_inv_p384_spec_generated
  bignum_mod_n384_spec_generated bignum_modinv_unchecked_spec_generated
  bignum_montmul_p384_spec_generated bignum_montmul_unchecked_spec_generated
  bignum_montsqr_p384_spec_generated bignum_neg_p384_spec_generated
  bignum_tomont_p384_spec_generated compress_aligned_spec p384_montjadd_spec_generated
  p384_montjdouble_spec_generated p384_montjmixadd_unequal_spec_generated aapcs64_call.mixadd

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p384EcdsaNew witnesses rind.aarch64.p384_ecdsa_public_key_new; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok
           c]; additional axioms: [rind.aarch64.aapcs64_call.vgp384, rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness p384_ecdsa_public_key_new using discharge_witness_p384EcdsaNew with [
    rind.aarch64.aapcs64_call.vgp384, rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms p384_ecdsa_public_key_new bignum_add_p384_spec_generated
  bignum_demont_p384_spec_generated bignum_demont_unchecked_spec_generated bignum_eq_spec_generated
  bignum_inv_p384_spec_generated bignum_mod_n384_spec_generated
  bignum_modinv_unchecked_spec_generated bignum_montmul_p384_spec_generated
  bignum_montmul_unchecked_spec_generated bignum_montsqr_p384_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p384_spec_generated
  bignum_tomont_p384_spec_generated compress_aligned_spec p384_montjadd_spec_generated
  p384_montjdouble_spec_generated p384_montjmixadd_unequal_spec_generated aapcs64_call.mixadd

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p384EcdsaNew witnesses rind.aarch64.p384_ecdsa_spki_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok
           c]; additional axioms: [rind.aarch64.aapcs64_call.vgp384, rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness p384_ecdsa_spki_panic_free using discharge_witness_p384EcdsaNew with [
    rind.aarch64.aapcs64_call.vgp384, rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms p384_ecdsa_spki_panic_free bignum_add_p384_spec_generated
  bignum_demont_p384_spec_generated bignum_demont_unchecked_spec_generated bignum_eq_spec_generated
  bignum_inv_p384_spec_generated bignum_mod_n384_spec_generated
  bignum_modinv_unchecked_spec_generated bignum_montmul_p384_spec_generated
  bignum_montmul_unchecked_spec_generated bignum_montsqr_p384_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p384_spec_generated
  bignum_tomont_p384_spec_generated compress_aligned_spec p384_montjadd_spec_generated
  p384_montjdouble_spec_generated p384_montjmixadd_unequal_spec_generated aapcs64_call.mixadd

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p384EcdsaNewAsn1 witnesses rind.aarch64.p384_ecdsa_public_key_new_asn1; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok
           c]; additional axioms: [rind.aarch64.aapcs64_call.vgp384, rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness p384_ecdsa_public_key_new_asn1 using discharge_witness_p384EcdsaNewAsn1 with [
    rind.aarch64.aapcs64_call.vgp384, rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms p384_ecdsa_public_key_new_asn1 bignum_add_p384_spec_generated
  bignum_demont_p384_spec_generated bignum_demont_unchecked_spec_generated bignum_eq_spec_generated
  bignum_inv_p384_spec_generated bignum_mod_n384_spec_generated
  bignum_modinv_unchecked_spec_generated bignum_montmul_p384_spec_generated
  bignum_montmul_unchecked_spec_generated bignum_montsqr_p384_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p384_spec_generated
  bignum_tomont_p384_spec_generated compress_aligned_spec p384_montjadd_spec_generated
  p384_montjdouble_spec_generated p384_montjmixadd_unequal_spec_generated aapcs64_call.mixadd

/-- info: rind.aarch64.witness.p521EcdsaGenerate witnesses rind.aarch64.p521_ecdsa_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 66#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p521_ecdsa_generate using witness.p521EcdsaGenerate

#bv_axioms p521_ecdsa_generate bignum_add_p521_spec_generated bignum_eq_spec_generated
  bignum_inv_p521_spec_generated bignum_mod_n521_spec_generated bignum_mul_p521_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p521_spec_generated bignum_sqr_p521_spec_generated
  p521_jdouble_spec_generated p521_jmixadd_spec_generated aapcs64_call.pointselect

/-- info: rind.aarch64.witness.p521EcdsaFromScalar witnesses rind.aarch64.p521_ecdsa_from_scalar_and_public_key; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p521_ecdsa_from_scalar_and_public_key using witness.p521EcdsaFromScalar

#bv_axioms p521_ecdsa_from_scalar_and_public_key bignum_add_p521_spec_generated
  bignum_eq_spec_generated bignum_inv_p521_spec_generated bignum_mod_n521_spec_generated
  bignum_mul_p521_spec_generated bignum_mux_unchecked_spec_generated bignum_neg_p521_spec_generated
  bignum_sqr_p521_spec_generated p521_jdouble_spec_generated p521_jmixadd_spec_generated
  aapcs64_call.pointselect

/-- info: rind.aarch64.witness.p521EcdsaFromScalar witnesses rind.aarch64.p521_ecdsa_from_scalar_and_public_key_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness p521_ecdsa_from_scalar_and_public_key_panic_free using witness.p521EcdsaFromScalar

#bv_axioms p521_ecdsa_from_scalar_and_public_key_panic_free bignum_add_p521_spec_generated
  bignum_eq_spec_generated bignum_inv_p521_spec_generated bignum_mod_n521_spec_generated
  bignum_mul_p521_spec_generated bignum_mux_unchecked_spec_generated bignum_neg_p521_spec_generated
  bignum_sqr_p521_spec_generated p521_jdouble_spec_generated p521_jmixadd_spec_generated
  aapcs64_call.pointselect

/-- info: rind.aarch64.witness.p521EcdsaLoad witnesses rind.aarch64.p521_ecdsa_from_pkcs8; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p521_ecdsa_from_pkcs8 using witness.p521EcdsaLoad

#bv_axioms p521_ecdsa_from_pkcs8 bignum_add_p521_spec_generated bignum_eq_spec_generated
  bignum_inv_p521_spec_generated bignum_mod_n521_spec_generated bignum_mul_p521_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p521_spec_generated bignum_sqr_p521_spec_generated
  p521_jdouble_spec_generated p521_jmixadd_spec_generated aapcs64_call.pointselect

/-- info: rind.aarch64.witness.p521EcdsaLoad witnesses rind.aarch64.p521_ecdsa_from_sec1; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p521_ecdsa_from_sec1 using witness.p521EcdsaLoad

#bv_axioms p521_ecdsa_from_sec1 bignum_add_p521_spec_generated bignum_eq_spec_generated
  bignum_inv_p521_spec_generated bignum_mod_n521_spec_generated bignum_mul_p521_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p521_spec_generated bignum_sqr_p521_spec_generated
  p521_jdouble_spec_generated p521_jmixadd_spec_generated aapcs64_call.pointselect

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p521EcdsaSign witnesses rind.aarch64.p521_ecdsa_sign; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 16#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok p]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness p521_ecdsa_sign using discharge_witness_p521EcdsaSign with [aapcs64_call.vgsha512]

#bv_axioms p521_ecdsa_sign bignum_add_p521_spec_generated bignum_demont_unchecked_spec_generated
  bignum_eq_spec_generated bignum_inv_p521_spec_generated bignum_mod_n521_spec_generated
  bignum_modadd_unchecked_spec_generated bignum_modinv_unchecked_spec_generated
  bignum_montmul_unchecked_spec_generated bignum_mul_p521_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p521_spec_generated bignum_sqr_p521_spec_generated
  compress_aligned_spec p521_jdouble_spec_generated p521_jmixadd_spec_generated
  aapcs64_call.pointselect

/-- info: rind.aarch64.witness.p521EcdsaPublic witnesses rind.aarch64.p521_ecdsa_key_pair_public_key; outside facts: [] -/
#guard_msgs in
#check_witness p521_ecdsa_key_pair_public_key using witness.p521EcdsaPublic

/-- info: 'rind.aarch64.p521_ecdsa_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p521_ecdsa_key_pair_public_key

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p521EcdsaVerify witnesses rind.aarch64.p521_ecdsa_key_pair_verify; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness p521_ecdsa_key_pair_verify using discharge_witness_p521EcdsaVerify with [rind.aarch64.aapcs64_call.vgsha512]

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
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_key_pair_verify

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p521EcdsaNew witnesses rind.aarch64.p521_ecdsa_public_key_new; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness p521_ecdsa_public_key_new using discharge_witness_p521EcdsaNew with [rind.aarch64.aapcs64_call.vgsha512]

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
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_public_key_new

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p521EcdsaNew witnesses rind.aarch64.p521_ecdsa_spki_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness p521_ecdsa_spki_panic_free using discharge_witness_p521EcdsaNew with [rind.aarch64.aapcs64_call.vgsha512]

/-- info: 'rind.aarch64.p521_ecdsa_spki_panic_free' depends on axioms: [propext,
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
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_spki_panic_free

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p521EcdsaNew witnesses rind.aarch64.p521_ecdsa_public_key_new_asn1; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness p521_ecdsa_public_key_new_asn1 using discharge_witness_p521EcdsaNew with [
    rind.aarch64.aapcs64_call.vgsha512]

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
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_public_key_new_asn1

/-- info: rind.aarch64.witness.sha3Digest witnesses rind.aarch64.sha3_family_digest; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness sha3_family_digest using witness.sha3Digest

/-- info: 'rind.aarch64.sha3_family_digest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms sha3_family_digest

/-- info: rind.aarch64.witness.sha3Context witnesses rind.aarch64.sha3_family_context; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness sha3_family_context using witness.sha3Context

/-- info: 'rind.aarch64.sha3_family_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms sha3_family_context

/-- info: rind.aarch64.witness.sha3FinishReset witnesses rind.aarch64.sha3_family_finish_reset; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness sha3_family_finish_reset using witness.sha3FinishReset

/-- info: 'rind.aarch64.sha3_family_finish_reset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms sha3_family_finish_reset

/-- info: rind.witness.noArguments witnesses rind.aarch64.sha3Family_fips202; outside facts: [] -/
#guard_msgs in
#check_witness sha3Family_fips202 using rind.witness.noArguments

/-- info: 'rind.aarch64.sha3Family_fips202' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha3Family_fips202

/-- info: rind.aarch64.witness.spongeNew witnesses rind.aarch64.sponge_new_spec; outside facts: [] -/
#guard_msgs in
#check_witness sponge_new_spec using witness.spongeNew

/-- info: 'rind.aarch64.sponge_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sponge_new_spec

/-- info: rind.aarch64.witness.absorb witnesses rind.aarch64.sponge_absorb_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness sponge_absorb_spec using witness.absorb

/-- info: 'rind.aarch64.sponge_absorb_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms sponge_absorb_spec

/-- info: rind.aarch64.witness.spongeFinish witnesses rind.aarch64.sponge_finish_spec; outside facts: [] -/
#guard_msgs in
#check_witness sponge_finish_spec using witness.spongeFinish

/-- info: 'rind.aarch64.sponge_finish_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sponge_finish_spec

/-- info: rind.aarch64.witness.squeeze witnesses rind.aarch64.squeezing_squeeze_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness squeezing_squeeze_spec using witness.squeeze

/-- info: 'rind.aarch64.squeezing_squeeze_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms squeezing_squeeze_spec

/-- info: rind.aarch64.witness.shake128New witnesses rind.aarch64.shake128x4_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness shake128x4_new_spec using witness.shake128New

/-- info: 'rind.aarch64.shake128x4_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms shake128x4_new_spec

/-- info: rind.aarch64.witness.shake128Squeeze witnesses rind.aarch64.shake128x4_squeeze_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness shake128x4_squeeze_spec using witness.shake128Squeeze

/-- info: 'rind.aarch64.shake128x4_squeeze_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms shake128x4_squeeze_spec

/-- info: rind.aarch64.witness.shake256Batch witnesses rind.aarch64.shake256_batch_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness shake256_batch_spec using witness.shake256Batch

/-- info: 'rind.aarch64.shake256_batch_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms shake256_batch_spec

/-- info: rind.aarch64.witness.aesModeNew witnesses rind.aarch64.expand_key_mode_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt] -/
#guard_msgs in
#check_witness expand_key_mode_spec using witness.aesModeNew

#bv_axioms expand_key_mode_spec aapcs64_call.aes aapcs64_call.vpaes

/-- info: rind.aarch64.witness.aesModeDecNew witnesses rind.aarch64.dec_key_new_mode_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt] -/
#guard_msgs in
#check_witness dec_key_new_mode_spec using witness.aesModeDecNew

#bv_axioms dec_key_new_mode_spec aapcs64_call.aes aapcs64_call.vpaes

/-- info: rind.aarch64.witness.aesCtr witnesses rind.aarch64.aes_ctr_apply_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt] -/
#guard_msgs in
#check_witness aes_ctr_apply_spec using witness.aesCtr

#bv_axioms aes_ctr_apply_spec aapcs64_call.aes aapcs64_call.vpaes

/-- info: rind.aarch64.witness.aesCbcEncrypt witnesses rind.aarch64.aes_cbc_encrypt_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt] -/
#guard_msgs in
#check_witness aes_cbc_encrypt_spec using witness.aesCbcEncrypt

#bv_axioms aes_cbc_encrypt_spec aapcs64_call.aes aapcs64_call.vpaes

/-- info: rind.aarch64.witness.aesCbcDecrypt witnesses rind.aarch64.aes_cbc_decrypt_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt] -/
#guard_msgs in
#check_witness aes_cbc_decrypt_spec using witness.aesCbcDecrypt

#bv_axioms aes_cbc_decrypt_spec aapcs64_call.aes aapcs64_call.vpaes

/-- info: rind.aarch64.witness.kekNew witnesses rind.aarch64.kek_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt] -/
#guard_msgs in
#check_witness kek_new_spec using witness.kekNew

/-- info: 'rind.aarch64.kek_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kek_new_spec

/-- info: rind.aarch64.witness.kekWrap witnesses rind.aarch64.kek_wrap_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt] -/
#guard_msgs in
#check_witness kek_wrap_spec using witness.kekWrap

#bv_axioms kek_wrap_spec aapcs64_call.aes aapcs64_call.vpaes

/-- info: rind.aarch64.witness.kekUnwrap witnesses rind.aarch64.kek_unwrap_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness kek_unwrap_spec using witness.kekUnwrap

#bv_axioms kek_unwrap_spec ct_compare_bytes_spec_generated aapcs64_call.aes aapcs64_call.compare
  aapcs64_call.vpaes

/-- info: rind.aarch64.witness.kekWrapPadded witnesses rind.aarch64.kek_wrap_padded_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt] -/
#guard_msgs in
#check_witness kek_wrap_padded_spec using witness.kekWrapPadded

#bv_axioms kek_wrap_padded_spec aapcs64_call.aes aapcs64_call.vpaes

/-- info: rind.aarch64.witness.kekUnwrapPadded witnesses rind.aarch64.kek_unwrap_padded_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness kek_unwrap_padded_spec using witness.kekUnwrapPadded

#bv_axioms kek_unwrap_padded_spec ct_compare_bytes_spec_generated aapcs64_call.aes
  aapcs64_call.compare aapcs64_call.vpaes

/-- info: rind.aarch64.witness.kekWrapKey witnesses rind.aarch64.kek_wrap_key_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt] -/
#guard_msgs in
#check_witness kek_wrap_key_spec using witness.kekWrapKey

#bv_axioms kek_wrap_key_spec aapcs64_call.aes aapcs64_call.vpaes

/-- info: rind.aarch64.witness.kekUnwrapKey witnesses rind.aarch64.kek_unwrap_key_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness kek_unwrap_key_spec using witness.kekUnwrapKey

#bv_axioms kek_unwrap_key_spec ct_compare_bytes_spec_generated aapcs64_call.aes aapcs64_call.compare
  aapcs64_call.vpaes

/-- info: rind.aarch64.witness.aesCtrNew witnesses rind.aarch64.aes_ctr_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt] -/
#guard_msgs in
#check_witness aes_ctr_new_spec using witness.aesCtrNew

#bv_axioms aes_ctr_new_spec aapcs64_call.aes aapcs64_call.vpaes

/-- info: rind.aarch64.witness.aesCtrApi witnesses rind.aarch64.aes_ctr_apply_keystream_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt] -/
#guard_msgs in
#check_witness aes_ctr_apply_keystream_spec using witness.aesCtrApi

#bv_axioms aes_ctr_apply_keystream_spec aapcs64_call.aes aapcs64_call.vpaes

/-- info: rind.aarch64.witness.aesCbcNew witnesses rind.aarch64.aes_cbc_encrypting_key_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt] -/
#guard_msgs in
#check_witness aes_cbc_encrypting_key_new_spec using witness.aesCbcNew

#bv_axioms aes_cbc_encrypting_key_new_spec aapcs64_call.aes aapcs64_call.vpaes

/-- info: rind.aarch64.witness.aesCbcDecNew witnesses rind.aarch64.aes_cbc_decrypting_key_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt] -/
#guard_msgs in
#check_witness aes_cbc_decrypting_key_new_spec using witness.aesCbcDecNew

#bv_axioms aes_cbc_decrypting_key_new_spec aapcs64_call.aes aapcs64_call.vpaes

/-- info: rind.aarch64.witness.aesCbcEncryptBlocks witnesses rind.aarch64.aes_cbc_encrypt_blocks_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt] -/
#guard_msgs in
#check_witness aes_cbc_encrypt_blocks_spec using witness.aesCbcEncryptBlocks

#bv_axioms aes_cbc_encrypt_blocks_spec aapcs64_call.aes aapcs64_call.vpaes

/-- info: rind.aarch64.witness.aesCbcDecryptBlocks witnesses rind.aarch64.aes_cbc_decrypt_blocks_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt] -/
#guard_msgs in
#check_witness aes_cbc_decrypt_blocks_spec using witness.aesCbcDecryptBlocks

#bv_axioms aes_cbc_decrypt_blocks_spec aapcs64_call.aes aapcs64_call.vpaes

/-- info: rind.aarch64.witness.aesCbcEncryptVec witnesses rind.aarch64.aes_cbc_encrypt_vec_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt] -/
#guard_msgs in
#check_witness aes_cbc_encrypt_vec_spec using witness.aesCbcEncryptVec

#bv_axioms aes_cbc_encrypt_vec_spec aapcs64_call.aes aapcs64_call.vpaes

/-- info: rind.aarch64.witness.aesCbcDecryptApi witnesses rind.aarch64.aes_cbc_decrypting_key_decrypt_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt] -/
#guard_msgs in
#check_witness aes_cbc_decrypting_key_decrypt_spec using witness.aesCbcDecryptApi

#bv_axioms aes_cbc_decrypting_key_decrypt_spec aapcs64_call.aes aapcs64_call.vpaes

/-- info: rind.aarch64.witness.assembly.d4_constant_time witnesses rind.aarch64.MlKemCompress.d4_constant_time; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCompress.d4_constant_time using witness.assembly.d4_constant_time

/-- info: 'rind.aarch64.MlKemCompress.d4_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCompress.d4_constant_time

/-- info: rind.aarch64.witness.assembly.d5_constant_time witnesses rind.aarch64.MlKemCompress.d5_constant_time; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCompress.d5_constant_time using witness.assembly.d5_constant_time

/-- info: 'rind.aarch64.MlKemCompress.d5_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCompress.d5_constant_time

/-- info: rind.aarch64.witness.assembly.d10_constant_time witnesses rind.aarch64.MlKemCompress.d10_constant_time; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCompress.d10_constant_time using witness.assembly.d10_constant_time

/-- info: 'rind.aarch64.MlKemCompress.d10_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCompress.d10_constant_time

/-- info: rind.aarch64.witness.assembly.d11_constant_time witnesses rind.aarch64.MlKemCompress.d11_constant_time; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCompress.d11_constant_time using witness.assembly.d11_constant_time

/-- info: 'rind.aarch64.MlKemCompress.d11_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCompress.d11_constant_time

/-- info: rind.aarch64.witness.assembly.bignum_eq_constant_time witnesses rind.aarch64.bignumEq.constant_time; outside facts: [] -/
#guard_msgs in
#check_witness bignumEq.constant_time using witness.assembly.bignum_eq_constant_time

/-- info: 'rind.aarch64.bignumEq.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignumEq.constant_time

/-- info: rind.aarch64.witness.assembly.bignum_cmp_lt_constant_time witnesses rind.aarch64.bignumCmpLt.constant_time; outside facts: [] -/
#guard_msgs in
#check_witness bignumCmpLt.constant_time using witness.assembly.bignum_cmp_lt_constant_time

/-- info: 'rind.aarch64.bignumCmpLt.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignumCmpLt.constant_time

/-- info: rind.aarch64.witness.assembly.bignum_mux_constant_time witnesses rind.aarch64.bignumMux.constant_time; outside facts: [] -/
#guard_msgs in
#check_witness bignumMux.constant_time using witness.assembly.bignum_mux_constant_time

/-- info: 'rind.aarch64.bignumMux.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignumMux.constant_time

/-- info: rind.aarch64.witness.assembly.bignum_modadd_constant_time witnesses rind.aarch64.bignumModAdd.constant_time; outside facts: [] -/
#guard_msgs in
#check_witness bignumModAdd.constant_time using witness.assembly.bignum_modadd_constant_time

/-- info: 'rind.aarch64.bignumModAdd.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignumModAdd.constant_time

/-- info: rind.aarch64.witness.assembly.bignum_modsub_constant_time witnesses rind.aarch64.bignumModSub.constant_time; outside facts: [] -/
#guard_msgs in
#check_witness bignumModSub.constant_time using witness.assembly.bignum_modsub_constant_time

/-- info: 'rind.aarch64.bignumModSub.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignumModSub.constant_time

/-- info: rind.aarch64.witness.assembly.bignum_demont_constant_time witnesses rind.aarch64.bignumDemont.constant_time; outside facts: [] -/
#guard_msgs in
#check_witness bignumDemont.constant_time using witness.assembly.bignum_demont_constant_time

/-- info: 'rind.aarch64.bignumDemont.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignumDemont.constant_time

/-- info: rind.aarch64.witness.assembly.bignum_montmul_constant_time witnesses rind.aarch64.bignumMontmul.constant_time; outside facts: [] -/
#guard_msgs in
#check_witness bignumMontmul.constant_time using witness.assembly.bignum_montmul_constant_time

/-- info: 'rind.aarch64.bignumMontmul.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignumMontmul.constant_time

/-- info: rind.aarch64.witness.assembly.bignum_modinv_constant_time witnesses rind.aarch64.bignumModinv.constant_time; outside facts: [] -/
#guard_msgs in
#check_witness bignumModinv.constant_time using witness.assembly.bignum_modinv_constant_time

/-- info: 'rind.aarch64.bignumModinv.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignumModinv.constant_time

/-- info: rind.aarch64.witness.mlkemDecompress witnesses rind.aarch64.MlKemCoding.decompress_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCoding.decompress_spec using witness.mlkemDecompress

/-- info: 'rind.aarch64.MlKemCoding.decompress_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCoding.decompress_spec

/-- info: rind.aarch64.witness.bytes32 witnesses rind.aarch64.MlKemCoding.from_message_bits_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCoding.from_message_bits_spec using witness.bytes32

/-- info: 'rind.aarch64.MlKemCoding.from_message_bits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCoding.from_message_bits_spec

/-- info: rind.aarch64.witness.mlkemToMessage witnesses rind.aarch64.MlKemCoding.to_message_bits_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCoding.to_message_bits_spec using witness.mlkemToMessage

/-- info: 'rind.aarch64.MlKemCoding.to_message_bits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCoding.to_message_bits_spec

/-- info: rind.aarch64.witness.mlkemCbd2 witnesses rind.aarch64.MlKemCoding.sample_cbd2_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCoding.sample_cbd2_spec using witness.mlkemCbd2

/-- info: 'rind.aarch64.MlKemCoding.sample_cbd2_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCoding.sample_cbd2_spec

/-- info: rind.aarch64.witness.mlkemCbd3 witnesses rind.aarch64.MlKemCoding.sample_cbd3_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCoding.sample_cbd3_spec using witness.mlkemCbd3

/-- info: 'rind.aarch64.MlKemCoding.sample_cbd3_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCoding.sample_cbd3_spec

/-- info: rind.aarch64.witness.mlkemFromBytes witnesses rind.aarch64.MlKemGeneric.mlkem_frombytes_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemGeneric.mlkem_frombytes_spec using witness.mlkemFromBytes

/-- info: 'rind.aarch64.MlKemGeneric.mlkem_frombytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemGeneric.mlkem_frombytes_spec

/-- info: rind.aarch64.witness.mlkemDecrypt witnesses rind.aarch64.MlKemPke.kpke_decrypt_fips; outside facts: [] -/
#guard_msgs in
#check_witness MlKemPke.kpke_decrypt_fips using witness.mlkemDecrypt

/-- info: 'rind.aarch64.MlKemPke.kpke_decrypt_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated] -/
#guard_msgs in
#print axioms MlKemPke.kpke_decrypt_fips

/-- info: rind.aarch64.witness.mlkemSample witnesses rind.aarch64.MlKemCbd.sample_poly_cbd_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemCbd.sample_poly_cbd_spec using witness.mlkemSample

/-- info: 'rind.aarch64.MlKemCbd.sample_poly_cbd_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemCbd.sample_poly_cbd_spec

/-- info: rind.aarch64.witness.mlkemEncrypt witnesses rind.aarch64.MlKemEncrypt.kpke_encrypt_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t,
         low.aarch64.cpu.HaveSha3.check =
           Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.mlkem_rej_uniform_vartime_generated] -/
#guard_msgs in
#check_witness MlKemEncrypt.kpke_encrypt_fips using witness.mlkemEncrypt with [mlkem_rej_uniform_vartime_generated]

/-- info: 'rind.aarch64.MlKemEncrypt.kpke_encrypt_fips' depends on axioms: [propext,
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
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemEncrypt.kpke_encrypt_fips

/-- info: rind.aarch64.witness.mlkemDecoded witnesses rind.aarch64.MlKemSample.decoded_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemSample.decoded_new_spec using witness.mlkemDecoded

/-- info: 'rind.aarch64.MlKemSample.decoded_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemSample.decoded_new_spec

/-- info: rind.aarch64.witness.mlkemKpkeKeygen witnesses rind.aarch64.MlKemKeygen.kpke_keygen_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemKeygen.kpke_keygen_fips using witness.mlkemKpkeKeygen

/-- info: 'rind.aarch64.MlKemKeygen.kpke_keygen_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 mlkem_tobytes_generated,
 mlkem_tomont_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemKeygen.kpke_keygen_fips

/-- info: rind.aarch64.witness.mlkemEncapsRind witnesses rind.aarch64.MlKemKem.encaps_rind_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t,
         low.aarch64.cpu.HaveSha3.check =
           Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.mlkem_rej_uniform_vartime_generated] -/
#guard_msgs in
#check_witness MlKemKem.encaps_rind_fips using witness.mlkemEncapsRind with [mlkem_rej_uniform_vartime_generated]

/-- info: 'rind.aarch64.MlKemKem.encaps_rind_fips' depends on axioms: [propext,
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
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemKem.encaps_rind_fips

/-- info: rind.aarch64.witness.mlkemDecapsRind witnesses rind.aarch64.MlKemKem.decaps_rind_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t,
         low.aarch64.cpu.HaveSha3.check =
           Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.mlkem_rej_uniform_vartime_generated] -/
#guard_msgs in
#check_witness MlKemKem.decaps_rind_fips using witness.mlkemDecapsRind with [mlkem_rej_uniform_vartime_generated]

#bv_axioms MlKemKem.decaps_rind_fips ct_compare_bytes_spec_generated mlkem_basemul_k2_generated
  mlkem_basemul_k3_generated mlkem_basemul_k4_generated mlkem_compress_d10_generated
  mlkem_compress_d11_generated mlkem_compress_d4_generated mlkem_compress_d5_generated
  mlkem_intt_generated mlkem_mulcache_compute_generated mlkem_ntt_generated mlkem_reduce_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.compare

/-- info: rind.aarch64.witness.mlkemDecaps witnesses rind.aarch64.MlKemKem.decaps_mitigated_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t,
         low.aarch64.cpu.HaveSha3.check =
           Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.mlkem_rej_uniform_vartime_generated] -/
#guard_msgs in
#check_witness MlKemKem.decaps_mitigated_fips using witness.mlkemDecaps with [mlkem_rej_uniform_vartime_generated]

#bv_axioms MlKemKem.decaps_mitigated_fips ct_compare_bytes_spec_generated mlkem_basemul_k2_generated
  mlkem_basemul_k3_generated mlkem_basemul_k4_generated mlkem_compress_d10_generated
  mlkem_compress_d11_generated mlkem_compress_d4_generated mlkem_compress_d5_generated
  mlkem_intt_generated mlkem_mulcache_compute_generated mlkem_ntt_generated mlkem_reduce_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.compare

/-- info: rind.aarch64.witness.mlkemEncap witnesses rind.aarch64.MlKemKem.encaps_mitigated_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemKem.encaps_mitigated_fips using witness.mlkemEncap

/-- info: 'rind.aarch64.MlKemKem.encaps_mitigated_fips' depends on axioms: [propext,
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
 mlkem_rej_uniform_vartime_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_encaps_ffi,
 vg_mlkem768_encaps_h_ffi] -/
#guard_msgs in
#print axioms MlKemKem.encaps_mitigated_fips

/-- info: rind.aarch64.witness.mlkemParse witnesses rind.aarch64.MlKemKem.parse_mitigated_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemKem.parse_mitigated_fips using witness.mlkemParse

/-- info: 'rind.aarch64.MlKemKem.parse_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 mlkem_tobytes_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_check_ek_ffi] -/
#guard_msgs in
#print axioms MlKemKem.parse_mitigated_fips

/-- info: rind.aarch64.witness.mlkemDecapLoad witnesses rind.aarch64.MlKemDecapKey.from_bytes_mitigated_fips; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemDecapKey.from_bytes_mitigated_fips using witness.mlkemDecapLoad

/-- info: 'rind.aarch64.MlKemDecapKey.from_bytes_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemDecapKey.from_bytes_mitigated_fips

/-- info: rind.aarch64.witness.mlkemDecapParse witnesses rind.aarch64.MlKemDecapKey.parse_mitigated_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemDecapKey.parse_mitigated_fips using witness.mlkemDecapParse

#bv_axioms MlKemDecapKey.parse_mitigated_fips ct_compare_bytes_spec_generated mlkem_reduce_generated
  mlkem_rej_uniform_vartime_generated mlkem_tobytes_generated sha3_keccak2_f1600_spec_generated
  sha3_keccak4_f1600_alt_spec_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_alt_spec_generated sha3_keccak_f1600_spec_generated aapcs64_call.compare

/-- info: rind.aarch64.witness.mlkemKeygen witnesses rind.aarch64.MlKemDecapKey.keygen_mitigated_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemDecapKey.keygen_mitigated_fips using witness.mlkemKeygen

/-- info: 'rind.aarch64.MlKemDecapKey.keygen_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 mlkem_tobytes_generated,
 mlkem_tomont_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemDecapKey.keygen_mitigated_fips

/-- info: rind.aarch64.witness.kem.undecoded witnesses rind.aarch64.MlKemDecapKey.decaps_undecoded_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemDecapKey.decaps_undecoded_fips using witness.kem.undecoded

#bv_axioms MlKemDecapKey.decaps_undecoded_fips ct_compare_bytes_spec_generated
  mlkem_basemul_k2_generated mlkem_basemul_k3_generated mlkem_basemul_k4_generated
  mlkem_compress_d10_generated mlkem_compress_d11_generated mlkem_compress_d4_generated
  mlkem_compress_d5_generated mlkem_intt_generated mlkem_mulcache_compute_generated
  mlkem_ntt_generated mlkem_reduce_generated mlkem_rej_uniform_vartime_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.compare

/-- info: rind.aarch64.witness.mlkemDecapsParsed witnesses rind.aarch64.MlKemDecapKey.decaps_parsed_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemDecapKey.decaps_parsed_fips using witness.mlkemDecapsParsed

#bv_axioms MlKemDecapKey.decaps_parsed_fips ct_compare_bytes_spec_generated
  mlkem_basemul_k2_generated mlkem_basemul_k3_generated mlkem_basemul_k4_generated
  mlkem_compress_d10_generated mlkem_compress_d11_generated mlkem_compress_d4_generated
  mlkem_compress_d5_generated mlkem_intt_generated mlkem_mulcache_compute_generated
  mlkem_ntt_generated mlkem_reduce_generated mlkem_rej_uniform_vartime_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.compare

/-- info: rind.aarch64.witness.kem.encode witnesses rind.aarch64.MlKemDecapKey.encode_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemDecapKey.encode_spec using witness.kem.encode

/-- info: 'rind.aarch64.MlKemDecapKey.encode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemDecapKey.encode_spec

/-- info: rind.aarch64.witness.kem.fromSeed witnesses rind.aarch64.MlKemApi.from_seed_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemApi.from_seed_fips using witness.kem.fromSeed

/-- info: 'rind.aarch64.MlKemApi.from_seed_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 mlkem_tobytes_generated,
 mlkem_tomont_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemApi.from_seed_fips

/-- info: rind.aarch64.witness.kem.generate witnesses rind.aarch64.MlKemApi.generate_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 64#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlKemApi.generate_fips using witness.kem.generate

/-- info: 'rind.aarch64.MlKemApi.generate_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 mlkem_tobytes_generated,
 mlkem_tomont_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemApi.generate_fips

/-- info: rind.aarch64.witness.kem.decapsulate witnesses rind.aarch64.MlKemApi.decapsulate_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemApi.decapsulate_fips using witness.kem.decapsulate

#bv_axioms MlKemApi.decapsulate_fips ct_compare_bytes_spec_generated mlkem_basemul_k2_generated
  mlkem_basemul_k3_generated mlkem_basemul_k4_generated mlkem_compress_d10_generated
  mlkem_compress_d11_generated mlkem_compress_d4_generated mlkem_compress_d5_generated
  mlkem_intt_generated mlkem_mulcache_compute_generated mlkem_ntt_generated mlkem_reduce_generated
  mlkem_rej_uniform_vartime_generated sha3_keccak2_f1600_spec_generated
  sha3_keccak4_f1600_alt_spec_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_alt_spec_generated sha3_keccak_f1600_spec_generated aapcs64_call.compare

/-- info: rind.aarch64.witness.kem.newKey witnesses rind.aarch64.MlKemApi.new_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemApi.new_fips using witness.kem.newKey

#bv_axioms MlKemApi.new_fips ct_compare_bytes_spec_generated mlkem_reduce_generated
  mlkem_rej_uniform_vartime_generated mlkem_tobytes_generated sha3_keccak2_f1600_spec_generated
  sha3_keccak4_f1600_alt_spec_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_alt_spec_generated sha3_keccak_f1600_spec_generated aapcs64_call.compare

/-- info: rind.aarch64.witness.kem.newKey witnesses rind.aarch64.MlKemApi.encapsulation_key_new_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemApi.encapsulation_key_new_fips using witness.kem.newKey

/-- info: 'rind.aarch64.MlKemApi.encapsulation_key_new_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 mlkem_tobytes_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_check_ek_ffi] -/
#guard_msgs in
#print axioms MlKemApi.encapsulation_key_new_fips

/-- info: rind.aarch64.witness.kem.encapsulate witnesses rind.aarch64.MlKemApi.encapsulate_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlKemApi.encapsulate_fips using witness.kem.encapsulate

/-- info: 'rind.aarch64.MlKemApi.encapsulate_fips' depends on axioms: [propext,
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
 mlkem_rej_uniform_vartime_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_encaps_ffi,
 vg_mlkem768_encaps_h_ffi] -/
#guard_msgs in
#print axioms MlKemApi.encapsulate_fips

/-- info: rind.aarch64.witness.kem.message witnesses rind.aarch64.MlKemApi.message_encapsulate_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemApi.message_encapsulate_fips using witness.kem.message

/-- info: 'rind.aarch64.MlKemApi.message_encapsulate_fips' depends on axioms: [propext,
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
 mlkem_rej_uniform_vartime_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_encaps_ffi,
 vg_mlkem768_encaps_h_ffi] -/
#guard_msgs in
#print axioms MlKemApi.message_encapsulate_fips

/-- info: rind.aarch64.witness.mlkemToBytes witnesses rind.aarch64.MlKemPoly.to_bytes_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemPoly.to_bytes_spec using witness.mlkemToBytes

/-- info: 'rind.aarch64.MlKemPoly.to_bytes_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_tobytes_generated] -/
#guard_msgs in
#print axioms MlKemPoly.to_bytes_spec

/-- info: rind.aarch64.witness.mlkemInverseNtt witnesses rind.aarch64.MlKemPoly.inverse_ntt_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemPoly.inverse_ntt_spec using witness.mlkemInverseNtt

/-- info: 'rind.aarch64.MlKemPoly.inverse_ntt_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_intt_generated] -/
#guard_msgs in
#print axioms MlKemPoly.inverse_ntt_spec

/-- info: rind.aarch64.witness.mlkemReduce witnesses rind.aarch64.MlKemPoly.reduce_in_place_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemPoly.reduce_in_place_spec using witness.mlkemReduce

/-- info: 'rind.aarch64.MlKemPoly.reduce_in_place_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_reduce_generated] -/
#guard_msgs in
#print axioms MlKemPoly.reduce_in_place_spec

/-- info: rind.aarch64.witness.mlkemAdd witnesses rind.aarch64.MlKemPoly.add1_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemPoly.add1_spec using witness.mlkemAdd

/-- info: 'rind.aarch64.MlKemPoly.add1_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemPoly.add1_spec

/-- info: rind.aarch64.witness.mlkemToMont witnesses rind.aarch64.MlKemRoutines.mlkem_tomont_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_tomont_spec using witness.mlkemToMont

/-- info: 'rind.aarch64.MlKemRoutines.mlkem_tomont_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_tomont_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_tomont_spec

/-- info: rind.aarch64.witness.mlkemCompress10 witnesses rind.aarch64.MlKemRoutines.mlkem_compress_d10_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_compress_d10_spec using witness.mlkemCompress10

/-- info: 'rind.aarch64.MlKemRoutines.mlkem_compress_d10_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_compress_d10_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_compress_d10_spec

/-- info: rind.aarch64.witness.mlkemCompress4 witnesses rind.aarch64.MlKemRoutines.mlkem_compress_d4_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_compress_d4_spec using witness.mlkemCompress4

/-- info: 'rind.aarch64.MlKemRoutines.mlkem_compress_d4_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_compress_d4_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_compress_d4_spec

/-- info: rind.aarch64.witness.ghashTable witnesses rind.aarch64.pmull.ghash_table_new_spec; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness pmull.ghash_table_new_spec using witness.ghashTable

#bv_axioms pmull.ghash_table_new_spec aapcs64_call.ghashpmull

/-- info: rind.aarch64.witness.ghashAdd witnesses rind.aarch64.add_dispatch; outside facts: [] -/
#guard_msgs in
#check_witness add_dispatch using witness.ghashAdd

#bv_axioms add_dispatch aapcs64_call.ghashneon aapcs64_call.ghashpmull

/-- info: rind.aarch64.witness.gcmCounterBlock witnesses rind.aarch64.counter_block_eq; outside facts: [] -/
#guard_msgs in
#check_witness counter_block_eq using witness.gcmCounterBlock

/-- info: 'rind.aarch64.counter_block_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms counter_block_eq

/-- info: rind.aarch64.witness.initialCounter witnesses rind.aarch64.initial_counter_spec; outside facts: [] -/
#guard_msgs in
#check_witness initial_counter_spec using witness.initialCounter

#bv_axioms initial_counter_spec aapcs64_call.ghashneon aapcs64_call.ghashpmull

/-- info: rind.aarch64.witness.taggedFromShort witnesses rind.aarch64.tagged_from_short_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ hw,
     low.aarch64.cpu.HaveCryptoExt.check =
       Aeneas.Std.Result.ok (some hw)]; additional axioms: [rind.aarch64.aapcs64_call.aes] -/
#guard_msgs in
#check_witness tagged_from_short_spec using witness.taggedFromShort with [rind.aarch64.aapcs64_call.aes]

#bv_axioms tagged_from_short_spec aapcs64_call.aesgcmshort

/-- info: rind.aarch64.witness.taggedSealShort witnesses rind.aarch64.tagged_seal_short_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ hw,
     low.aarch64.cpu.HaveCryptoExt.check =
       Aeneas.Std.Result.ok (some hw)]; additional axioms: [rind.aarch64.aapcs64_call.aes] -/
#guard_msgs in
#check_witness tagged_seal_short_spec using witness.taggedSealShort with [rind.aarch64.aapcs64_call.aes]

#bv_axioms tagged_seal_short_spec aapcs64_call.aesgcmshort

/-- info: rind.aarch64.witness.taggedOpenShort witnesses rind.aarch64.tagged_open_short_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ hw,
     low.aarch64.cpu.HaveCryptoExt.check =
       Aeneas.Std.Result.ok (some hw)]; additional axioms: [rind.aarch64.aapcs64_call.aes] -/
#guard_msgs in
#check_witness tagged_open_short_spec using witness.taggedOpenShort with [rind.aarch64.aapcs64_call.aes]

#bv_axioms tagged_open_short_spec aapcs64_call.aesgcmshort

/-- info: rind.aarch64.witness.taggedFrom witnesses rind.aarch64.long.tagged_from_spec; outside facts: [] -/
#guard_msgs in
#check_witness long.tagged_from_spec using witness.taggedFrom

#bv_axioms long.tagged_from_spec aes128_gcm_dec_alt_spec_generated aes128_gcm_dec_spec_generated
  aes128_gcm_enc_alt_spec_generated aes128_gcm_enc_spec_generated aes256_gcm_dec_alt_spec_generated
  aes256_gcm_dec_spec_generated aes256_gcm_enc_alt_spec_generated aes256_gcm_enc_spec_generated
  aapcs64_call.aes aapcs64_call.aesgcm aapcs64_call.aesgcmshort aapcs64_call.ghashneon
  aapcs64_call.ghashpmull aapcs64_call.vpaes

/-- info: rind.aarch64.witness.taggedSeal witnesses rind.aarch64.long.tagged_seal_spec; outside facts: [] -/
#guard_msgs in
#check_witness long.tagged_seal_spec using witness.taggedSeal

#bv_axioms long.tagged_seal_spec aes128_gcm_dec_alt_spec_generated aes128_gcm_dec_spec_generated
  aes128_gcm_enc_alt_spec_generated aes128_gcm_enc_spec_generated aes256_gcm_dec_alt_spec_generated
  aes256_gcm_dec_spec_generated aes256_gcm_enc_alt_spec_generated aes256_gcm_enc_spec_generated
  aapcs64_call.aes aapcs64_call.aesgcm aapcs64_call.aesgcmshort aapcs64_call.ghashneon
  aapcs64_call.ghashpmull aapcs64_call.vpaes

/-- info: rind.aarch64.witness.taggedSeal witnesses rind.aarch64.long.tagged_open_spec; outside facts: [] -/
#guard_msgs in
#check_witness long.tagged_open_spec using witness.taggedSeal

#bv_axioms long.tagged_open_spec aes128_gcm_dec_alt_spec_generated aes128_gcm_dec_spec_generated
  aes128_gcm_enc_alt_spec_generated aes128_gcm_enc_spec_generated aes256_gcm_dec_alt_spec_generated
  aes256_gcm_dec_spec_generated aes256_gcm_enc_alt_spec_generated aes256_gcm_enc_spec_generated
  aapcs64_call.aes aapcs64_call.aesgcm aapcs64_call.aesgcmshort aapcs64_call.ghashneon
  aapcs64_call.ghashpmull aapcs64_call.vpaes

/-- info: rind.aarch64.witness.composedGcm witnesses rind.aarch64.composed.composed_spec; outside facts: [] -/
#guard_msgs in
#check_witness composed.composed_spec using witness.composedGcm

#bv_axioms composed.composed_spec aapcs64_call.aes aapcs64_call.ghashneon aapcs64_call.ghashpmull
  aapcs64_call.vpaes

/-- info: rind.aarch64.witness.aesGcmNew witnesses rind.aarch64.aes_gcm_new; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness aes_gcm_new using witness.aesGcmNew

#bv_axioms aes_gcm_new aapcs64_call.aes aapcs64_call.ghashneon aapcs64_call.ghashpmull
  aapcs64_call.vpaes

/-- info: rind.aarch64.witness.aesGcmSealer witnesses rind.aarch64.aes_gcm_sealer; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness aes_gcm_sealer using witness.aesGcmSealer

#bv_axioms aes_gcm_sealer aapcs64_call.aes aapcs64_call.ghashneon aapcs64_call.ghashpmull
  aapcs64_call.vpaes

/-- info: rind.aarch64.witness.aesGcmSeal witnesses rind.aarch64.aes_gcm_seal; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness aes_gcm_seal using witness.aesGcmSeal

#bv_axioms aes_gcm_seal aes128_gcm_dec_alt_spec_generated aes128_gcm_dec_spec_generated
  aes128_gcm_enc_alt_spec_generated aes128_gcm_enc_spec_generated aes256_gcm_dec_alt_spec_generated
  aes256_gcm_dec_spec_generated aes256_gcm_enc_alt_spec_generated aes256_gcm_enc_spec_generated
  vg_aes_gcm_prepare_aes_ffi vg_aes_gcm_seal_contiguous_prepared_aes_ffi aapcs64_call.aes
  aapcs64_call.aesgcm aapcs64_call.aesgcmshort aapcs64_call.ghashneon aapcs64_call.ghashpmull
  aapcs64_call.vpaes

/-- info: rind.aarch64.witness.aesGcmAppend witnesses rind.aarch64.aes_gcm_seal_append_tag; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness aes_gcm_seal_append_tag using witness.aesGcmAppend

#bv_axioms aes_gcm_seal_append_tag aes128_gcm_dec_alt_spec_generated aes128_gcm_dec_spec_generated
  aes128_gcm_enc_alt_spec_generated aes128_gcm_enc_spec_generated aes256_gcm_dec_alt_spec_generated
  aes256_gcm_dec_spec_generated aes256_gcm_enc_alt_spec_generated aes256_gcm_enc_spec_generated
  vg_aes_gcm_prepare_aes_ffi vg_aes_gcm_seal_contiguous_prepared_aes_ffi aapcs64_call.aes
  aapcs64_call.aesgcm aapcs64_call.aesgcmshort aapcs64_call.ghashneon aapcs64_call.ghashpmull
  aapcs64_call.vpaes

/-- info: rind.aarch64.witness.aesGcmSealVec witnesses rind.aarch64.aes_gcm_seal_append_tag_vec; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness aes_gcm_seal_append_tag_vec using witness.aesGcmSealVec

#bv_axioms aes_gcm_seal_append_tag_vec aes128_gcm_dec_alt_spec_generated
  aes128_gcm_dec_spec_generated aes128_gcm_enc_alt_spec_generated aes128_gcm_enc_spec_generated
  aes256_gcm_dec_alt_spec_generated aes256_gcm_dec_spec_generated aes256_gcm_enc_alt_spec_generated
  aes256_gcm_enc_spec_generated vg_aes_gcm_prepare_aes_ffi
  vg_aes_gcm_seal_contiguous_prepared_aes_ffi aapcs64_call.aes aapcs64_call.aesgcm
  aapcs64_call.aesgcmshort aapcs64_call.ghashneon aapcs64_call.ghashpmull aapcs64_call.vpaes

/-- info: rind.aarch64.witness.aesGcmOpenTag witnesses rind.aarch64.aes_gcm_open_separate_tag; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_open_separate_tag using witness.aesGcmOpenTag

#bv_axioms aes_gcm_open_separate_tag aes128_gcm_dec_alt_spec_generated aes128_gcm_dec_spec_generated
  aes128_gcm_enc_alt_spec_generated aes128_gcm_enc_spec_generated aes256_gcm_dec_alt_spec_generated
  aes256_gcm_dec_spec_generated aes256_gcm_enc_alt_spec_generated aes256_gcm_enc_spec_generated
  ct_compare_bytes_spec_generated vg_aes_gcm_open_prepared_aes_ffi vg_aes_gcm_prepare_aes_ffi
  aapcs64_call.aes aapcs64_call.aesgcm aapcs64_call.aesgcmshort aapcs64_call.compare
  aapcs64_call.ghashneon aapcs64_call.ghashpmull aapcs64_call.vpaes

/-- info: rind.aarch64.witness.aesGcmOpen witnesses rind.aarch64.aes_gcm_open; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_open using witness.aesGcmOpen

#bv_axioms aes_gcm_open aes128_gcm_dec_alt_spec_generated aes128_gcm_dec_spec_generated
  aes128_gcm_enc_alt_spec_generated aes128_gcm_enc_spec_generated aes256_gcm_dec_alt_spec_generated
  aes256_gcm_dec_spec_generated aes256_gcm_enc_alt_spec_generated aes256_gcm_enc_spec_generated
  ct_compare_bytes_spec_generated vg_aes_gcm_open_prepared_aes_ffi vg_aes_gcm_prepare_aes_ffi
  aapcs64_call.aes aapcs64_call.aesgcm aapcs64_call.aesgcmshort aapcs64_call.compare
  aapcs64_call.ghashneon aapcs64_call.ghashpmull aapcs64_call.vpaes

/-- info: rind.aarch64.witness.gcmNew witnesses rind.aarch64.gcm_key_new; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness gcm_key_new using witness.gcmNew

#bv_axioms gcm_key_new aapcs64_call.aes aapcs64_call.ghashneon aapcs64_call.ghashpmull
  aapcs64_call.vpaes

/-- info: rind.aarch64.witness.gcmSeal witnesses rind.aarch64.gcm_key_seal; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness gcm_key_seal using witness.gcmSeal

#bv_axioms gcm_key_seal aes128_gcm_dec_alt_spec_generated aes128_gcm_dec_spec_generated
  aes128_gcm_enc_alt_spec_generated aes128_gcm_enc_spec_generated aes256_gcm_dec_alt_spec_generated
  aes256_gcm_dec_spec_generated aes256_gcm_enc_alt_spec_generated aes256_gcm_enc_spec_generated
  vg_aes_gcm_prepare_aes_ffi vg_aes_gcm_seal_contiguous_prepared_aes_ffi aapcs64_call.aes
  aapcs64_call.aesgcm aapcs64_call.aesgcmshort aapcs64_call.ghashneon aapcs64_call.ghashpmull
  aapcs64_call.vpaes

/-- info: rind.aarch64.witness.gcmAppend witnesses rind.aarch64.gcm_key_seal_append_tag; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness gcm_key_seal_append_tag using witness.gcmAppend

#bv_axioms gcm_key_seal_append_tag aes128_gcm_dec_alt_spec_generated aes128_gcm_dec_spec_generated
  aes128_gcm_enc_alt_spec_generated aes128_gcm_enc_spec_generated aes256_gcm_dec_alt_spec_generated
  aes256_gcm_dec_spec_generated aes256_gcm_enc_alt_spec_generated aes256_gcm_enc_spec_generated
  vg_aes_gcm_prepare_aes_ffi vg_aes_gcm_seal_contiguous_prepared_aes_ffi aapcs64_call.aes
  aapcs64_call.aesgcm aapcs64_call.aesgcmshort aapcs64_call.ghashneon aapcs64_call.ghashpmull
  aapcs64_call.vpaes

/-- info: rind.aarch64.witness.gcmOpenTag witnesses rind.aarch64.gcm_key_open_separate_tag; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness gcm_key_open_separate_tag using witness.gcmOpenTag

#bv_axioms gcm_key_open_separate_tag aes128_gcm_dec_alt_spec_generated aes128_gcm_dec_spec_generated
  aes128_gcm_enc_alt_spec_generated aes128_gcm_enc_spec_generated aes256_gcm_dec_alt_spec_generated
  aes256_gcm_dec_spec_generated aes256_gcm_enc_alt_spec_generated aes256_gcm_enc_spec_generated
  ct_compare_bytes_spec_generated vg_aes_gcm_open_prepared_aes_ffi vg_aes_gcm_prepare_aes_ffi
  aapcs64_call.aes aapcs64_call.aesgcm aapcs64_call.aesgcmshort aapcs64_call.compare
  aapcs64_call.ghashneon aapcs64_call.ghashpmull aapcs64_call.vpaes

/-- info: rind.aarch64.witness.gcmOpen witnesses rind.aarch64.gcm_key_open; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness gcm_key_open using witness.gcmOpen

#bv_axioms gcm_key_open aes128_gcm_dec_alt_spec_generated aes128_gcm_dec_spec_generated
  aes128_gcm_enc_alt_spec_generated aes128_gcm_enc_spec_generated aes256_gcm_dec_alt_spec_generated
  aes256_gcm_dec_spec_generated aes256_gcm_enc_alt_spec_generated aes256_gcm_enc_spec_generated
  ct_compare_bytes_spec_generated vg_aes_gcm_open_prepared_aes_ffi vg_aes_gcm_prepare_aes_ffi
  aapcs64_call.aes aapcs64_call.aesgcm aapcs64_call.aesgcmshort aapcs64_call.compare
  aapcs64_call.ghashneon aapcs64_call.ghashpmull aapcs64_call.vpaes

/-- info: rind.aarch64.witness.sealSve2 witnesses rind.aarch64.chacha20_poly1305_seal_sve2_spec; outside facts: [∃ t,
   chacha20.low.aarch64.cpu.HaveSve2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness chacha20_poly1305_seal_sve2_spec using witness.sealSve2

#bv_axioms chacha20_poly1305_seal_sve2_spec aapcs64_call.vgchacha20poly1305

/-- info: rind.aarch64.witness.openSve2 witnesses rind.aarch64.chacha20_poly1305_open_sve2_spec; outside facts: [∃ t,
   chacha20.low.aarch64.cpu.HaveSve2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness chacha20_poly1305_open_sve2_spec using witness.openSve2

#bv_axioms chacha20_poly1305_open_sve2_spec aapcs64_call.vgchacha20poly1305

/-- info: rind.aarch64.witness.sealNeon witnesses rind.aarch64.chacha20_poly1305_seal_neon_spec; outside facts: [chacha20.low.aarch64.cpu.HaveSve2.check =
   Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness chacha20_poly1305_seal_neon_spec using witness.sealNeon

#bv_axioms chacha20_poly1305_seal_neon_spec aapcs64_call.vgchacha20poly1305

/-- info: rind.aarch64.witness.openNeon witnesses rind.aarch64.chacha20_poly1305_open_neon_spec; outside facts: [chacha20.low.aarch64.cpu.HaveSve2.check =
   Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness chacha20_poly1305_open_neon_spec using witness.openNeon

#bv_axioms chacha20_poly1305_open_neon_spec aapcs64_call.vgchacha20poly1305

/-- info: rind.aarch64.witness.sealAwsLc witnesses rind.aarch64.chacha20_poly1305_seal_aws_lc_spec; outside facts: [chacha20.low.aarch64.cpu.HaveSve2.check =
   Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness chacha20_poly1305_seal_aws_lc_spec using witness.sealAwsLc

#bv_axioms chacha20_poly1305_seal_aws_lc_spec aapcs64_call.chacha20poly1305

/-- info: rind.aarch64.witness.openAwsLc witnesses rind.aarch64.chacha20_poly1305_open_aws_lc_spec; outside facts: [low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok (),
 chacha20.low.aarch64.cpu.HaveSve2.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness chacha20_poly1305_open_aws_lc_spec using witness.openAwsLc

#bv_axioms chacha20_poly1305_open_aws_lc_spec ct_compare_bytes_spec_generated
  aapcs64_call.chacha20poly1305 aapcs64_call.compare

/-- info: rind.aarch64.witness.sealsDispatch witnesses rind.aarch64.seals; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, chacha20.low.aarch64.cpu.HaveSve2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness seals using witness.sealsDispatch

#bv_axioms seals aapcs64_call.chacha20poly1305 aapcs64_call.vgchacha20poly1305

/-- info: rind.aarch64.witness.opensDispatch witnesses rind.aarch64.opens; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, chacha20.low.aarch64.cpu.HaveSve2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness opens using witness.opensDispatch

#bv_axioms opens ct_compare_bytes_spec_generated aapcs64_call.chacha20poly1305 aapcs64_call.compare
  aapcs64_call.vgchacha20poly1305

/-- info: rind.aarch64.witness.chachaKey witnesses rind.aarch64.chacha20_poly1305_new; outside facts: [] -/
#guard_msgs in
#check_witness chacha20_poly1305_new using witness.chachaKey

/-- info: 'rind.aarch64.chacha20_poly1305_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_new

/-- info: rind.aarch64.witness.chachaSeal witnesses rind.aarch64.chacha20_poly1305_seal; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     chacha20.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.aarch64.aapcs64_call.vgchacha20poly1305] and bv_decide's -/
#guard_msgs in
#bv_witness chacha20_poly1305_seal using witness.chachaSeal with [aapcs64_call.vgchacha20poly1305]

/-- info: 'rind.aarch64.chacha20_poly1305_seal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_seal

/-- info: rind.aarch64.witness.chachaSealAppendTag witnesses rind.aarch64.chacha20_poly1305_seal_append_tag; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     chacha20.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.aarch64.aapcs64_call.vgchacha20poly1305] and bv_decide's -/
#guard_msgs in
#bv_witness chacha20_poly1305_seal_append_tag using witness.chachaSealAppendTag with [aapcs64_call.vgchacha20poly1305]

/-- info: 'rind.aarch64.chacha20_poly1305_seal_append_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_seal_append_tag

/-- info: rind.aarch64.witness.chachaSealVec witnesses rind.aarch64.chacha20_poly1305_seal_append_tag_vec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     chacha20.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.aarch64.aapcs64_call.vgchacha20poly1305] and bv_decide's -/
#guard_msgs in
#bv_witness chacha20_poly1305_seal_append_tag_vec using witness.chachaSealVec with [aapcs64_call.vgchacha20poly1305]

/-- info: 'rind.aarch64.chacha20_poly1305_seal_append_tag_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_seal_append_tag_vec

/-- info: rind.aarch64.witness.chachaOpenTag witnesses rind.aarch64.chacha20_poly1305_open_separate_tag; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     chacha20.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.aarch64.aapcs64_call.vgchacha20poly1305] and bv_decide's -/
#guard_msgs in
#bv_witness chacha20_poly1305_open_separate_tag using witness.chachaOpenTag with [aapcs64_call.vgchacha20poly1305]

/-- info: 'rind.aarch64.chacha20_poly1305_open_separate_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_open_separate_tag

/-- info: rind.aarch64.witness.chachaOpen witnesses rind.aarch64.chacha20_poly1305_open; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     chacha20.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.aarch64.aapcs64_call.vgchacha20poly1305] and bv_decide's -/
#guard_msgs in
#bv_witness chacha20_poly1305_open using witness.chachaOpen with [aapcs64_call.vgchacha20poly1305]

/-- info: 'rind.aarch64.chacha20_poly1305_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_open

/-- info: rind.aarch64.witness.bytes32 witnesses rind.aarch64.randomized_nonce_key_new; outside facts: [] -/
#guard_msgs in
#check_witness randomized_nonce_key_new using witness.bytes32

/-- info: 'rind.aarch64.randomized_nonce_key_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms randomized_nonce_key_new

open Aeneas Aeneas.Std Result rind.aarch64.chacha20 in
theorem rind.aarch64.witness.randomNonceSeal
    (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hc : ∃ t, low.aarch64.cpu.HaveSve2.check = ok (some t)) (hf : getrandom.Returns 24#usize) :
    hypotheses_of% randomized_nonce_key_seal_append_tag_vec := by
  obtain ⟨t, ht⟩ := hc
  have h := witness.sealsZero ⟨he, t, ht⟩
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  have room : 16 ≤ Usize.max := by
    rcases Usize.bounds_eq with w | w <;> simp [w, U32.max_eq, U64.max_eq]
  exact ⟨⟨⟨Array.repeat 32#usize 0#u8⟩⟩, witness.emptyBytes, ⟨witness.emptyBytes⟩, h,
    by decide, room, r, out, hr, trivial⟩

/-- info: rind.aarch64.witness.randomNonceSeal witnesses rind.aarch64.randomized_nonce_key_seal_append_tag_vec; outside facts: [∃
   e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ t, chacha20.low.aarch64.cpu.HaveSve2.check = Aeneas.Std.Result.ok (some t),
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 24#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok p]; additional axioms: [rind.aarch64.aapcs64_call.vgchacha20poly1305] and bv_decide's -/
#guard_msgs in
#bv_witness randomized_nonce_key_seal_append_tag_vec using witness.randomNonceSeal with [
    aapcs64_call.vgchacha20poly1305]

/-- info: 'rind.aarch64.randomized_nonce_key_seal_append_tag_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms randomized_nonce_key_seal_append_tag_vec

/-- info: rind.aarch64.witness.randomNonceOpen witnesses rind.aarch64.randomized_nonce_key_open; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     chacha20.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.aarch64.aapcs64_call.vgchacha20poly1305] and bv_decide's -/
#guard_msgs in
#bv_witness randomized_nonce_key_open using witness.randomNonceOpen with [aapcs64_call.vgchacha20poly1305]

/-- info: 'rind.aarch64.randomized_nonce_key_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms randomized_nonce_key_open

/-- info: rind.aarch64.witness.chachaCipher witnesses rind.aarch64.chacha20_apply_keystream; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ s, chacha20.low.aarch64.cpu.HaveSve2.check = Aeneas.Std.Result.ok s] -/
#guard_msgs in
#check_witness chacha20_apply_keystream using witness.chachaCipher

#bv_axioms chacha20_apply_keystream aapcs64_call.vgchacha20

/-- info: rind.aarch64.witness.polyUnbounded witnesses rind.aarch64.poly_simd.Unbounded.mac_spec; outside facts: [] -/
#guard_msgs in
#check_witness poly_simd.Unbounded.mac_spec using witness.polyUnbounded

/-- info: 'rind.aarch64.poly_simd.Unbounded.mac_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms poly_simd.Unbounded.mac_spec

/-- info: rind.aarch64.witness.chachaSealer witnesses rind.aarch64.chacha20_poly1305_sealer; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ s, chacha20.low.aarch64.cpu.HaveSve2.check = Aeneas.Std.Result.ok s] -/
#guard_msgs in
#check_witness chacha20_poly1305_sealer using witness.chachaSealer

#bv_axioms chacha20_poly1305_sealer aapcs64_call.vgchacha20

/-- info: rind.aarch64.vg_mlkem768_encaps_x2_sha3_keccak_sha3_ct.witness witnesses rind.aarch64.vg_mlkem768_encaps_x2_sha3_keccak_sha3_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_mlkem768_encaps_x2_sha3_keccak_sha3_ct using vg_mlkem768_encaps_x2_sha3_keccak_sha3_ct.witness
/-- info: 'rind.aarch64.vg_mlkem768_encaps_x2_sha3_keccak_sha3_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_x2_sha3_keccak_sha3_ct

/-- info: rind.aarch64.vg_mlkem768_encaps_h_x2_sha3_keccak_sha3_ct.witness witnesses rind.aarch64.vg_mlkem768_encaps_h_x2_sha3_keccak_sha3_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_mlkem768_encaps_h_x2_sha3_keccak_sha3_ct using vg_mlkem768_encaps_h_x2_sha3_keccak_sha3_ct.witness
/-- info: 'rind.aarch64.vg_mlkem768_encaps_h_x2_sha3_keccak_sha3_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_h_x2_sha3_keccak_sha3_ct

-- `Classical.choice` reaches these two through VG's `AArch64.eval`, which uses Lean
-- core's `BitVec.instLinearOrderPackage`, whose proof uses `Classical.not_not` from 4.36.
/-- info: rind.aarch64.vg_chacha20_poly1305_seal_sve2_ct.witness witnesses rind.aarch64.vg_chacha20_poly1305_seal_sve2_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_chacha20_poly1305_seal_sve2_ct using vg_chacha20_poly1305_seal_sve2_ct.witness
/-- info: 'rind.aarch64.vg_chacha20_poly1305_seal_sve2_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_chacha20_poly1305_seal_sve2_ct

/-- info: rind.aarch64.vg_chacha20_poly1305_open_sve2_ct.witness witnesses rind.aarch64.vg_chacha20_poly1305_open_sve2_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_chacha20_poly1305_open_sve2_ct using vg_chacha20_poly1305_open_sve2_ct.witness
/-- info: 'rind.aarch64.vg_chacha20_poly1305_open_sve2_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_chacha20_poly1305_open_sve2_ct

/-- info: rind.aarch64.vg_aes_gcm_seal_contiguous_prepared_aes_ct.witness witnesses rind.aarch64.vg_aes_gcm_seal_contiguous_prepared_aes_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_aes_gcm_seal_contiguous_prepared_aes_ct using vg_aes_gcm_seal_contiguous_prepared_aes_ct.witness
/-- info: 'rind.aarch64.vg_aes_gcm_seal_contiguous_prepared_aes_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_aes_gcm_seal_contiguous_prepared_aes_ct

/-- info: rind.aarch64.vg_aes_gcm_open_prepared_aes_ct.witness witnesses rind.aarch64.vg_aes_gcm_open_prepared_aes_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_aes_gcm_open_prepared_aes_ct using vg_aes_gcm_open_prepared_aes_ct.witness
/-- info: 'rind.aarch64.vg_aes_gcm_open_prepared_aes_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_aes_gcm_open_prepared_aes_ct

/-- info: rind.aarch64.vg_aes_gcm_prepare_aes_ct.witness witnesses rind.aarch64.vg_aes_gcm_prepare_aes_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_aes_gcm_prepare_aes_ct using vg_aes_gcm_prepare_aes_ct.witness
/-- info: 'rind.aarch64.vg_aes_gcm_prepare_aes_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_aes_gcm_prepare_aes_ct

/-- info: rind.aarch64.vg_chacha20_init_ct.witness witnesses rind.aarch64.vg_chacha20_init_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_chacha20_init_ct using vg_chacha20_init_ct.witness
/-- info: 'rind.aarch64.vg_chacha20_init_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_chacha20_init_ct

/-- info: rind.aarch64.vg_chacha20_apply_neon_ct.witness witnesses rind.aarch64.vg_chacha20_apply_neon_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_chacha20_apply_neon_ct using vg_chacha20_apply_neon_ct.witness
/-- info: 'rind.aarch64.vg_chacha20_apply_neon_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_chacha20_apply_neon_ct

/-- info: rind.aarch64.vg_chacha20_apply_sve2_ct.witness witnesses rind.aarch64.vg_chacha20_apply_sve2_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_chacha20_apply_sve2_ct using vg_chacha20_apply_sve2_ct.witness
/-- info: 'rind.aarch64.vg_chacha20_apply_sve2_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_chacha20_apply_sve2_ct

/-- info: rind.aarch64.vg_chacha20_poly1305_seal_neon_ct.witness witnesses rind.aarch64.vg_chacha20_poly1305_seal_neon_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_chacha20_poly1305_seal_neon_ct using vg_chacha20_poly1305_seal_neon_ct.witness
/-- info: 'rind.aarch64.vg_chacha20_poly1305_seal_neon_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_chacha20_poly1305_seal_neon_ct

/-- info: rind.aarch64.vg_chacha20_poly1305_open_neon_ct.witness witnesses rind.aarch64.vg_chacha20_poly1305_open_neon_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_chacha20_poly1305_open_neon_ct using vg_chacha20_poly1305_open_neon_ct.witness
/-- info: 'rind.aarch64.vg_chacha20_poly1305_open_neon_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_chacha20_poly1305_open_neon_ct

/-- info: rind.aarch64.vg_mlkem768_check_ek_ct.witness witnesses rind.aarch64.vg_mlkem768_check_ek_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_mlkem768_check_ek_ct using vg_mlkem768_check_ek_ct.witness
/-- info: 'rind.aarch64.vg_mlkem768_check_ek_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_mlkem768_check_ek_ct

/-- info: rind.aarch64.vg_ec_p256_public_key_ct.witness witnesses rind.aarch64.vg_ec_p256_public_key_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_ec_p256_public_key_ct using vg_ec_p256_public_key_ct.witness
/-- info: 'rind.aarch64.vg_ec_p256_public_key_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_ec_p256_public_key_ct

/-- info: rind.aarch64.vg_ecdh_p256_ct.witness witnesses rind.aarch64.vg_ecdh_p256_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_ecdh_p256_ct using vg_ecdh_p256_ct.witness
/-- info: 'rind.aarch64.vg_ecdh_p256_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_ecdh_p256_ct

/-- info: rind.aarch64.vg_ecdsa_p256_verify_ct.witness witnesses rind.aarch64.vg_ecdsa_p256_verify_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_ecdsa_p256_verify_ct using vg_ecdsa_p256_verify_ct.witness
/-- info: 'rind.aarch64.vg_ecdsa_p256_verify_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_ecdsa_p256_verify_ct

/-- info: rind.aarch64.vg_ec_p384_public_key_ct.witness witnesses rind.aarch64.vg_ec_p384_public_key_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_ec_p384_public_key_ct using vg_ec_p384_public_key_ct.witness
/-- info: 'rind.aarch64.vg_ec_p384_public_key_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_ec_p384_public_key_ct

/-- info: rind.aarch64.vg_ecdsa_p384_verify_ct.witness witnesses rind.aarch64.vg_ecdsa_p384_verify_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_ecdsa_p384_verify_ct using vg_ecdsa_p384_verify_ct.witness
/-- info: 'rind.aarch64.vg_ecdsa_p384_verify_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_ecdsa_p384_verify_ct

/-- info: rind.aarch64.vg_pbkdf2_hmac_sha1_sha2_ct.witness witnesses rind.aarch64.vg_pbkdf2_hmac_sha1_sha2_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_pbkdf2_hmac_sha1_sha2_ct using vg_pbkdf2_hmac_sha1_sha2_ct.witness
/-- info: 'rind.aarch64.vg_pbkdf2_hmac_sha1_sha2_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_pbkdf2_hmac_sha1_sha2_ct

/-- info: rind.aarch64.vg_pbkdf2_hmac_sha256_sha2_ct.witness witnesses rind.aarch64.vg_pbkdf2_hmac_sha256_sha2_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_pbkdf2_hmac_sha256_sha2_ct using vg_pbkdf2_hmac_sha256_sha2_ct.witness
/-- info: 'rind.aarch64.vg_pbkdf2_hmac_sha256_sha2_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_pbkdf2_hmac_sha256_sha2_ct

/-- info: rind.aarch64.vg_pbkdf2_hmac_sha384_sha512_ct.witness witnesses rind.aarch64.vg_pbkdf2_hmac_sha384_sha512_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_pbkdf2_hmac_sha384_sha512_ct using vg_pbkdf2_hmac_sha384_sha512_ct.witness
/-- info: 'rind.aarch64.vg_pbkdf2_hmac_sha384_sha512_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_pbkdf2_hmac_sha384_sha512_ct

/-- info: rind.aarch64.vg_pbkdf2_hmac_sha512_sha512_ct.witness witnesses rind.aarch64.vg_pbkdf2_hmac_sha512_sha512_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_pbkdf2_hmac_sha512_sha512_ct using vg_pbkdf2_hmac_sha512_sha512_ct.witness
/-- info: 'rind.aarch64.vg_pbkdf2_hmac_sha512_sha512_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_pbkdf2_hmac_sha512_sha512_ct

/-- info: rind.aarch64.vg_rsa_public_precompute_ct.witness witnesses rind.aarch64.vg_rsa_public_precompute_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_rsa_public_precompute_ct using vg_rsa_public_precompute_ct.witness
/-- info: 'rind.aarch64.vg_rsa_public_precompute_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_rsa_public_precompute_ct

/-- info: rind.aarch64.vg_sha512_compress_sha512_ct.witness witnesses rind.aarch64.vg_sha512_compress_sha512_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_sha512_compress_sha512_ct using vg_sha512_compress_sha512_ct.witness
/-- info: 'rind.aarch64.vg_sha512_compress_sha512_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_sha512_compress_sha512_ct

/-- info: rind.aarch64.witness.p521AffineOfJacobian witnesses rind.aarch64.P521.Field.as_affine_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness P521.Field.as_affine_spec using witness.p521AffineOfJacobian

/-- info: 'rind.aarch64.P521.Field.as_affine_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_inv_p521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_sqr_p521_spec_generated] -/
#guard_msgs in
#print axioms P521.Field.as_affine_spec

/-- info: rind.aarch64.witness.p521Agree witnesses rind.aarch64.p521_agree; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness p521_agree using witness.p521Agree

/-- info: 'rind.aarch64.p521_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jscalarmul_spec_generated] -/
#guard_msgs in
#print axioms p521_agree

/-- info: rind.aarch64.witness.p521Secret witnesses rind.aarch64.p521_shared_secret; outside facts: [] -/
#guard_msgs in
#check_witness p521_shared_secret using witness.p521Secret

/-- info: 'rind.aarch64.p521_shared_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p521_shared_secret

/-- info: rind.aarch64.witness.p521Generate witnesses rind.aarch64.p521_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 ∀ (i : ℕ), ∃ p, mid.p521.PrivateKey.draw i (Aeneas.Std.Array.repeat 66#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p521_generate using witness.p521Generate

#bv_axioms p521_generate bignum_add_p521_spec_generated bignum_eq_spec_generated
  bignum_inv_p521_spec_generated bignum_mod_n521_spec_generated bignum_mul_p521_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p521_spec_generated bignum_sqr_p521_spec_generated
  p521_jdouble_spec_generated p521_jmixadd_spec_generated aapcs64_call.pointselect

/-- info: rind.aarch64.witness.p521FromScalar witnesses rind.aarch64.p521_from_scalar; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness p521_from_scalar using witness.p521FromScalar

#bv_axioms p521_from_scalar bignum_add_p521_spec_generated bignum_eq_spec_generated
  bignum_inv_p521_spec_generated bignum_mod_n521_spec_generated bignum_mul_p521_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p521_spec_generated bignum_sqr_p521_spec_generated
  p521_jdouble_spec_generated p521_jmixadd_spec_generated aapcs64_call.pointselect

/-- info: rind.aarch64.witness.p521FromScalar witnesses rind.aarch64.p521_from_scalar_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness p521_from_scalar_panic_free using witness.p521FromScalar

#bv_axioms p521_from_scalar_panic_free bignum_add_p521_spec_generated bignum_eq_spec_generated
  bignum_inv_p521_spec_generated bignum_mod_n521_spec_generated bignum_mul_p521_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p521_spec_generated bignum_sqr_p521_spec_generated
  p521_jdouble_spec_generated p521_jmixadd_spec_generated aapcs64_call.pointselect

/-- info: rind.aarch64.witness.p521FromScalar witnesses rind.aarch64.p521_from_pkcs8; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness p521_from_pkcs8 using witness.p521FromScalar

#bv_axioms p521_from_pkcs8 bignum_add_p521_spec_generated bignum_eq_spec_generated
  bignum_inv_p521_spec_generated bignum_mod_n521_spec_generated bignum_mul_p521_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p521_spec_generated bignum_sqr_p521_spec_generated
  p521_jdouble_spec_generated p521_jmixadd_spec_generated aapcs64_call.pointselect

/-- info: rind.aarch64.witness.p521FromScalar witnesses rind.aarch64.p521_from_sec1; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness p521_from_sec1 using witness.p521FromScalar

#bv_axioms p521_from_sec1 bignum_add_p521_spec_generated bignum_eq_spec_generated
  bignum_inv_p521_spec_generated bignum_mod_n521_spec_generated bignum_mul_p521_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p521_spec_generated bignum_sqr_p521_spec_generated
  p521_jdouble_spec_generated p521_jmixadd_spec_generated aapcs64_call.pointselect

/-- info: rind.aarch64.witness.p521Public witnesses rind.aarch64.p521_public_key; outside facts: [] -/
#guard_msgs in
#check_witness p521_public_key using witness.p521Public

/-- info: 'rind.aarch64.p521_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p521_public_key

/-- info: rind.aarch64.witness.assembly.pointwise_acc_l4_ct witnesses rind.aarch64.MlDsaCt.pointwise_acc_l4_ct; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaCt.pointwise_acc_l4_ct using witness.assembly.pointwise_acc_l4_ct

/-- info: 'rind.aarch64.MlDsaCt.pointwise_acc_l4_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaCt.pointwise_acc_l4_ct

/-- info: rind.aarch64.witness.assembly.pointwise_acc_l5_ct witnesses rind.aarch64.MlDsaCt.pointwise_acc_l5_ct; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaCt.pointwise_acc_l5_ct using witness.assembly.pointwise_acc_l5_ct

/-- info: 'rind.aarch64.MlDsaCt.pointwise_acc_l5_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaCt.pointwise_acc_l5_ct

/-- info: rind.aarch64.witness.assembly.pointwise_acc_l7_ct witnesses rind.aarch64.MlDsaCt.pointwise_acc_l7_ct; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaCt.pointwise_acc_l7_ct using witness.assembly.pointwise_acc_l7_ct

/-- info: 'rind.aarch64.MlDsaCt.pointwise_acc_l7_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaCt.pointwise_acc_l7_ct

/-- info: rind.aarch64.witness.mlDsaDecompose32 witnesses rind.aarch64.MlDsaRoutines.decompose32_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaRoutines.decompose32_spec using witness.mlDsaDecompose32

/-- info: 'rind.aarch64.MlDsaRoutines.decompose32_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_decompose_32_generated] -/
#guard_msgs in
#print axioms MlDsaRoutines.decompose32_spec

/-- info: rind.aarch64.witness.mlDsaDecompose88 witnesses rind.aarch64.MlDsaRoutines.decompose88_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaRoutines.decompose88_spec using witness.mlDsaDecompose88

/-- info: 'rind.aarch64.MlDsaRoutines.decompose88_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_decompose_88_generated] -/
#guard_msgs in
#print axioms MlDsaRoutines.decompose88_spec

/-- info: rind.aarch64.witness.mlDsaUseHint32 witnesses rind.aarch64.MlDsaRoutines.useHint32_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaRoutines.useHint32_spec using witness.mlDsaUseHint32

/-- info: 'rind.aarch64.MlDsaRoutines.useHint32_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_poly_use_hint_32_generated] -/
#guard_msgs in
#print axioms MlDsaRoutines.useHint32_spec

/-- info: rind.aarch64.witness.mlDsaUseHint88 witnesses rind.aarch64.MlDsaRoutines.useHint88_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaRoutines.useHint88_spec using witness.mlDsaUseHint88

/-- info: 'rind.aarch64.MlDsaRoutines.useHint88_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_poly_use_hint_88_generated] -/
#guard_msgs in
#print axioms MlDsaRoutines.useHint88_spec

/-- info: rind.aarch64.witness.mlDsaPointwiseAcc witnesses rind.aarch64.MlDsaRoutines.pointwiseAcc_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaRoutines.pointwiseAcc_spec using witness.mlDsaPointwiseAcc

#bv_axioms MlDsaRoutines.pointwiseAcc_spec aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.keygen44 witnesses rind.aarch64.MlDsaKeygen.keygen_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaKeygen.keygen_44 using witness.dsa.keygen44

#bv_axioms MlDsaKeygen.keygen_44 mldsa_caddq_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_rej_uniform_eta2_vartime_generated mldsa_rej_uniform_eta4_vartime_generated
  mldsa_rej_uniform_vartime_unchecked_generated sha3_keccak2_f1600_spec_generated
  sha3_keccak4_f1600_alt_spec_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_alt_spec_generated sha3_keccak_f1600_spec_generated aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.keygen65 witnesses rind.aarch64.MlDsaKeygen.keygen_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaKeygen.keygen_65 using witness.dsa.keygen65

#bv_axioms MlDsaKeygen.keygen_65 mldsa_caddq_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_rej_uniform_eta2_vartime_generated mldsa_rej_uniform_eta4_vartime_generated
  mldsa_rej_uniform_vartime_unchecked_generated sha3_keccak2_f1600_spec_generated
  sha3_keccak4_f1600_alt_spec_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_alt_spec_generated sha3_keccak_f1600_spec_generated aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.keygen87 witnesses rind.aarch64.MlDsaKeygen.keygen_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaKeygen.keygen_87 using witness.dsa.keygen87

#bv_axioms MlDsaKeygen.keygen_87 mldsa_caddq_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_rej_uniform_eta2_vartime_generated mldsa_rej_uniform_eta4_vartime_generated
  mldsa_rej_uniform_vartime_unchecked_generated sha3_keccak2_f1600_spec_generated
  sha3_keccak4_f1600_alt_spec_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_alt_spec_generated sha3_keccak_f1600_spec_generated aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.seeded44 witnesses rind.aarch64.MlDsaKeyPair.from_seed_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_44 using witness.dsa.seeded44

#bv_axioms MlDsaKeyPair.from_seed_44 mldsa_caddq_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_rej_uniform_eta2_vartime_generated mldsa_rej_uniform_eta4_vartime_generated
  mldsa_rej_uniform_vartime_unchecked_generated sha3_keccak2_f1600_spec_generated
  sha3_keccak4_f1600_alt_spec_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_alt_spec_generated sha3_keccak_f1600_spec_generated aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.seeded65 witnesses rind.aarch64.MlDsaKeyPair.from_seed_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_65 using witness.dsa.seeded65

#bv_axioms MlDsaKeyPair.from_seed_65 mldsa_caddq_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_rej_uniform_eta2_vartime_generated mldsa_rej_uniform_eta4_vartime_generated
  mldsa_rej_uniform_vartime_unchecked_generated sha3_keccak2_f1600_spec_generated
  sha3_keccak4_f1600_alt_spec_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_alt_spec_generated sha3_keccak_f1600_spec_generated aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.seeded87 witnesses rind.aarch64.MlDsaKeyPair.from_seed_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_87 using witness.dsa.seeded87

#bv_axioms MlDsaKeyPair.from_seed_87 mldsa_caddq_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_rej_uniform_eta2_vartime_generated mldsa_rej_uniform_eta4_vartime_generated
  mldsa_rej_uniform_vartime_unchecked_generated sha3_keccak2_f1600_spec_generated
  sha3_keccak4_f1600_alt_spec_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_alt_spec_generated sha3_keccak_f1600_spec_generated aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.generateExact44 witnesses rind.aarch64.MlDsaKeyPair.generate_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_44 using witness.dsa.generateExact44

#bv_axioms MlDsaKeyPair.generate_44 mldsa_caddq_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_rej_uniform_eta2_vartime_generated mldsa_rej_uniform_eta4_vartime_generated
  mldsa_rej_uniform_vartime_unchecked_generated sha3_keccak2_f1600_spec_generated
  sha3_keccak4_f1600_alt_spec_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_alt_spec_generated sha3_keccak_f1600_spec_generated aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.generateExact65 witnesses rind.aarch64.MlDsaKeyPair.generate_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_65 using witness.dsa.generateExact65

#bv_axioms MlDsaKeyPair.generate_65 mldsa_caddq_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_rej_uniform_eta2_vartime_generated mldsa_rej_uniform_eta4_vartime_generated
  mldsa_rej_uniform_vartime_unchecked_generated sha3_keccak2_f1600_spec_generated
  sha3_keccak4_f1600_alt_spec_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_alt_spec_generated sha3_keccak_f1600_spec_generated aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.generateExact87 witnesses rind.aarch64.MlDsaKeyPair.generate_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_87 using witness.dsa.generateExact87

#bv_axioms MlDsaKeyPair.generate_87 mldsa_caddq_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_rej_uniform_eta2_vartime_generated mldsa_rej_uniform_eta4_vartime_generated
  mldsa_rej_uniform_vartime_unchecked_generated sha3_keccak2_f1600_spec_generated
  sha3_keccak4_f1600_alt_spec_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_alt_spec_generated sha3_keccak_f1600_spec_generated aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.fromSeed44 witnesses rind.aarch64.MlDsaKeyPair.from_seed_44_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_44_returns using witness.dsa.fromSeed44

#bv_axioms MlDsaKeyPair.from_seed_44_returns mldsa_caddq_generated mldsa_intt_generated
  mldsa_ntt_generated mldsa_rej_uniform_eta2_vartime_generated
  mldsa_rej_uniform_eta4_vartime_generated mldsa_rej_uniform_vartime_unchecked_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.fromSeed65 witnesses rind.aarch64.MlDsaKeyPair.from_seed_65_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_65_returns using witness.dsa.fromSeed65

#bv_axioms MlDsaKeyPair.from_seed_65_returns mldsa_caddq_generated mldsa_intt_generated
  mldsa_ntt_generated mldsa_rej_uniform_eta2_vartime_generated
  mldsa_rej_uniform_eta4_vartime_generated mldsa_rej_uniform_vartime_unchecked_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.fromSeed87 witnesses rind.aarch64.MlDsaKeyPair.from_seed_87_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_87_returns using witness.dsa.fromSeed87

#bv_axioms MlDsaKeyPair.from_seed_87_returns mldsa_caddq_generated mldsa_intt_generated
  mldsa_ntt_generated mldsa_rej_uniform_eta2_vartime_generated
  mldsa_rej_uniform_eta4_vartime_generated mldsa_rej_uniform_vartime_unchecked_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.generate44 witnesses rind.aarch64.MlDsaKeyPair.generate_44_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_44_returns using witness.dsa.generate44

#bv_axioms MlDsaKeyPair.generate_44_returns mldsa_caddq_generated mldsa_intt_generated
  mldsa_ntt_generated mldsa_rej_uniform_eta2_vartime_generated
  mldsa_rej_uniform_eta4_vartime_generated mldsa_rej_uniform_vartime_unchecked_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.generate65 witnesses rind.aarch64.MlDsaKeyPair.generate_65_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_65_returns using witness.dsa.generate65

#bv_axioms MlDsaKeyPair.generate_65_returns mldsa_caddq_generated mldsa_intt_generated
  mldsa_ntt_generated mldsa_rej_uniform_eta2_vartime_generated
  mldsa_rej_uniform_eta4_vartime_generated mldsa_rej_uniform_vartime_unchecked_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.generate87 witnesses rind.aarch64.MlDsaKeyPair.generate_87_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_87_returns using witness.dsa.generate87

#bv_axioms MlDsaKeyPair.generate_87_returns mldsa_caddq_generated mldsa_intt_generated
  mldsa_ntt_generated mldsa_rej_uniform_eta2_vartime_generated
  mldsa_rej_uniform_eta4_vartime_generated mldsa_rej_uniform_vartime_unchecked_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.loadSecret44 witnesses rind.aarch64.MlDsaLoad.from_secret_key_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_44 using witness.dsa.loadSecret44

#bv_axioms MlDsaLoad.from_secret_key_44 ct_compare_bytes_spec_generated mldsa_caddq_generated
  mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_rej_uniform_vartime_unchecked_generated sha3_keccak2_f1600_spec_generated
  sha3_keccak4_f1600_alt_spec_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_alt_spec_generated sha3_keccak_f1600_spec_generated aapcs64_call.compare
  aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.loadSecret65 witnesses rind.aarch64.MlDsaLoad.from_secret_key_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_65 using witness.dsa.loadSecret65

#bv_axioms MlDsaLoad.from_secret_key_65 ct_compare_bytes_spec_generated mldsa_caddq_generated
  mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_rej_uniform_vartime_unchecked_generated sha3_keccak2_f1600_spec_generated
  sha3_keccak4_f1600_alt_spec_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_alt_spec_generated sha3_keccak_f1600_spec_generated aapcs64_call.compare
  aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.loadSecret87 witnesses rind.aarch64.MlDsaLoad.from_secret_key_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_87 using witness.dsa.loadSecret87

#bv_axioms MlDsaLoad.from_secret_key_87 ct_compare_bytes_spec_generated mldsa_caddq_generated
  mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_rej_uniform_vartime_unchecked_generated sha3_keccak2_f1600_spec_generated
  sha3_keccak4_f1600_alt_spec_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_alt_spec_generated sha3_keccak_f1600_spec_generated aapcs64_call.compare
  aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.fromSecret44 witnesses rind.aarch64.MlDsaLoad.from_secret_key_44_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_44_returns using witness.dsa.fromSecret44

#bv_axioms MlDsaLoad.from_secret_key_44_returns ct_compare_bytes_spec_generated
  mldsa_caddq_generated mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_rej_uniform_vartime_unchecked_generated sha3_keccak2_f1600_spec_generated
  sha3_keccak4_f1600_alt_spec_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_alt_spec_generated sha3_keccak_f1600_spec_generated aapcs64_call.compare
  aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.fromSecret65 witnesses rind.aarch64.MlDsaLoad.from_secret_key_65_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_65_returns using witness.dsa.fromSecret65

#bv_axioms MlDsaLoad.from_secret_key_65_returns ct_compare_bytes_spec_generated
  mldsa_caddq_generated mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_rej_uniform_vartime_unchecked_generated sha3_keccak2_f1600_spec_generated
  sha3_keccak4_f1600_alt_spec_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_alt_spec_generated sha3_keccak_f1600_spec_generated aapcs64_call.compare
  aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.fromSecret87 witnesses rind.aarch64.MlDsaLoad.from_secret_key_87_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_87_returns using witness.dsa.fromSecret87

#bv_axioms MlDsaLoad.from_secret_key_87_returns ct_compare_bytes_spec_generated
  mldsa_caddq_generated mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_rej_uniform_vartime_unchecked_generated sha3_keccak2_f1600_spec_generated
  sha3_keccak4_f1600_alt_spec_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_alt_spec_generated sha3_keccak_f1600_spec_generated aapcs64_call.compare
  aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.loadsKey witnesses rind.aarch64.MlDsaLoad.keyGen_loads; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaLoad.keyGen_loads using witness.dsa.loadsKey

/-- info: 'rind.aarch64.MlDsaLoad.keyGen_loads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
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

/-- info: rind.aarch64.witness.dsa.wrongLength witnesses rind.aarch64.MlDsaStream.wrong_length; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlDsaStream.wrong_length using witness.dsa.wrongLength

/-- info: 'rind.aarch64.MlDsaStream.wrong_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaStream.wrong_length

/-- info: rind.aarch64.witness.dsa.streamSign witnesses rind.aarch64.MlDsaStream.sign_mu; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaStream.sign_mu using witness.dsa.streamSign

/-- info: 'rind.aarch64.MlDsaStream.sign_mu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaStream.sign_mu

/-- info: rind.aarch64.witness.dsa.streamVerify witnesses rind.aarch64.MlDsaStream.verify_mu; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaStream.verify_mu using witness.dsa.streamVerify

/-- info: 'rind.aarch64.MlDsaStream.verify_mu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaStream.verify_mu

/-- info: rind.aarch64.witness.dsa.streamSignEq witnesses rind.aarch64.MlDsaStream.sign_eq; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaStream.sign_eq using witness.dsa.streamSignEq

/-- info: 'rind.aarch64.MlDsaStream.sign_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaStream.sign_eq

/-- info: rind.aarch64.witness.dsa.streamEq witnesses rind.aarch64.MlDsaStream.verify_eq; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaStream.verify_eq using witness.dsa.streamEq

/-- info: 'rind.aarch64.MlDsaStream.verify_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaStream.verify_eq

/-- info: rind.aarch64.witness.dsa.pkcs44 witnesses rind.aarch64.MlDsaPkcs8.from_pkcs8_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaPkcs8.from_pkcs8_44 using witness.dsa.pkcs44

#bv_axioms MlDsaPkcs8.from_pkcs8_44 ct_compare_bytes_spec_generated mldsa_caddq_generated
  mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_rej_uniform_eta2_vartime_generated mldsa_rej_uniform_eta4_vartime_generated
  mldsa_rej_uniform_vartime_unchecked_generated sha3_keccak2_f1600_spec_generated
  sha3_keccak4_f1600_alt_spec_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_alt_spec_generated sha3_keccak_f1600_spec_generated aapcs64_call.compare
  aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.pkcs65 witnesses rind.aarch64.MlDsaPkcs8.from_pkcs8_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaPkcs8.from_pkcs8_65 using witness.dsa.pkcs65

#bv_axioms MlDsaPkcs8.from_pkcs8_65 ct_compare_bytes_spec_generated mldsa_caddq_generated
  mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_rej_uniform_eta2_vartime_generated mldsa_rej_uniform_eta4_vartime_generated
  mldsa_rej_uniform_vartime_unchecked_generated sha3_keccak2_f1600_spec_generated
  sha3_keccak4_f1600_alt_spec_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_alt_spec_generated sha3_keccak_f1600_spec_generated aapcs64_call.compare
  aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.pkcs87 witnesses rind.aarch64.MlDsaPkcs8.from_pkcs8_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaPkcs8.from_pkcs8_87 using witness.dsa.pkcs87

#bv_axioms MlDsaPkcs8.from_pkcs8_87 ct_compare_bytes_spec_generated mldsa_caddq_generated
  mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_rej_uniform_eta2_vartime_generated mldsa_rej_uniform_eta4_vartime_generated
  mldsa_rej_uniform_vartime_unchecked_generated sha3_keccak2_f1600_spec_generated
  sha3_keccak4_f1600_alt_spec_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_alt_spec_generated sha3_keccak_f1600_spec_generated aapcs64_call.compare
  aapcs64_call.mldsa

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

/-- info: rind.aarch64.witness.dsa.spki44 witnesses rind.aarch64.MlDsaSpki.from_spki_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaSpki.from_spki_44 using witness.dsa.spki44

/-- info: 'rind.aarch64.MlDsaSpki.from_spki_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSpki.from_spki_44

/-- info: rind.aarch64.witness.dsa.spki65 witnesses rind.aarch64.MlDsaSpki.from_spki_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaSpki.from_spki_65 using witness.dsa.spki65

/-- info: 'rind.aarch64.MlDsaSpki.from_spki_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSpki.from_spki_65

/-- info: rind.aarch64.witness.dsa.spki87 witnesses rind.aarch64.MlDsaSpki.from_spki_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaSpki.from_spki_87 using witness.dsa.spki87

/-- info: 'rind.aarch64.MlDsaSpki.from_spki_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSpki.from_spki_87

/-- info: rind.aarch64.witness.dsa.loadsDer witnesses rind.aarch64.MlDsaSpki.loads_der; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaSpki.loads_der using witness.dsa.loadsDer

/-- info: 'rind.aarch64.MlDsaSpki.loads_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaSpki.loads_der

/-- info: rind.aarch64.witness.dsa.holdsVerifies witnesses rind.aarch64.MlDsaSpki.holds_verifies; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaSpki.holds_verifies using witness.dsa.holdsVerifies

/-- info: 'rind.aarch64.MlDsaSpki.holds_verifies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaSpki.holds_verifies

/-- info: rind.aarch64.witness.dsa.signMuExact44 witnesses rind.aarch64.MlDsaSignFips.sign_mu_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_44 using witness.dsa.signMuExact44

#bv_axioms MlDsaSignFips.sign_mu_44 mldsa_caddq_generated mldsa_chknorm_generated
  mldsa_decompose_32_generated mldsa_decompose_88_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_pointwise_generated mldsa_polyz_unpack_17_generated mldsa_polyz_unpack_19_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.signMuExact65 witnesses rind.aarch64.MlDsaSignFips.sign_mu_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_65 using witness.dsa.signMuExact65

#bv_axioms MlDsaSignFips.sign_mu_65 mldsa_caddq_generated mldsa_chknorm_generated
  mldsa_decompose_32_generated mldsa_decompose_88_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_pointwise_generated mldsa_polyz_unpack_17_generated mldsa_polyz_unpack_19_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.signMuExact87 witnesses rind.aarch64.MlDsaSignFips.sign_mu_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_87 using witness.dsa.signMuExact87

#bv_axioms MlDsaSignFips.sign_mu_87 mldsa_caddq_generated mldsa_chknorm_generated
  mldsa_decompose_32_generated mldsa_decompose_88_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_pointwise_generated mldsa_polyz_unpack_17_generated mldsa_polyz_unpack_19_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.signMuReturns44 witnesses rind.aarch64.MlDsaSignFips.sign_mu_44_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_44_returns using witness.dsa.signMuReturns44

#bv_axioms MlDsaSignFips.sign_mu_44_returns mldsa_caddq_generated mldsa_chknorm_generated
  mldsa_decompose_32_generated mldsa_decompose_88_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_pointwise_generated mldsa_polyz_unpack_17_generated mldsa_polyz_unpack_19_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.signMuReturns65 witnesses rind.aarch64.MlDsaSignFips.sign_mu_65_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_65_returns using witness.dsa.signMuReturns65

#bv_axioms MlDsaSignFips.sign_mu_65_returns mldsa_caddq_generated mldsa_chknorm_generated
  mldsa_decompose_32_generated mldsa_decompose_88_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_pointwise_generated mldsa_polyz_unpack_17_generated mldsa_polyz_unpack_19_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.signMuReturns87 witnesses rind.aarch64.MlDsaSignFips.sign_mu_87_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_87_returns using witness.dsa.signMuReturns87

#bv_axioms MlDsaSignFips.sign_mu_87_returns mldsa_caddq_generated mldsa_chknorm_generated
  mldsa_decompose_32_generated mldsa_decompose_88_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_pointwise_generated mldsa_polyz_unpack_17_generated mldsa_polyz_unpack_19_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.signContext44 witnesses rind.aarch64.MlDsaSignApi.sign_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_44 using witness.dsa.signContext44

#bv_axioms MlDsaSignApi.sign_44 mldsa_caddq_generated mldsa_chknorm_generated
  mldsa_decompose_32_generated mldsa_decompose_88_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_pointwise_generated mldsa_polyz_unpack_17_generated mldsa_polyz_unpack_19_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.signContext65 witnesses rind.aarch64.MlDsaSignApi.sign_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_65 using witness.dsa.signContext65

#bv_axioms MlDsaSignApi.sign_65 mldsa_caddq_generated mldsa_chknorm_generated
  mldsa_decompose_32_generated mldsa_decompose_88_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_pointwise_generated mldsa_polyz_unpack_17_generated mldsa_polyz_unpack_19_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.signContext87 witnesses rind.aarch64.MlDsaSignApi.sign_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_87 using witness.dsa.signContext87

#bv_axioms MlDsaSignApi.sign_87 mldsa_caddq_generated mldsa_chknorm_generated
  mldsa_decompose_32_generated mldsa_decompose_88_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_pointwise_generated mldsa_polyz_unpack_17_generated mldsa_polyz_unpack_19_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.signReturns44 witnesses rind.aarch64.MlDsaSignApi.sign_44_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_44_returns using witness.dsa.signReturns44

#bv_axioms MlDsaSignApi.sign_44_returns mldsa_caddq_generated mldsa_chknorm_generated
  mldsa_decompose_32_generated mldsa_decompose_88_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_pointwise_generated mldsa_polyz_unpack_17_generated mldsa_polyz_unpack_19_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.signReturns65 witnesses rind.aarch64.MlDsaSignApi.sign_65_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_65_returns using witness.dsa.signReturns65

#bv_axioms MlDsaSignApi.sign_65_returns mldsa_caddq_generated mldsa_chknorm_generated
  mldsa_decompose_32_generated mldsa_decompose_88_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_pointwise_generated mldsa_polyz_unpack_17_generated mldsa_polyz_unpack_19_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.signReturns87 witnesses rind.aarch64.MlDsaSignApi.sign_87_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_87_returns using witness.dsa.signReturns87

#bv_axioms MlDsaSignApi.sign_87_returns mldsa_caddq_generated mldsa_chknorm_generated
  mldsa_decompose_32_generated mldsa_decompose_88_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_pointwise_generated mldsa_polyz_unpack_17_generated mldsa_polyz_unpack_19_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.verifyMu44 witnesses rind.aarch64.MlDsaVerifyFips.verify_mu_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_mu_44 using witness.dsa.verifyMu44

#bv_axioms MlDsaVerifyFips.verify_mu_44 ct_compare_bytes_spec_generated mldsa_caddq_generated
  mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated mldsa_pointwise_generated
  mldsa_poly_use_hint_32_generated mldsa_poly_use_hint_88_generated mldsa_polyz_unpack_17_generated
  mldsa_polyz_unpack_19_generated mldsa_rej_uniform_vartime_unchecked_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.compare aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.verifyMu65 witnesses rind.aarch64.MlDsaVerifyFips.verify_mu_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_mu_65 using witness.dsa.verifyMu65

#bv_axioms MlDsaVerifyFips.verify_mu_65 ct_compare_bytes_spec_generated mldsa_caddq_generated
  mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated mldsa_pointwise_generated
  mldsa_poly_use_hint_32_generated mldsa_poly_use_hint_88_generated mldsa_polyz_unpack_17_generated
  mldsa_polyz_unpack_19_generated mldsa_rej_uniform_vartime_unchecked_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.compare aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.verifyMu87 witnesses rind.aarch64.MlDsaVerifyFips.verify_mu_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_mu_87 using witness.dsa.verifyMu87

#bv_axioms MlDsaVerifyFips.verify_mu_87 ct_compare_bytes_spec_generated mldsa_caddq_generated
  mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated mldsa_pointwise_generated
  mldsa_poly_use_hint_32_generated mldsa_poly_use_hint_88_generated mldsa_polyz_unpack_17_generated
  mldsa_polyz_unpack_19_generated mldsa_rej_uniform_vartime_unchecked_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.compare aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.internal44 witnesses rind.aarch64.MlDsaVerifyFips.verify_internal_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_44 using witness.dsa.internal44

#bv_axioms MlDsaVerifyFips.verify_internal_44 ct_compare_bytes_spec_generated mldsa_caddq_generated
  mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated mldsa_pointwise_generated
  mldsa_poly_use_hint_32_generated mldsa_poly_use_hint_88_generated mldsa_polyz_unpack_17_generated
  mldsa_polyz_unpack_19_generated mldsa_rej_uniform_vartime_unchecked_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.compare aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.internalReturns44 witnesses rind.aarch64.MlDsaVerifyFips.verify_internal_44_returns; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_44_returns using witness.dsa.internalReturns44

#bv_axioms MlDsaVerifyFips.verify_internal_44_returns ct_compare_bytes_spec_generated
  mldsa_caddq_generated mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_pointwise_generated mldsa_poly_use_hint_32_generated mldsa_poly_use_hint_88_generated
  mldsa_polyz_unpack_17_generated mldsa_polyz_unpack_19_generated
  mldsa_rej_uniform_vartime_unchecked_generated sha3_keccak2_f1600_spec_generated
  sha3_keccak4_f1600_alt_spec_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_alt_spec_generated sha3_keccak_f1600_spec_generated aapcs64_call.compare
  aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.internal65 witnesses rind.aarch64.MlDsaVerifyFips.verify_internal_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_65 using witness.dsa.internal65

#bv_axioms MlDsaVerifyFips.verify_internal_65 ct_compare_bytes_spec_generated mldsa_caddq_generated
  mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated mldsa_pointwise_generated
  mldsa_poly_use_hint_32_generated mldsa_poly_use_hint_88_generated mldsa_polyz_unpack_17_generated
  mldsa_polyz_unpack_19_generated mldsa_rej_uniform_vartime_unchecked_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.compare aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.internalReturns65 witnesses rind.aarch64.MlDsaVerifyFips.verify_internal_65_returns; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_65_returns using witness.dsa.internalReturns65

#bv_axioms MlDsaVerifyFips.verify_internal_65_returns ct_compare_bytes_spec_generated
  mldsa_caddq_generated mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_pointwise_generated mldsa_poly_use_hint_32_generated mldsa_poly_use_hint_88_generated
  mldsa_polyz_unpack_17_generated mldsa_polyz_unpack_19_generated
  mldsa_rej_uniform_vartime_unchecked_generated sha3_keccak2_f1600_spec_generated
  sha3_keccak4_f1600_alt_spec_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_alt_spec_generated sha3_keccak_f1600_spec_generated aapcs64_call.compare
  aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.internal87 witnesses rind.aarch64.MlDsaVerifyFips.verify_internal_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_87 using witness.dsa.internal87

#bv_axioms MlDsaVerifyFips.verify_internal_87 ct_compare_bytes_spec_generated mldsa_caddq_generated
  mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated mldsa_pointwise_generated
  mldsa_poly_use_hint_32_generated mldsa_poly_use_hint_88_generated mldsa_polyz_unpack_17_generated
  mldsa_polyz_unpack_19_generated mldsa_rej_uniform_vartime_unchecked_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.compare aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.internalReturns87 witnesses rind.aarch64.MlDsaVerifyFips.verify_internal_87_returns; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_87_returns using witness.dsa.internalReturns87

#bv_axioms MlDsaVerifyFips.verify_internal_87_returns ct_compare_bytes_spec_generated
  mldsa_caddq_generated mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_pointwise_generated mldsa_poly_use_hint_32_generated mldsa_poly_use_hint_88_generated
  mldsa_polyz_unpack_17_generated mldsa_polyz_unpack_19_generated
  mldsa_rej_uniform_vartime_unchecked_generated sha3_keccak2_f1600_spec_generated
  sha3_keccak4_f1600_alt_spec_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_alt_spec_generated sha3_keccak_f1600_spec_generated aapcs64_call.compare
  aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.verify44 witnesses rind.aarch64.MlDsaApi.verify_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_44 using witness.dsa.verify44

#bv_axioms MlDsaApi.verify_44 ct_compare_bytes_spec_generated mldsa_caddq_generated
  mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated mldsa_pointwise_generated
  mldsa_poly_use_hint_32_generated mldsa_poly_use_hint_88_generated mldsa_polyz_unpack_17_generated
  mldsa_polyz_unpack_19_generated mldsa_rej_uniform_vartime_unchecked_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.compare aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.verifyReturns44 witnesses rind.aarch64.MlDsaApi.verify_44_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_44_returns using witness.dsa.verifyReturns44

#bv_axioms MlDsaApi.verify_44_returns ct_compare_bytes_spec_generated mldsa_caddq_generated
  mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated mldsa_pointwise_generated
  mldsa_poly_use_hint_32_generated mldsa_poly_use_hint_88_generated mldsa_polyz_unpack_17_generated
  mldsa_polyz_unpack_19_generated mldsa_rej_uniform_vartime_unchecked_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.compare aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.verify65 witnesses rind.aarch64.MlDsaApi.verify_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_65 using witness.dsa.verify65

#bv_axioms MlDsaApi.verify_65 ct_compare_bytes_spec_generated mldsa_caddq_generated
  mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated mldsa_pointwise_generated
  mldsa_poly_use_hint_32_generated mldsa_poly_use_hint_88_generated mldsa_polyz_unpack_17_generated
  mldsa_polyz_unpack_19_generated mldsa_rej_uniform_vartime_unchecked_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.compare aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.verifyReturns65 witnesses rind.aarch64.MlDsaApi.verify_65_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_65_returns using witness.dsa.verifyReturns65

#bv_axioms MlDsaApi.verify_65_returns ct_compare_bytes_spec_generated mldsa_caddq_generated
  mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated mldsa_pointwise_generated
  mldsa_poly_use_hint_32_generated mldsa_poly_use_hint_88_generated mldsa_polyz_unpack_17_generated
  mldsa_polyz_unpack_19_generated mldsa_rej_uniform_vartime_unchecked_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.compare aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.verify87 witnesses rind.aarch64.MlDsaApi.verify_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_87 using witness.dsa.verify87

#bv_axioms MlDsaApi.verify_87 ct_compare_bytes_spec_generated mldsa_caddq_generated
  mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated mldsa_pointwise_generated
  mldsa_poly_use_hint_32_generated mldsa_poly_use_hint_88_generated mldsa_polyz_unpack_17_generated
  mldsa_polyz_unpack_19_generated mldsa_rej_uniform_vartime_unchecked_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.compare aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.verifyReturns87 witnesses rind.aarch64.MlDsaApi.verify_87_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_87_returns using witness.dsa.verifyReturns87

#bv_axioms MlDsaApi.verify_87_returns ct_compare_bytes_spec_generated mldsa_caddq_generated
  mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated mldsa_pointwise_generated
  mldsa_poly_use_hint_32_generated mldsa_poly_use_hint_88_generated mldsa_polyz_unpack_17_generated
  mldsa_polyz_unpack_19_generated mldsa_rej_uniform_vartime_unchecked_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.compare aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.newKey witnesses rind.aarch64.MlDsaApi.new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.new_spec using witness.dsa.newKey

/-- info: 'rind.aarch64.MlDsaApi.new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaApi.new_spec

/-- info: rind.aarch64.witness.xwingCombiner witnesses rind.aarch64.XWing.combiner_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness XWing.combiner_spec using witness.xwingCombiner

/-- info: 'rind.aarch64.XWing.combiner_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms XWing.combiner_spec

/-- info: rind.aarch64.witness.xwingExpand witnesses rind.aarch64.XWing.expand_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness XWing.expand_spec using witness.xwingExpand

/-- info: 'rind.aarch64.XWing.expand_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms XWing.expand_spec

/-- info: rind.aarch64.witness.xwingGenerate witnesses rind.aarch64.XWing.xwing_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ o, low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok o,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness XWing.xwing_generate using witness.xwingGenerate

/-- info: 'rind.aarch64.XWing.xwing_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms XWing.xwing_generate

/-- info: rind.aarch64.witness.xwingFromSeed witnesses rind.aarch64.XWing.xwing_from_seed; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ o, low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness XWing.xwing_from_seed using witness.xwingFromSeed

/-- info: 'rind.aarch64.XWing.xwing_from_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms XWing.xwing_from_seed

/-- info: rind.aarch64.witness.xwingPublicKey witnesses rind.aarch64.XWing.xwing_public_key; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness XWing.xwing_public_key using witness.xwingPublicKey

/-- info: 'rind.aarch64.XWing.xwing_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XWing.xwing_public_key

/-- info: rind.aarch64.witness.xwingKeyBytes witnesses rind.aarch64.XWing.xwing_encapsulation_key_bytes; outside facts: [] -/
#guard_msgs in
#check_witness XWing.xwing_encapsulation_key_bytes using witness.xwingKeyBytes

/-- info: 'rind.aarch64.XWing.xwing_encapsulation_key_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XWing.xwing_encapsulation_key_bytes

/-- info: rind.aarch64.witness.xwingParseKey witnesses rind.aarch64.XWing.xwing_parse_encapsulation_key; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness XWing.xwing_parse_encapsulation_key using witness.xwingParseKey

/-- info: 'rind.aarch64.XWing.xwing_parse_encapsulation_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XWing.xwing_parse_encapsulation_key

theorem rind.aarch64.witness.xwingEncapsulate (h : Runs) (h3 : RunsSha3)
    (hc : NoCurveIfma) (hf : getrandom.Returns 64#usize) : hypotheses_of% XWing.xwing_encapsulate :=
  xwingEncapsulateOf (o := none) h h3 hc hc hf

/-- info: rind.aarch64.witness.xwingEncapsulate witnesses rind.aarch64.XWing.xwing_encapsulate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 64#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness XWing.xwing_encapsulate using witness.xwingEncapsulate

/-- info: 'rind.aarch64.XWing.xwing_encapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519_spec_generated,
 curve25519_x25519base_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms XWing.xwing_encapsulate

/-- info: rind.aarch64.witness.chachaKey witnesses rind.aarch64.XWing.xwing_parse_ciphertext; outside facts: [] -/
#guard_msgs in
#check_witness XWing.xwing_parse_ciphertext using witness.chachaKey

/-- info: 'rind.aarch64.XWing.xwing_parse_ciphertext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XWing.xwing_parse_ciphertext

/-- info: rind.aarch64.witness.xwingDecapsulate witnesses rind.aarch64.XWing.xwing_decapsulate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness XWing.xwing_decapsulate using witness.xwingDecapsulate

/-- info: 'rind.aarch64.XWing.xwing_decapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms XWing.xwing_decapsulate

-- No higher-level pin reaches the modular subtraction wrapper's HOL Light contract.
/-- info: rind.aarch64.witness.modSub witnesses rind.aarch64.bignum_modsub_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_modsub_spec using witness.modSub

/-- info: 'rind.aarch64.bignum_modsub_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_modsub_unchecked_spec_generated] -/
#guard_msgs in
#print axioms bignum_modsub_spec

/-- info: rind.aarch64.witness.montMul witnesses rind.aarch64.mont_mul_spec; outside facts: [] -/
#guard_msgs in
#check_witness mont_mul_spec using witness.montMul

#bv_axioms mont_mul_spec aapcs64_call.rsamont

/-- info: rind.aarch64.witness.montSqr witnesses rind.aarch64.mont_sqr_spec; outside facts: [] -/
#guard_msgs in
#check_witness mont_sqr_spec using witness.montSqr

#bv_axioms mont_sqr_spec aapcs64_call.rsamont

/-- info: rind.aarch64.witness.montProducts witnesses rind.aarch64.mont_products; outside facts: [] -/
#guard_msgs in
#check_witness mont_products using witness.montProducts

#bv_axioms mont_products aapcs64_call.rsamont

/-- info: rind.aarch64.witness.negModInv witnesses rind.aarch64.bignum_negmodinv_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_negmodinv_spec using witness.negModInv

/-- info: 'rind.aarch64.bignum_negmodinv_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated] -/
#guard_msgs in
#print axioms bignum_negmodinv_spec

/-- info: rind.aarch64.witness.rsaVerify witnesses rind.aarch64.pkcs1_sha256_verify; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness pkcs1_sha256_verify using witness.rsaVerify

#bv_axioms pkcs1_sha256_verify bignum_cmp_lt_spec_generated
  bignum_negmodinv_unchecked_spec_generated sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.rsamont

/-- info: rind.aarch64.witness.rsaPss witnesses rind.aarch64.pss_sha256_verify; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness pss_sha256_verify using witness.rsaPss

#bv_axioms pss_sha256_verify bignum_cmp_lt_spec_generated bignum_negmodinv_unchecked_spec_generated
  ct_compare_bytes_spec_generated sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.compare aapcs64_call.rsamont

/-- info: rind.aarch64.witness.pssEncode witnesses rind.aarch64.encode_pss_sig_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.aarch64.sha256_block_data_order_hw_spec_generated,
 rind.aarch64.sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#check_witness encode_pss_sig_spec using witness.pssEncode with [
  sha256_block_data_order_hw_spec_generated, sha256_block_data_order_nohw_spec_generated]

/-- info: 'rind.aarch64.encode_pss_sig_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms encode_pss_sig_spec

/-- info: rind.aarch64.witness.oaepEncode witnesses rind.aarch64.encode_oaep_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.aarch64.sha256_block_data_order_hw_spec_generated,
 rind.aarch64.sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#check_witness encode_oaep_spec using witness.oaepEncode with [
  sha256_block_data_order_hw_spec_generated, sha256_block_data_order_nohw_spec_generated]

/-- info: 'rind.aarch64.encode_oaep_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms encode_oaep_spec

/-- info: rind.aarch64.witness.oaepDecode witnesses rind.aarch64.decode_oaep_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t,
       low.aarch64.cpu.HaveCryptoExt.check =
         Aeneas.Std.Result.ok
           t]; additional axioms: [rind.aarch64.sha256_block_data_order_hw_spec_generated,
 rind.aarch64.sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#check_witness decode_oaep_spec using witness.oaepDecode with [
  sha256_block_data_order_hw_spec_generated, sha256_block_data_order_nohw_spec_generated]

#bv_axioms decode_oaep_spec ct_compare_bytes_spec_generated aapcs64_call.compare

/-- info: rind.aarch64.witness.oaepEncrypt witnesses rind.aarch64.rsa_oaep_encrypt_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.aarch64.sha256_block_data_order_hw_spec_generated,
 rind.aarch64.sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#check_witness rsa_oaep_encrypt_spec using witness.oaepEncrypt with [
  sha256_block_data_order_hw_spec_generated, sha256_block_data_order_nohw_spec_generated]

#bv_axioms rsa_oaep_encrypt_spec bignum_cmp_lt_spec_generated
  bignum_negmodinv_unchecked_spec_generated aapcs64_call.rsamont

/-- info: rind.aarch64.witness.oaepEncrypt witnesses rind.aarch64.rsa_oaep_encrypt_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.aarch64.sha256_block_data_order_hw_spec_generated,
 rind.aarch64.sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#check_witness rsa_oaep_encrypt_panic_free using witness.oaepEncrypt with [
  sha256_block_data_order_hw_spec_generated, sha256_block_data_order_nohw_spec_generated]

#bv_axioms rsa_oaep_encrypt_panic_free bignum_cmp_lt_spec_generated
  bignum_negmodinv_unchecked_spec_generated aapcs64_call.rsamont

/-- info: rind.aarch64.witness.oaepDecrypt witnesses rind.aarch64.rsa_oaep_decrypt_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t,
       low.aarch64.cpu.HaveCryptoExt.check =
         Aeneas.Std.Result.ok
           t]; additional axioms: [rind.aarch64.sha256_block_data_order_hw_spec_generated,
 rind.aarch64.sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#check_witness rsa_oaep_decrypt_spec using witness.oaepDecrypt with [
  sha256_block_data_order_hw_spec_generated, sha256_block_data_order_nohw_spec_generated]

#bv_axioms rsa_oaep_decrypt_spec bignum_add_spec_generated bignum_cmp_lt_spec_generated
  bignum_copy_row_from_table_16_unchecked_spec_generated
  bignum_copy_row_from_table_32_unchecked_spec_generated
  bignum_copy_row_from_table_8n_unchecked_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_unchecked_spec_generated
  bignum_digitsize_spec_generated bignum_eq_spec_generated bignum_modsub_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated ct_compare_bytes_spec_generated aapcs64_call.compare
  aapcs64_call.rsamont

/-- info: rind.aarch64.witness.oaepDecryptValid witnesses rind.aarch64.rsa_oaep_decrypt_valid_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t,
       low.aarch64.cpu.HaveCryptoExt.check =
         Aeneas.Std.Result.ok
           t]; additional axioms: [rind.aarch64.sha256_block_data_order_hw_spec_generated,
 rind.aarch64.sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#check_witness rsa_oaep_decrypt_valid_spec using witness.oaepDecryptValid with [
  sha256_block_data_order_hw_spec_generated, sha256_block_data_order_nohw_spec_generated]

#bv_axioms rsa_oaep_decrypt_valid_spec bignum_add_spec_generated bignum_cmp_lt_spec_generated
  bignum_copy_row_from_table_16_unchecked_spec_generated
  bignum_copy_row_from_table_32_unchecked_spec_generated
  bignum_copy_row_from_table_8n_unchecked_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_unchecked_spec_generated
  bignum_digitsize_spec_generated bignum_eq_spec_generated bignum_modsub_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated ct_compare_bytes_spec_generated aapcs64_call.compare
  aapcs64_call.rsamont

/-- info: rind.aarch64.witness.oaepDecrypt witnesses rind.aarch64.rsa_oaep_decrypt_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t,
       low.aarch64.cpu.HaveCryptoExt.check =
         Aeneas.Std.Result.ok
           t]; additional axioms: [rind.aarch64.sha256_block_data_order_hw_spec_generated,
 rind.aarch64.sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#check_witness rsa_oaep_decrypt_panic_free using witness.oaepDecrypt with [
  sha256_block_data_order_hw_spec_generated, sha256_block_data_order_nohw_spec_generated]

#bv_axioms rsa_oaep_decrypt_panic_free bignum_add_spec_generated bignum_cmp_lt_spec_generated
  bignum_copy_row_from_table_16_unchecked_spec_generated
  bignum_copy_row_from_table_32_unchecked_spec_generated
  bignum_copy_row_from_table_8n_unchecked_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_unchecked_spec_generated
  bignum_digitsize_spec_generated bignum_eq_spec_generated bignum_modsub_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated ct_compare_bytes_spec_generated aapcs64_call.compare
  aapcs64_call.rsamont

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_oaepLoadPublic witnesses rind.aarch64.rsa_oaep_encrypting_from_pkcs1_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()]; additional axioms: [] and bv_decide's -/
#guard_msgs in
#bv_witness rsa_oaep_encrypting_from_pkcs1_spec using discharge_oaepLoadPublic

/-- info: 'rind.aarch64.rsa_oaep_encrypting_from_pkcs1_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 aapcs64_call.vgrsa] -/
#guard_msgs in
#print axioms rsa_oaep_encrypting_from_pkcs1_spec

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_oaepLoadPublic witnesses rind.aarch64.rsa_oaep_encrypting_from_pkcs1_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()]; additional axioms: [] and bv_decide's -/
#guard_msgs in
#bv_witness rsa_oaep_encrypting_from_pkcs1_panic_free using discharge_oaepLoadPublic

/-- info: 'rind.aarch64.rsa_oaep_encrypting_from_pkcs1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 aapcs64_call.vgrsa] -/
#guard_msgs in
#print axioms rsa_oaep_encrypting_from_pkcs1_panic_free

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_oaepLoadPublic witnesses rind.aarch64.rsa_oaep_encrypting_from_spki_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()]; additional axioms: [] and bv_decide's -/
#guard_msgs in
#bv_witness rsa_oaep_encrypting_from_spki_spec using discharge_oaepLoadPublic

/-- info: 'rind.aarch64.rsa_oaep_encrypting_from_spki_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 aapcs64_call.vgrsa] -/
#guard_msgs in
#print axioms rsa_oaep_encrypting_from_spki_spec

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_oaepLoadPublic witnesses rind.aarch64.rsa_oaep_encrypting_from_spki_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()]; additional axioms: [] and bv_decide's -/
#guard_msgs in
#bv_witness rsa_oaep_encrypting_from_spki_panic_free using discharge_oaepLoadPublic

/-- info: 'rind.aarch64.rsa_oaep_encrypting_from_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 aapcs64_call.vgrsa] -/
#guard_msgs in
#print axioms rsa_oaep_encrypting_from_spki_panic_free

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_oaepLoadComponents witnesses rind.aarch64.rsa_oaep_encrypting_from_components_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()]; additional axioms: [] and bv_decide's -/
#guard_msgs in
#bv_witness rsa_oaep_encrypting_from_components_spec using discharge_oaepLoadComponents

/-- info: 'rind.aarch64.rsa_oaep_encrypting_from_components_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 aapcs64_call.vgrsa] -/
#guard_msgs in
#print axioms rsa_oaep_encrypting_from_components_spec

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_oaepLoadComponents witnesses rind.aarch64.rsa_oaep_encrypting_from_components_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()]; additional axioms: [] and bv_decide's -/
#guard_msgs in
#bv_witness rsa_oaep_encrypting_from_components_panic_free using discharge_oaepLoadComponents

/-- info: 'rind.aarch64.rsa_oaep_encrypting_from_components_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 aapcs64_call.vgrsa] -/
#guard_msgs in
#print axioms rsa_oaep_encrypting_from_components_panic_free

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_oaepLoadPrivate witnesses rind.aarch64.rsa_oaep_decrypting_from_pkcs1_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()]; additional axioms: [] and bv_decide's -/
#guard_msgs in
#bv_witness rsa_oaep_decrypting_from_pkcs1_spec using discharge_oaepLoadPrivate

#bv_axioms rsa_oaep_decrypting_from_pkcs1_spec bignum_bitsize_spec_generated
  bignum_cmp_lt_spec_generated bignum_eq_spec_generated bignum_montifier_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated bignum_optsub_unchecked_spec_generated
  word_recip_spec_generated aapcs64_call.rsamont aapcs64_call.vgrsa

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_oaepLoadPrivate witnesses rind.aarch64.rsa_oaep_decrypting_from_pkcs1_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()]; additional axioms: [] and bv_decide's -/
#guard_msgs in
#bv_witness rsa_oaep_decrypting_from_pkcs1_panic_free using discharge_oaepLoadPrivate

#bv_axioms rsa_oaep_decrypting_from_pkcs1_panic_free bignum_bitsize_spec_generated
  bignum_cmp_lt_spec_generated bignum_eq_spec_generated bignum_montifier_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated bignum_optsub_unchecked_spec_generated
  word_recip_spec_generated aapcs64_call.rsamont aapcs64_call.vgrsa

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_oaepLoadPrivate witnesses rind.aarch64.rsa_oaep_decrypting_from_pkcs8_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()]; additional axioms: [] and bv_decide's -/
#guard_msgs in
#bv_witness rsa_oaep_decrypting_from_pkcs8_spec using discharge_oaepLoadPrivate

#bv_axioms rsa_oaep_decrypting_from_pkcs8_spec bignum_bitsize_spec_generated
  bignum_cmp_lt_spec_generated bignum_eq_spec_generated bignum_montifier_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated bignum_optsub_unchecked_spec_generated
  word_recip_spec_generated aapcs64_call.rsamont aapcs64_call.vgrsa

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_oaepLoadPrivate witnesses rind.aarch64.rsa_oaep_decrypting_from_pkcs8_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()]; additional axioms: [] and bv_decide's -/
#guard_msgs in
#bv_witness rsa_oaep_decrypting_from_pkcs8_panic_free using discharge_oaepLoadPrivate

#bv_axioms rsa_oaep_decrypting_from_pkcs8_panic_free bignum_bitsize_spec_generated
  bignum_cmp_lt_spec_generated bignum_eq_spec_generated bignum_montifier_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated bignum_optsub_unchecked_spec_generated
  word_recip_spec_generated aapcs64_call.rsamont aapcs64_call.vgrsa

/-- info: rind.aarch64.witness.rsaVerifySafe witnesses rind.aarch64.rsa_sha256_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness rsa_sha256_verify_panic_free using witness.rsaVerifySafe

#bv_axioms rsa_sha256_verify_panic_free bignum_cmp_lt_spec_generated
  bignum_negmodinv_unchecked_spec_generated ct_compare_bytes_spec_generated
  sha256_block_data_order_hw_spec_generated sha256_block_data_order_nohw_spec_generated
  aapcs64_call.compare aapcs64_call.rsamont

/-- info: rind.aarch64.witness.rsaSha1VerifySafe witnesses rind.aarch64.rsa_sha1_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness rsa_sha1_verify_panic_free using witness.rsaSha1VerifySafe

#bv_axioms rsa_sha1_verify_panic_free bignum_cmp_lt_spec_generated
  bignum_negmodinv_unchecked_spec_generated aapcs64_call.rsamont aapcs64_call.sha1

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_rsaSha512VerifySafe witnesses rind.aarch64.rsa_sha512_verify_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness rsa_sha512_verify_panic_free using discharge_witness_rsaSha512VerifySafe with [aapcs64_call.vgsha512]

#bv_axioms rsa_sha512_verify_panic_free bignum_cmp_lt_spec_generated
  bignum_negmodinv_unchecked_spec_generated compress_aligned_spec ct_compare_bytes_spec_generated
  aapcs64_call.compare aapcs64_call.rsamont

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_rsaFromPkcs1 witnesses rind.aarch64.rsa_signature_from_pkcs1_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()]; additional axioms: [] and bv_decide's -/
#guard_msgs in
#bv_witness rsa_signature_from_pkcs1_spec using discharge_rsaFromPkcs1

/-- info: 'rind.aarch64.rsa_signature_from_pkcs1_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 aapcs64_call.vgrsa] -/
#guard_msgs in
#print axioms rsa_signature_from_pkcs1_spec

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_rsaSpki witnesses rind.aarch64.rsa_signature_from_spki_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()]; additional axioms: [] and bv_decide's -/
#guard_msgs in
#bv_witness rsa_signature_from_spki_spec using discharge_rsaSpki

/-- info: 'rind.aarch64.rsa_signature_from_spki_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 aapcs64_call.vgrsa] -/
#guard_msgs in
#print axioms rsa_signature_from_spki_spec

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_rsaPrivateNew witnesses rind.aarch64.rsa_private_key_new_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()]; additional axioms: [] and bv_decide's -/
#guard_msgs in
#bv_witness rsa_private_key_new_spec using discharge_rsaPrivateNew

#bv_axioms rsa_private_key_new_spec bignum_bitsize_spec_generated bignum_cmp_lt_spec_generated
  bignum_eq_spec_generated bignum_montifier_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated bignum_optsub_unchecked_spec_generated
  word_recip_spec_generated aapcs64_call.rsamont aapcs64_call.vgrsa

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_signingComponents witnesses rind.aarch64.signing_key_from_components_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()]; additional axioms: [] and bv_decide's -/
#guard_msgs in
#bv_witness signing_key_from_components_spec using discharge_signingComponents

#bv_axioms signing_key_from_components_spec bignum_bitsize_spec_generated
  bignum_cmp_lt_spec_generated bignum_eq_spec_generated bignum_montifier_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated bignum_optsub_unchecked_spec_generated
  word_recip_spec_generated aapcs64_call.rsamont aapcs64_call.vgrsa

/-- info: rind.aarch64.witness.rsaPrivate witnesses rind.aarch64.private_op_spec; outside facts: [] -/
#guard_msgs in
#check_witness private_op_spec using witness.rsaPrivate

#bv_axioms private_op_spec bignum_add_spec_generated bignum_cmp_lt_spec_generated
  bignum_copy_row_from_table_16_unchecked_spec_generated
  bignum_copy_row_from_table_32_unchecked_spec_generated
  bignum_copy_row_from_table_8n_unchecked_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_unchecked_spec_generated
  bignum_digitsize_spec_generated bignum_eq_spec_generated bignum_modsub_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated aapcs64_call.rsamont

/-- info: rind.aarch64.witness.rsaSign witnesses rind.aarch64.sign_pkcs1_sha2_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t,
       low.aarch64.cpu.HaveCryptoExt.check =
         Aeneas.Std.Result.ok
           t]; additional axioms: [rind.aarch64.sha256_block_data_order_hw_spec_generated,
 rind.aarch64.sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#check_witness sign_pkcs1_sha2_spec using witness.rsaSign with [
  sha256_block_data_order_hw_spec_generated, sha256_block_data_order_nohw_spec_generated]

#bv_axioms sign_pkcs1_sha2_spec bignum_add_spec_generated bignum_cmp_lt_spec_generated
  bignum_copy_row_from_table_16_unchecked_spec_generated
  bignum_copy_row_from_table_32_unchecked_spec_generated
  bignum_copy_row_from_table_8n_unchecked_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_unchecked_spec_generated
  bignum_digitsize_spec_generated bignum_eq_spec_generated bignum_modsub_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated aapcs64_call.rsamont

/-- info: rind.aarch64.witness.rsaSignPss witnesses rind.aarch64.sign_pss_sha2_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.aarch64.sha256_block_data_order_hw_spec_generated,
 rind.aarch64.sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#check_witness sign_pss_sha2_spec using witness.rsaSignPss with [
  sha256_block_data_order_hw_spec_generated, sha256_block_data_order_nohw_spec_generated]

#bv_axioms sign_pss_sha2_spec bignum_add_spec_generated bignum_cmp_lt_spec_generated
  bignum_copy_row_from_table_16_unchecked_spec_generated
  bignum_copy_row_from_table_32_unchecked_spec_generated
  bignum_copy_row_from_table_8n_unchecked_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_unchecked_spec_generated
  bignum_digitsize_spec_generated bignum_eq_spec_generated bignum_modsub_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated aapcs64_call.rsamont

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_rsaGeneric witnesses rind.aarch64.rsa_pkcs1_sign_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t,
       low.aarch64.cpu.HaveCryptoExt.check =
         Aeneas.Std.Result.ok
           t]; additional axioms: [rind.aarch64.sha256_block_data_order_hw_spec_generated,
 rind.aarch64.sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#check_witness rsa_pkcs1_sign_spec using discharge_witness_rsaGeneric with [
  sha256_block_data_order_hw_spec_generated, sha256_block_data_order_nohw_spec_generated]

#bv_axioms rsa_pkcs1_sign_spec bignum_add_spec_generated bignum_cmp_lt_spec_generated
  bignum_copy_row_from_table_16_unchecked_spec_generated
  bignum_copy_row_from_table_32_unchecked_spec_generated
  bignum_copy_row_from_table_8n_unchecked_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_unchecked_spec_generated
  bignum_digitsize_spec_generated bignum_eq_spec_generated bignum_modsub_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated aapcs64_call.rsamont

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_rsaGenericPss witnesses rind.aarch64.rsa_pss_sign_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.aarch64.sha256_block_data_order_hw_spec_generated,
 rind.aarch64.sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#check_witness rsa_pss_sign_spec using discharge_witness_rsaGenericPss with [
  sha256_block_data_order_hw_spec_generated, sha256_block_data_order_nohw_spec_generated]

#bv_axioms rsa_pss_sign_spec bignum_add_spec_generated bignum_cmp_lt_spec_generated
  bignum_copy_row_from_table_16_unchecked_spec_generated
  bignum_copy_row_from_table_32_unchecked_spec_generated
  bignum_copy_row_from_table_8n_unchecked_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_unchecked_spec_generated
  bignum_digitsize_spec_generated bignum_eq_spec_generated bignum_modsub_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated aapcs64_call.rsamont

/-- info: rind.aarch64.witness.rsaSignApi witnesses rind.aarch64.rsa_pkcs1_sha256_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness rsa_pkcs1_sha256_sign_spec using witness.rsaSignApi

#bv_axioms rsa_pkcs1_sha256_sign_spec bignum_add_spec_generated bignum_cmp_lt_spec_generated
  bignum_copy_row_from_table_16_unchecked_spec_generated
  bignum_copy_row_from_table_32_unchecked_spec_generated
  bignum_copy_row_from_table_8n_unchecked_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_unchecked_spec_generated
  bignum_digitsize_spec_generated bignum_eq_spec_generated bignum_modsub_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.rsamont

/-- info: rind.aarch64.witness.rsaSignSafe witnesses rind.aarch64.rsa_pkcs1_sha256_sign_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness rsa_pkcs1_sha256_sign_panic_free using witness.rsaSignSafe

#bv_axioms rsa_pkcs1_sha256_sign_panic_free bignum_add_spec_generated bignum_cmp_lt_spec_generated
  bignum_copy_row_from_table_16_unchecked_spec_generated
  bignum_copy_row_from_table_32_unchecked_spec_generated
  bignum_copy_row_from_table_8n_unchecked_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_unchecked_spec_generated
  bignum_digitsize_spec_generated bignum_eq_spec_generated bignum_modsub_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.rsamont

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_rsaSignLong witnesses rind.aarch64.rsa_pkcs1_sha384_sign_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness rsa_pkcs1_sha384_sign_spec using discharge_witness_rsaSignLong with [rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms rsa_pkcs1_sha384_sign_spec bignum_add_spec_generated bignum_cmp_lt_spec_generated
  bignum_copy_row_from_table_16_unchecked_spec_generated
  bignum_copy_row_from_table_32_unchecked_spec_generated
  bignum_copy_row_from_table_8n_unchecked_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_unchecked_spec_generated
  bignum_digitsize_spec_generated bignum_eq_spec_generated bignum_modsub_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated compress_aligned_spec aapcs64_call.rsamont

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_rsaSignLongSafe witnesses rind.aarch64.rsa_pkcs1_sha384_sign_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness rsa_pkcs1_sha384_sign_panic_free using discharge_witness_rsaSignLongSafe with [
    rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms rsa_pkcs1_sha384_sign_panic_free bignum_add_spec_generated bignum_cmp_lt_spec_generated
  bignum_copy_row_from_table_16_unchecked_spec_generated
  bignum_copy_row_from_table_32_unchecked_spec_generated
  bignum_copy_row_from_table_8n_unchecked_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_unchecked_spec_generated
  bignum_digitsize_spec_generated bignum_eq_spec_generated bignum_modsub_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated compress_aligned_spec aapcs64_call.rsamont

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_rsaSignLong witnesses rind.aarch64.rsa_pkcs1_sha512_sign_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness rsa_pkcs1_sha512_sign_spec using discharge_witness_rsaSignLong with [rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms rsa_pkcs1_sha512_sign_spec bignum_add_spec_generated bignum_cmp_lt_spec_generated
  bignum_copy_row_from_table_16_unchecked_spec_generated
  bignum_copy_row_from_table_32_unchecked_spec_generated
  bignum_copy_row_from_table_8n_unchecked_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_unchecked_spec_generated
  bignum_digitsize_spec_generated bignum_eq_spec_generated bignum_modsub_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated compress_aligned_spec aapcs64_call.rsamont

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_rsaSignLongSafe witnesses rind.aarch64.rsa_pkcs1_sha512_sign_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness rsa_pkcs1_sha512_sign_panic_free using discharge_witness_rsaSignLongSafe with [
    rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms rsa_pkcs1_sha512_sign_panic_free bignum_add_spec_generated bignum_cmp_lt_spec_generated
  bignum_copy_row_from_table_16_unchecked_spec_generated
  bignum_copy_row_from_table_32_unchecked_spec_generated
  bignum_copy_row_from_table_8n_unchecked_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_unchecked_spec_generated
  bignum_digitsize_spec_generated bignum_eq_spec_generated bignum_modsub_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated compress_aligned_spec aapcs64_call.rsamont

/-- info: rind.aarch64.witness.rsaSignApiPss witnesses rind.aarch64.rsa_pss_sha256_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness rsa_pss_sha256_sign_spec using witness.rsaSignApiPss

#bv_axioms rsa_pss_sha256_sign_spec bignum_add_spec_generated bignum_cmp_lt_spec_generated
  bignum_copy_row_from_table_16_unchecked_spec_generated
  bignum_copy_row_from_table_32_unchecked_spec_generated
  bignum_copy_row_from_table_8n_unchecked_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_unchecked_spec_generated
  bignum_digitsize_spec_generated bignum_eq_spec_generated bignum_modsub_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.rsamont

/-- info: rind.aarch64.witness.rsaSignSafePss witnesses rind.aarch64.rsa_pss_sha256_sign_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness rsa_pss_sha256_sign_panic_free using witness.rsaSignSafePss

#bv_axioms rsa_pss_sha256_sign_panic_free bignum_add_spec_generated bignum_cmp_lt_spec_generated
  bignum_copy_row_from_table_16_unchecked_spec_generated
  bignum_copy_row_from_table_32_unchecked_spec_generated
  bignum_copy_row_from_table_8n_unchecked_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_unchecked_spec_generated
  bignum_digitsize_spec_generated bignum_eq_spec_generated bignum_modsub_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.rsamont

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_rsaPss384 witnesses rind.aarch64.rsa_pss_sha384_sign_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 48#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok p]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness rsa_pss_sha384_sign_spec using discharge_witness_rsaPss384 with [rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms rsa_pss_sha384_sign_spec bignum_add_spec_generated bignum_cmp_lt_spec_generated
  bignum_copy_row_from_table_16_unchecked_spec_generated
  bignum_copy_row_from_table_32_unchecked_spec_generated
  bignum_copy_row_from_table_8n_unchecked_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_unchecked_spec_generated
  bignum_digitsize_spec_generated bignum_eq_spec_generated bignum_modsub_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated compress_aligned_spec aapcs64_call.rsamont

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_rsaPss384Safe witnesses rind.aarch64.rsa_pss_sha384_sign_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 48#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok p]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness rsa_pss_sha384_sign_panic_free using discharge_witness_rsaPss384Safe with [
    rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms rsa_pss_sha384_sign_panic_free bignum_add_spec_generated bignum_cmp_lt_spec_generated
  bignum_copy_row_from_table_16_unchecked_spec_generated
  bignum_copy_row_from_table_32_unchecked_spec_generated
  bignum_copy_row_from_table_8n_unchecked_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_unchecked_spec_generated
  bignum_digitsize_spec_generated bignum_eq_spec_generated bignum_modsub_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated compress_aligned_spec aapcs64_call.rsamont

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_rsaPss512 witnesses rind.aarch64.rsa_pss_sha512_sign_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 64#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok p]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness rsa_pss_sha512_sign_spec using discharge_witness_rsaPss512 with [rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms rsa_pss_sha512_sign_spec bignum_add_spec_generated bignum_cmp_lt_spec_generated
  bignum_copy_row_from_table_16_unchecked_spec_generated
  bignum_copy_row_from_table_32_unchecked_spec_generated
  bignum_copy_row_from_table_8n_unchecked_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_unchecked_spec_generated
  bignum_digitsize_spec_generated bignum_eq_spec_generated bignum_modsub_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated compress_aligned_spec aapcs64_call.rsamont

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_rsaPss512Safe witnesses rind.aarch64.rsa_pss_sha512_sign_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 64#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok p]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness rsa_pss_sha512_sign_panic_free using discharge_witness_rsaPss512Safe with [
    rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms rsa_pss_sha512_sign_panic_free bignum_add_spec_generated bignum_cmp_lt_spec_generated
  bignum_copy_row_from_table_16_unchecked_spec_generated
  bignum_copy_row_from_table_32_unchecked_spec_generated
  bignum_copy_row_from_table_8n_unchecked_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_unchecked_spec_generated
  bignum_digitsize_spec_generated bignum_eq_spec_generated bignum_modsub_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated compress_aligned_spec aapcs64_call.rsamont

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_rsaLoad witnesses rind.aarch64.rsa_key_pair_from_pkcs1_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()]; additional axioms: [] and bv_decide's -/
#guard_msgs in
#bv_witness rsa_key_pair_from_pkcs1_spec using discharge_rsaLoad

#bv_axioms rsa_key_pair_from_pkcs1_spec bignum_bitsize_spec_generated bignum_cmp_lt_spec_generated
  bignum_eq_spec_generated bignum_montifier_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated bignum_optsub_unchecked_spec_generated
  word_recip_spec_generated aapcs64_call.rsamont aapcs64_call.vgrsa

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_rsaLoad witnesses rind.aarch64.rsa_key_pair_from_pkcs1_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()]; additional axioms: [] and bv_decide's -/
#guard_msgs in
#bv_witness rsa_key_pair_from_pkcs1_panic_free using discharge_rsaLoad

#bv_axioms rsa_key_pair_from_pkcs1_panic_free bignum_bitsize_spec_generated
  bignum_cmp_lt_spec_generated bignum_eq_spec_generated bignum_montifier_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated bignum_optsub_unchecked_spec_generated
  word_recip_spec_generated aapcs64_call.rsamont aapcs64_call.vgrsa

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_rsaLoad witnesses rind.aarch64.rsa_key_pair_from_pkcs8_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()]; additional axioms: [] and bv_decide's -/
#guard_msgs in
#bv_witness rsa_key_pair_from_pkcs8_spec using discharge_rsaLoad

#bv_axioms rsa_key_pair_from_pkcs8_spec bignum_bitsize_spec_generated bignum_cmp_lt_spec_generated
  bignum_eq_spec_generated bignum_montifier_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated bignum_optsub_unchecked_spec_generated
  word_recip_spec_generated aapcs64_call.rsamont aapcs64_call.vgrsa

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_rsaLoad witnesses rind.aarch64.rsa_key_pair_from_pkcs8_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()]; additional axioms: [] and bv_decide's -/
#guard_msgs in
#bv_witness rsa_key_pair_from_pkcs8_panic_free using discharge_rsaLoad

#bv_axioms rsa_key_pair_from_pkcs8_panic_free bignum_bitsize_spec_generated
  bignum_cmp_lt_spec_generated bignum_eq_spec_generated bignum_montifier_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated bignum_optsub_unchecked_spec_generated
  word_recip_spec_generated aapcs64_call.rsamont aapcs64_call.vgrsa

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_rsaLoadComponents witnesses rind.aarch64.rsa_key_pair_from_components_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()]; additional axioms: [] and bv_decide's -/
#guard_msgs in
#bv_witness rsa_key_pair_from_components_spec using discharge_rsaLoadComponents

#bv_axioms rsa_key_pair_from_components_spec bignum_bitsize_spec_generated
  bignum_cmp_lt_spec_generated bignum_eq_spec_generated bignum_montifier_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated bignum_optsub_unchecked_spec_generated
  word_recip_spec_generated aapcs64_call.rsamont aapcs64_call.vgrsa

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_rsaLoadComponents witnesses rind.aarch64.rsa_key_pair_from_components_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()]; additional axioms: [] and bv_decide's -/
#guard_msgs in
#bv_witness rsa_key_pair_from_components_panic_free using discharge_rsaLoadComponents

#bv_axioms rsa_key_pair_from_components_panic_free bignum_bitsize_spec_generated
  bignum_cmp_lt_spec_generated bignum_eq_spec_generated bignum_montifier_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated bignum_optsub_unchecked_spec_generated
  word_recip_spec_generated aapcs64_call.rsamont aapcs64_call.vgrsa

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_rsaLoad witnesses rind.aarch64.signing_key_from_pkcs1_der_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()]; additional axioms: [] and bv_decide's -/
#guard_msgs in
#bv_witness signing_key_from_pkcs1_der_spec using discharge_rsaLoad

#bv_axioms signing_key_from_pkcs1_der_spec bignum_bitsize_spec_generated
  bignum_cmp_lt_spec_generated bignum_eq_spec_generated bignum_montifier_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated bignum_optsub_unchecked_spec_generated
  word_recip_spec_generated aapcs64_call.rsamont aapcs64_call.vgrsa

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_rsaLoad witnesses rind.aarch64.signing_key_from_pkcs8_der_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()]; additional axioms: [] and bv_decide's -/
#guard_msgs in
#bv_witness signing_key_from_pkcs8_der_spec using discharge_rsaLoad

#bv_axioms signing_key_from_pkcs8_der_spec bignum_bitsize_spec_generated
  bignum_cmp_lt_spec_generated bignum_eq_spec_generated bignum_montifier_unchecked_spec_generated
  bignum_montredc_unchecked_spec_generated bignum_mul_unchecked_spec_generated
  bignum_negmodinv_unchecked_spec_generated bignum_optsub_unchecked_spec_generated
  word_recip_spec_generated aapcs64_call.rsamont aapcs64_call.vgrsa

/-- info: rind.aarch64.witness.signingPublic witnesses rind.aarch64.signing_public_key_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness signing_public_key_spec using witness.signingPublic

/-- info: 'rind.aarch64.signing_public_key_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms signing_public_key_spec

/-- info: rind.aarch64.witness.signingWidth witnesses rind.aarch64.signing_modulus_len_bytes_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness signing_modulus_len_bytes_spec using witness.signingWidth

/-- info: 'rind.aarch64.signing_modulus_len_bytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms signing_modulus_len_bytes_spec

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_rsaLoad witnesses rind.aarch64.rsa_signature_from_pkcs1_load_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()]; additional axioms: [] and bv_decide's -/
#guard_msgs in
#bv_witness rsa_signature_from_pkcs1_load_spec using discharge_rsaLoad

/-- info: 'rind.aarch64.rsa_signature_from_pkcs1_load_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 aapcs64_call.vgrsa] -/
#guard_msgs in
#print axioms rsa_signature_from_pkcs1_load_spec

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_rsaComponents witnesses rind.aarch64.rsa_signature_from_components_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()]; additional axioms: [] and bv_decide's -/
#guard_msgs in
#bv_witness rsa_signature_from_components_spec using discharge_rsaComponents

/-- info: 'rind.aarch64.rsa_signature_from_components_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 aapcs64_call.vgrsa] -/
#guard_msgs in
#print axioms rsa_signature_from_components_spec

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_rsaComponentsSafe witnesses rind.aarch64.rsa_signature_from_components_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()]; additional axioms: [] and bv_decide's -/
#guard_msgs in
#bv_witness rsa_signature_from_components_panic_free using discharge_rsaComponentsSafe

/-- info: 'rind.aarch64.rsa_signature_from_components_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 aapcs64_call.vgrsa] -/
#guard_msgs in
#print axioms rsa_signature_from_components_panic_free

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_rsaLoad witnesses rind.aarch64.rsa_signature_from_spki_load_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()]; additional axioms: [] and bv_decide's -/
#guard_msgs in
#bv_witness rsa_signature_from_spki_load_spec using discharge_rsaLoad

/-- info: 'rind.aarch64.rsa_signature_from_spki_load_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 aapcs64_call.vgrsa] -/
#guard_msgs in
#print axioms rsa_signature_from_spki_load_spec

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_rsaLoad witnesses rind.aarch64.rsa_signature_from_pkcs1_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()]; additional axioms: [] and bv_decide's -/
#guard_msgs in
#bv_witness rsa_signature_from_pkcs1_panic_free using discharge_rsaLoad

/-- info: 'rind.aarch64.rsa_signature_from_pkcs1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 aapcs64_call.vgrsa] -/
#guard_msgs in
#print axioms rsa_signature_from_pkcs1_panic_free

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_rsaLoad witnesses rind.aarch64.rsa_signature_from_spki_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()]; additional axioms: [] and bv_decide's -/
#guard_msgs in
#bv_witness rsa_signature_from_spki_panic_free using discharge_rsaLoad

/-- info: 'rind.aarch64.rsa_signature_from_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 aapcs64_call.vgrsa] -/
#guard_msgs in
#print axioms rsa_signature_from_spki_panic_free

/-- info: rind.witness.noArguments witnesses rind.aarch64.sha256x4.sha256_compress_x4_correct; outside facts: [] -/
#guard_msgs in
#check_witness sha256x4.sha256_compress_x4_correct using rind.witness.noArguments

/-- info: 'rind.aarch64.sha256x4.sha256_compress_x4_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sha256x4.sha256_compress_x4_correct

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_slh_verify witnesses rind.aarch64.SlhDsaApi.api_verify_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ e,
   low.entry.Entry.new_public =
     Aeneas.Std.Result.ok e]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness SlhDsaApi.api_verify_spec using discharge_witness_slh_verify with [rind.aarch64.aapcs64_call.vgsha512]

/-- info: 'rind.aarch64.SlhDsaApi.api_verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_compress_x4_spec_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms SlhDsaApi.api_verify_spec

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_slh_sign witnesses rind.aarch64.SlhDsaSign.api_sign_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 16#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok p]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness SlhDsaSign.api_sign_spec using discharge_witness_slh_sign with [rind.aarch64.aapcs64_call.vgsha512]

/-- info: 'rind.aarch64.SlhDsaSign.api_sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_compress_x4_spec_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms SlhDsaSign.api_sign_spec

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_slh_generate witnesses rind.aarch64.SlhDsaSign.api_generate_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 48#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok p]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness SlhDsaSign.api_generate_spec using discharge_witness_slh_generate with [rind.aarch64.aapcs64_call.vgsha512]

/-- info: 'rind.aarch64.SlhDsaSign.api_generate_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_compress_x4_spec_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms SlhDsaSign.api_generate_spec

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_slh_load witnesses rind.aarch64.SlhDsaSign.from_secret_key_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t,
         low.aarch64.cpu.HaveSha3.check =
           Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness SlhDsaSign.from_secret_key_spec using discharge_witness_slh_load with [rind.aarch64.aapcs64_call.vgsha512]

/-- info: 'rind.aarch64.SlhDsaSign.from_secret_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_compress_x4_spec_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms SlhDsaSign.from_secret_key_spec

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_slh_pkcs8 witnesses rind.aarch64.SlhDsaSign.pkcs8_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t,
         low.aarch64.cpu.HaveSha3.check =
           Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness SlhDsaSign.pkcs8_panic_free using discharge_witness_slh_pkcs8 with [rind.aarch64.aapcs64_call.vgsha512]

/-- info: 'rind.aarch64.SlhDsaSign.pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_compress_x4_spec_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms SlhDsaSign.pkcs8_panic_free

/-- info: rind.aarch64.witness.slh.spki witnesses rind.aarch64.SlhDsaSign.spki_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness SlhDsaSign.spki_panic_free using witness.slh.spki

/-- info: 'rind.aarch64.SlhDsaSign.spki_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SlhDsaSign.spki_panic_free

/-- info: rind.aarch64.witness.slh.newKey witnesses rind.aarch64.SlhDsaSign.new_panic_free; outside facts: [] -/
#guard_msgs (whitespace := lax) in
#check_witness SlhDsaSign.new_panic_free using witness.slh.newKey

/-- info: 'rind.aarch64.SlhDsaSign.new_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SlhDsaSign.new_panic_free

/-- info: rind.aarch64.witness.xwingApi.generate witnesses rind.aarch64.XWingApi.keygen; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ o, low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok o,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness XWingApi.keygen using witness.xwingApi.generate

/-- info: 'rind.aarch64.XWingApi.keygen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_spec_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 mlkem_tobytes_generated,
 mlkem_tomont_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms XWingApi.keygen

/-- info: rind.aarch64.witness.xwingApi.encapsulate witnesses rind.aarch64.XWingApi.encapsulate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 64#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok p]; additional axioms: [rind.aarch64.mlkem_tomont_generated] -/
#guard_msgs in
#check_witness XWingApi.encapsulate using witness.xwingApi.encapsulate with [rind.aarch64.mlkem_tomont_generated]

/-- info: 'rind.aarch64.XWingApi.encapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519_spec_generated,
 curve25519_x25519base_spec_generated,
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
 mlkem_rej_uniform_vartime_generated,
 mlkem_tobytes_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_check_ek_ffi,
 vg_mlkem768_encaps_ffi,
 vg_mlkem768_encaps_h_ffi] -/
#guard_msgs in
#print axioms XWingApi.encapsulate

/-- info: rind.aarch64.witness.xwingApi.decapsulate witnesses rind.aarch64.XWingApi.decapsulate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check =
   Aeneas.Std.Result.ok
     none]; additional axioms: [rind.aarch64.curve25519_x25519base_spec_generated,
 rind.aarch64.mlkem_tobytes_generated,
 rind.aarch64.mlkem_tomont_generated] -/
#guard_msgs in
#check_witness XWingApi.decapsulate using witness.xwingApi.decapsulate with [
  rind.aarch64.curve25519_x25519base_spec_generated, rind.aarch64.mlkem_tobytes_generated,
  rind.aarch64.mlkem_tomont_generated]

#bv_axioms XWingApi.decapsulate ct_compare_bytes_spec_generated curve25519_x25519_spec_generated
  mlkem_basemul_k2_generated mlkem_basemul_k3_generated mlkem_basemul_k4_generated
  mlkem_compress_d10_generated mlkem_compress_d11_generated mlkem_compress_d4_generated
  mlkem_compress_d5_generated mlkem_intt_generated mlkem_mulcache_compute_generated
  mlkem_ntt_generated mlkem_reduce_generated mlkem_rej_uniform_vartime_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.compare

/-- info: rind.aarch64.witness.xwingApi.fromSeed witnesses rind.aarch64.XWingApi.from_seed; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ o, low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness XWingApi.from_seed using witness.xwingApi.fromSeed

/-- info: 'rind.aarch64.XWingApi.from_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_spec_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 mlkem_tobytes_generated,
 mlkem_tomont_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms XWingApi.from_seed

/-- info: rind.aarch64.witness.xwingApi.parse witnesses rind.aarch64.XWingApi.parse_encapsulation_key; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness XWingApi.parse_encapsulation_key using witness.xwingApi.parse

/-- info: 'rind.aarch64.XWingApi.parse_encapsulation_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 mlkem_tobytes_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_check_ek_ffi] -/
#guard_msgs in
#print axioms XWingApi.parse_encapsulation_key

/-- info: rind.aarch64.witness.xwingApi.fromSeed witnesses rind.aarch64.XWingApi.from_seed_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ o, low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness XWingApi.from_seed_panic_free using witness.xwingApi.fromSeed

/-- info: 'rind.aarch64.XWingApi.from_seed_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_spec_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 mlkem_tobytes_generated,
 mlkem_tomont_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms XWingApi.from_seed_panic_free

/-- info: rind.aarch64.witness.xwingApi.parse witnesses rind.aarch64.XWingApi.encapsulation_key_new_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness XWingApi.encapsulation_key_new_panic_free using witness.xwingApi.parse

/-- info: 'rind.aarch64.XWingApi.encapsulation_key_new_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 mlkem_tobytes_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_check_ek_ffi] -/
#guard_msgs in
#print axioms XWingApi.encapsulation_key_new_panic_free

/-- info: rind.aarch64.witness.xwingApi.decapsulate witnesses rind.aarch64.XWingApi.decapsulate_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check =
   Aeneas.Std.Result.ok
     none]; additional axioms: [rind.aarch64.curve25519_x25519base_spec_generated,
 rind.aarch64.mlkem_tobytes_generated,
 rind.aarch64.mlkem_tomont_generated] -/
#guard_msgs in
#check_witness XWingApi.decapsulate_panic_free using witness.xwingApi.decapsulate with [
  rind.aarch64.curve25519_x25519base_spec_generated, rind.aarch64.mlkem_tobytes_generated,
  rind.aarch64.mlkem_tomont_generated]

#bv_axioms XWingApi.decapsulate_panic_free ct_compare_bytes_spec_generated
  curve25519_x25519_spec_generated mlkem_basemul_k2_generated mlkem_basemul_k3_generated
  mlkem_basemul_k4_generated mlkem_compress_d10_generated mlkem_compress_d11_generated
  mlkem_compress_d4_generated mlkem_compress_d5_generated mlkem_intt_generated
  mlkem_mulcache_compute_generated mlkem_ntt_generated mlkem_reduce_generated
  mlkem_rej_uniform_vartime_generated sha3_keccak2_f1600_spec_generated
  sha3_keccak4_f1600_alt_spec_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_alt_spec_generated sha3_keccak_f1600_spec_generated aapcs64_call.compare

/-- info: rind.aarch64.witness.xwingApi.vgKeyChecks witnesses rind.aarch64.XWingApi.vgKeyPairChecks; outside facts: [] -/
#guard_msgs in
#check_witness XWingApi.vgKeyPairChecks using witness.xwingApi.vgKeyChecks

/-- info: 'rind.aarch64.XWingApi.vgKeyPairChecks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XWingApi.vgKeyPairChecks

/-- info: rind.aarch64.witness.xwingApi.vgChecks witnesses rind.aarch64.XWingApi.vgEncapsChecks; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness XWingApi.vgEncapsChecks using witness.xwingApi.vgChecks

/-- info: 'rind.aarch64.XWingApi.vgEncapsChecks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XWingApi.vgEncapsChecks

/-! Panic freedom: each hostile-input entry point's `PanicFree` corollary,
which rests on its total-correctness theorem's axioms and nothing more. -/

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p256FromScalar witnesses rind.aarch64.p256_from_pkcs8_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t,
     low.aarch64.p256_vg.P256.check_public_key =
       Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.aapcs64_call.vgp256] and bv_decide's -/
#guard_msgs in
#bv_witness p256_from_pkcs8_panic_free using discharge_witness_p256FromScalar with [rind.aarch64.aapcs64_call.vgp256]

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
 p256_scalarmulbase_spec_generated] -/
#guard_msgs in
#print axioms p256_from_pkcs8_panic_free

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p256FromScalar witnesses rind.aarch64.p256_from_sec1_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t,
     low.aarch64.p256_vg.P256.check_public_key =
       Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.aapcs64_call.vgp256] and bv_decide's -/
#guard_msgs in
#bv_witness p256_from_sec1_panic_free using discharge_witness_p256FromScalar with [rind.aarch64.aapcs64_call.vgp256]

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
 p256_scalarmulbase_spec_generated] -/
#guard_msgs in
#print axioms p256_from_sec1_panic_free

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p384FromScalar witnesses rind.aarch64.p384_from_pkcs8_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t,
     low.aarch64.p384_vg.Verify.check =
       Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.aapcs64_call.vgp384] and bv_decide's -/
#guard_msgs in
#bv_witness p384_from_pkcs8_panic_free using discharge_witness_p384FromScalar with [rind.aarch64.aapcs64_call.vgp384]

#bv_axioms p384_from_pkcs8_panic_free bignum_add_p384_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_p384_spec_generated
  bignum_eq_spec_generated bignum_inv_p384_spec_generated bignum_mod_n384_spec_generated
  bignum_montmul_p384_spec_generated bignum_montsqr_p384_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p384_spec_generated
  bignum_tomont_p384_spec_generated p384_montjdouble_spec_generated
  p384_montjmixadd_unequal_spec_generated aapcs64_call.mixadd

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p384FromScalar witnesses rind.aarch64.p384_from_sec1_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t,
     low.aarch64.p384_vg.Verify.check =
       Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.aapcs64_call.vgp384] and bv_decide's -/
#guard_msgs in
#bv_witness p384_from_sec1_panic_free using discharge_witness_p384FromScalar with [rind.aarch64.aapcs64_call.vgp384]

#bv_axioms p384_from_sec1_panic_free bignum_add_p384_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_p384_spec_generated
  bignum_eq_spec_generated bignum_inv_p384_spec_generated bignum_mod_n384_spec_generated
  bignum_montmul_p384_spec_generated bignum_montsqr_p384_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p384_spec_generated
  bignum_tomont_p384_spec_generated p384_montjdouble_spec_generated
  p384_montjmixadd_unequal_spec_generated aapcs64_call.mixadd

/-- info: rind.aarch64.witness.p521FromScalar witnesses rind.aarch64.p521_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness p521_from_pkcs8_panic_free using witness.p521FromScalar

#bv_axioms p521_from_pkcs8_panic_free bignum_add_p521_spec_generated bignum_eq_spec_generated
  bignum_inv_p521_spec_generated bignum_mod_n521_spec_generated bignum_mul_p521_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p521_spec_generated bignum_sqr_p521_spec_generated
  p521_jdouble_spec_generated p521_jmixadd_spec_generated aapcs64_call.pointselect

/-- info: rind.aarch64.witness.p521FromScalar witnesses rind.aarch64.p521_from_sec1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness p521_from_sec1_panic_free using witness.p521FromScalar

#bv_axioms p521_from_sec1_panic_free bignum_add_p521_spec_generated bignum_eq_spec_generated
  bignum_inv_p521_spec_generated bignum_mod_n521_spec_generated bignum_mul_p521_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p521_spec_generated bignum_sqr_p521_spec_generated
  p521_jdouble_spec_generated p521_jmixadd_spec_generated aapcs64_call.pointselect

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p256EcdsaLoad witnesses rind.aarch64.p256_ecdsa_from_pkcs8_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok ()]; additional axioms: [rind.aarch64.aapcs64_call.vgp256] and bv_decide's -/
#guard_msgs in
#bv_witness p256_ecdsa_from_pkcs8_panic_free using discharge_witness_p256EcdsaLoad with [
    rind.aarch64.aapcs64_call.vgp256]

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
 p256_scalarmulbase_spec_generated] -/
#guard_msgs in
#print axioms p256_ecdsa_from_pkcs8_panic_free

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p256EcdsaLoad witnesses rind.aarch64.p256_ecdsa_from_sec1_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok ()]; additional axioms: [rind.aarch64.aapcs64_call.vgp256] and bv_decide's -/
#guard_msgs in
#bv_witness p256_ecdsa_from_sec1_panic_free using discharge_witness_p256EcdsaLoad with [
    rind.aarch64.aapcs64_call.vgp256]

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
 p256_scalarmulbase_spec_generated] -/
#guard_msgs in
#print axioms p256_ecdsa_from_sec1_panic_free

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p384EcdsaLoad witnesses rind.aarch64.p384_ecdsa_from_pkcs8_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok ()]; additional axioms: [rind.aarch64.aapcs64_call.vgp384] and bv_decide's -/
#guard_msgs in
#bv_witness p384_ecdsa_from_pkcs8_panic_free using discharge_witness_p384EcdsaLoad with [
    rind.aarch64.aapcs64_call.vgp384]

#bv_axioms p384_ecdsa_from_pkcs8_panic_free bignum_add_p384_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_p384_spec_generated
  bignum_eq_spec_generated bignum_inv_p384_spec_generated bignum_mod_n384_spec_generated
  bignum_montmul_p384_spec_generated bignum_montsqr_p384_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p384_spec_generated
  bignum_tomont_p384_spec_generated p384_montjdouble_spec_generated
  p384_montjmixadd_unequal_spec_generated aapcs64_call.mixadd

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p384EcdsaLoad witnesses rind.aarch64.p384_ecdsa_from_sec1_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok ()]; additional axioms: [rind.aarch64.aapcs64_call.vgp384] and bv_decide's -/
#guard_msgs in
#bv_witness p384_ecdsa_from_sec1_panic_free using discharge_witness_p384EcdsaLoad with [
    rind.aarch64.aapcs64_call.vgp384]

#bv_axioms p384_ecdsa_from_sec1_panic_free bignum_add_p384_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_p384_spec_generated
  bignum_eq_spec_generated bignum_inv_p384_spec_generated bignum_mod_n384_spec_generated
  bignum_montmul_p384_spec_generated bignum_montsqr_p384_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p384_spec_generated
  bignum_tomont_p384_spec_generated p384_montjdouble_spec_generated
  p384_montjmixadd_unequal_spec_generated aapcs64_call.mixadd

/-- info: rind.aarch64.witness.p521EcdsaLoad witnesses rind.aarch64.p521_ecdsa_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p521_ecdsa_from_pkcs8_panic_free using witness.p521EcdsaLoad

#bv_axioms p521_ecdsa_from_pkcs8_panic_free bignum_add_p521_spec_generated bignum_eq_spec_generated
  bignum_inv_p521_spec_generated bignum_mod_n521_spec_generated bignum_mul_p521_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p521_spec_generated bignum_sqr_p521_spec_generated
  p521_jdouble_spec_generated p521_jmixadd_spec_generated aapcs64_call.pointselect

/-- info: rind.aarch64.witness.p521EcdsaLoad witnesses rind.aarch64.p521_ecdsa_from_sec1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p521_ecdsa_from_sec1_panic_free using witness.p521EcdsaLoad

#bv_axioms p521_ecdsa_from_sec1_panic_free bignum_add_p521_spec_generated bignum_eq_spec_generated
  bignum_inv_p521_spec_generated bignum_mod_n521_spec_generated bignum_mul_p521_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p521_spec_generated bignum_sqr_p521_spec_generated
  p521_jdouble_spec_generated p521_jmixadd_spec_generated aapcs64_call.pointselect

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p256EcdsaNew witnesses rind.aarch64.p256_ecdsa_verify_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t,
       low.aarch64.cpu.HaveCryptoExt.check =
         Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.aapcs64_call.vgp256] and bv_decide's -/
#guard_msgs in
#bv_witness p256_ecdsa_verify_panic_free using discharge_witness_p256EcdsaNew with [rind.aarch64.aapcs64_call.vgp256]

#bv_axioms p256_ecdsa_verify_panic_free bignum_add_p256_spec_generated
  bignum_demont_p256_spec_generated bignum_demont_unchecked_spec_generated bignum_eq_spec_generated
  bignum_inv_p256_spec_generated bignum_mod_n256_spec_generated
  bignum_modinv_unchecked_spec_generated bignum_montmul_p256_spec_generated
  bignum_montmul_unchecked_spec_generated bignum_montsqr_p256_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p256_spec_generated
  bignum_tomont_p256_spec_generated p256_montjadd_spec_generated p256_montjdouble_spec_generated
  p256_montjmixadd_unequal_spec_generated sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.mixadd

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p256EcdsaNew witnesses rind.aarch64.p256_ecdsa_verify_asn1_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t,
       low.aarch64.cpu.HaveCryptoExt.check =
         Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.aapcs64_call.vgp256] and bv_decide's -/
#guard_msgs in
#bv_witness p256_ecdsa_verify_asn1_panic_free using discharge_witness_p256EcdsaNew with [
    rind.aarch64.aapcs64_call.vgp256]

#bv_axioms p256_ecdsa_verify_asn1_panic_free bignum_add_p256_spec_generated
  bignum_demont_p256_spec_generated bignum_demont_unchecked_spec_generated bignum_eq_spec_generated
  bignum_inv_p256_spec_generated bignum_mod_n256_spec_generated
  bignum_modinv_unchecked_spec_generated bignum_montmul_p256_spec_generated
  bignum_montmul_unchecked_spec_generated bignum_montsqr_p256_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p256_spec_generated
  bignum_tomont_p256_spec_generated p256_montjadd_spec_generated p256_montjdouble_spec_generated
  p256_montjmixadd_unequal_spec_generated sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.mixadd

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p384EcdsaNew witnesses rind.aarch64.p384_ecdsa_verify_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok
           c]; additional axioms: [rind.aarch64.aapcs64_call.vgp384, rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness p384_ecdsa_verify_panic_free using discharge_witness_p384EcdsaNew with [
    rind.aarch64.aapcs64_call.vgp384, rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms p384_ecdsa_verify_panic_free bignum_add_p384_spec_generated
  bignum_demont_p384_spec_generated bignum_demont_unchecked_spec_generated bignum_eq_spec_generated
  bignum_inv_p384_spec_generated bignum_mod_n384_spec_generated
  bignum_modinv_unchecked_spec_generated bignum_montmul_p384_spec_generated
  bignum_montmul_unchecked_spec_generated bignum_montsqr_p384_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p384_spec_generated
  bignum_tomont_p384_spec_generated compress_aligned_spec p384_montjadd_spec_generated
  p384_montjdouble_spec_generated p384_montjmixadd_unequal_spec_generated aapcs64_call.mixadd

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p384EcdsaNew witnesses rind.aarch64.p384_ecdsa_verify_asn1_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok
           c]; additional axioms: [rind.aarch64.aapcs64_call.vgp384, rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness p384_ecdsa_verify_asn1_panic_free using discharge_witness_p384EcdsaNew with [
    rind.aarch64.aapcs64_call.vgp384, rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms p384_ecdsa_verify_asn1_panic_free bignum_add_p384_spec_generated
  bignum_demont_p384_spec_generated bignum_demont_unchecked_spec_generated bignum_eq_spec_generated
  bignum_inv_p384_spec_generated bignum_mod_n384_spec_generated
  bignum_modinv_unchecked_spec_generated bignum_montmul_p384_spec_generated
  bignum_montmul_unchecked_spec_generated bignum_montsqr_p384_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p384_spec_generated
  bignum_tomont_p384_spec_generated compress_aligned_spec p384_montjadd_spec_generated
  p384_montjdouble_spec_generated p384_montjmixadd_unequal_spec_generated aapcs64_call.mixadd

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p521EcdsaNew witnesses rind.aarch64.p521_ecdsa_verify_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness p521_ecdsa_verify_panic_free using discharge_witness_p521EcdsaNew with [rind.aarch64.aapcs64_call.vgsha512]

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
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_verify_panic_free

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p521EcdsaNew witnesses rind.aarch64.p521_ecdsa_verify_asn1_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness p521_ecdsa_verify_asn1_panic_free using discharge_witness_p521EcdsaNew with [
    rind.aarch64.aapcs64_call.vgsha512]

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
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_verify_asn1_panic_free

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p256EcdsaSha512Safe witnesses rind.aarch64.p256_ecdsa_sha512_verify_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok
           c]; additional axioms: [rind.aarch64.aapcs64_call.vgp256, rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness p256_ecdsa_sha512_verify_panic_free using discharge_witness_p256EcdsaSha512Safe with [
    rind.aarch64.aapcs64_call.vgp256, rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms p256_ecdsa_sha512_verify_panic_free bignum_add_p256_spec_generated
  bignum_demont_p256_spec_generated bignum_demont_unchecked_spec_generated bignum_eq_spec_generated
  bignum_inv_p256_spec_generated bignum_mod_n256_spec_generated
  bignum_modinv_unchecked_spec_generated bignum_montmul_p256_spec_generated
  bignum_montmul_unchecked_spec_generated bignum_montsqr_p256_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p256_spec_generated
  bignum_tomont_p256_spec_generated compress_aligned_spec p256_montjadd_spec_generated
  p256_montjdouble_spec_generated p256_montjmixadd_unequal_spec_generated aapcs64_call.mixadd

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p256EcdsaSha512Safe witnesses rind.aarch64.p256_ecdsa_sha512_spki_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok
           c]; additional axioms: [rind.aarch64.aapcs64_call.vgp256, rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness p256_ecdsa_sha512_spki_panic_free using discharge_witness_p256EcdsaSha512Safe with [
    rind.aarch64.aapcs64_call.vgp256, rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms p256_ecdsa_sha512_spki_panic_free bignum_add_p256_spec_generated
  bignum_demont_p256_spec_generated bignum_demont_unchecked_spec_generated bignum_eq_spec_generated
  bignum_inv_p256_spec_generated bignum_mod_n256_spec_generated
  bignum_modinv_unchecked_spec_generated bignum_montmul_p256_spec_generated
  bignum_montmul_unchecked_spec_generated bignum_montsqr_p256_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p256_spec_generated
  bignum_tomont_p256_spec_generated compress_aligned_spec p256_montjadd_spec_generated
  p256_montjdouble_spec_generated p256_montjmixadd_unequal_spec_generated aapcs64_call.mixadd

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p384EcdsaSha256Safe witnesses rind.aarch64.p384_ecdsa_sha256_verify_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t,
       low.aarch64.cpu.HaveCryptoExt.check =
         Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.aapcs64_call.vgp384] and bv_decide's -/
#guard_msgs in
#bv_witness p384_ecdsa_sha256_verify_panic_free using discharge_witness_p384EcdsaSha256Safe with [
    rind.aarch64.aapcs64_call.vgp384]

#bv_axioms p384_ecdsa_sha256_verify_panic_free bignum_add_p384_spec_generated
  bignum_demont_p384_spec_generated bignum_demont_unchecked_spec_generated bignum_eq_spec_generated
  bignum_inv_p384_spec_generated bignum_mod_n384_spec_generated
  bignum_modinv_unchecked_spec_generated bignum_montmul_p384_spec_generated
  bignum_montmul_unchecked_spec_generated bignum_montsqr_p384_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p384_spec_generated
  bignum_tomont_p384_spec_generated p384_montjadd_spec_generated p384_montjdouble_spec_generated
  p384_montjmixadd_unequal_spec_generated sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.mixadd

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p384EcdsaSha256Safe witnesses rind.aarch64.p384_ecdsa_sha256_spki_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t,
       low.aarch64.cpu.HaveCryptoExt.check =
         Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.aapcs64_call.vgp384] and bv_decide's -/
#guard_msgs in
#bv_witness p384_ecdsa_sha256_spki_panic_free using discharge_witness_p384EcdsaSha256Safe with [
    rind.aarch64.aapcs64_call.vgp384]

#bv_axioms p384_ecdsa_sha256_spki_panic_free bignum_add_p384_spec_generated
  bignum_demont_p384_spec_generated bignum_demont_unchecked_spec_generated bignum_eq_spec_generated
  bignum_inv_p384_spec_generated bignum_mod_n384_spec_generated
  bignum_modinv_unchecked_spec_generated bignum_montmul_p384_spec_generated
  bignum_montmul_unchecked_spec_generated bignum_montsqr_p384_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p384_spec_generated
  bignum_tomont_p384_spec_generated p384_montjadd_spec_generated p384_montjdouble_spec_generated
  p384_montjmixadd_unequal_spec_generated sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_nohw_spec_generated aapcs64_call.mixadd

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p384EcdsaNew witnesses rind.aarch64.p384_ecdsa_sha512_verify_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok
           c]; additional axioms: [rind.aarch64.aapcs64_call.vgp384, rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness p384_ecdsa_sha512_verify_panic_free using discharge_witness_p384EcdsaNew with [
    rind.aarch64.aapcs64_call.vgp384, rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms p384_ecdsa_sha512_verify_panic_free bignum_add_p384_spec_generated
  bignum_demont_p384_spec_generated bignum_demont_unchecked_spec_generated bignum_eq_spec_generated
  bignum_inv_p384_spec_generated bignum_mod_n384_spec_generated
  bignum_modinv_unchecked_spec_generated bignum_montmul_p384_spec_generated
  bignum_montmul_unchecked_spec_generated bignum_montsqr_p384_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p384_spec_generated
  bignum_tomont_p384_spec_generated compress_aligned_spec p384_montjadd_spec_generated
  p384_montjdouble_spec_generated p384_montjmixadd_unequal_spec_generated aapcs64_call.mixadd

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p384EcdsaNew witnesses rind.aarch64.p384_ecdsa_sha512_spki_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok
           c]; additional axioms: [rind.aarch64.aapcs64_call.vgp384, rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness p384_ecdsa_sha512_spki_panic_free using discharge_witness_p384EcdsaNew with [
    rind.aarch64.aapcs64_call.vgp384, rind.aarch64.aapcs64_call.vgsha512]

#bv_axioms p384_ecdsa_sha512_spki_panic_free bignum_add_p384_spec_generated
  bignum_demont_p384_spec_generated bignum_demont_unchecked_spec_generated bignum_eq_spec_generated
  bignum_inv_p384_spec_generated bignum_mod_n384_spec_generated
  bignum_modinv_unchecked_spec_generated bignum_montmul_p384_spec_generated
  bignum_montmul_unchecked_spec_generated bignum_montsqr_p384_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p384_spec_generated
  bignum_tomont_p384_spec_generated compress_aligned_spec p384_montjadd_spec_generated
  p384_montjdouble_spec_generated p384_montjmixadd_unequal_spec_generated aapcs64_call.mixadd

/-- info: rind.aarch64.witness.p521EcdsaSha256Safe witnesses rind.aarch64.p521_ecdsa_sha256_verify_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p521_ecdsa_sha256_verify_panic_free using witness.p521EcdsaSha256Safe

/-- info: 'rind.aarch64.p521_ecdsa_sha256_verify_panic_free' depends on axioms: [propext,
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
 p521_jadd_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_sha256_verify_panic_free

/-- info: rind.aarch64.witness.p521EcdsaSha256Safe witnesses rind.aarch64.p521_ecdsa_sha256_spki_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs (whitespace := lax) in
#check_witness p521_ecdsa_sha256_spki_panic_free using witness.p521EcdsaSha256Safe

/-- info: 'rind.aarch64.p521_ecdsa_sha256_spki_panic_free' depends on axioms: [propext,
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
 p521_jadd_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs (whitespace := lax) in
#print axioms p521_ecdsa_sha256_spki_panic_free

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p521EcdsaNew witnesses rind.aarch64.p521_ecdsa_sha384_verify_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness p521_ecdsa_sha384_verify_panic_free using discharge_witness_p521EcdsaNew with [
    rind.aarch64.aapcs64_call.vgsha512]

/-- info: 'rind.aarch64.p521_ecdsa_sha384_verify_panic_free' depends on axioms: [propext,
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
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_sha384_verify_panic_free

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p521EcdsaNew witnesses rind.aarch64.p521_ecdsa_sha384_spki_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness p521_ecdsa_sha384_spki_panic_free using discharge_witness_p521EcdsaNew with [
    rind.aarch64.aapcs64_call.vgsha512]

/-- info: 'rind.aarch64.p521_ecdsa_sha384_spki_panic_free' depends on axioms: [propext,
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
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_sha384_spki_panic_free

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_ed25519Parse witnesses rind.aarch64.ed25519_verify_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma.check =
   Aeneas.Std.Result.ok none]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness ed25519_verify_panic_free using discharge_witness_ed25519Parse with [rind.aarch64.aapcs64_call.vgsha512]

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
 edwards25519_pdouble_spec_generated] -/
#guard_msgs in
#print axioms ed25519_verify_panic_free

/-- info: rind.aarch64.witness.x25519Agree witnesses rind.aarch64.x25519_agree_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness x25519_agree_panic_free using witness.x25519Agree

/-- info: 'rind.aarch64.x25519_agree_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_eq_spec_generated,
 curve25519_x25519_spec_generated] -/
#guard_msgs in
#print axioms x25519_agree_panic_free

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p256Agree witnesses rind.aarch64.p256_agree_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t,
     low.aarch64.p256_vg.P256.check_public_key =
       Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.aapcs64_call.vgp256] and bv_decide's -/
#guard_msgs in
#bv_witness p256_agree_panic_free using discharge_witness_p256Agree with [rind.aarch64.aapcs64_call.vgp256]

/-- info: 'rind.aarch64.p256_agree_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmul_spec_generated] -/
#guard_msgs in
#print axioms p256_agree_panic_free

/-- info: rind.aarch64.witness.p384Agree witnesses rind.aarch64.p384_agree_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness p384_agree_panic_free using witness.p384Agree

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

/-- info: rind.aarch64.witness.p521Agree witnesses rind.aarch64.p521_agree_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness p521_agree_panic_free using witness.p521Agree

/-- info: 'rind.aarch64.p521_agree_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jscalarmul_spec_generated] -/
#guard_msgs in
#print axioms p521_agree_panic_free

/-- info: rind.aarch64.witness.aesGcmOpen witnesses rind.aarch64.aes_gcm_open_panic_free; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_open_panic_free using witness.aesGcmOpen

#bv_axioms aes_gcm_open_panic_free aes128_gcm_dec_alt_spec_generated aes128_gcm_dec_spec_generated
  aes128_gcm_enc_alt_spec_generated aes128_gcm_enc_spec_generated aes256_gcm_dec_alt_spec_generated
  aes256_gcm_dec_spec_generated aes256_gcm_enc_alt_spec_generated aes256_gcm_enc_spec_generated
  ct_compare_bytes_spec_generated vg_aes_gcm_open_prepared_aes_ffi vg_aes_gcm_prepare_aes_ffi
  aapcs64_call.aes aapcs64_call.aesgcm aapcs64_call.aesgcmshort aapcs64_call.compare
  aapcs64_call.ghashneon aapcs64_call.ghashpmull aapcs64_call.vpaes

/-- info: rind.aarch64.witness.aesGcmOpenTag witnesses rind.aarch64.aes_gcm_open_separate_tag_panic_free; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_open_separate_tag_panic_free using witness.aesGcmOpenTag

#bv_axioms aes_gcm_open_separate_tag_panic_free aes128_gcm_dec_alt_spec_generated
  aes128_gcm_dec_spec_generated aes128_gcm_enc_alt_spec_generated aes128_gcm_enc_spec_generated
  aes256_gcm_dec_alt_spec_generated aes256_gcm_dec_spec_generated aes256_gcm_enc_alt_spec_generated
  aes256_gcm_enc_spec_generated ct_compare_bytes_spec_generated vg_aes_gcm_open_prepared_aes_ffi
  vg_aes_gcm_prepare_aes_ffi aapcs64_call.aes aapcs64_call.aesgcm aapcs64_call.aesgcmshort
  aapcs64_call.compare aapcs64_call.ghashneon aapcs64_call.ghashpmull aapcs64_call.vpaes

/-- info: rind.aarch64.witness.gcmOpen witnesses rind.aarch64.gcm_key_open_panic_free; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness gcm_key_open_panic_free using witness.gcmOpen

#bv_axioms gcm_key_open_panic_free aes128_gcm_dec_alt_spec_generated aes128_gcm_dec_spec_generated
  aes128_gcm_enc_alt_spec_generated aes128_gcm_enc_spec_generated aes256_gcm_dec_alt_spec_generated
  aes256_gcm_dec_spec_generated aes256_gcm_enc_alt_spec_generated aes256_gcm_enc_spec_generated
  ct_compare_bytes_spec_generated vg_aes_gcm_open_prepared_aes_ffi vg_aes_gcm_prepare_aes_ffi
  aapcs64_call.aes aapcs64_call.aesgcm aapcs64_call.aesgcmshort aapcs64_call.compare
  aapcs64_call.ghashneon aapcs64_call.ghashpmull aapcs64_call.vpaes

/-- info: rind.aarch64.witness.gcmOpenTag witnesses rind.aarch64.gcm_key_open_separate_tag_panic_free; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness gcm_key_open_separate_tag_panic_free using witness.gcmOpenTag

#bv_axioms gcm_key_open_separate_tag_panic_free aes128_gcm_dec_alt_spec_generated
  aes128_gcm_dec_spec_generated aes128_gcm_enc_alt_spec_generated aes128_gcm_enc_spec_generated
  aes256_gcm_dec_alt_spec_generated aes256_gcm_dec_spec_generated aes256_gcm_enc_alt_spec_generated
  aes256_gcm_enc_spec_generated ct_compare_bytes_spec_generated vg_aes_gcm_open_prepared_aes_ffi
  vg_aes_gcm_prepare_aes_ffi aapcs64_call.aes aapcs64_call.aesgcm aapcs64_call.aesgcmshort
  aapcs64_call.compare aapcs64_call.ghashneon aapcs64_call.ghashpmull aapcs64_call.vpaes

/-- info: rind.aarch64.witness.chachaOpen witnesses rind.aarch64.chacha20_poly1305_open_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     chacha20.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.aarch64.aapcs64_call.vgchacha20poly1305] and bv_decide's -/
#guard_msgs in
#bv_witness chacha20_poly1305_open_panic_free using witness.chachaOpen with [aapcs64_call.vgchacha20poly1305]

/-- info: 'rind.aarch64.chacha20_poly1305_open_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_open_panic_free

/-- info: rind.aarch64.witness.chachaOpenTag witnesses rind.aarch64.chacha20_poly1305_open_separate_tag_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     chacha20.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.aarch64.aapcs64_call.vgchacha20poly1305] and bv_decide's -/
#guard_msgs in
#bv_witness chacha20_poly1305_open_separate_tag_panic_free using witness.chachaOpenTag with [
    aapcs64_call.vgchacha20poly1305]

/-- info: 'rind.aarch64.chacha20_poly1305_open_separate_tag_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_open_separate_tag_panic_free

/-- info: rind.aarch64.witness.randomNonceOpen witnesses rind.aarch64.randomized_nonce_key_open_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     chacha20.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.aarch64.aapcs64_call.vgchacha20poly1305] and bv_decide's -/
#guard_msgs in
#bv_witness randomized_nonce_key_open_panic_free using witness.randomNonceOpen with [aapcs64_call.vgchacha20poly1305]

/-- info: 'rind.aarch64.randomized_nonce_key_open_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms randomized_nonce_key_open_panic_free

/-- info: rind.aarch64.witness.kekUnwrapKey witnesses rind.aarch64.kek_unwrap_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness kek_unwrap_panic_free using witness.kekUnwrapKey

#bv_axioms kek_unwrap_panic_free ct_compare_bytes_spec_generated aapcs64_call.aes
  aapcs64_call.compare aapcs64_call.vpaes

/-- info: rind.aarch64.witness.kem.ciphertextNew witnesses rind.aarch64.mlkem_ciphertext_new_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness mlkem_ciphertext_new_panic_free using witness.kem.ciphertextNew

/-- info: 'rind.aarch64.mlkem_ciphertext_new_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mlkem_ciphertext_new_panic_free

/-- info: rind.aarch64.witness.kem.newKey witnesses rind.aarch64.mlkem_encapsulation_key_new_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness mlkem_encapsulation_key_new_panic_free using witness.kem.newKey

/-- info: 'rind.aarch64.mlkem_encapsulation_key_new_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 mlkem_tobytes_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_check_ek_ffi] -/
#guard_msgs in
#print axioms mlkem_encapsulation_key_new_panic_free

/-- info: rind.aarch64.witness.kem.newKey witnesses rind.aarch64.mlkem_decapsulation_key_new_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness mlkem_decapsulation_key_new_panic_free using witness.kem.newKey

#bv_axioms mlkem_decapsulation_key_new_panic_free ct_compare_bytes_spec_generated
  mlkem_reduce_generated mlkem_rej_uniform_vartime_generated mlkem_tobytes_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.compare

/-- info: rind.aarch64.witness.mlkemDecapPanicFree witnesses rind.aarch64.mlkem_decapsulate_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness mlkem_decapsulate_panic_free using witness.mlkemDecapPanicFree

#bv_axioms mlkem_decapsulate_panic_free ct_compare_bytes_spec_generated mlkem_basemul_k2_generated
  mlkem_basemul_k3_generated mlkem_basemul_k4_generated mlkem_compress_d10_generated
  mlkem_compress_d11_generated mlkem_compress_d4_generated mlkem_compress_d5_generated
  mlkem_intt_generated mlkem_mulcache_compute_generated mlkem_ntt_generated mlkem_reduce_generated
  mlkem_rej_uniform_vartime_generated sha3_keccak2_f1600_spec_generated
  sha3_keccak4_f1600_alt_spec_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_alt_spec_generated sha3_keccak_f1600_spec_generated aapcs64_call.compare

/-- info: rind.aarch64.witness.xwingCiphertext witnesses rind.aarch64.xwing_ciphertext_new_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness xwing_ciphertext_new_panic_free using witness.xwingCiphertext

/-- info: 'rind.aarch64.xwing_ciphertext_new_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms xwing_ciphertext_new_panic_free

/-- info: rind.aarch64.witness.xwingParseKey witnesses rind.aarch64.xwing_encapsulation_key_new_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness xwing_encapsulation_key_new_panic_free using witness.xwingParseKey

/-- info: 'rind.aarch64.xwing_encapsulation_key_new_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms xwing_encapsulation_key_new_panic_free

/-- info: rind.aarch64.witness.xwingDecapsulate witnesses rind.aarch64.xwing_decapsulate_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness xwing_decapsulate_panic_free using witness.xwingDecapsulate

/-- info: 'rind.aarch64.xwing_decapsulate_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms xwing_decapsulate_panic_free

/-- info: rind.aarch64.witness.dsa.newKey witnesses rind.aarch64.mldsa_public_key_new_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa_public_key_new_panic_free using witness.dsa.newKey

/-- info: 'rind.aarch64.mldsa_public_key_new_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mldsa_public_key_new_panic_free

/-- info: rind.aarch64.witness.dsa.spkiPanicFree witnesses rind.aarch64.mldsa_public_key_from_spki_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa_public_key_from_spki_panic_free using witness.dsa.spkiPanicFree

/-- info: 'rind.aarch64.mldsa_public_key_from_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mldsa_public_key_from_spki_panic_free

/-- info: rind.aarch64.witness.dsa.verifyReturns44 witnesses rind.aarch64.mldsa44_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa44_verify_panic_free using witness.dsa.verifyReturns44

#bv_axioms mldsa44_verify_panic_free ct_compare_bytes_spec_generated mldsa_caddq_generated
  mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated mldsa_pointwise_generated
  mldsa_poly_use_hint_32_generated mldsa_poly_use_hint_88_generated mldsa_polyz_unpack_17_generated
  mldsa_polyz_unpack_19_generated mldsa_rej_uniform_vartime_unchecked_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.compare aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.verifyReturns65 witnesses rind.aarch64.mldsa65_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa65_verify_panic_free using witness.dsa.verifyReturns65

#bv_axioms mldsa65_verify_panic_free ct_compare_bytes_spec_generated mldsa_caddq_generated
  mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated mldsa_pointwise_generated
  mldsa_poly_use_hint_32_generated mldsa_poly_use_hint_88_generated mldsa_polyz_unpack_17_generated
  mldsa_polyz_unpack_19_generated mldsa_rej_uniform_vartime_unchecked_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.compare aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.verifyReturns87 witnesses rind.aarch64.mldsa87_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa87_verify_panic_free using witness.dsa.verifyReturns87

#bv_axioms mldsa87_verify_panic_free ct_compare_bytes_spec_generated mldsa_caddq_generated
  mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated mldsa_pointwise_generated
  mldsa_poly_use_hint_32_generated mldsa_poly_use_hint_88_generated mldsa_polyz_unpack_17_generated
  mldsa_polyz_unpack_19_generated mldsa_rej_uniform_vartime_unchecked_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.compare aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.streamSafe44 witnesses rind.aarch64.mldsa44_stream_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa44_stream_verify_panic_free using witness.dsa.streamSafe44

#bv_axioms mldsa44_stream_verify_panic_free ct_compare_bytes_spec_generated mldsa_caddq_generated
  mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated mldsa_pointwise_generated
  mldsa_poly_use_hint_32_generated mldsa_poly_use_hint_88_generated mldsa_polyz_unpack_17_generated
  mldsa_polyz_unpack_19_generated mldsa_rej_uniform_vartime_unchecked_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.compare aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.streamSafe65 witnesses rind.aarch64.mldsa65_stream_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa65_stream_verify_panic_free using witness.dsa.streamSafe65

#bv_axioms mldsa65_stream_verify_panic_free ct_compare_bytes_spec_generated mldsa_caddq_generated
  mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated mldsa_pointwise_generated
  mldsa_poly_use_hint_32_generated mldsa_poly_use_hint_88_generated mldsa_polyz_unpack_17_generated
  mldsa_polyz_unpack_19_generated mldsa_rej_uniform_vartime_unchecked_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.compare aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.streamSafe87 witnesses rind.aarch64.mldsa87_stream_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa87_stream_verify_panic_free using witness.dsa.streamSafe87

#bv_axioms mldsa87_stream_verify_panic_free ct_compare_bytes_spec_generated mldsa_caddq_generated
  mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated mldsa_pointwise_generated
  mldsa_poly_use_hint_32_generated mldsa_poly_use_hint_88_generated mldsa_polyz_unpack_17_generated
  mldsa_polyz_unpack_19_generated mldsa_rej_uniform_vartime_unchecked_generated
  sha3_keccak2_f1600_spec_generated sha3_keccak4_f1600_alt_spec_generated
  sha3_keccak4_f1600_spec_generated sha3_keccak_f1600_alt_spec_generated
  sha3_keccak_f1600_spec_generated aapcs64_call.compare aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.fromSecret44 witnesses rind.aarch64.mldsa44_from_secret_key_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa44_from_secret_key_panic_free using witness.dsa.fromSecret44

#bv_axioms mldsa44_from_secret_key_panic_free ct_compare_bytes_spec_generated mldsa_caddq_generated
  mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_rej_uniform_vartime_unchecked_generated sha3_keccak2_f1600_spec_generated
  sha3_keccak4_f1600_alt_spec_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_alt_spec_generated sha3_keccak_f1600_spec_generated aapcs64_call.compare
  aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.fromSecret65 witnesses rind.aarch64.mldsa65_from_secret_key_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa65_from_secret_key_panic_free using witness.dsa.fromSecret65

#bv_axioms mldsa65_from_secret_key_panic_free ct_compare_bytes_spec_generated mldsa_caddq_generated
  mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_rej_uniform_vartime_unchecked_generated sha3_keccak2_f1600_spec_generated
  sha3_keccak4_f1600_alt_spec_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_alt_spec_generated sha3_keccak_f1600_spec_generated aapcs64_call.compare
  aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.fromSecret87 witnesses rind.aarch64.mldsa87_from_secret_key_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa87_from_secret_key_panic_free using witness.dsa.fromSecret87

#bv_axioms mldsa87_from_secret_key_panic_free ct_compare_bytes_spec_generated mldsa_caddq_generated
  mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_rej_uniform_vartime_unchecked_generated sha3_keccak2_f1600_spec_generated
  sha3_keccak4_f1600_alt_spec_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_alt_spec_generated sha3_keccak_f1600_spec_generated aapcs64_call.compare
  aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.pkcs44 witnesses rind.aarch64.mldsa44_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa44_from_pkcs8_panic_free using witness.dsa.pkcs44

#bv_axioms mldsa44_from_pkcs8_panic_free ct_compare_bytes_spec_generated mldsa_caddq_generated
  mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_rej_uniform_eta2_vartime_generated mldsa_rej_uniform_eta4_vartime_generated
  mldsa_rej_uniform_vartime_unchecked_generated sha3_keccak2_f1600_spec_generated
  sha3_keccak4_f1600_alt_spec_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_alt_spec_generated sha3_keccak_f1600_spec_generated aapcs64_call.compare
  aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.pkcs65 witnesses rind.aarch64.mldsa65_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa65_from_pkcs8_panic_free using witness.dsa.pkcs65

#bv_axioms mldsa65_from_pkcs8_panic_free ct_compare_bytes_spec_generated mldsa_caddq_generated
  mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_rej_uniform_eta2_vartime_generated mldsa_rej_uniform_eta4_vartime_generated
  mldsa_rej_uniform_vartime_unchecked_generated sha3_keccak2_f1600_spec_generated
  sha3_keccak4_f1600_alt_spec_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_alt_spec_generated sha3_keccak_f1600_spec_generated aapcs64_call.compare
  aapcs64_call.mldsa

/-- info: rind.aarch64.witness.dsa.pkcs87 witnesses rind.aarch64.mldsa87_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa87_from_pkcs8_panic_free using witness.dsa.pkcs87

#bv_axioms mldsa87_from_pkcs8_panic_free ct_compare_bytes_spec_generated mldsa_caddq_generated
  mldsa_chknorm_generated mldsa_intt_generated mldsa_ntt_generated
  mldsa_rej_uniform_eta2_vartime_generated mldsa_rej_uniform_eta4_vartime_generated
  mldsa_rej_uniform_vartime_unchecked_generated sha3_keccak2_f1600_spec_generated
  sha3_keccak4_f1600_alt_spec_generated sha3_keccak4_f1600_spec_generated
  sha3_keccak_f1600_alt_spec_generated sha3_keccak_f1600_spec_generated aapcs64_call.compare
  aapcs64_call.mldsa

/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_slh_verify witnesses rind.aarch64.slhdsa_verify_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ e,
   low.entry.Entry.new_public =
     Aeneas.Std.Result.ok e]; additional axioms: [rind.aarch64.aapcs64_call.vgsha512] and bv_decide's -/
#guard_msgs in
#bv_witness slhdsa_verify_panic_free using discharge_witness_slh_verify with [rind.aarch64.aapcs64_call.vgsha512]

/-- info: 'rind.aarch64.slhdsa_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_compress_x4_spec_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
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

/-- info: rind.aarch64.witness.md5Digest witnesses rind.aarch64.md5_digest_api_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness md5_digest_api_spec using witness.md5Digest

/-- info: 'rind.aarch64.md5_digest_api_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms md5_digest_api_spec

/-- info: rind.aarch64.witness.md5Context witnesses rind.aarch64.md5_context_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness md5_context_spec using witness.md5Context

/-- info: 'rind.aarch64.md5_context_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms md5_context_spec

/- ECDSA signing loader panic-freedom pins. -/
/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p256SigningPkcs8 witnesses rind.aarch64.p256_signing_pkcs8_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok ()]; additional axioms: [rind.aarch64.aapcs64_call.vgp256] and bv_decide's -/
#guard_msgs in
#bv_witness p256_signing_pkcs8_panic_free using discharge_witness_p256SigningPkcs8 with [
    rind.aarch64.aapcs64_call.vgp256]
/-- info: 'rind.aarch64.p256_signing_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmulbase_spec_generated] -/
#guard_msgs in
#print axioms p256_signing_pkcs8_panic_free
/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p256SigningSec1 witnesses rind.aarch64.p256_signing_sec1_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok ()]; additional axioms: [rind.aarch64.aapcs64_call.vgp256] and bv_decide's -/
#guard_msgs in
#bv_witness p256_signing_sec1_panic_free using discharge_witness_p256SigningSec1 with [rind.aarch64.aapcs64_call.vgp256]
/-- info: 'rind.aarch64.p256_signing_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmulbase_spec_generated] -/
#guard_msgs in
#print axioms p256_signing_sec1_panic_free
/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p256SigningScalar witnesses rind.aarch64.p256_signing_scalar_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok ()]; additional axioms: [rind.aarch64.aapcs64_call.vgp256] and bv_decide's -/
#guard_msgs in
#bv_witness p256_signing_scalar_panic_free using discharge_witness_p256SigningScalar with [
    rind.aarch64.aapcs64_call.vgp256]
/-- info: 'rind.aarch64.p256_signing_scalar_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmulbase_spec_generated] -/
#guard_msgs in
#print axioms p256_signing_scalar_panic_free
/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p384SigningPkcs8 witnesses rind.aarch64.p384_signing_pkcs8_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok ()]; additional axioms: [rind.aarch64.aapcs64_call.vgp384] and bv_decide's -/
#guard_msgs in
#bv_witness p384_signing_pkcs8_panic_free using discharge_witness_p384SigningPkcs8 with [
    rind.aarch64.aapcs64_call.vgp384]
#bv_axioms p384_signing_pkcs8_panic_free bignum_add_p384_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_p384_spec_generated
  bignum_eq_spec_generated bignum_inv_p384_spec_generated bignum_mod_n384_spec_generated
  bignum_montmul_p384_spec_generated bignum_montsqr_p384_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p384_spec_generated
  bignum_tomont_p384_spec_generated p384_montjdouble_spec_generated
  p384_montjmixadd_unequal_spec_generated aapcs64_call.mixadd
/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p384SigningSec1 witnesses rind.aarch64.p384_signing_sec1_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok ()]; additional axioms: [rind.aarch64.aapcs64_call.vgp384] and bv_decide's -/
#guard_msgs in
#bv_witness p384_signing_sec1_panic_free using discharge_witness_p384SigningSec1 with [rind.aarch64.aapcs64_call.vgp384]
#bv_axioms p384_signing_sec1_panic_free bignum_add_p384_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_p384_spec_generated
  bignum_eq_spec_generated bignum_inv_p384_spec_generated bignum_mod_n384_spec_generated
  bignum_montmul_p384_spec_generated bignum_montsqr_p384_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p384_spec_generated
  bignum_tomont_p384_spec_generated p384_montjdouble_spec_generated
  p384_montjmixadd_unequal_spec_generated aapcs64_call.mixadd
/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_p384SigningScalar witnesses rind.aarch64.p384_signing_scalar_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok ()]; additional axioms: [rind.aarch64.aapcs64_call.vgp384] and bv_decide's -/
#guard_msgs in
#bv_witness p384_signing_scalar_panic_free using discharge_witness_p384SigningScalar with [
    rind.aarch64.aapcs64_call.vgp384]
#bv_axioms p384_signing_scalar_panic_free bignum_add_p384_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_p384_spec_generated
  bignum_eq_spec_generated bignum_inv_p384_spec_generated bignum_mod_n384_spec_generated
  bignum_montmul_p384_spec_generated bignum_montsqr_p384_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p384_spec_generated
  bignum_tomont_p384_spec_generated p384_montjdouble_spec_generated
  p384_montjmixadd_unequal_spec_generated aapcs64_call.mixadd
/-- info: rind.aarch64.witness.p521SigningPkcs8 witnesses rind.aarch64.p521_signing_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p521_signing_pkcs8_panic_free using witness.p521SigningPkcs8
#bv_axioms p521_signing_pkcs8_panic_free bignum_add_p521_spec_generated bignum_eq_spec_generated
  bignum_inv_p521_spec_generated bignum_mod_n521_spec_generated bignum_mul_p521_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p521_spec_generated bignum_sqr_p521_spec_generated
  p521_jdouble_spec_generated p521_jmixadd_spec_generated aapcs64_call.pointselect
/-- info: rind.aarch64.witness.p521SigningSec1 witnesses rind.aarch64.p521_signing_sec1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p521_signing_sec1_panic_free using witness.p521SigningSec1
#bv_axioms p521_signing_sec1_panic_free bignum_add_p521_spec_generated bignum_eq_spec_generated
  bignum_inv_p521_spec_generated bignum_mod_n521_spec_generated bignum_mul_p521_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p521_spec_generated bignum_sqr_p521_spec_generated
  p521_jdouble_spec_generated p521_jmixadd_spec_generated aapcs64_call.pointselect
/-- info: rind.aarch64.witness.p521SigningScalar witnesses rind.aarch64.p521_signing_scalar_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p521_signing_scalar_panic_free using witness.p521SigningScalar
#bv_axioms p521_signing_scalar_panic_free bignum_add_p521_spec_generated bignum_eq_spec_generated
  bignum_inv_p521_spec_generated bignum_mod_n521_spec_generated bignum_mul_p521_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p521_spec_generated bignum_sqr_p521_spec_generated
  p521_jdouble_spec_generated p521_jmixadd_spec_generated aapcs64_call.pointselect
/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_ecdsaSigningPkcs8 witnesses rind.aarch64.ecdsa_signing_pkcs8_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok
     ()]; additional axioms: [rind.aarch64.aapcs64_call.vgp256, rind.aarch64.aapcs64_call.vgp384] and bv_decide's -/
#guard_msgs in
#bv_witness ecdsa_signing_pkcs8_panic_free using discharge_witness_ecdsaSigningPkcs8 with [
    rind.aarch64.aapcs64_call.vgp256, rind.aarch64.aapcs64_call.vgp384]
#bv_axioms ecdsa_signing_pkcs8_panic_free bignum_add_p256_spec_generated
  bignum_add_p384_spec_generated bignum_add_p521_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_p256_spec_generated
  bignum_demont_p384_spec_generated bignum_eq_spec_generated bignum_inv_p384_spec_generated
  bignum_inv_p521_spec_generated bignum_mod_n256_spec_generated bignum_mod_n384_spec_generated
  bignum_mod_n521_spec_generated bignum_montmul_p256_spec_generated
  bignum_montmul_p384_spec_generated bignum_montsqr_p256_spec_generated
  bignum_montsqr_p384_spec_generated bignum_mul_p521_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p384_spec_generated bignum_neg_p521_spec_generated
  bignum_sqr_p521_spec_generated bignum_tomont_p256_spec_generated bignum_tomont_p384_spec_generated
  p256_scalarmulbase_spec_generated p384_montjdouble_spec_generated
  p384_montjmixadd_unequal_spec_generated p521_jdouble_spec_generated p521_jmixadd_spec_generated
  aapcs64_call.mixadd aapcs64_call.pointselect
/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_ecdsaSigningSec1 witnesses rind.aarch64.ecdsa_signing_sec1_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok
     ()]; additional axioms: [rind.aarch64.aapcs64_call.vgp256, rind.aarch64.aapcs64_call.vgp384] and bv_decide's -/
#guard_msgs in
#bv_witness ecdsa_signing_sec1_panic_free using discharge_witness_ecdsaSigningSec1 with [
    rind.aarch64.aapcs64_call.vgp256, rind.aarch64.aapcs64_call.vgp384]
#bv_axioms ecdsa_signing_sec1_panic_free bignum_add_p256_spec_generated
  bignum_add_p384_spec_generated bignum_add_p521_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_p256_spec_generated
  bignum_demont_p384_spec_generated bignum_eq_spec_generated bignum_inv_p384_spec_generated
  bignum_inv_p521_spec_generated bignum_mod_n256_spec_generated bignum_mod_n384_spec_generated
  bignum_mod_n521_spec_generated bignum_montmul_p256_spec_generated
  bignum_montmul_p384_spec_generated bignum_montsqr_p256_spec_generated
  bignum_montsqr_p384_spec_generated bignum_mul_p521_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p384_spec_generated bignum_neg_p521_spec_generated
  bignum_sqr_p521_spec_generated bignum_tomont_p256_spec_generated bignum_tomont_p384_spec_generated
  p256_scalarmulbase_spec_generated p384_montjdouble_spec_generated
  p384_montjmixadd_unequal_spec_generated p521_jdouble_spec_generated p521_jmixadd_spec_generated
  aapcs64_call.mixadd aapcs64_call.pointselect
/-- info: _private.Rind.Aarch64.Axioms.0.discharge_witness_ecdsaSigningScalar witnesses rind.aarch64.ecdsa_signing_scalar_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok
     ()]; additional axioms: [rind.aarch64.aapcs64_call.vgp256, rind.aarch64.aapcs64_call.vgp384] and bv_decide's -/
#guard_msgs in
#bv_witness ecdsa_signing_scalar_panic_free using discharge_witness_ecdsaSigningScalar with [
    rind.aarch64.aapcs64_call.vgp256, rind.aarch64.aapcs64_call.vgp384]
#bv_axioms ecdsa_signing_scalar_panic_free bignum_add_p256_spec_generated
  bignum_add_p384_spec_generated bignum_add_p521_spec_generated
  bignum_copy_row_from_table_unchecked_spec_generated bignum_demont_p256_spec_generated
  bignum_demont_p384_spec_generated bignum_eq_spec_generated bignum_inv_p384_spec_generated
  bignum_inv_p521_spec_generated bignum_mod_n256_spec_generated bignum_mod_n384_spec_generated
  bignum_mod_n521_spec_generated bignum_montmul_p256_spec_generated
  bignum_montmul_p384_spec_generated bignum_montsqr_p256_spec_generated
  bignum_montsqr_p384_spec_generated bignum_mul_p521_spec_generated
  bignum_mux_unchecked_spec_generated bignum_neg_p384_spec_generated bignum_neg_p521_spec_generated
  bignum_sqr_p521_spec_generated bignum_tomont_p256_spec_generated bignum_tomont_p384_spec_generated
  p256_scalarmulbase_spec_generated p384_montjdouble_spec_generated
  p384_montjmixadd_unequal_spec_generated p521_jdouble_spec_generated p521_jmixadd_spec_generated
  aapcs64_call.mixadd aapcs64_call.pointselect
