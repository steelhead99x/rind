module
public import Rind.Portable.Md5
public import Rind.Portable.Sha512
public import Rind.Portable.Pbkdf2
public import Rind.Portable.ChaCha20
public import Rind.Portable.Sha3
public import Rind.Portable.MlKem
public import Rind.Portable.PanicFree
@[expose] public section
open rind.portable

/-!
The axioms each theorem rests on: Lean's own, and nothing else. The SHA-2
block functions are proven here; `RunsSha512` and `Sha256Blocks`, hypotheses
of the SHA-512 family's theorems and of HMAC's, HKDF's, and PBKDF2's, state
only their entry checks. The compares behind HMAC's and PBKDF2's `verify`
and ChaCha20's rounds are proven here too, as is the SHA-3 sponge down to
its Keccak-f. ML-KEM uses that sponge and the same compares. Its two VG
probes return no token on every input, including for ML-KEM-768. RSA
verification's word routines and Montgomery products stay parked in
`proofs/parked/Rind/Portable/` until the four-product `mul_add` is proved.
MD5's digest API rests on no axiom, only on `Rind.Hide`'s hand model of
the optimiser barrier its steps run; `RunsMd5`, its hypothesis, states only
its entry checks.
A change here is a change to the trust base.
-/

/-- info: 'rind.portable.sha512_family_digest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha512_family_digest

/-- info: 'rind.portable.sha512_family_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha512_family_context

/-- info: 'rind.portable.key_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms key_new_spec

/-- info: 'rind.portable.sign_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sign_spec

/-- info: 'rind.portable.verify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verify_spec

/-- info: 'rind.portable.context_with_key_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms context_with_key_spec

/-- info: 'rind.portable.context_update_spec'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms context_update_spec'

/-- info: 'rind.portable.context_sign_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms context_sign_spec

/-- info: 'rind.portable.kdf.salt_extract_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kdf.salt_extract_spec

/-- info: 'rind.portable.kdf.prk_fill_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kdf.prk_fill_spec

/-- info: 'rind.portable.kdf.hkdf_fill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kdf.hkdf_fill

/-- info: 'rind.portable.kdf.prk_new_fill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kdf.prk_new_fill

/-- info: 'rind.portable.kdf.derive_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kdf.derive_spec

/-- info: 'rind.portable.kdf.verify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kdf.verify_spec

/-- info: 'rind.portable.chacha20_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_new

/-- info: 'rind.portable.chacha20_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_mask

/-- info: 'rind.portable.sha3_family_digest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha3_family_digest

/-- info: 'rind.portable.sha3_family_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha3_family_context

/-- info: 'rind.portable.sha3Family_fips202' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha3Family_fips202

/-- info: 'rind.portable.sponge_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sponge_new_spec

/-- info: 'rind.portable.sponge_absorb_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sponge_absorb_spec

/-- info: 'rind.portable.sponge_finish_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sponge_finish_spec

/-- info: 'rind.portable.squeezing_squeeze_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms squeezing_squeeze_spec

/-- info: 'rind.portable.shake128x4_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shake128x4_new_spec

/-- info: 'rind.portable.shake128x4_squeeze_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shake128x4_squeeze_spec

/-- info: 'rind.portable.shake256_batch_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shake256_batch_spec

/-- info: 'rind.portable.MlKemApi.portable_dispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.portable_dispatch

/-- info: 'rind.portable.MlKemApi.from_seed_fips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.from_seed_fips

/-- info: 'rind.portable.MlKemApi.generate_fips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.generate_fips

/-- info: 'rind.portable.MlKemApi.new_fips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.new_fips

/-- info: 'rind.portable.MlKemApi.decapsulate_fips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.decapsulate_fips

/-- info: 'rind.portable.MlKemApi.encapsulation_key_new_fips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.encapsulation_key_new_fips

/-- info: 'rind.portable.MlKemApi.encapsulate_fips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.encapsulate_fips

/-- info: 'rind.portable.MlKemApi.message_encapsulate_fips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.message_encapsulate_fips

/-- info: 'rind.portable.MlKemApi.to_bytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.to_bytes_spec

/-- info: 'rind.portable.MlKemApi.to_seed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.to_seed_spec

/-- info: 'rind.portable.MlKemApi.public_key_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.public_key_spec

/-- info: 'rind.portable.MlKemApi.encapsulation_key_as_ref_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.encapsulation_key_as_ref_spec

/-- info: 'rind.portable.MlKemApi.ciphertext_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.ciphertext_new_spec

/-- info: 'rind.portable.MlKemApi.ciphertext_as_ref_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.ciphertext_as_ref_spec

/-- info: 'rind.portable.MlKemApi.shared_secret_as_ref_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.shared_secret_as_ref_spec

/-- info: 'rind.portable.md5_digest_api_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms md5_digest_api_spec

/-- info: 'rind.portable.md5_context_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms md5_context_spec
