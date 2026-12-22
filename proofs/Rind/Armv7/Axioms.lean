module
public import Rind.Armv7.Md5
public import Rind.Armv7.ChaCha20
public import Rind.Armv7.ChaCha20Api
public import Rind.Armv7.ChaCha20Cipher
public import Rind.Armv7.ChaCha20Poly1305Api
public import Rind.Armv7.ChaCha20Poly1305
public import Rind.Armv7.XChaCha20Poly1305
public import Rind.Armv7.HaclPoly1305Buffer
public import Rind.Armv7.X25519
public import Rind.Armv7.Ed25519
public import Rind.Armv7.PanicFree
public import Rind.Armv7.AesNohwKey
public import Rind.Armv7.AesModes
public import Rind.Armv7.GcmKey
public import Rind.Armv7.GhashNeon
public import Rind.Armv7.DigestApi
public import Rind.Armv7.HmacApi
public import Rind.Armv7.Poly1305Mac
@[expose] public section
open rind.armv7

/-!
The axioms each theorem rests on, beyond Lean's own. X25519's and
Ed25519's rest on `Rind.Armv7.Dalek`'s restatements of Beneficial AI
Foundation's theorems about the curve25519-dalek functions they call,
X25519's agreement on `Rind.Armv7.Curve25519`'s restatement of the HOL Light
proof of BoringSSL's NEON ladder too, and Ed25519's on
`Rind.Armv7.Sha512Entry`'s of aws-lc's integer and NEON SHA-512 routines. The SHA-1
dispatch rests on `Rind.Armv7.Sha1Entry`'s restatements of
`SHA1_BLOCK_DATA_ORDER_HW_SUBROUTINE_CORRECT`, `_NEON_`, and `_NOHW_`, and the
SHA-256 dispatch on `Rind.Armv7.Sha256Entry`'s of
`SHA256_BLOCK_DATA_ORDER_HW_SUBROUTINE_CORRECT`, `_NEON_`, and `_NOHW_`.
The public digest proofs use the same restatements, and HMAC's over SHA-1
and SHA-256 use both hashes', its `verify` the constant-time compares' too.
The AES and GHASH
axioms are below.
MD5's digest API rests on no axiom, only on `Rind.Hide`'s hand model of
the optimiser barrier its steps run; `RunsMd5`, its hypothesis, states only
its entry checks.
A change here is a change to the trust base.
-/

/-- info: 'rind.armv7.chacha20_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_new

/-- info: 'rind.armv7.chacha20_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_mask

/-- info: 'rind.armv7.chacha.ctr32_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 chacha.neon_spec,
 chacha.nohw_spec] -/
#guard_msgs in
#print axioms chacha.ctr32_spec

/-- info: 'rind.armv7.chacha.cipher_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 chacha.neon_spec,
 chacha.nohw_spec] -/
#guard_msgs in
#print axioms chacha.cipher_spec

/-- info: 'rind.armv7.chacha.cipher_otk_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 chacha.neon_spec,
 chacha.nohw_spec] -/
#guard_msgs in
#print axioms chacha.cipher_otk_spec

/-- info: 'rind.armv7.chacha20poly1305.check_counter_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20poly1305.check_counter_spec

/-- info: 'rind.armv7.hacl.mac_after_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hacl.mac_after_blocks

/-- info: 'rind.armv7.sha1_compress_blocks_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha1_block_data_order_hw_spec,
 sha1_block_data_order_neon_spec,
 sha1_block_data_order_nohw_spec] -/
#guard_msgs in
#print axioms sha1_compress_blocks_spec

/-- info: 'rind.armv7.sha1_hashSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha1_block_data_order_hw_spec,
 sha1_block_data_order_neon_spec,
 sha1_block_data_order_nohw_spec] -/
#guard_msgs in
#print axioms sha1_hashSpec

/-- info: 'rind.armv7.sha1_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha1_block_data_order_hw_spec,
 sha1_block_data_order_neon_spec,
 sha1_block_data_order_nohw_spec] -/
#guard_msgs in
#print axioms sha1_context

/-- info: 'rind.armv7.sha256_compress_blocks_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha256_block_data_order_hw_spec,
 sha256_block_data_order_neon_spec,
 sha256_block_data_order_nohw_spec] -/
#guard_msgs in
#print axioms sha256_compress_blocks_spec

/-- info: 'rind.armv7.sha256_hashSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha256_block_data_order_hw_spec,
 sha256_block_data_order_neon_spec,
 sha256_block_data_order_nohw_spec] -/
#guard_msgs in
#print axioms sha256_hashSpec

/-- info: 'rind.armv7.sha256_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha256_block_data_order_hw_spec,
 sha256_block_data_order_neon_spec,
 sha256_block_data_order_nohw_spec] -/
#guard_msgs in
#print axioms sha256_context

/-- info: 'rind.armv7.hmac_sha1_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha1_block_data_order_hw_spec,
 sha1_block_data_order_neon_spec,
 sha1_block_data_order_nohw_spec] -/
#guard_msgs in
#print axioms hmac_sha1_sign

/-- info: 'rind.armv7.hmac_sha256_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha256_block_data_order_hw_spec,
 sha256_block_data_order_neon_spec,
 sha256_block_data_order_nohw_spec] -/
#guard_msgs in
#print axioms hmac_sha256_sign

/-- info: 'rind.armv7.key_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha1_block_data_order_hw_spec,
 sha1_block_data_order_neon_spec,
 sha1_block_data_order_nohw_spec,
 sha256_block_data_order_hw_spec,
 sha256_block_data_order_neon_spec,
 sha256_block_data_order_nohw_spec] -/
#guard_msgs in
#print axioms key_new_spec

/-- info: 'rind.armv7.sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha1_block_data_order_hw_spec,
 sha1_block_data_order_neon_spec,
 sha1_block_data_order_nohw_spec,
 sha256_block_data_order_hw_spec,
 sha256_block_data_order_neon_spec,
 sha256_block_data_order_nohw_spec] -/
#guard_msgs in
#print axioms sign_spec

/-- info: 'rind.armv7.context_with_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha1_block_data_order_hw_spec,
 sha1_block_data_order_neon_spec,
 sha1_block_data_order_nohw_spec,
 sha256_block_data_order_hw_spec,
 sha256_block_data_order_neon_spec,
 sha256_block_data_order_nohw_spec] -/
#guard_msgs in
#print axioms context_with_key_spec

/-- info: 'rind.armv7.context_update_spec'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha1_block_data_order_hw_spec,
 sha1_block_data_order_neon_spec,
 sha1_block_data_order_nohw_spec,
 sha256_block_data_order_hw_spec,
 sha256_block_data_order_neon_spec,
 sha256_block_data_order_nohw_spec] -/
#guard_msgs in
#print axioms context_update_spec'

/-- info: 'rind.armv7.context_sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha1_block_data_order_hw_spec,
 sha1_block_data_order_neon_spec,
 sha1_block_data_order_nohw_spec,
 sha256_block_data_order_hw_spec,
 sha256_block_data_order_neon_spec,
 sha256_block_data_order_nohw_spec] -/
#guard_msgs in
#print axioms context_sign_spec

/-- info: 'rind.armv7.stream_clone_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha1_block_data_order_hw_spec,
 sha1_block_data_order_neon_spec,
 sha1_block_data_order_nohw_spec,
 sha256_block_data_order_hw_spec,
 sha256_block_data_order_neon_spec,
 sha256_block_data_order_nohw_spec] -/
#guard_msgs in
#print axioms stream_clone_spec

/-- info: 'rind.armv7.hmac_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha1_block_data_order_hw_spec,
 sha1_block_data_order_neon_spec,
 sha1_block_data_order_nohw_spec,
 sha256_block_data_order_hw_spec,
 sha256_block_data_order_neon_spec,
 sha256_block_data_order_nohw_spec] -/
#guard_msgs in
#print axioms hmac_sign

/-- info: 'rind.armv7.verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha1_block_data_order_hw_spec,
 sha1_block_data_order_neon_spec,
 sha1_block_data_order_nohw_spec,
 sha256_block_data_order_hw_spec,
 sha256_block_data_order_neon_spec,
 sha256_block_data_order_nohw_spec] -/
#guard_msgs in
#print axioms verify_spec

/-- info: 'rind.armv7.x25519_generate' depends on axioms: [propext, Classical.choice, Quot.sound, dalek_mul_base_clamped_spec] -/
#guard_msgs in
#print axioms x25519_generate

/-- info: 'rind.armv7.x25519_from_scalar' depends on axioms: [propext, Classical.choice, Quot.sound, dalek_mul_base_clamped_spec] -/
#guard_msgs in
#print axioms x25519_from_scalar

/-- info: 'rind.armv7.x25519_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms x25519_public_key

/-- info: 'rind.armv7.x25519_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 dalek_mul_clamped_spec,
 ladder_neon_spec_generated] -/
#guard_msgs in
#print axioms x25519_agree

/-- info: 'rind.armv7.x25519_shared_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms x25519_shared_secret

/-- info: 'rind.armv7.ed25519_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 dalek_compress_spec,
 dalek_from_bytes_mod_order_spec,
 dalek_mul_base_spec,
 sha512_block_data_order_neon_spec,
 sha512_block_data_order_nohw_spec] -/
#guard_msgs in
#print axioms ed25519_generate

/-- info: 'rind.armv7.ed25519_from_seed_and_public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 dalek_compress_spec,
 dalek_from_bytes_mod_order_spec,
 dalek_mul_base_spec,
 sha512_block_data_order_neon_spec,
 sha512_block_data_order_nohw_spec] -/
#guard_msgs in
#print axioms ed25519_from_seed_and_public_key

/-- info: 'rind.armv7.ed25519_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 dalek_compress_spec,
 dalek_from_bytes_mod_order_wide_spec,
 dalek_mul_base_spec,
 dalek_scalar_add_spec,
 dalek_scalar_mul_spec,
 sha512_block_data_order_neon_spec,
 sha512_block_data_order_nohw_spec] -/
#guard_msgs in
#print axioms ed25519_sign

/-- info: 'rind.armv7.ed25519_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ed25519_key_pair_public_key

/-- info: 'rind.armv7.ed25519_key_pair_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 dalek_compress_spec,
 dalek_from_bytes_mod_order_wide_spec,
 dalek_from_canonical_bytes_spec,
 dalek_neg_spec,
 dalek_vartime_double_scalar_mul_basepoint_spec,
 sha512_block_data_order_neon_spec,
 sha512_block_data_order_nohw_spec] -/
#guard_msgs in
#print axioms ed25519_key_pair_verify

/-- info: 'rind.armv7.ed25519_public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 dalek_compress_spec,
 dalek_decompress_spec,
 dalek_from_bytes_mod_order_wide_spec,
 dalek_from_canonical_bytes_spec,
 dalek_neg_spec,
 dalek_vartime_double_scalar_mul_basepoint_spec,
 sha512_block_data_order_neon_spec,
 sha512_block_data_order_nohw_spec] -/
#guard_msgs in
#print axioms ed25519_public_key_new

/-!
The bitsliced AES's theorems rest on Lean's own axioms and on the ones
`bv_decide` adds, one a call: each states that Lean's compiled LRAT checker
accepted a SAT solver's certificate for one bit-vector identity of the S-box
circuit, a round step, a key schedule step, the batch layout, or a counter or
GHASH step. `#bv_axioms` fails on any other but the ones it names after the
theorem: AES-GCM's tag check also rests on the axioms
`Rind.Armv7.Generated.HolLight` generates from rind's HOL Light proofs of
its constant-time compares. So do
the AEAD API's and the custom-IV key's theorems above `AesGcm`. `AesGcm::new`
and the theorems that key through it also rest on the crypto extension's and
NEON's axioms below.
-/

open Lean Elab Command in
/-- Fails unless the theorem rests only on Lean's axioms, `bv_decide`'s, and
the ones named after it. -/
elab "#bv_axioms " id:ident extra:ident* : command => do
  let thm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let allowed ← liftCoreM <| extra.toList.mapM realizeGlobalConstNoOverloadWithInfo
  let axs ← liftCoreM <| collectAxioms thm
  let other := axs.filter fun a =>
    a != ``propext && a != ``Classical.choice && a != ``Quot.sound && !allowed.contains a &&
      (a.toString.splitOn "._native.bv_decide.ax_").length != 2
  unless other.isEmpty do throwError "{thm} depends on axioms: {other}"

#bv_axioms sha256_context_new
#bv_axioms sha256_digest sha256_block_data_order_hw_spec sha256_block_data_order_neon_spec sha256_block_data_order_nohw_spec
#bv_axioms sha256_context_update sha256_block_data_order_hw_spec sha256_block_data_order_neon_spec sha256_block_data_order_nohw_spec
#bv_axioms sha256_context_finish sha256_block_data_order_hw_spec sha256_block_data_order_neon_spec sha256_block_data_order_nohw_spec
#bv_axioms sha256_context sha256_block_data_order_hw_spec sha256_block_data_order_neon_spec sha256_block_data_order_nohw_spec

#bv_axioms encrypt_batch_spec
#bv_axioms encrypt_block_spec
#bv_axioms new_schedule_spec
#bv_axioms schedule_encrypt_block
#bv_axioms aes_gcm_new_spec aes_hw_key_new_spec aes_hw_encrypt_block_spec aes_hw_ctr32_spec ghashv8_table_new_spec
  ghashv8_table_ghash_spec neon_key_new_spec neon_encrypt_block_spec neon_ctr32_bsaes_spec
  neon_ctr32_vpaes_spec neon_table_new_spec neon_table_ghash_spec
#bv_axioms aes_gcm_encrypt_spec
#bv_axioms aes_gcm_decrypt_spec ct_compare_16_spec_generated ct_compare_bytes_spec_generated
#bv_axioms aes_gcm_encrypt_any_spec
#bv_axioms aes_gcm_decrypt_any_spec ct_compare_16_spec_generated ct_compare_bytes_spec_generated
#bv_axioms aes_gcm_new aes_hw_key_new_spec aes_hw_encrypt_block_spec aes_hw_ctr32_spec ghashv8_table_new_spec
  ghashv8_table_ghash_spec neon_key_new_spec neon_encrypt_block_spec neon_ctr32_bsaes_spec
  neon_ctr32_vpaes_spec neon_table_new_spec neon_table_ghash_spec
#bv_axioms aes_gcm_seal
#bv_axioms aes_gcm_seal_append_tag
#bv_axioms aes_gcm_open_separate_tag ct_compare_16_spec_generated ct_compare_bytes_spec_generated
#bv_axioms aes_gcm_open ct_compare_16_spec_generated ct_compare_bytes_spec_generated
#bv_axioms gcm_key_new aes_hw_key_new_spec aes_hw_encrypt_block_spec aes_hw_ctr32_spec ghashv8_table_new_spec
  ghashv8_table_ghash_spec neon_key_new_spec neon_encrypt_block_spec neon_ctr32_bsaes_spec
  neon_ctr32_vpaes_spec neon_table_new_spec neon_table_ghash_spec
#bv_axioms gcm_key_seal
#bv_axioms gcm_key_seal_append_tag
#bv_axioms gcm_key_open_separate_tag ct_compare_16_spec_generated ct_compare_bytes_spec_generated
#bv_axioms gcm_key_open ct_compare_16_spec_generated ct_compare_bytes_spec_generated

/-!
NEON GHASH's theorems also rest on `Rind.Armv7.GhashNeon`'s restatements of
rind's HOL Light proofs of `gcm_init_neon` and `gcm_ghash_neon`.
-/

#bv_axioms neon_ghashFor neon_table_ghash_spec
#bv_axioms neon_new_ghashFor neon_table_new_spec neon_table_ghash_spec

/-!
NEON AES's theorems also rest on `Rind.Armv7.AesNeon`'s restatements of
rind's HOL Light proofs of `vpaes_set_encrypt_key`,
`vpaes_encrypt_key_to_bsaes`, `vpaes_encrypt`, `vpaes_ctr32_encrypt_blocks`,
and `bsaes_ctr32_encrypt_blocks`; the transliterations of their specs are
proven Vale's with none.
-/

#bv_axioms aesFipsCipher_eq
#bv_axioms fipsKeyExpansion_eq
#bv_axioms neon_key_new_vale neon_key_new_spec
#bv_axioms neon_encrypt_block_vale neon_encrypt_block_spec
#bv_axioms neon_ctr32_bsaes_vale neon_ctr32_bsaes_spec
#bv_axioms neon_ctr32_vpaes_vale neon_ctr32_vpaes_spec
#bv_axioms bsaes_blocks_spec
#bv_axioms vpaes_add32_spec
#bv_axioms neon_ctr32_vale neon_ctr32_bsaes_spec neon_ctr32_vpaes_spec
#bv_axioms neon_partsFor neon_encrypt_block_spec neon_ctr32_bsaes_spec neon_ctr32_vpaes_spec neon_table_ghash_spec
#bv_axioms neon_new_spec neon_key_new_spec neon_encrypt_block_spec neon_table_new_spec neon_table_ghash_spec

/-!
The crypto extension's AES and GHASH theorems also rest on `Rind.Armv7.AesHw`'s
and `Rind.Armv7.GhashV8`'s restatements of rind's HOL Light proofs of
`aes_hw_set_encrypt_key`, `aes_hw_encrypt`, `aes_hw_ctr32_encrypt_blocks`,
`gcm_init_v8`, and `gcm_ghash_v8`; the transliterations of their specs are
proven Vale's with none.
-/

#bv_axioms aesv8Encrypt_eq
#bv_axioms aesv8KeySchedule_eq
#bv_axioms aesv8Decrypt_eq
#bv_axioms aesv8DecKeySchedule_eq
#bv_axioms aesv8Decrypt_schedule_eq
#bv_axioms aesCtr32Block_rev
#bv_axioms aes_hw_key_new_vale aes_hw_key_new_spec
#bv_axioms aes_hw_encrypt_block_vale aes_hw_encrypt_block_spec
#bv_axioms aes_hw_ctr32_vale aes_hw_ctr32_spec
#bv_axioms arm_partsFor
#bv_axioms hw_ghashFor ghashv8_table_ghash_spec
#bv_axioms hw_partsFor aes_hw_encrypt_block_spec aes_hw_ctr32_spec ghashv8_table_ghash_spec
#bv_axioms hw_new_spec aes_hw_key_new_spec aes_hw_encrypt_block_spec ghashv8_table_new_spec

/-! The AES block and modes APIs compose the same crypto-extension and NEON
contracts with the crypto extension's decryption schedule, inverse block
cipher, and CBC contracts. NEON's CBC encryption is its translated loop over
the block contract, and `ctr_blocks_spec` takes the key's counter mode as a
premise. -/
#bv_axioms aes_new aes_hw_key_new_spec neon_key_new_spec
#bv_axioms aes_encrypt_block aes_hw_encrypt_block_spec neon_encrypt_block_spec
#bv_axioms aes_header_new aes_hw_key_new_spec neon_key_new_spec
#bv_axioms aes_header_mask aes_hw_encrypt_block_spec neon_encrypt_block_spec
#bv_axioms mode_key_new aes_hw_key_new_spec neon_key_new_spec
#bv_axioms mode_dec_key_new aes_hw_dec_key_new_spec
#bv_axioms mode_decrypt_block aes_hw_decrypt_block_spec
#bv_axioms aes_hw_dec_key_new_vale aes_hw_dec_key_new_spec
#bv_axioms aes_hw_decrypt_block_vale aes_hw_decrypt_block_spec
#bv_axioms ctr_blocks_spec
#bv_axioms aes_ctr_apply_spec aes_hw_ctr32_spec neon_ctr32_bsaes_spec neon_ctr32_vpaes_spec
#bv_axioms neon_cbc_encrypt_vale neon_encrypt_block_spec
#bv_axioms aes_cbc_encrypt_spec aes_hw_cbc_encrypt_spec neon_encrypt_block_spec
#bv_axioms aes_cbc_decrypt_spec aes_hw_cbc_decrypt_spec

/-! The constructor, streaming updates, and finalizer use the armv7 HOL
Light contracts for the two assembly routines, including the in-place
add-multiply and its separate-output squaring call. -/
#bv_axioms poly1305.mac_spec poly1305.square_spec poly1305.addmulmod_spec poly1305.neon2_blocks_spec

/-! HACL*'s streaming Poly1305, which runs without NEON, rests on no other
axiom. ChaCha20-Poly1305's API theorems also rest on the HOL Light contracts
of `ChaCha20_ctr32_nohw` and `ChaCha20_ctr32_neon` and, through the NEON branch
of `Poly1305::new`, on the NEON Poly1305 contracts above; opening also rests on
the constant-time compares'. -/
#bv_axioms hacl.new_spec
#bv_axioms hacl.add_bytes_spec
#bv_axioms hacl.finish_spec
#bv_axioms chacha20poly1305.chacha20_poly1305_new
#bv_axioms chacha20poly1305.chacha20_poly1305_seal chacha.nohw_spec chacha.neon_spec poly1305.square_spec poly1305.addmulmod_spec
  poly1305.neon2_blocks_spec
#bv_axioms chacha20poly1305.chacha20_poly1305_seal_append_tag chacha.nohw_spec chacha.neon_spec poly1305.square_spec
  poly1305.addmulmod_spec poly1305.neon2_blocks_spec
#bv_axioms chacha20poly1305.chacha20_poly1305_open_separate_tag chacha.nohw_spec chacha.neon_spec poly1305.square_spec
  poly1305.addmulmod_spec poly1305.neon2_blocks_spec ct_compare_16_spec_generated ct_compare_bytes_spec_generated
#bv_axioms chacha20poly1305.chacha20_poly1305_open chacha.nohw_spec chacha.neon_spec poly1305.square_spec poly1305.addmulmod_spec
  poly1305.neon2_blocks_spec ct_compare_16_spec_generated ct_compare_bytes_spec_generated

/-! `cipher::ChaCha20` rests on the two ChaCha20 contracts alone, and
XChaCha20-Poly1305's theorems on what ChaCha20-Poly1305's do: HChaCha20 is
HACL*'s Rust, proven with no axiom. -/
#bv_axioms chacha.apply_keystream_spec chacha.nohw_spec chacha.neon_spec
#bv_axioms chacha.hchacha20_spec
#bv_axioms chacha20poly1305.randomized_nonce_key_new
#bv_axioms chacha20poly1305.randomized_nonce_key_seal_append_tag chacha.nohw_spec chacha.neon_spec
  poly1305.square_spec poly1305.addmulmod_spec poly1305.neon2_blocks_spec
#bv_axioms chacha20poly1305.randomized_nonce_key_seal_append_tag_vec chacha.nohw_spec chacha.neon_spec
  poly1305.square_spec poly1305.addmulmod_spec poly1305.neon2_blocks_spec
#bv_axioms chacha20poly1305.randomized_nonce_key_open chacha.nohw_spec chacha.neon_spec poly1305.square_spec
  poly1305.addmulmod_spec poly1305.neon2_blocks_spec ct_compare_16_spec_generated ct_compare_bytes_spec_generated

/-- info: 'rind.armv7.x25519_agree_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 dalek_mul_clamped_spec,
 ladder_neon_spec_generated] -/
#guard_msgs in
#print axioms x25519_agree_panic_free

/-- info: 'rind.armv7.ed25519_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 dalek_compress_spec,
 dalek_decompress_spec,
 dalek_from_bytes_mod_order_wide_spec,
 dalek_from_canonical_bytes_spec,
 dalek_neg_spec,
 dalek_vartime_double_scalar_mul_basepoint_spec,
 sha512_block_data_order_neon_spec,
 sha512_block_data_order_nohw_spec] -/
#guard_msgs in
#print axioms ed25519_verify_panic_free

/-- info: 'rind.armv7.aes_gcm_open_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 _private.Rind.Armv7.AesGcm.0.rind.armv7.add32_bv._native.bv_decide.ax_1_5] -/
#guard_msgs in
#print axioms aes_gcm_open_panic_free

/-- info: 'rind.armv7.aes_gcm_open_separate_tag_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 _private.Rind.Armv7.AesGcm.0.rind.armv7.add32_bv._native.bv_decide.ax_1_5] -/
#guard_msgs in
#print axioms aes_gcm_open_separate_tag_panic_free

/-- info: 'rind.armv7.gcm_key_open_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 _private.Rind.Armv7.AesGcm.0.rind.armv7.add32_bv._native.bv_decide.ax_1_5] -/
#guard_msgs in
#print axioms gcm_key_open_panic_free

/-- info: 'rind.armv7.gcm_key_open_separate_tag_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 _private.Rind.Armv7.AesGcm.0.rind.armv7.add32_bv._native.bv_decide.ax_1_5] -/
#guard_msgs in
#print axioms gcm_key_open_separate_tag_panic_free

/-- info: 'rind.armv7.chacha20_poly1305_open_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 chacha.neon_spec,
 chacha.nohw_spec,
 poly1305.addmulmod_spec,
 poly1305.neon2_blocks_spec,
 poly1305.square_spec,
 _private.Rind.Armv7.HaclPoly1305Block.0.rind.armv7.hacl.carry_bv._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.HaclPoly1305Block.0.rind.armv7.hacl.eq_mask_bv._native.bv_decide.ax_1_10,
 _private.Rind.Armv7.HaclPoly1305Block.0.rind.armv7.hacl.eq_mask_bv._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.HaclPoly1305Block.0.rind.armv7.hacl.gte_mask_bv._native.bv_decide.ax_1_10,
 _private.Rind.Armv7.HaclPoly1305Block.0.rind.armv7.hacl.gte_mask_bv._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.Poly1305Bytes.0.rind.armv7.poly1305.decode_value._native.bv_decide.ax_1_9,
 _private.Rind.Armv7.Poly1305Bytes.0.rind.armv7.poly1305.mask_val._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.Poly1305Bytes.0.rind.armv7.poly1305.outputWords_join._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.Poly1305Bytes.0.rind.armv7.poly1305.remove_pad_bit._native.bv_decide.ax_1_7,
 _private.Rind.Armv7.Poly1305Bytes.0.rind.armv7.poly1305.select_bound._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.Poly1305Bytes.0.rind.armv7.poly1305.select_packed._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.Poly1305Bytes.0.rind.armv7.poly1305.wordBytes_join._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.Poly1305Key.0.rind.armv7.poly1305.keyWords_spec._native.bv_decide.ax_1_13,
 _private.Rind.Armv7.Poly1305Key.0.rind.armv7.poly1305.keyWords_spec._native.bv_decide.ax_1_8] -/
#guard_msgs in
#print axioms chacha20_poly1305_open_panic_free

/-- info: 'rind.armv7.chacha20_poly1305_open_separate_tag_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 chacha.neon_spec,
 chacha.nohw_spec,
 poly1305.addmulmod_spec,
 poly1305.neon2_blocks_spec,
 poly1305.square_spec,
 _private.Rind.Armv7.HaclPoly1305Block.0.rind.armv7.hacl.carry_bv._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.HaclPoly1305Block.0.rind.armv7.hacl.eq_mask_bv._native.bv_decide.ax_1_10,
 _private.Rind.Armv7.HaclPoly1305Block.0.rind.armv7.hacl.eq_mask_bv._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.HaclPoly1305Block.0.rind.armv7.hacl.gte_mask_bv._native.bv_decide.ax_1_10,
 _private.Rind.Armv7.HaclPoly1305Block.0.rind.armv7.hacl.gte_mask_bv._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.Poly1305Bytes.0.rind.armv7.poly1305.decode_value._native.bv_decide.ax_1_9,
 _private.Rind.Armv7.Poly1305Bytes.0.rind.armv7.poly1305.mask_val._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.Poly1305Bytes.0.rind.armv7.poly1305.outputWords_join._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.Poly1305Bytes.0.rind.armv7.poly1305.remove_pad_bit._native.bv_decide.ax_1_7,
 _private.Rind.Armv7.Poly1305Bytes.0.rind.armv7.poly1305.select_bound._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.Poly1305Bytes.0.rind.armv7.poly1305.select_packed._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.Poly1305Bytes.0.rind.armv7.poly1305.wordBytes_join._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.Poly1305Key.0.rind.armv7.poly1305.keyWords_spec._native.bv_decide.ax_1_13,
 _private.Rind.Armv7.Poly1305Key.0.rind.armv7.poly1305.keyWords_spec._native.bv_decide.ax_1_8] -/
#guard_msgs in
#print axioms chacha20_poly1305_open_separate_tag_panic_free

/-- info: 'rind.armv7.randomized_nonce_key_open_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 chacha.neon_spec,
 chacha.nohw_spec,
 poly1305.addmulmod_spec,
 poly1305.neon2_blocks_spec,
 poly1305.square_spec,
 _private.Rind.Armv7.HaclPoly1305Block.0.rind.armv7.hacl.carry_bv._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.HaclPoly1305Block.0.rind.armv7.hacl.eq_mask_bv._native.bv_decide.ax_1_10,
 _private.Rind.Armv7.HaclPoly1305Block.0.rind.armv7.hacl.eq_mask_bv._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.HaclPoly1305Block.0.rind.armv7.hacl.gte_mask_bv._native.bv_decide.ax_1_10,
 _private.Rind.Armv7.HaclPoly1305Block.0.rind.armv7.hacl.gte_mask_bv._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.Poly1305Bytes.0.rind.armv7.poly1305.decode_value._native.bv_decide.ax_1_9,
 _private.Rind.Armv7.Poly1305Bytes.0.rind.armv7.poly1305.mask_val._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.Poly1305Bytes.0.rind.armv7.poly1305.outputWords_join._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.Poly1305Bytes.0.rind.armv7.poly1305.remove_pad_bit._native.bv_decide.ax_1_7,
 _private.Rind.Armv7.Poly1305Bytes.0.rind.armv7.poly1305.select_bound._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.Poly1305Bytes.0.rind.armv7.poly1305.select_packed._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.Poly1305Bytes.0.rind.armv7.poly1305.wordBytes_join._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.Poly1305Key.0.rind.armv7.poly1305.keyWords_spec._native.bv_decide.ax_1_13,
 _private.Rind.Armv7.Poly1305Key.0.rind.armv7.poly1305.keyWords_spec._native.bv_decide.ax_1_8] -/
#guard_msgs in
#print axioms randomized_nonce_key_open_panic_free

/-- info: 'rind.armv7.md5_digest_api_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms md5_digest_api_spec

/-- info: 'rind.armv7.md5_context_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms md5_context_spec
