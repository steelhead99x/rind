module
import all Rind.FunsExternal
import all Rind.Portable.FunsExternal
import Rind.BvAxioms
-- Inspect the private bv_decide declarations behind the exported proofs.
import all Rind.Aes
import all Rind.AesRoundtrip
import all Rind.Portable.AesGcm
import all Rind.Portable.AesNohw
import all Rind.Portable.AesNohwCtr
import all Rind.Portable.AesNohwKey
import all Rind.Portable.AesNohwLanes
import all Rind.Portable.AesNohwRound
import all Rind.Portable.GhashFold
import all Rind.Portable.GhashNohw
import all Rind.Portable.GhashWide
public import Rind.Portable.AesModesWitnesses
public import Rind.Portable.AesScheduleWitnesses
public import Rind.Portable.KwWitnesses
public import Rind.Portable.GcmWitnesses
public import Rind.Portable.RsaWitnesses
public import Rind.Portable.ChaChaWitnesses
public import Rind.Portable.HashWitnesses
public import Rind.Portable.KdfWitnesses
public import Rind.Portable.MlDsaApiWitnesses
public import Rind.Portable.MlKemApiWitnesses
public import Rind.Portable.Sha3Witnesses
public import Rind.Portable.SlhDsaWitnesses
public import Rind.Portable.X25519Witnesses
public import Rind.Portable.Md5
public import Rind.Portable.Sha512
public import Rind.Portable.Pbkdf2
public import Rind.Portable.ChaCha20
public import Rind.Portable.Sha3
public import Rind.Portable.MlKem
public import Rind.Portable.XWingWitnesses
public import Rind.Portable.RsaDispatch
public import Rind.Portable.PanicFree
public import Rind.Portable.Edwards.Ed25519Witnesses
public import Rind.Portable.Edwards32.Ed25519Witnesses
@[expose] public section
set_option rind.requireWitness true
open rind.portable

/-!
The axioms each theorem rests on: Lean's own, plus BAIF's
RustAx.subtle and RustAx.zeroize for X25519 and its use in X-Wing. The SHA-2
block functions are proven here; `RunsSha512` and `Sha256Blocks`, hypotheses
of the SHA-512 family's theorems and of HMAC's, HKDF's, and PBKDF2's, state
only their entry checks, as `Runs` does for RSA verification's. The compares
behind HMAC's and PBKDF2's `verify` and RSASSA-PSS's, ChaCha20's rounds, and
RSA's word routines and Montgomery products are proven here too, the last
in `rsa2048_mont_products`, which discharges RSA's `MontProducts`, as is the
SHA-3 sponge down to its Keccak-f. ML-KEM uses that sponge and the same
compares. Its two VG probes return no token on every input, including for
ML-KEM-768. ML-DSA uses portable Keccak, the translated polynomial
routines and the same parameter and expansion cache models as x86_64.
SLH-DSA uses the proven SHA-2 and SHA-3 functions, with
quote-checked models of the multilane glue and parameter constants.
MD5's digest API rests on no axiom, only on `Rind.Hide`'s hand model of
the optimiser barrier its steps run; `RunsMd5`, its hypothesis, states only
its entry checks.
Ed25519 also uses BAIF's RustAx.subtle contract. The Edwards families pin
all six signature API theorems for each limb width this target runs.
The bitsliced AES's keys, both block directions, counter mode, and CBC rest
on Lean's own and `bv_decide`'s, as do `cipher::Aes`'s keys, block, CTR, and
CBC APIs above it, key wrap, AES's QUIC header protection, and one-shot
AES-GCM, its integer GHASH included, through `aead::Key` and the custom-IV key;
`RunsAes` and `RunsAesGcm`, their hypotheses, state only their entry checks.
A change here is a change to the trust base.
-/

/-- info: rind.portable.witness.schedule.new witnesses rind.portable.aes_key_new_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes_key_new_spec using witness.schedule.new
#bv_axioms aes_key_new_spec

/-- info: rind.portable.witness.schedule.decNew witnesses rind.portable.aes_dec_key_new_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes_dec_key_new_spec using witness.schedule.decNew
#bv_axioms aes_dec_key_new_spec

/-- info: rind.portable.witness.schedule.encrypt witnesses rind.portable.aes_key_encrypt_block_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes_key_encrypt_block_spec using witness.schedule.encrypt
#bv_axioms aes_key_encrypt_block_spec

/-- info: rind.portable.witness.schedule.decrypt witnesses rind.portable.aes_dec_key_decrypt_block_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes_dec_key_decrypt_block_spec using witness.schedule.decrypt
#bv_axioms aes_dec_key_decrypt_block_spec

/-- info: rind.portable.witness.schedule.ctr32 witnesses rind.portable.aes_key_ctr32_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes_key_ctr32_spec using witness.schedule.ctr32
#bv_axioms aes_key_ctr32_spec

/-- info: rind.portable.witness.schedule.cbcEncrypt witnesses rind.portable.aes_key_cbc_encrypt_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes_key_cbc_encrypt_spec using witness.schedule.cbcEncrypt
#bv_axioms aes_key_cbc_encrypt_spec

/-- info: rind.portable.witness.schedule.cbcDecrypt witnesses rind.portable.aes_dec_key_cbc_decrypt_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes_dec_key_cbc_decrypt_spec using witness.schedule.cbcDecrypt
#bv_axioms aes_dec_key_cbc_decrypt_spec

/-- info: rind.portable.aes.witness.expandKey witnesses rind.portable.aes.expand_key_mode_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.expand_key_mode_spec using aes.witness.expandKey
#bv_axioms aes.expand_key_mode_spec

/-- info: rind.portable.aes.witness.decKeyNew witnesses rind.portable.aes.dec_key_new_mode_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.dec_key_new_mode_spec using aes.witness.decKeyNew
#bv_axioms aes.dec_key_new_mode_spec

/-- info: rind.portable.aes.witness.aesNew witnesses rind.portable.aes.aes_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.aes_new using aes.witness.aesNew
#bv_axioms aes.aes_new

/-- info: rind.portable.aes.witness.aesEncrypt witnesses rind.portable.aes.aes_encrypt_block; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.aes_encrypt_block using aes.witness.aesEncrypt
#bv_axioms aes.aes_encrypt_block

/-- info: rind.portable.aes.witness.ctrApply witnesses rind.portable.aes.aes_ctr_apply_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes.aes_ctr_apply_spec using aes.witness.ctrApply
#bv_axioms aes.aes_ctr_apply_spec

/-- info: rind.portable.aes.witness.cbcEncrypt witnesses rind.portable.aes.aes_cbc_encrypt_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes.aes_cbc_encrypt_spec using aes.witness.cbcEncrypt
#bv_axioms aes.aes_cbc_encrypt_spec

/-- info: rind.portable.aes.witness.cbcDecrypt witnesses rind.portable.aes.aes_cbc_decrypt_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes.aes_cbc_decrypt_spec using aes.witness.cbcDecrypt
#bv_axioms aes.aes_cbc_decrypt_spec

/-- info: rind.portable.aes.witness.ctrNew witnesses rind.portable.aes.aes_ctr_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.aes_ctr_new_spec using aes.witness.ctrNew
#bv_axioms aes.aes_ctr_new_spec

/-- info: rind.portable.aes.witness.ctrApi witnesses rind.portable.aes.aes_ctr_apply_keystream_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.aes_ctr_apply_keystream_spec using aes.witness.ctrApi
#bv_axioms aes.aes_ctr_apply_keystream_spec

/-- info: rind.portable.aes.witness.cbcEncNew witnesses rind.portable.aes.aes_cbc_encrypting_key_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.aes_cbc_encrypting_key_new_spec using aes.witness.cbcEncNew
#bv_axioms aes.aes_cbc_encrypting_key_new_spec

/-- info: rind.portable.aes.witness.cbcDecNew witnesses rind.portable.aes.aes_cbc_decrypting_key_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.aes_cbc_decrypting_key_new_spec using aes.witness.cbcDecNew
#bv_axioms aes.aes_cbc_decrypting_key_new_spec

/-- info: rind.portable.aes.witness.cbcEncryptBlocks witnesses rind.portable.aes.aes_cbc_encrypt_blocks_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.aes_cbc_encrypt_blocks_spec using aes.witness.cbcEncryptBlocks
#bv_axioms aes.aes_cbc_encrypt_blocks_spec

/-- info: rind.portable.aes.witness.cbcDecryptBlocks witnesses rind.portable.aes.aes_cbc_decrypt_blocks_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.aes_cbc_decrypt_blocks_spec using aes.witness.cbcDecryptBlocks
#bv_axioms aes.aes_cbc_decrypt_blocks_spec

/-- info: rind.portable.aes.witness.cbcDecryptApi witnesses rind.portable.aes.aes_cbc_decrypting_key_decrypt_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.aes_cbc_decrypting_key_decrypt_spec using aes.witness.cbcDecryptApi
#bv_axioms aes.aes_cbc_decrypting_key_decrypt_spec

/-- info: rind.portable.aes.witness.cbcEncryptVec witnesses rind.portable.aes.aes_cbc_encrypt_vec_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.aes_cbc_encrypt_vec_spec using aes.witness.cbcEncryptVec
#bv_axioms aes.aes_cbc_encrypt_vec_spec

/-- info: rind.portable.aes.witness.kekNew witnesses rind.portable.aes.kek_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.kek_new_spec using aes.witness.kekNew

/-- info: 'rind.portable.aes.kek_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes.kek_new_spec

/-- info: rind.portable.aes.witness.kekWrap witnesses rind.portable.aes.kek_wrap_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.kek_wrap_spec using aes.witness.kekWrap
#bv_axioms aes.kek_wrap_spec

/-- info: rind.portable.aes.witness.kekUnwrap witnesses rind.portable.aes.kek_unwrap_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.kek_unwrap_spec using aes.witness.kekUnwrap
#bv_axioms aes.kek_unwrap_spec

/-- info: rind.portable.aes.witness.kekWrapPadded witnesses rind.portable.aes.kek_wrap_padded_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.kek_wrap_padded_spec using aes.witness.kekWrapPadded
#bv_axioms aes.kek_wrap_padded_spec

/-- info: rind.portable.aes.witness.kekUnwrapPadded witnesses rind.portable.aes.kek_unwrap_padded_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.kek_unwrap_padded_spec using aes.witness.kekUnwrapPadded
#bv_axioms aes.kek_unwrap_padded_spec

/-- info: rind.portable.aes.witness.kekWrapKey witnesses rind.portable.aes.kek_wrap_key_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.kek_wrap_key_spec using aes.witness.kekWrapKey
#bv_axioms aes.kek_wrap_key_spec

/-- info: rind.portable.aes.witness.kekUnwrapKey witnesses rind.portable.aes.kek_unwrap_key_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.kek_unwrap_key_spec using aes.witness.kekUnwrapKey
#bv_axioms aes.kek_unwrap_key_spec

/-- info: rind.portable.aes.witness.kekUnwrapKey witnesses rind.portable.aes.kek_unwrap_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.kek_unwrap_panic_free using aes.witness.kekUnwrapKey
#bv_axioms aes.kek_unwrap_panic_free

/-- info: rind.portable.witness.gcm.gcmNew witnesses rind.portable.aes.aes_gcm_new_spec; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.aes_gcm_new_spec using witness.gcm.gcmNew
#bv_axioms aes.aes_gcm_new_spec

/-- info: rind.portable.witness.gcm.gcmEncrypt witnesses rind.portable.aes.aes_gcm_encrypt_spec; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.aes_gcm_encrypt_spec using witness.gcm.gcmEncrypt
#bv_axioms aes.aes_gcm_encrypt_spec

/-- info: rind.portable.witness.gcm.gcmDecrypt witnesses rind.portable.aes.aes_gcm_decrypt_spec; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.aes_gcm_decrypt_spec using witness.gcm.gcmDecrypt
#bv_axioms aes.aes_gcm_decrypt_spec

/-- info: rind.portable.witness.gcm.gcmEncryptAny witnesses rind.portable.aes.aes_gcm_encrypt_any_spec; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.aes_gcm_encrypt_any_spec using witness.gcm.gcmEncryptAny
#bv_axioms aes.aes_gcm_encrypt_any_spec

/-- info: rind.portable.witness.gcm.gcmDecryptAny witnesses rind.portable.aes.aes_gcm_decrypt_any_spec; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.aes_gcm_decrypt_any_spec using witness.gcm.gcmDecryptAny
#bv_axioms aes.aes_gcm_decrypt_any_spec

/-- info: rind.portable.witness.gcm.keyNew witnesses rind.portable.aes_gcm_new; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes_gcm_new using witness.gcm.keyNew
#bv_axioms aes_gcm_new

/-- info: rind.portable.witness.gcm.keySealer witnesses rind.portable.aes_gcm_sealer; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes_gcm_sealer using witness.gcm.keySealer
#bv_axioms aes_gcm_sealer

/-- info: rind.portable.witness.gcm.keySeal witnesses rind.portable.aes_gcm_seal; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes_gcm_seal using witness.gcm.keySeal
#bv_axioms aes_gcm_seal

/-- info: rind.portable.witness.gcm.keyAppend witnesses rind.portable.aes_gcm_seal_append_tag; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes_gcm_seal_append_tag using witness.gcm.keyAppend
#bv_axioms aes_gcm_seal_append_tag

/-- info: rind.portable.witness.gcm.keyAppendVec witnesses rind.portable.aes_gcm_seal_append_tag_vec; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes_gcm_seal_append_tag_vec using witness.gcm.keyAppendVec
#bv_axioms aes_gcm_seal_append_tag_vec

/-- info: rind.portable.witness.gcm.keyOpenTag witnesses rind.portable.aes_gcm_open_separate_tag; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness aes_gcm_open_separate_tag using witness.gcm.keyOpenTag
#bv_axioms aes_gcm_open_separate_tag

/-- info: rind.portable.witness.gcm.keyOpen witnesses rind.portable.aes_gcm_open; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness aes_gcm_open using witness.gcm.keyOpen
#bv_axioms aes_gcm_open

/-- info: rind.portable.witness.gcm.customNew witnesses rind.portable.gcm_key_new; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness gcm_key_new using witness.gcm.customNew
#bv_axioms gcm_key_new

/-- info: rind.portable.witness.gcm.customSeal witnesses rind.portable.gcm_key_seal; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness gcm_key_seal using witness.gcm.customSeal
#bv_axioms gcm_key_seal

/-- info: rind.portable.witness.gcm.customAppend witnesses rind.portable.gcm_key_seal_append_tag; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness gcm_key_seal_append_tag using witness.gcm.customAppend
#bv_axioms gcm_key_seal_append_tag

/-- info: rind.portable.witness.gcm.customOpenTag witnesses rind.portable.gcm_key_open_separate_tag; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness gcm_key_open_separate_tag using witness.gcm.customOpenTag
#bv_axioms gcm_key_open_separate_tag

/-- info: rind.portable.witness.gcm.customOpen witnesses rind.portable.gcm_key_open; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness gcm_key_open using witness.gcm.customOpen
#bv_axioms gcm_key_open

/-- info: rind.portable.witness.gcm.keyOpenTag witnesses rind.portable.aes_gcm_open_separate_tag_panic_free; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness aes_gcm_open_separate_tag_panic_free using witness.gcm.keyOpenTag
#bv_axioms aes_gcm_open_separate_tag_panic_free

/-- info: rind.portable.witness.gcm.keyOpen witnesses rind.portable.aes_gcm_open_panic_free; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness aes_gcm_open_panic_free using witness.gcm.keyOpen
#bv_axioms aes_gcm_open_panic_free

/-- info: rind.portable.witness.gcm.customOpenTag witnesses rind.portable.gcm_key_open_separate_tag_panic_free; outside facts: [∃
   e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness gcm_key_open_separate_tag_panic_free using witness.gcm.customOpenTag
#bv_axioms gcm_key_open_separate_tag_panic_free

/-- info: rind.portable.witness.gcm.customOpen witnesses rind.portable.gcm_key_open_panic_free; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness gcm_key_open_panic_free using witness.gcm.customOpen
#bv_axioms gcm_key_open_panic_free

/-- info: rind.portable.witness.gcm.headerNew witnesses rind.portable.aes_header_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes_header_new using witness.gcm.headerNew
#bv_axioms aes_header_new

/-- info: rind.portable.witness.gcm.headerMask witnesses rind.portable.aes_header_mask; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes_header_mask using witness.gcm.headerMask
#bv_axioms aes_header_mask

/-- info: rind.portable.witness.dsa.keygen44 witnesses rind.portable.MlDsaKeygen.keygen_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaKeygen.keygen_44 using witness.dsa.keygen44

/-- info: 'rind.portable.MlDsaKeygen.keygen_44' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaKeygen.keygen_44

/-- info: rind.portable.witness.dsa.keygen65 witnesses rind.portable.MlDsaKeygen.keygen_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaKeygen.keygen_65 using witness.dsa.keygen65

/-- info: 'rind.portable.MlDsaKeygen.keygen_65' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaKeygen.keygen_65

/-- info: rind.portable.witness.dsa.keygen87 witnesses rind.portable.MlDsaKeygen.keygen_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaKeygen.keygen_87 using witness.dsa.keygen87

/-- info: 'rind.portable.MlDsaKeygen.keygen_87' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaKeygen.keygen_87

/-- info: rind.portable.witness.dsa.seeded44 witnesses rind.portable.MlDsaKeyPair.from_seed_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_44 using witness.dsa.seeded44

/-- info: 'rind.portable.MlDsaKeyPair.from_seed_44' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_44

/-- info: rind.portable.witness.dsa.seeded65 witnesses rind.portable.MlDsaKeyPair.from_seed_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_65 using witness.dsa.seeded65

/-- info: 'rind.portable.MlDsaKeyPair.from_seed_65' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_65

/-- info: rind.portable.witness.dsa.seeded87 witnesses rind.portable.MlDsaKeyPair.from_seed_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_87 using witness.dsa.seeded87

/-- info: 'rind.portable.MlDsaKeyPair.from_seed_87' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_87

/-- info: rind.portable.witness.dsa.generateExact44 witnesses rind.portable.MlDsaKeyPair.generate_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_44 using witness.dsa.generateExact44

/-- info: 'rind.portable.MlDsaKeyPair.generate_44' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_44

/-- info: rind.portable.witness.dsa.generateExact65 witnesses rind.portable.MlDsaKeyPair.generate_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_65 using witness.dsa.generateExact65

/-- info: 'rind.portable.MlDsaKeyPair.generate_65' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_65

/-- info: rind.portable.witness.dsa.generateExact87 witnesses rind.portable.MlDsaKeyPair.generate_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_87 using witness.dsa.generateExact87

/-- info: 'rind.portable.MlDsaKeyPair.generate_87' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_87

/-- info: rind.portable.witness.dsa.fromSeed44 witnesses rind.portable.MlDsaKeyPair.from_seed_44_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_44_returns using witness.dsa.fromSeed44

/-- info: 'rind.portable.MlDsaKeyPair.from_seed_44_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_44_returns

/-- info: rind.portable.witness.dsa.fromSeed65 witnesses rind.portable.MlDsaKeyPair.from_seed_65_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_65_returns using witness.dsa.fromSeed65

/-- info: 'rind.portable.MlDsaKeyPair.from_seed_65_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_65_returns

/-- info: rind.portable.witness.dsa.fromSeed87 witnesses rind.portable.MlDsaKeyPair.from_seed_87_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_87_returns using witness.dsa.fromSeed87

/-- info: 'rind.portable.MlDsaKeyPair.from_seed_87_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_87_returns

/-- info: rind.portable.witness.dsa.generate44 witnesses rind.portable.MlDsaKeyPair.generate_44_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_44_returns using witness.dsa.generate44

/-- info: 'rind.portable.MlDsaKeyPair.generate_44_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_44_returns

/-- info: rind.portable.witness.dsa.generate65 witnesses rind.portable.MlDsaKeyPair.generate_65_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_65_returns using witness.dsa.generate65

/-- info: 'rind.portable.MlDsaKeyPair.generate_65_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_65_returns

/-- info: rind.portable.witness.dsa.generate87 witnesses rind.portable.MlDsaKeyPair.generate_87_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_87_returns using witness.dsa.generate87

/-- info: 'rind.portable.MlDsaKeyPair.generate_87_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_87_returns

/-- info: rind.portable.witness.dsa.loadSecret44 witnesses rind.portable.MlDsaLoad.from_secret_key_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_44 using witness.dsa.loadSecret44

/-- info: 'rind.portable.MlDsaLoad.from_secret_key_44' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_44

/-- info: rind.portable.witness.dsa.loadSecret65 witnesses rind.portable.MlDsaLoad.from_secret_key_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_65 using witness.dsa.loadSecret65

/-- info: 'rind.portable.MlDsaLoad.from_secret_key_65' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_65

/-- info: rind.portable.witness.dsa.loadSecret87 witnesses rind.portable.MlDsaLoad.from_secret_key_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_87 using witness.dsa.loadSecret87

/-- info: 'rind.portable.MlDsaLoad.from_secret_key_87' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_87

/-- info: rind.portable.witness.dsa.fromSecret44 witnesses rind.portable.MlDsaLoad.from_secret_key_44_returns; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_44_returns using witness.dsa.fromSecret44

/-- info: 'rind.portable.MlDsaLoad.from_secret_key_44_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_44_returns

/-- info: rind.portable.witness.dsa.fromSecret65 witnesses rind.portable.MlDsaLoad.from_secret_key_65_returns; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_65_returns using witness.dsa.fromSecret65

/-- info: 'rind.portable.MlDsaLoad.from_secret_key_65_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_65_returns

/-- info: rind.portable.witness.dsa.fromSecret87 witnesses rind.portable.MlDsaLoad.from_secret_key_87_returns; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_87_returns using witness.dsa.fromSecret87

/-- info: 'rind.portable.MlDsaLoad.from_secret_key_87_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_87_returns

/-- info: rind.portable.witness.dsa.loadsKey witnesses rind.portable.MlDsaLoad.keyGen_loads; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaLoad.keyGen_loads using witness.dsa.loadsKey

/-- info: 'rind.portable.MlDsaLoad.keyGen_loads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaLoad.keyGen_loads

/-- info: rind.portable.witness.dsa.wrongLength witnesses rind.portable.MlDsaStream.wrong_length; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness MlDsaStream.wrong_length using witness.dsa.wrongLength

/-- info: 'rind.portable.MlDsaStream.wrong_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaStream.wrong_length

/-- info: rind.portable.witness.dsa.streamSign witnesses rind.portable.MlDsaStream.sign_mu; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaStream.sign_mu using witness.dsa.streamSign

/-- info: 'rind.portable.MlDsaStream.sign_mu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaStream.sign_mu

/-- info: rind.portable.witness.dsa.streamVerify witnesses rind.portable.MlDsaStream.verify_mu; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaStream.verify_mu using witness.dsa.streamVerify

/-- info: 'rind.portable.MlDsaStream.verify_mu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaStream.verify_mu

/-- info: rind.portable.witness.dsa.streamSignEq witnesses rind.portable.MlDsaStream.sign_eq; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaStream.sign_eq using witness.dsa.streamSignEq

/-- info: 'rind.portable.MlDsaStream.sign_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaStream.sign_eq

/-- info: rind.portable.witness.dsa.streamEq witnesses rind.portable.MlDsaStream.verify_eq; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaStream.verify_eq using witness.dsa.streamEq

/-- info: 'rind.portable.MlDsaStream.verify_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaStream.verify_eq

/-- info: rind.portable.witness.dsa.pkcs44 witnesses rind.portable.MlDsaPkcs8.from_pkcs8_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaPkcs8.from_pkcs8_44 using witness.dsa.pkcs44

/-- info: 'rind.portable.MlDsaPkcs8.from_pkcs8_44' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaPkcs8.from_pkcs8_44

/-- info: rind.portable.witness.dsa.pkcs65 witnesses rind.portable.MlDsaPkcs8.from_pkcs8_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaPkcs8.from_pkcs8_65 using witness.dsa.pkcs65

/-- info: 'rind.portable.MlDsaPkcs8.from_pkcs8_65' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaPkcs8.from_pkcs8_65

/-- info: rind.portable.witness.dsa.pkcs87 witnesses rind.portable.MlDsaPkcs8.from_pkcs8_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaPkcs8.from_pkcs8_87 using witness.dsa.pkcs87

/-- info: 'rind.portable.MlDsaPkcs8.from_pkcs8_87' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaPkcs8.from_pkcs8_87

/-- info: rind.portable.witness.dsa.spki44 witnesses rind.portable.MlDsaSpki.from_spki_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaSpki.from_spki_44 using witness.dsa.spki44

/-- info: 'rind.portable.MlDsaSpki.from_spki_44' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaSpki.from_spki_44

/-- info: rind.portable.witness.dsa.spki65 witnesses rind.portable.MlDsaSpki.from_spki_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaSpki.from_spki_65 using witness.dsa.spki65

/-- info: 'rind.portable.MlDsaSpki.from_spki_65' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaSpki.from_spki_65

/-- info: rind.portable.witness.dsa.spki87 witnesses rind.portable.MlDsaSpki.from_spki_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaSpki.from_spki_87 using witness.dsa.spki87

/-- info: 'rind.portable.MlDsaSpki.from_spki_87' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaSpki.from_spki_87

/-- info: rind.portable.witness.dsa.loadsDer witnesses rind.portable.MlDsaSpki.loads_der; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaSpki.loads_der using witness.dsa.loadsDer

/-- info: 'rind.portable.MlDsaSpki.loads_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaSpki.loads_der

/-- info: rind.portable.witness.dsa.holdsVerifies witnesses rind.portable.MlDsaSpki.holds_verifies; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaSpki.holds_verifies using witness.dsa.holdsVerifies

/-- info: 'rind.portable.MlDsaSpki.holds_verifies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaSpki.holds_verifies

/-- info: rind.portable.witness.dsa.signMuExact44 witnesses rind.portable.MlDsaSignFips.sign_mu_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_44 using witness.dsa.signMuExact44

/-- info: 'rind.portable.MlDsaSignFips.sign_mu_44' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_44

/-- info: rind.portable.witness.dsa.signMuExact65 witnesses rind.portable.MlDsaSignFips.sign_mu_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_65 using witness.dsa.signMuExact65

/-- info: 'rind.portable.MlDsaSignFips.sign_mu_65' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_65

/-- info: rind.portable.witness.dsa.signMuExact87 witnesses rind.portable.MlDsaSignFips.sign_mu_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_87 using witness.dsa.signMuExact87

/-- info: 'rind.portable.MlDsaSignFips.sign_mu_87' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_87

/-- info: rind.portable.witness.dsa.signMuReturns44 witnesses rind.portable.MlDsaSignFips.sign_mu_44_returns; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_44_returns using witness.dsa.signMuReturns44

/-- info: 'rind.portable.MlDsaSignFips.sign_mu_44_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_44_returns

/-- info: rind.portable.witness.dsa.signMuReturns65 witnesses rind.portable.MlDsaSignFips.sign_mu_65_returns; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_65_returns using witness.dsa.signMuReturns65

/-- info: 'rind.portable.MlDsaSignFips.sign_mu_65_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_65_returns

/-- info: rind.portable.witness.dsa.signMuReturns87 witnesses rind.portable.MlDsaSignFips.sign_mu_87_returns; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_87_returns using witness.dsa.signMuReturns87

/-- info: 'rind.portable.MlDsaSignFips.sign_mu_87_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_87_returns

/-- info: rind.portable.witness.dsa.signContext44 witnesses rind.portable.MlDsaSignApi.sign_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_44 using witness.dsa.signContext44

/-- info: 'rind.portable.MlDsaSignApi.sign_44' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_44

/-- info: rind.portable.witness.dsa.signContext65 witnesses rind.portable.MlDsaSignApi.sign_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_65 using witness.dsa.signContext65

/-- info: 'rind.portable.MlDsaSignApi.sign_65' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_65

/-- info: rind.portable.witness.dsa.signContext87 witnesses rind.portable.MlDsaSignApi.sign_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_87 using witness.dsa.signContext87

/-- info: 'rind.portable.MlDsaSignApi.sign_87' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_87

/-- info: rind.portable.witness.dsa.signReturns44 witnesses rind.portable.MlDsaSignApi.sign_44_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_44_returns using witness.dsa.signReturns44

/-- info: 'rind.portable.MlDsaSignApi.sign_44_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_44_returns

/-- info: rind.portable.witness.dsa.signReturns65 witnesses rind.portable.MlDsaSignApi.sign_65_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_65_returns using witness.dsa.signReturns65

/-- info: 'rind.portable.MlDsaSignApi.sign_65_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_65_returns

/-- info: rind.portable.witness.dsa.signReturns87 witnesses rind.portable.MlDsaSignApi.sign_87_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_87_returns using witness.dsa.signReturns87

/-- info: 'rind.portable.MlDsaSignApi.sign_87_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_87_returns

/-- info: rind.portable.witness.dsa.verifyMu44 witnesses rind.portable.MlDsaVerifyFips.verify_mu_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_mu_44 using witness.dsa.verifyMu44

/-- info: 'rind.portable.MlDsaVerifyFips.verify_mu_44' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_mu_44

/-- info: rind.portable.witness.dsa.verifyMu65 witnesses rind.portable.MlDsaVerifyFips.verify_mu_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_mu_65 using witness.dsa.verifyMu65

/-- info: 'rind.portable.MlDsaVerifyFips.verify_mu_65' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_mu_65

/-- info: rind.portable.witness.dsa.verifyMu87 witnesses rind.portable.MlDsaVerifyFips.verify_mu_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_mu_87 using witness.dsa.verifyMu87

/-- info: 'rind.portable.MlDsaVerifyFips.verify_mu_87' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_mu_87

/-- info: rind.portable.witness.dsa.internal44 witnesses rind.portable.MlDsaVerifyFips.verify_internal_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_44 using witness.dsa.internal44

/-- info: 'rind.portable.MlDsaVerifyFips.verify_internal_44' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_44

/-- info: rind.portable.witness.dsa.internalReturns44 witnesses rind.portable.MlDsaVerifyFips.verify_internal_44_returns; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_44_returns using witness.dsa.internalReturns44

/-- info: 'rind.portable.MlDsaVerifyFips.verify_internal_44_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_44_returns

/-- info: rind.portable.witness.dsa.internal65 witnesses rind.portable.MlDsaVerifyFips.verify_internal_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_65 using witness.dsa.internal65

/-- info: 'rind.portable.MlDsaVerifyFips.verify_internal_65' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_65

/-- info: rind.portable.witness.dsa.internalReturns65 witnesses rind.portable.MlDsaVerifyFips.verify_internal_65_returns; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_65_returns using witness.dsa.internalReturns65

/-- info: 'rind.portable.MlDsaVerifyFips.verify_internal_65_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_65_returns

/-- info: rind.portable.witness.dsa.internal87 witnesses rind.portable.MlDsaVerifyFips.verify_internal_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_87 using witness.dsa.internal87

/-- info: 'rind.portable.MlDsaVerifyFips.verify_internal_87' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_87

/-- info: rind.portable.witness.dsa.internalReturns87 witnesses rind.portable.MlDsaVerifyFips.verify_internal_87_returns; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_87_returns using witness.dsa.internalReturns87

/-- info: 'rind.portable.MlDsaVerifyFips.verify_internal_87_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_87_returns

/-- info: rind.portable.witness.dsa.verify44 witnesses rind.portable.MlDsaApi.verify_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_44 using witness.dsa.verify44

/-- info: 'rind.portable.MlDsaApi.verify_44' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaApi.verify_44

/-- info: rind.portable.witness.dsa.verifyReturns44 witnesses rind.portable.MlDsaApi.verify_44_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_44_returns using witness.dsa.verifyReturns44

/-- info: 'rind.portable.MlDsaApi.verify_44_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaApi.verify_44_returns

/-- info: rind.portable.witness.dsa.verify65 witnesses rind.portable.MlDsaApi.verify_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_65 using witness.dsa.verify65

/-- info: 'rind.portable.MlDsaApi.verify_65' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaApi.verify_65

/-- info: rind.portable.witness.dsa.verifyReturns65 witnesses rind.portable.MlDsaApi.verify_65_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_65_returns using witness.dsa.verifyReturns65

/-- info: 'rind.portable.MlDsaApi.verify_65_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaApi.verify_65_returns

/-- info: rind.portable.witness.dsa.verify87 witnesses rind.portable.MlDsaApi.verify_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_87 using witness.dsa.verify87

/-- info: 'rind.portable.MlDsaApi.verify_87' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaApi.verify_87

/-- info: rind.portable.witness.dsa.verifyReturns87 witnesses rind.portable.MlDsaApi.verify_87_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_87_returns using witness.dsa.verifyReturns87

/-- info: 'rind.portable.MlDsaApi.verify_87_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaApi.verify_87_returns

/-- info: rind.portable.witness.dsa.newKey witnesses rind.portable.MlDsaApi.new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.new_spec using witness.dsa.newKey

/-- info: 'rind.portable.MlDsaApi.new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaApi.new_spec

/-- info: rind.portable.witness.dsa.newKey witnesses rind.portable.mldsa_public_key_new_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa_public_key_new_panic_free using witness.dsa.newKey

/-- info: 'rind.portable.mldsa_public_key_new_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mldsa_public_key_new_panic_free

/-- info: rind.portable.witness.dsa.spkiPanicFree witnesses rind.portable.mldsa_public_key_from_spki_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa_public_key_from_spki_panic_free using witness.dsa.spkiPanicFree

/-- info: 'rind.portable.mldsa_public_key_from_spki_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mldsa_public_key_from_spki_panic_free

/-- info: rind.portable.witness.dsa.verifyReturns44 witnesses rind.portable.mldsa44_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa44_verify_panic_free using witness.dsa.verifyReturns44

/-- info: 'rind.portable.mldsa44_verify_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mldsa44_verify_panic_free

/-- info: rind.portable.witness.dsa.verifyReturns65 witnesses rind.portable.mldsa65_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa65_verify_panic_free using witness.dsa.verifyReturns65

/-- info: 'rind.portable.mldsa65_verify_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mldsa65_verify_panic_free

/-- info: rind.portable.witness.dsa.verifyReturns87 witnesses rind.portable.mldsa87_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa87_verify_panic_free using witness.dsa.verifyReturns87

/-- info: 'rind.portable.mldsa87_verify_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mldsa87_verify_panic_free

/-- info: rind.portable.witness.dsa.streamSafe44 witnesses rind.portable.mldsa44_stream_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa44_stream_verify_panic_free using witness.dsa.streamSafe44

/-- info: 'rind.portable.mldsa44_stream_verify_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mldsa44_stream_verify_panic_free

/-- info: rind.portable.witness.dsa.streamSafe65 witnesses rind.portable.mldsa65_stream_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa65_stream_verify_panic_free using witness.dsa.streamSafe65

/-- info: 'rind.portable.mldsa65_stream_verify_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mldsa65_stream_verify_panic_free

/-- info: rind.portable.witness.dsa.streamSafe87 witnesses rind.portable.mldsa87_stream_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa87_stream_verify_panic_free using witness.dsa.streamSafe87

/-- info: 'rind.portable.mldsa87_stream_verify_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mldsa87_stream_verify_panic_free

/-- info: rind.portable.witness.dsa.fromSecret44 witnesses rind.portable.mldsa44_from_secret_key_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa44_from_secret_key_panic_free using witness.dsa.fromSecret44

/-- info: 'rind.portable.mldsa44_from_secret_key_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mldsa44_from_secret_key_panic_free

/-- info: rind.portable.witness.dsa.fromSecret65 witnesses rind.portable.mldsa65_from_secret_key_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa65_from_secret_key_panic_free using witness.dsa.fromSecret65

/-- info: 'rind.portable.mldsa65_from_secret_key_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mldsa65_from_secret_key_panic_free

/-- info: rind.portable.witness.dsa.fromSecret87 witnesses rind.portable.mldsa87_from_secret_key_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa87_from_secret_key_panic_free using witness.dsa.fromSecret87

/-- info: 'rind.portable.mldsa87_from_secret_key_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mldsa87_from_secret_key_panic_free

/-- info: rind.portable.witness.dsa.pkcs44 witnesses rind.portable.mldsa44_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa44_from_pkcs8_panic_free using witness.dsa.pkcs44

/-- info: 'rind.portable.mldsa44_from_pkcs8_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mldsa44_from_pkcs8_panic_free

/-- info: rind.portable.witness.dsa.pkcs65 witnesses rind.portable.mldsa65_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa65_from_pkcs8_panic_free using witness.dsa.pkcs65

/-- info: 'rind.portable.mldsa65_from_pkcs8_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mldsa65_from_pkcs8_panic_free

/-- info: rind.portable.witness.dsa.pkcs87 witnesses rind.portable.mldsa87_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa87_from_pkcs8_panic_free using witness.dsa.pkcs87

/-- info: 'rind.portable.mldsa87_from_pkcs8_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mldsa87_from_pkcs8_panic_free

/-- info: rind.portable.witness.slh.verify witnesses rind.portable.SlhDsaApi.api_verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness SlhDsaApi.api_verify_spec using witness.slh.verify

/-- info: 'rind.portable.SlhDsaApi.api_verify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SlhDsaApi.api_verify_spec

/-- info: rind.portable.witness.slh.sign witnesses rind.portable.SlhDsaSign.api_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 16#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness SlhDsaSign.api_sign_spec using witness.slh.sign

/-- info: 'rind.portable.SlhDsaSign.api_sign_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SlhDsaSign.api_sign_spec

/-- info: rind.portable.witness.slh.generate witnesses rind.portable.SlhDsaSign.api_generate_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 48#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness SlhDsaSign.api_generate_spec using witness.slh.generate

/-- info: 'rind.portable.SlhDsaSign.api_generate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SlhDsaSign.api_generate_spec

/-- info: rind.portable.witness.slh.load witnesses rind.portable.SlhDsaSign.from_secret_key_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness SlhDsaSign.from_secret_key_spec using witness.slh.load

/-- info: 'rind.portable.SlhDsaSign.from_secret_key_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SlhDsaSign.from_secret_key_spec

/-- info: rind.portable.witness.slh.pkcs8 witnesses rind.portable.SlhDsaSign.pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness SlhDsaSign.pkcs8_panic_free using witness.slh.pkcs8

/-- info: 'rind.portable.SlhDsaSign.pkcs8_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SlhDsaSign.pkcs8_panic_free

/-- info: rind.portable.witness.slh.spki witnesses rind.portable.SlhDsaSign.spki_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness SlhDsaSign.spki_panic_free using witness.slh.spki

/-- info: 'rind.portable.SlhDsaSign.spki_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SlhDsaSign.spki_panic_free

/-- info: rind.portable.witness.slh.newKey witnesses rind.portable.SlhDsaSign.new_panic_free; outside facts: [] -/
#guard_msgs (whitespace := lax) in
#check_witness SlhDsaSign.new_panic_free using witness.slh.newKey

/-- info: 'rind.portable.SlhDsaSign.new_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SlhDsaSign.new_panic_free

/-- info: rind.portable.witness.slh.verify witnesses rind.portable.slhdsa_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness slhdsa_verify_panic_free using witness.slh.verify

/-- info: 'rind.portable.slhdsa_verify_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms slhdsa_verify_panic_free

/-- info: rind.portable.witness.digest witnesses rind.portable.sha512_family_digest; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness sha512_family_digest using witness.digest

/-- info: 'rind.portable.sha512_family_digest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha512_family_digest

/-- info: rind.portable.witness.digestContext witnesses rind.portable.sha512_family_context; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness sha512_family_context using witness.digestContext

/-- info: 'rind.portable.sha512_family_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha512_family_context

/-- info: rind.portable.witness.newKey witnesses rind.portable.key_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness key_new_spec using witness.newKey

/-- info: 'rind.portable.key_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms key_new_spec

/-- info: rind.portable.witness.sign witnesses rind.portable.sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness sign_spec using witness.sign

/-- info: 'rind.portable.sign_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sign_spec

/-- info: rind.portable.witness.verify witnesses rind.portable.verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness verify_spec using witness.verify

/-- info: 'rind.portable.verify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verify_spec

/-- info: rind.portable.witness.withKey witnesses rind.portable.context_with_key_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness context_with_key_spec using witness.withKey

/-- info: 'rind.portable.context_with_key_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms context_with_key_spec

/-- info: rind.portable.witness.update witnesses rind.portable.context_update_spec'; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness context_update_spec' using witness.update

/-- info: 'rind.portable.context_update_spec'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms context_update_spec'

/-- info: rind.portable.witness.finish witnesses rind.portable.context_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness context_sign_spec using witness.finish

/-- info: 'rind.portable.context_sign_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms context_sign_spec

/-- info: rind.portable.witness.sign witnesses rind.portable.kdf.salt_extract_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness kdf.salt_extract_spec using witness.sign

/-- info: 'rind.portable.kdf.salt_extract_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kdf.salt_extract_spec

/-- info: rind.portable.witness.prk witnesses rind.portable.kdf.prk_fill_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness kdf.prk_fill_spec using witness.prk

/-- info: 'rind.portable.kdf.prk_fill_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kdf.prk_fill_spec

/-- info: rind.portable.witness.expand witnesses rind.portable.kdf.hkdf_fill; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness kdf.hkdf_fill using witness.expand

/-- info: 'rind.portable.kdf.hkdf_fill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kdf.hkdf_fill

/-- info: rind.portable.witness.expandHmac witnesses rind.portable.kdf.expand_hmac_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness kdf.expand_hmac_spec using witness.expandHmac

/-- info: 'rind.portable.kdf.expand_hmac_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kdf.expand_hmac_spec

/-- info: rind.portable.witness.newPrk witnesses rind.portable.kdf.prk_new_fill; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness kdf.prk_new_fill using witness.newPrk

/-- info: 'rind.portable.kdf.prk_new_fill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kdf.prk_new_fill

/-- info: rind.portable.witness.derive witnesses rind.portable.kdf.derive_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness kdf.derive_spec using witness.derive

/-- info: 'rind.portable.kdf.derive_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kdf.derive_spec

/-- info: rind.portable.witness.derive witnesses rind.portable.kdf.verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness kdf.verify_spec using witness.derive

/-- info: 'rind.portable.kdf.verify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kdf.verify_spec

/-- info: rind.portable.witness.chachaKey witnesses rind.portable.chacha20_new; outside facts: [] -/
#guard_msgs in
#check_witness chacha20_new using witness.chachaKey

/-- info: 'rind.portable.chacha20_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_new

/-- info: rind.portable.witness.mask witnesses rind.portable.chacha20_mask; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness chacha20_mask using witness.mask

/-- info: 'rind.portable.chacha20_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_mask

/-- info: rind.portable.witness.rsaFromPkcs1 witnesses rind.portable.rsa_signature_from_pkcs1_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_pkcs1_spec using witness.rsaFromPkcs1

/-- info: 'rind.portable.rsa_signature_from_pkcs1_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_signature_from_pkcs1_spec

/-- info: rind.portable.witness.rsaSpki witnesses rind.portable.rsa_signature_from_spki_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_spki_spec using witness.rsaSpki

/-- info: 'rind.portable.rsa_signature_from_spki_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_signature_from_spki_spec

/-- info: rind.portable.witness.rsaComponents witnesses rind.portable.rsa_signature_from_components_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_components_spec using witness.rsaComponents

/-- info: 'rind.portable.rsa_signature_from_components_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_signature_from_components_spec

/-- info: rind.portable.witness.rsaComponentsSafe witnesses rind.portable.rsa_signature_from_components_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness rsa_signature_from_components_panic_free using witness.rsaComponentsSafe

/-- info: 'rind.portable.rsa_signature_from_components_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rsa_signature_from_components_panic_free

/-- info: rind.portable.witness.rsaPkcs1 witnesses rind.portable.rsa_pkcs1_sha256_verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_pkcs1_sha256_verify_spec using witness.rsaPkcs1

/-- info: 'rind.portable.rsa_pkcs1_sha256_verify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_pkcs1_sha256_verify_spec

/-- info: rind.portable.witness.rsaPss witnesses rind.portable.rsa_pss_sha256_verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_pss_sha256_verify_spec using witness.rsaPss

/-- info: 'rind.portable.rsa_pss_sha256_verify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_pss_sha256_verify_spec

/-- info: rind.portable.witness.rsaVerify witnesses rind.portable.pkcs1_sha256_verify; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness pkcs1_sha256_verify using witness.rsaVerify

/-- info: 'rind.portable.pkcs1_sha256_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pkcs1_sha256_verify

/-- info: rind.portable.witness.rsaVerifyPss witnesses rind.portable.pss_sha256_verify; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness pss_sha256_verify using witness.rsaVerifyPss

/-- info: 'rind.portable.pss_sha256_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pss_sha256_verify

/-- info: rind.portable.witness.rsaVerifyLong witnesses rind.portable.rsa_pkcs1_sha384_verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_pkcs1_sha384_verify_spec using witness.rsaVerifyLong

/-- info: 'rind.portable.rsa_pkcs1_sha384_verify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_pkcs1_sha384_verify_spec

/-- info: rind.portable.witness.rsaVerifyLong witnesses rind.portable.rsa_pkcs1_sha512_verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_pkcs1_sha512_verify_spec using witness.rsaVerifyLong

/-- info: 'rind.portable.rsa_pkcs1_sha512_verify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_pkcs1_sha512_verify_spec

/-- info: rind.portable.witness.rsaVerifyLong witnesses rind.portable.rsa_pss_sha384_verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_pss_sha384_verify_spec using witness.rsaVerifyLong

/-- info: 'rind.portable.rsa_pss_sha384_verify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_pss_sha384_verify_spec

/-- info: rind.portable.witness.rsaVerifyLong witnesses rind.portable.rsa_pss_sha512_verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_pss_sha512_verify_spec using witness.rsaVerifyLong

/-- info: 'rind.portable.rsa_pss_sha512_verify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_pss_sha512_verify_spec

/-- info: rind.portable.witness.rsa2048Mont witnesses rind.portable.rsa2048_mont_products; outside facts: [] -/
#guard_msgs in
#check_witness rsa2048_mont_products using witness.rsa2048Mont

/-- info: 'rind.portable.rsa2048_mont_products' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa2048_mont_products

/-- info: rind.portable.witness.sha3Digest witnesses rind.portable.sha3_family_digest; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness sha3_family_digest using witness.sha3Digest

/-- info: 'rind.portable.sha3_family_digest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha3_family_digest

/-- info: rind.portable.witness.sha3Context witnesses rind.portable.sha3_family_context; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness sha3_family_context using witness.sha3Context

/-- info: 'rind.portable.sha3_family_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha3_family_context

/-- info: rind.portable.witness.sha3FinishReset witnesses rind.portable.sha3_family_finish_reset; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness sha3_family_finish_reset using witness.sha3FinishReset

/-- info: 'rind.portable.sha3_family_finish_reset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha3_family_finish_reset

/-- info: rind.witness.noArguments witnesses rind.portable.sha3Family_fips202; outside facts: [] -/
#guard_msgs in
#check_witness sha3Family_fips202 using rind.witness.noArguments

/-- info: 'rind.portable.sha3Family_fips202' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha3Family_fips202

/-- info: rind.portable.witness.spongeNew witnesses rind.portable.sponge_new_spec; outside facts: [] -/
#guard_msgs in
#check_witness sponge_new_spec using witness.spongeNew

/-- info: 'rind.portable.sponge_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sponge_new_spec

/-- info: rind.portable.witness.absorb witnesses rind.portable.sponge_absorb_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness sponge_absorb_spec using witness.absorb

/-- info: 'rind.portable.sponge_absorb_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sponge_absorb_spec

/-- info: rind.portable.witness.spongeFinish witnesses rind.portable.sponge_finish_spec; outside facts: [] -/
#guard_msgs in
#check_witness sponge_finish_spec using witness.spongeFinish

/-- info: 'rind.portable.sponge_finish_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sponge_finish_spec

/-- info: rind.portable.witness.squeeze witnesses rind.portable.squeezing_squeeze_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness squeezing_squeeze_spec using witness.squeeze

/-- info: 'rind.portable.squeezing_squeeze_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms squeezing_squeeze_spec

/-- info: rind.portable.witness.shake128New witnesses rind.portable.shake128x4_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness shake128x4_new_spec using witness.shake128New

/-- info: 'rind.portable.shake128x4_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shake128x4_new_spec

/-- info: rind.portable.witness.shake128Squeeze witnesses rind.portable.shake128x4_squeeze_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness shake128x4_squeeze_spec using witness.shake128Squeeze

/-- info: 'rind.portable.shake128x4_squeeze_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shake128x4_squeeze_spec

/-- info: rind.portable.witness.shake256Batch witnesses rind.portable.shake256_batch_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness shake256_batch_spec using witness.shake256Batch

/-- info: 'rind.portable.shake256_batch_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shake256_batch_spec

/-- info: rind.portable.witness.kem.dispatch witnesses rind.portable.MlKemApi.portable_dispatch; outside facts: [] -/
#guard_msgs in
#check_witness MlKemApi.portable_dispatch using witness.kem.dispatch

/-- info: 'rind.portable.MlKemApi.portable_dispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.portable_dispatch

/-- info: rind.portable.witness.kem.fromSeed witnesses rind.portable.MlKemApi.from_seed_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness MlKemApi.from_seed_fips using witness.kem.fromSeed

/-- info: 'rind.portable.MlKemApi.from_seed_fips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.from_seed_fips

/-- info: rind.portable.witness.kem.generate witnesses rind.portable.MlKemApi.generate_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 64#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlKemApi.generate_fips using witness.kem.generate

/-- info: 'rind.portable.MlKemApi.generate_fips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.generate_fips

/-- info: rind.portable.witness.kem.newKey witnesses rind.portable.MlKemApi.new_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness MlKemApi.new_fips using witness.kem.newKey

/-- info: 'rind.portable.MlKemApi.new_fips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.new_fips

/-- info: rind.portable.witness.kem.decapsulate witnesses rind.portable.MlKemApi.decapsulate_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness MlKemApi.decapsulate_fips using witness.kem.decapsulate

/-- info: 'rind.portable.MlKemApi.decapsulate_fips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.decapsulate_fips

/-- info: rind.portable.witness.kem.newKey witnesses rind.portable.MlKemApi.encapsulation_key_new_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness MlKemApi.encapsulation_key_new_fips using witness.kem.newKey

/-- info: 'rind.portable.MlKemApi.encapsulation_key_new_fips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.encapsulation_key_new_fips

/-- info: rind.portable.witness.kem.encapsulate witnesses rind.portable.MlKemApi.encapsulate_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlKemApi.encapsulate_fips using witness.kem.encapsulate

/-- info: 'rind.portable.MlKemApi.encapsulate_fips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.encapsulate_fips

/-- info: rind.portable.witness.kem.message witnesses rind.portable.MlKemApi.message_encapsulate_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness MlKemApi.message_encapsulate_fips using witness.kem.message

/-- info: 'rind.portable.MlKemApi.message_encapsulate_fips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.message_encapsulate_fips

/-- info: rind.portable.witness.kem.toBytes witnesses rind.portable.MlKemApi.to_bytes_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlKemApi.to_bytes_spec using witness.kem.toBytes

/-- info: 'rind.portable.MlKemApi.to_bytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.to_bytes_spec

/-- info: rind.portable.witness.kem.toSeed witnesses rind.portable.MlKemApi.to_seed_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_secret_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness MlKemApi.to_seed_spec using witness.kem.toSeed

/-- info: 'rind.portable.MlKemApi.to_seed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.to_seed_spec

/-- info: rind.portable.witness.kem.publicKey witnesses rind.portable.MlKemApi.public_key_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemApi.public_key_spec using witness.kem.publicKey

/-- info: 'rind.portable.MlKemApi.public_key_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.public_key_spec

/-- info: rind.portable.witness.kem.keyRef witnesses rind.portable.MlKemApi.encapsulation_key_as_ref_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemApi.encapsulation_key_as_ref_spec using witness.kem.keyRef

/-- info: 'rind.portable.MlKemApi.encapsulation_key_as_ref_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.encapsulation_key_as_ref_spec

/-- info: rind.portable.witness.kem.ciphertextNew witnesses rind.portable.MlKemApi.ciphertext_new_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemApi.ciphertext_new_spec using witness.kem.ciphertextNew

/-- info: 'rind.portable.MlKemApi.ciphertext_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.ciphertext_new_spec

/-- info: rind.portable.witness.kem.cipherRef witnesses rind.portable.MlKemApi.ciphertext_as_ref_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemApi.ciphertext_as_ref_spec using witness.kem.cipherRef

/-- info: 'rind.portable.MlKemApi.ciphertext_as_ref_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.ciphertext_as_ref_spec

/-- info: rind.portable.witness.kem.secretRef witnesses rind.portable.MlKemApi.shared_secret_as_ref_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemApi.shared_secret_as_ref_spec using witness.kem.secretRef

/-- info: 'rind.portable.MlKemApi.shared_secret_as_ref_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.shared_secret_as_ref_spec

/-- info: rind.portable.witness.rsaLoad witnesses rind.portable.rsa_signature_from_pkcs1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_pkcs1_panic_free using witness.rsaLoad

/-- info: 'rind.portable.rsa_signature_from_pkcs1_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_signature_from_pkcs1_panic_free

/-- info: rind.portable.witness.rsaLoad witnesses rind.portable.rsa_signature_from_spki_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_spki_panic_free using witness.rsaLoad

/-- info: 'rind.portable.rsa_signature_from_spki_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_signature_from_spki_panic_free

/-- info: rind.portable.witness.rsaVerifySafe witnesses rind.portable.rsa_sha256_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_sha256_verify_panic_free using witness.rsaVerifySafe

/-- info: 'rind.portable.rsa_sha256_verify_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_sha256_verify_panic_free

/-- info: rind.portable.witness.rsaVerifySafe witnesses rind.portable.rsa_sha256_any_salt_1024_verify_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_sha256_any_salt_1024_verify_panic_free using witness.rsaVerifySafe

/-- info: 'rind.portable.rsa_sha256_any_salt_1024_verify_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_sha256_any_salt_1024_verify_panic_free

/-- info: rind.portable.witness.rsaSha1VerifySafe witnesses rind.portable.rsa_sha1_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_sha1_verify_panic_free using witness.rsaSha1VerifySafe

/-- info: 'rind.portable.rsa_sha1_verify_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_sha1_verify_panic_free

/-- info: rind.portable.witness.rsaSha512VerifySafe witnesses rind.portable.rsa_sha512_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_sha512_verify_panic_free using witness.rsaSha512VerifySafe

/-- info: 'rind.portable.rsa_sha512_verify_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_sha512_verify_panic_free

/-- info: rind.portable.witness.rsaLoadVerifySafe witnesses rind.portable.rsa_spki_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_spki_verify_panic_free using witness.rsaLoadVerifySafe

/-- info: 'rind.portable.rsa_spki_verify_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_spki_verify_panic_free

/-- info: rind.portable.witness.rsaLoadVerifySafe witnesses rind.portable.rsa_pkcs1_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_pkcs1_verify_panic_free using witness.rsaLoadVerifySafe

/-- info: 'rind.portable.rsa_pkcs1_verify_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_pkcs1_verify_panic_free

/-- info: rind.portable.witness.kem.ciphertextNew witnesses rind.portable.mlkem_ciphertext_new_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness mlkem_ciphertext_new_panic_free using witness.kem.ciphertextNew

/-- info: 'rind.portable.mlkem_ciphertext_new_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mlkem_ciphertext_new_panic_free

/-- info: rind.portable.witness.kem.loadSafe witnesses rind.portable.mlkem_encapsulation_key_new_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness mlkem_encapsulation_key_new_panic_free using witness.kem.loadSafe

/-- info: 'rind.portable.mlkem_encapsulation_key_new_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mlkem_encapsulation_key_new_panic_free

/-- info: rind.portable.witness.kem.loadSafe witnesses rind.portable.mlkem_decapsulation_key_new_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness mlkem_decapsulation_key_new_panic_free using witness.kem.loadSafe

/-- info: 'rind.portable.mlkem_decapsulation_key_new_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mlkem_decapsulation_key_new_panic_free

/-- info: rind.portable.witness.kem.decapsulateSafe witnesses rind.portable.mlkem_decapsulate_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness mlkem_decapsulate_panic_free using witness.kem.decapsulateSafe

/-- info: 'rind.portable.mlkem_decapsulate_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mlkem_decapsulate_panic_free

/-- info: rind.portable.witness.md5Digest witnesses rind.portable.md5_digest_api_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness md5_digest_api_spec using witness.md5Digest

/-- info: 'rind.portable.md5_digest_api_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms md5_digest_api_spec

/-- info: rind.portable.witness.md5Context witnesses rind.portable.md5_context_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness md5_context_spec using witness.md5Context

/-- info: 'rind.portable.md5_context_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms md5_context_spec

/-- info: rind.portable.witness.x25519Generate witnesses rind.portable.x25519_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness x25519_generate using witness.x25519Generate

/-- info: 'rind.portable.x25519_generate' depends on axioms: [propext, Classical.choice, Quot.sound, RustAx.subtle] -/
#guard_msgs in
#print axioms x25519_generate

/-- info: rind.portable.witness.x25519FromScalar witnesses rind.portable.x25519_from_scalar; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness x25519_from_scalar using witness.x25519FromScalar

/-- info: 'rind.portable.x25519_from_scalar' depends on axioms: [propext, Classical.choice, Quot.sound, RustAx.subtle] -/
#guard_msgs in
#print axioms x25519_from_scalar

/-- info: rind.portable.witness.x25519FromScalar witnesses rind.portable.x25519_from_scalar_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness x25519_from_scalar_panic_free using witness.x25519FromScalar

/-- info: 'rind.portable.x25519_from_scalar_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound, RustAx.subtle] -/
#guard_msgs (whitespace := lax) in
#print axioms x25519_from_scalar_panic_free

/-- info: rind.portable.witness.x25519FromScalar witnesses rind.portable.x25519_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness x25519_pkcs8_panic_free using witness.x25519FromScalar

/-- info: 'rind.portable.x25519_pkcs8_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound, RustAx.subtle] -/
#guard_msgs (whitespace := lax) in
#print axioms x25519_pkcs8_panic_free

/-- info: rind.portable.witness.x25519Public witnesses rind.portable.x25519_public_key; outside facts: [] -/
#guard_msgs in
#check_witness x25519_public_key using witness.x25519Public

/-- info: 'rind.portable.x25519_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms x25519_public_key

/-- info: rind.portable.witness.x25519Agree witnesses rind.portable.x25519_agree; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness x25519_agree using witness.x25519Agree

/-- info: 'rind.portable.x25519_agree' depends on axioms: [propext, Classical.choice, Quot.sound, RustAx.subtle, RustAx.zeroize] -/
#guard_msgs in
#print axioms x25519_agree

/-- info: rind.portable.witness.x25519Agree witnesses rind.portable.x25519_agree_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness x25519_agree_panic_free using witness.x25519Agree

/-- info: 'rind.portable.x25519_agree_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound, RustAx.subtle, RustAx.zeroize] -/
#guard_msgs (whitespace := lax) in
#print axioms x25519_agree_panic_free

/-- info: rind.portable.witness.bytes32 witnesses rind.portable.x25519_shared_secret; outside facts: [] -/
#guard_msgs in
#check_witness x25519_shared_secret using witness.bytes32

/-- info: 'rind.portable.x25519_shared_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms x25519_shared_secret

/-- info: rind.portable.witness.xwingApi.generate witnesses rind.portable.XWingApi.keygen; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness XWingApi.keygen using witness.xwingApi.generate

/-- info: 'rind.portable.XWingApi.keygen' depends on axioms: [propext, Classical.choice, Quot.sound, RustAx.subtle] -/
#guard_msgs in
#print axioms XWingApi.keygen

/-- info: rind.portable.witness.xwingApi.fromSeed witnesses rind.portable.XWingApi.from_seed; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness XWingApi.from_seed using witness.xwingApi.fromSeed

/-- info: 'rind.portable.XWingApi.from_seed' depends on axioms: [propext, Classical.choice, Quot.sound, RustAx.subtle] -/
#guard_msgs in
#print axioms XWingApi.from_seed

/-- info: rind.portable.witness.xwingApi.parse witnesses rind.portable.XWingApi.parse_encapsulation_key; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness XWingApi.parse_encapsulation_key using witness.xwingApi.parse

/-- info: 'rind.portable.XWingApi.parse_encapsulation_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XWingApi.parse_encapsulation_key

/-- info: rind.portable.witness.xwingApi.encapsulate witnesses rind.portable.XWingApi.encapsulate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 64#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness XWingApi.encapsulate using witness.xwingApi.encapsulate

/-- info: 'rind.portable.XWingApi.encapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 RustAx.zeroize] -/
#guard_msgs in
#print axioms XWingApi.encapsulate

/-- info: rind.portable.witness.xwingApi.decapsulate witnesses rind.portable.XWingApi.decapsulate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness XWingApi.decapsulate using witness.xwingApi.decapsulate

/-- info: 'rind.portable.XWingApi.decapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 RustAx.zeroize] -/
#guard_msgs in
#print axioms XWingApi.decapsulate

/-- info: rind.portable.witness.xwingApi.fromSeed witnesses rind.portable.XWingApi.from_seed_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness XWingApi.from_seed_panic_free using witness.xwingApi.fromSeed

/-- info: 'rind.portable.XWingApi.from_seed_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound, RustAx.subtle] -/
#guard_msgs in
#print axioms XWingApi.from_seed_panic_free

/-- info: rind.portable.witness.xwingApi.parse witnesses rind.portable.XWingApi.encapsulation_key_new_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness XWingApi.encapsulation_key_new_panic_free using witness.xwingApi.parse

/-- info: 'rind.portable.XWingApi.encapsulation_key_new_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XWingApi.encapsulation_key_new_panic_free

/-- info: rind.portable.witness.xwingApi.decapsulate witnesses rind.portable.XWingApi.decapsulate_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness XWingApi.decapsulate_panic_free using witness.xwingApi.decapsulate

/-- info: 'rind.portable.XWingApi.decapsulate_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 RustAx.zeroize] -/
#guard_msgs in
#print axioms XWingApi.decapsulate_panic_free

/-- info: rind.portable.witness.xwingApi.ciphertext witnesses rind.portable.XWing.ciphertext_new; outside facts: [] -/
#guard_msgs in
#check_witness XWing.ciphertext_new using witness.xwingApi.ciphertext

/-- info: 'rind.portable.XWing.ciphertext_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XWing.ciphertext_new

/-- info: rind.portable.witness.xwingApi.ciphertext witnesses rind.portable.xwing_ciphertext_new_panic_free; outside facts: [] -/
#guard_msgs (whitespace := lax) in
#check_witness xwing_ciphertext_new_panic_free using witness.xwingApi.ciphertext

/-- info: 'rind.portable.xwing_ciphertext_new_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xwing_ciphertext_new_panic_free

section
open rind.portable.edwards

/-- info: rind.portable.edwards.witness.ed25519Generate witnesses rind.portable.edwards.ed25519_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness ed25519_generate using edwards.witness.ed25519Generate

/-- info: 'rind.portable.edwards.ed25519_generate' depends on axioms: [propext, Classical.choice, Quot.sound, RustAx.subtle] -/
#guard_msgs in
#print axioms ed25519_generate

/-- info: rind.portable.edwards.witness.ed25519Load witnesses rind.portable.edwards.ed25519_from_seed_and_public_key; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness ed25519_from_seed_and_public_key using edwards.witness.ed25519Load

/-- info: 'rind.portable.edwards.ed25519_from_seed_and_public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle] -/
#guard_msgs in
#print axioms ed25519_from_seed_and_public_key

/-- info: rind.portable.edwards.witness.ed25519Sign witnesses rind.portable.edwards.ed25519_sign; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness ed25519_sign using edwards.witness.ed25519Sign

/-- info: 'rind.portable.edwards.ed25519_sign' depends on axioms: [propext, Classical.choice, Quot.sound, RustAx.subtle] -/
#guard_msgs in
#print axioms ed25519_sign

/-- info: rind.portable.edwards.witness.ed25519Public witnesses rind.portable.edwards.ed25519_key_pair_public_key; outside facts: []; additional axioms: [RustAx.subtle] -/
#guard_msgs in
#check_witness ed25519_key_pair_public_key using edwards.witness.ed25519Public
  with [RustAx.subtle]

/-- info: 'rind.portable.edwards.ed25519_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ed25519_key_pair_public_key

/-- info: rind.portable.edwards.witness.ed25519Verify witnesses rind.portable.edwards.ed25519_key_pair_verify; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness ed25519_key_pair_verify using edwards.witness.ed25519Verify

/-- info: 'rind.portable.edwards.ed25519_key_pair_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle] -/
#guard_msgs in
#print axioms ed25519_key_pair_verify

/-- info: rind.portable.edwards.witness.ed25519Parse witnesses rind.portable.edwards.ed25519_public_key_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness ed25519_public_key_new using edwards.witness.ed25519Parse

/-- info: 'rind.portable.edwards.ed25519_public_key_new' depends on axioms: [propext, Classical.choice, Quot.sound, RustAx.subtle] -/
#guard_msgs in
#print axioms ed25519_public_key_new

/-- info: rind.portable.edwards.witness.ed25519Parse witnesses rind.portable.edwards.ed25519_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness ed25519_pkcs8_panic_free using edwards.witness.ed25519Parse

/-- info: 'rind.portable.edwards.ed25519_pkcs8_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound, RustAx.subtle] -/
#guard_msgs (whitespace := lax) in
#print axioms ed25519_pkcs8_panic_free

/-- info: rind.portable.edwards.witness.ed25519Parse witnesses rind.portable.edwards.ed25519_spki_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness ed25519_spki_panic_free using edwards.witness.ed25519Parse

/-- info: 'rind.portable.edwards.ed25519_spki_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound, RustAx.subtle] -/
#guard_msgs (whitespace := lax) in
#print axioms ed25519_spki_panic_free

/-- info: rind.portable.edwards.witness.ed25519Parse witnesses rind.portable.edwards.ed25519_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness ed25519_verify_panic_free using edwards.witness.ed25519Parse

/-- info: 'rind.portable.edwards.ed25519_verify_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound, RustAx.subtle] -/
#guard_msgs (whitespace := lax) in
#print axioms ed25519_verify_panic_free

end

section
open rind.portable.edwards32

/-- info: rind.portable.edwards32.witness.ed25519Generate witnesses rind.portable.edwards32.ed25519_generate; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness ed25519_generate using edwards32.witness.ed25519Generate

/-- info: 'rind.portable.edwards32.ed25519_generate' depends on axioms: [propext, Classical.choice, Quot.sound, RustAx.subtle] -/
#guard_msgs in
#print axioms ed25519_generate

/-- info: rind.portable.edwards32.witness.ed25519Load witnesses rind.portable.edwards32.ed25519_from_seed_and_public_key; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness ed25519_from_seed_and_public_key using edwards32.witness.ed25519Load

/-- info: 'rind.portable.edwards32.ed25519_from_seed_and_public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle] -/
#guard_msgs in
#print axioms ed25519_from_seed_and_public_key

/-- info: rind.portable.edwards32.witness.ed25519Sign witnesses rind.portable.edwards32.ed25519_sign; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness ed25519_sign using edwards32.witness.ed25519Sign

/-- info: 'rind.portable.edwards32.ed25519_sign' depends on axioms: [propext, Classical.choice, Quot.sound, RustAx.subtle] -/
#guard_msgs in
#print axioms ed25519_sign

/-- info: rind.portable.edwards32.witness.ed25519Public witnesses rind.portable.edwards32.ed25519_key_pair_public_key; outside facts: []; additional axioms: [RustAx.subtle] -/
#guard_msgs in
#check_witness ed25519_key_pair_public_key using edwards32.witness.ed25519Public
  with [RustAx.subtle]

/-- info: 'rind.portable.edwards32.ed25519_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ed25519_key_pair_public_key

/-- info: rind.portable.edwards32.witness.ed25519Verify witnesses rind.portable.edwards32.ed25519_key_pair_verify; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness ed25519_key_pair_verify using edwards32.witness.ed25519Verify

/-- info: 'rind.portable.edwards32.ed25519_key_pair_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle] -/
#guard_msgs in
#print axioms ed25519_key_pair_verify

/-- info: rind.portable.edwards32.witness.ed25519Parse witnesses rind.portable.edwards32.ed25519_public_key_new; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness ed25519_public_key_new using edwards32.witness.ed25519Parse

/-- info: 'rind.portable.edwards32.ed25519_public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle] -/
#guard_msgs in
#print axioms ed25519_public_key_new

/-- info: rind.portable.edwards32.witness.ed25519Parse witnesses rind.portable.edwards32.ed25519_pkcs8_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness ed25519_pkcs8_panic_free using edwards32.witness.ed25519Parse

/-- info: 'rind.portable.edwards32.ed25519_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle] -/
#guard_msgs (whitespace := lax) in
#print axioms ed25519_pkcs8_panic_free

/-- info: rind.portable.edwards32.witness.ed25519Parse witnesses rind.portable.edwards32.ed25519_spki_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness ed25519_spki_panic_free using edwards32.witness.ed25519Parse

/-- info: 'rind.portable.edwards32.ed25519_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle] -/
#guard_msgs (whitespace := lax) in
#print axioms ed25519_spki_panic_free

/-- info: rind.portable.edwards32.witness.ed25519Parse witnesses rind.portable.edwards32.ed25519_verify_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness ed25519_verify_panic_free using edwards32.witness.ed25519Parse

/-- info: 'rind.portable.edwards32.ed25519_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle] -/
#guard_msgs (whitespace := lax) in
#print axioms ed25519_verify_panic_free

end
