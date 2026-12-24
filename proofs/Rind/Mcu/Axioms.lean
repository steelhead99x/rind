module
import all Rind.FunsExternal
import all Rind.Mcu.FunsExternal
import Rind.BvAxioms
-- Inspect the private bv_decide declarations behind the exported proofs.
import all Rind.Aes
import all Rind.AesRoundtrip
import all Rind.Mcu.AesGcm
import all Rind.Mcu.AesNohw
import all Rind.Mcu.AesNohwCtr
import all Rind.Mcu.AesNohwKey
import all Rind.Mcu.AesNohwLanes
import all Rind.Mcu.AesNohwRound
import all Rind.Mcu.GhashFold
import all Rind.Mcu.GhashNohw
import all Rind.Mcu.Poly1305Block
import all Rind.Mcu.Poly1305Tag
import all Rind.Mcu.Poly1305Words
public import Rind.Mcu.AesModesWitnesses
public import Rind.Mcu.AesScheduleWitnesses
public import Rind.Mcu.KwWitnesses
public import Rind.Mcu.GcmWitnesses
public import Rind.Mcu.ChaChaWitnesses
public import Rind.Mcu.HashWitnesses
public import Rind.Mcu.PolyWitnesses
public import Rind.Mcu.Md5
public import Rind.Mcu.Sha512
public import Rind.Mcu.HmacApi
public import Rind.Mcu.ChaCha20Poly1305Api
public import Rind.Mcu.PanicFree
public import Rind.Mcu.RsaWitnesses
public import Rind.Mcu.Edwards.Ed25519Witnesses
@[expose] public section
set_option rind.requireWitness true
open rind.mcu

/-!
The axioms the SHA-512 family's theorems on 32-bit microcontrollers rest on:
Lean's own, and nothing else. The rolled SHA-512 block function is proven
here; `RunsSha512`, a hypothesis of the SHA-512 family's theorems, states only
its entry checks.
MD5's digest API rests on no axiom, only on `Rind.Hide`'s hand model of
the optimiser barrier its steps run; `RunsMd5`, its hypothesis, states only
its entry checks.
RSA verification on 32-bit limbs rests on Lean's own, with its word routines,
Montgomery products and eager PKCS#1 DER encoder proven here, the last
Montgomery product in `rsa2048_mont_products`. Its key loading theorems and
the panic freedom of verifying from DER are pinned with compiled witnesses.
Ed25519 also uses BAIF's RustAx.subtle contract. The Edwards families pin
all six signature API theorems for each limb width this target runs.
The bitsliced AES's keys, both block directions, counter mode, and CBC rest
on Lean's own and `bv_decide`'s, as do `cipher::Aes`'s keys, block, CTR, and
CBC APIs above it, key wrap, AES's QUIC header protection, and one-shot
AES-GCM, its integer GHASH included, through `aead::Key` and the custom-IV key;
`RunsAes` and `RunsAesGcm`, their hypotheses, state only their entry checks.
A change here is a change to the trust base.
-/

/-- info: rind.mcu.witness.schedule.new witnesses rind.mcu.aes_key_new_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes_key_new_spec using witness.schedule.new
#bv_axioms aes_key_new_spec

/-- info: rind.mcu.witness.schedule.decNew witnesses rind.mcu.aes_dec_key_new_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes_dec_key_new_spec using witness.schedule.decNew
#bv_axioms aes_dec_key_new_spec

/-- info: rind.mcu.witness.schedule.encrypt witnesses rind.mcu.aes_key_encrypt_block_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes_key_encrypt_block_spec using witness.schedule.encrypt
#bv_axioms aes_key_encrypt_block_spec

/-- info: rind.mcu.witness.schedule.decrypt witnesses rind.mcu.aes_dec_key_decrypt_block_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes_dec_key_decrypt_block_spec using witness.schedule.decrypt
#bv_axioms aes_dec_key_decrypt_block_spec

/-- info: rind.mcu.witness.schedule.ctr32 witnesses rind.mcu.aes_key_ctr32_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes_key_ctr32_spec using witness.schedule.ctr32
#bv_axioms aes_key_ctr32_spec

/-- info: rind.mcu.witness.schedule.cbcEncrypt witnesses rind.mcu.aes_key_cbc_encrypt_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes_key_cbc_encrypt_spec using witness.schedule.cbcEncrypt
#bv_axioms aes_key_cbc_encrypt_spec

/-- info: rind.mcu.witness.schedule.cbcDecrypt witnesses rind.mcu.aes_dec_key_cbc_decrypt_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes_dec_key_cbc_decrypt_spec using witness.schedule.cbcDecrypt
#bv_axioms aes_dec_key_cbc_decrypt_spec

/-- info: rind.mcu.aes.witness.expandKey witnesses rind.mcu.aes.expand_key_mode_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.expand_key_mode_spec using aes.witness.expandKey
#bv_axioms aes.expand_key_mode_spec

/-- info: rind.mcu.aes.witness.decKeyNew witnesses rind.mcu.aes.dec_key_new_mode_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.dec_key_new_mode_spec using aes.witness.decKeyNew
#bv_axioms aes.dec_key_new_mode_spec

/-- info: rind.mcu.aes.witness.aesNew witnesses rind.mcu.aes.aes_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.aes_new using aes.witness.aesNew
#bv_axioms aes.aes_new

/-- info: rind.mcu.aes.witness.aesEncrypt witnesses rind.mcu.aes.aes_encrypt_block; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.aes_encrypt_block using aes.witness.aesEncrypt
#bv_axioms aes.aes_encrypt_block

/-- info: rind.mcu.aes.witness.ctrApply witnesses rind.mcu.aes.aes_ctr_apply_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes.aes_ctr_apply_spec using aes.witness.ctrApply
#bv_axioms aes.aes_ctr_apply_spec

/-- info: rind.mcu.aes.witness.cbcEncrypt witnesses rind.mcu.aes.aes_cbc_encrypt_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes.aes_cbc_encrypt_spec using aes.witness.cbcEncrypt
#bv_axioms aes.aes_cbc_encrypt_spec

/-- info: rind.mcu.aes.witness.cbcDecrypt witnesses rind.mcu.aes.aes_cbc_decrypt_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes.aes_cbc_decrypt_spec using aes.witness.cbcDecrypt
#bv_axioms aes.aes_cbc_decrypt_spec

/-- info: rind.mcu.aes.witness.ctrNew witnesses rind.mcu.aes.aes_ctr_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.aes_ctr_new_spec using aes.witness.ctrNew
#bv_axioms aes.aes_ctr_new_spec

/-- info: rind.mcu.aes.witness.ctrApi witnesses rind.mcu.aes.aes_ctr_apply_keystream_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.aes_ctr_apply_keystream_spec using aes.witness.ctrApi
#bv_axioms aes.aes_ctr_apply_keystream_spec

/-- info: rind.mcu.aes.witness.cbcEncNew witnesses rind.mcu.aes.aes_cbc_encrypting_key_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.aes_cbc_encrypting_key_new_spec using aes.witness.cbcEncNew
#bv_axioms aes.aes_cbc_encrypting_key_new_spec

/-- info: rind.mcu.aes.witness.cbcDecNew witnesses rind.mcu.aes.aes_cbc_decrypting_key_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.aes_cbc_decrypting_key_new_spec using aes.witness.cbcDecNew
#bv_axioms aes.aes_cbc_decrypting_key_new_spec

/-- info: rind.mcu.aes.witness.cbcEncryptBlocks witnesses rind.mcu.aes.aes_cbc_encrypt_blocks_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.aes_cbc_encrypt_blocks_spec using aes.witness.cbcEncryptBlocks
#bv_axioms aes.aes_cbc_encrypt_blocks_spec

/-- info: rind.mcu.aes.witness.cbcDecryptBlocks witnesses rind.mcu.aes.aes_cbc_decrypt_blocks_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.aes_cbc_decrypt_blocks_spec using aes.witness.cbcDecryptBlocks
#bv_axioms aes.aes_cbc_decrypt_blocks_spec

/-- info: rind.mcu.aes.witness.cbcDecryptApi witnesses rind.mcu.aes.aes_cbc_decrypting_key_decrypt_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.aes_cbc_decrypting_key_decrypt_spec using aes.witness.cbcDecryptApi
#bv_axioms aes.aes_cbc_decrypting_key_decrypt_spec

/-- info: rind.mcu.aes.witness.cbcEncryptVec witnesses rind.mcu.aes.aes_cbc_encrypt_vec_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.aes_cbc_encrypt_vec_spec using aes.witness.cbcEncryptVec
#bv_axioms aes.aes_cbc_encrypt_vec_spec

/-- info: rind.mcu.aes.witness.kekNew witnesses rind.mcu.aes.kek_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.kek_new_spec using aes.witness.kekNew

/-- info: 'rind.mcu.aes.kek_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes.kek_new_spec

/-- info: rind.mcu.aes.witness.kekWrap witnesses rind.mcu.aes.kek_wrap_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.kek_wrap_spec using aes.witness.kekWrap
#bv_axioms aes.kek_wrap_spec

/-- info: rind.mcu.aes.witness.kekUnwrap witnesses rind.mcu.aes.kek_unwrap_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.kek_unwrap_spec using aes.witness.kekUnwrap
#bv_axioms aes.kek_unwrap_spec

/-- info: rind.mcu.aes.witness.kekWrapPadded witnesses rind.mcu.aes.kek_wrap_padded_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.kek_wrap_padded_spec using aes.witness.kekWrapPadded
#bv_axioms aes.kek_wrap_padded_spec

/-- info: rind.mcu.aes.witness.kekUnwrapPadded witnesses rind.mcu.aes.kek_unwrap_padded_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.kek_unwrap_padded_spec using aes.witness.kekUnwrapPadded
#bv_axioms aes.kek_unwrap_padded_spec

/-- info: rind.mcu.aes.witness.kekWrapKey witnesses rind.mcu.aes.kek_wrap_key_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.kek_wrap_key_spec using aes.witness.kekWrapKey
#bv_axioms aes.kek_wrap_key_spec

/-- info: rind.mcu.aes.witness.kekUnwrapKey witnesses rind.mcu.aes.kek_unwrap_key_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.kek_unwrap_key_spec using aes.witness.kekUnwrapKey
#bv_axioms aes.kek_unwrap_key_spec

/-- info: rind.mcu.aes.witness.kekUnwrapKey witnesses rind.mcu.aes.kek_unwrap_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.kek_unwrap_panic_free using aes.witness.kekUnwrapKey
#bv_axioms aes.kek_unwrap_panic_free

/-- info: rind.mcu.witness.gcm.gcmNew witnesses rind.mcu.aes.aes_gcm_new_spec; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.aes_gcm_new_spec using witness.gcm.gcmNew
#bv_axioms aes.aes_gcm_new_spec

/-- info: rind.mcu.witness.gcm.gcmEncrypt witnesses rind.mcu.aes.aes_gcm_encrypt_spec; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.aes_gcm_encrypt_spec using witness.gcm.gcmEncrypt
#bv_axioms aes.aes_gcm_encrypt_spec

/-- info: rind.mcu.witness.gcm.gcmDecrypt witnesses rind.mcu.aes.aes_gcm_decrypt_spec; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.aes_gcm_decrypt_spec using witness.gcm.gcmDecrypt
#bv_axioms aes.aes_gcm_decrypt_spec

/-- info: rind.mcu.witness.gcm.gcmEncryptAny witnesses rind.mcu.aes.aes_gcm_encrypt_any_spec; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.aes_gcm_encrypt_any_spec using witness.gcm.gcmEncryptAny
#bv_axioms aes.aes_gcm_encrypt_any_spec

/-- info: rind.mcu.witness.gcm.gcmDecryptAny witnesses rind.mcu.aes.aes_gcm_decrypt_any_spec; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness aes.aes_gcm_decrypt_any_spec using witness.gcm.gcmDecryptAny
#bv_axioms aes.aes_gcm_decrypt_any_spec

/-- info: rind.mcu.witness.gcm.keyNew witnesses rind.mcu.aes_gcm_new; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes_gcm_new using witness.gcm.keyNew
#bv_axioms aes_gcm_new

/-- info: rind.mcu.witness.gcm.keySealer witnesses rind.mcu.aes_gcm_sealer; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes_gcm_sealer using witness.gcm.keySealer
#bv_axioms aes_gcm_sealer

/-- info: rind.mcu.witness.gcm.keySeal witnesses rind.mcu.aes_gcm_seal; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes_gcm_seal using witness.gcm.keySeal
#bv_axioms aes_gcm_seal

/-- info: rind.mcu.witness.gcm.keyAppend witnesses rind.mcu.aes_gcm_seal_append_tag; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes_gcm_seal_append_tag using witness.gcm.keyAppend
#bv_axioms aes_gcm_seal_append_tag

/-- info: rind.mcu.witness.gcm.keyAppendVec witnesses rind.mcu.aes_gcm_seal_append_tag_vec; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes_gcm_seal_append_tag_vec using witness.gcm.keyAppendVec
#bv_axioms aes_gcm_seal_append_tag_vec

/-- info: rind.mcu.witness.gcm.keyOpenTag witnesses rind.mcu.aes_gcm_open_separate_tag; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness aes_gcm_open_separate_tag using witness.gcm.keyOpenTag
#bv_axioms aes_gcm_open_separate_tag

/-- info: rind.mcu.witness.gcm.keyOpen witnesses rind.mcu.aes_gcm_open; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness aes_gcm_open using witness.gcm.keyOpen
#bv_axioms aes_gcm_open

/-- info: rind.mcu.witness.gcm.customNew witnesses rind.mcu.gcm_key_new; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness gcm_key_new using witness.gcm.customNew
#bv_axioms gcm_key_new

/-- info: rind.mcu.witness.gcm.customSeal witnesses rind.mcu.gcm_key_seal; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness gcm_key_seal using witness.gcm.customSeal
#bv_axioms gcm_key_seal

/-- info: rind.mcu.witness.gcm.customAppend witnesses rind.mcu.gcm_key_seal_append_tag; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness gcm_key_seal_append_tag using witness.gcm.customAppend
#bv_axioms gcm_key_seal_append_tag

/-- info: rind.mcu.witness.gcm.customOpenTag witnesses rind.mcu.gcm_key_open_separate_tag; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness gcm_key_open_separate_tag using witness.gcm.customOpenTag
#bv_axioms gcm_key_open_separate_tag

/-- info: rind.mcu.witness.gcm.customOpen witnesses rind.mcu.gcm_key_open; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness gcm_key_open using witness.gcm.customOpen
#bv_axioms gcm_key_open

/-- info: rind.mcu.witness.gcm.keyOpenTag witnesses rind.mcu.aes_gcm_open_separate_tag_panic_free; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness aes_gcm_open_separate_tag_panic_free using witness.gcm.keyOpenTag
#bv_axioms aes_gcm_open_separate_tag_panic_free

/-- info: rind.mcu.witness.gcm.keyOpen witnesses rind.mcu.aes_gcm_open_panic_free; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness aes_gcm_open_panic_free using witness.gcm.keyOpen
#bv_axioms aes_gcm_open_panic_free

/-- info: rind.mcu.witness.gcm.customOpenTag witnesses rind.mcu.gcm_key_open_separate_tag_panic_free; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness gcm_key_open_separate_tag_panic_free using witness.gcm.customOpenTag
#bv_axioms gcm_key_open_separate_tag_panic_free

/-- info: rind.mcu.witness.gcm.customOpen witnesses rind.mcu.gcm_key_open_panic_free; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness gcm_key_open_panic_free using witness.gcm.customOpen
#bv_axioms gcm_key_open_panic_free

/-- info: rind.mcu.witness.gcm.headerNew witnesses rind.mcu.aes_header_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes_header_new using witness.gcm.headerNew
#bv_axioms aes_header_new

/-- info: rind.mcu.witness.gcm.headerMask witnesses rind.mcu.aes_header_mask; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness aes_header_mask using witness.gcm.headerMask
#bv_axioms aes_header_mask

/-- info: rind.mcu.witness.digest witnesses rind.mcu.sha512_family_digest; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness sha512_family_digest using witness.digest

/-- info: 'rind.mcu.sha512_family_digest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha512_family_digest

/-- info: rind.mcu.witness.digestContext witnesses rind.mcu.sha512_family_context; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness sha512_family_context using witness.digestContext

/-- info: 'rind.mcu.sha512_family_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha512_family_context

/-- info: rind.mcu.witness.sign witnesses rind.mcu.sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness sign_spec using witness.sign

/-- info: 'rind.mcu.sign_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sign_spec

/-- info: rind.mcu.witness.verify witnesses rind.mcu.verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness verify_spec using witness.verify

/-- info: 'rind.mcu.verify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verify_spec

/-- info: rind.mcu.witness.withKey witnesses rind.mcu.context_with_key_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness context_with_key_spec using witness.withKey

/-- info: 'rind.mcu.context_with_key_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms context_with_key_spec

/-- info: rind.mcu.witness.update witnesses rind.mcu.context_update_spec'; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness context_update_spec' using witness.update

/-- info: 'rind.mcu.context_update_spec'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms context_update_spec'

/-- info: rind.mcu.witness.finish witnesses rind.mcu.context_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness context_sign_spec using witness.finish

/-- info: 'rind.mcu.context_sign_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms context_sign_spec

/-- info: rind.mcu.witness.chachaKey witnesses rind.mcu.chacha20_new; outside facts: [] -/
#guard_msgs in
#check_witness chacha20_new using witness.chachaKey

/-- info: 'rind.mcu.chacha20_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_new

/-- info: rind.mcu.witness.mask witnesses rind.mcu.chacha20_mask; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness chacha20_mask using witness.mask

/-- info: 'rind.mcu.chacha20_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_mask

/-- info: rind.mcu.witness.hChaCha witnesses rind.mcu.chacha.hchacha20_spec; outside facts: [] -/
#guard_msgs in
#check_witness chacha.hchacha20_spec using witness.hChaCha

/-- info: 'rind.mcu.chacha.hchacha20_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha.hchacha20_spec

/-- info: rind.mcu.witness.cipher witnesses rind.mcu.chacha.cipher_spec; outside facts: [] -/
#guard_msgs in
#check_witness chacha.cipher_spec using witness.cipher

/-- info: 'rind.mcu.chacha.cipher_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha.cipher_spec

/-- info: rind.mcu.witness.absorb witnesses rind.mcu.poly.absorb; outside facts: [] -/
#guard_msgs in
#check_witness poly.absorb using witness.absorb

/-- info: 'rind.mcu.poly.absorb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms poly.absorb

/-- info: rind.mcu.witness.split witnesses rind.mcu.poly.split_spec; outside facts: [] -/
#guard_msgs in
#check_witness poly.split_spec using witness.split

/-- info: 'rind.mcu.poly.split_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms poly.split_spec

/-- info: rind.mcu.witness.carry witnesses rind.mcu.poly.carry_spec; outside facts: [] -/
#guard_msgs in
#check_witness poly.carry_spec using witness.carry

/-- info: 'rind.mcu.poly.carry_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms poly.carry_spec

/-- info: rind.mcu.witness.normalize witnesses rind.mcu.poly.normalize; outside facts: [] -/
#guard_msgs in
#check_witness poly.normalize using witness.normalize

/-- info: 'rind.mcu.poly.normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms poly.normalize

/-!
The Poly1305 word identities use `bv_decide`. As in `Rind.Armv7.Axioms`,
allow the compiled LRAT checker's certificates and Lean's own axioms.
The opaque alignment choice has no specification axiom. Both loads must
give the same answer.
-/

/-- info: rind.mcu.witness.mac witnesses rind.mcu.poly.mac_spec; outside facts: [] -/
#guard_msgs in
#check_witness poly.mac_spec using witness.mac
#bv_axioms poly.mac_spec

/-- info: rind.mcu.witness.sealSpec witnesses rind.mcu.chacha20poly1305.seal_spec; outside facts: [] -/
#guard_msgs in
#check_witness chacha20poly1305.seal_spec using witness.sealSpec
#bv_axioms chacha20poly1305.seal_spec

/-- info: rind.mcu.witness.openTag witnesses rind.mcu.chacha20poly1305.open_spec; outside facts: [low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness chacha20poly1305.open_spec using witness.openTag
#bv_axioms chacha20poly1305.open_spec

/-- info: rind.mcu.witness.encrypt witnesses rind.mcu.chacha20poly1305.encrypt_spec; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness chacha20poly1305.encrypt_spec using witness.encrypt
#bv_axioms chacha20poly1305.encrypt_spec

/-- info: rind.mcu.witness.decrypt witnesses rind.mcu.chacha20poly1305.decrypt_spec; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness chacha20poly1305.decrypt_spec using witness.decrypt
#bv_axioms chacha20poly1305.decrypt_spec

/-- info: rind.mcu.witness.xencrypt witnesses rind.mcu.chacha20poly1305.xencrypt_spec; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness chacha20poly1305.xencrypt_spec using witness.xencrypt
#bv_axioms chacha20poly1305.xencrypt_spec

/-- info: rind.mcu.witness.xdecrypt witnesses rind.mcu.chacha20poly1305.xdecrypt_spec; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness chacha20poly1305.xdecrypt_spec using witness.xdecrypt
#bv_axioms chacha20poly1305.xdecrypt_spec

/-- info: rind.mcu.witness.chachaKey witnesses rind.mcu.chacha20poly1305.chacha20_poly1305_new; outside facts: [] -/
#guard_msgs in
#check_witness chacha20poly1305.chacha20_poly1305_new using witness.chachaKey
#bv_axioms chacha20poly1305.chacha20_poly1305_new

/-- info: rind.mcu.witness.chachaSeal witnesses rind.mcu.chacha20poly1305.chacha20_poly1305_seal; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness chacha20poly1305.chacha20_poly1305_seal using witness.chachaSeal
#bv_axioms chacha20poly1305.chacha20_poly1305_seal

/-- info: rind.mcu.witness.chachaAppend witnesses rind.mcu.chacha20poly1305.chacha20_poly1305_seal_append_tag; outside facts: [∃
   e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness chacha20poly1305.chacha20_poly1305_seal_append_tag using witness.chachaAppend
#bv_axioms chacha20poly1305.chacha20_poly1305_seal_append_tag

/-- info: rind.mcu.witness.chachaOpenTag witnesses rind.mcu.chacha20poly1305.chacha20_poly1305_open_separate_tag; outside facts: [∃
   e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness chacha20poly1305.chacha20_poly1305_open_separate_tag using witness.chachaOpenTag
#bv_axioms chacha20poly1305.chacha20_poly1305_open_separate_tag

/-- info: rind.mcu.witness.chachaOpen witnesses rind.mcu.chacha20poly1305.chacha20_poly1305_open; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness chacha20poly1305.chacha20_poly1305_open using witness.chachaOpen
#bv_axioms chacha20poly1305.chacha20_poly1305_open

/-- info: rind.mcu.witness.bytes32 witnesses rind.mcu.chacha20poly1305.randomized_nonce_key_new; outside facts: [] -/
#guard_msgs in
#check_witness chacha20poly1305.randomized_nonce_key_new using witness.bytes32
#bv_axioms chacha20poly1305.randomized_nonce_key_new

/-- info: rind.mcu.witness.randomAppend witnesses rind.mcu.chacha20poly1305.randomized_nonce_key_seal_append_tag; outside facts: [∃
   e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 24#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness chacha20poly1305.randomized_nonce_key_seal_append_tag using witness.randomAppend
#bv_axioms chacha20poly1305.randomized_nonce_key_seal_append_tag

/-- info: rind.mcu.witness.randomAppendVec witnesses rind.mcu.chacha20poly1305.randomized_nonce_key_seal_append_tag_vec; outside facts: [∃
   e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 24#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness chacha20poly1305.randomized_nonce_key_seal_append_tag_vec using witness.randomAppendVec
#bv_axioms chacha20poly1305.randomized_nonce_key_seal_append_tag_vec

/-- info: rind.mcu.witness.randomOpen witnesses rind.mcu.chacha20poly1305.randomized_nonce_key_open; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness chacha20poly1305.randomized_nonce_key_open using witness.randomOpen
#bv_axioms chacha20poly1305.randomized_nonce_key_open

/-- info: rind.mcu.witness.chachaOpen witnesses rind.mcu.chacha20_poly1305_open_panic_free; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness chacha20_poly1305_open_panic_free using witness.chachaOpen
#bv_axioms chacha20_poly1305_open_panic_free

/-- info: rind.mcu.witness.chachaOpenTag witnesses rind.mcu.chacha20_poly1305_open_separate_tag_panic_free; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness chacha20_poly1305_open_separate_tag_panic_free using witness.chachaOpenTag
#bv_axioms chacha20_poly1305_open_separate_tag_panic_free

/-- info: rind.mcu.witness.randomOpen witnesses rind.mcu.randomized_nonce_key_open_panic_free; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness randomized_nonce_key_open_panic_free using witness.randomOpen
#bv_axioms randomized_nonce_key_open_panic_free

/-- info: rind.mcu.witness.md5Digest witnesses rind.mcu.md5_digest_api_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness md5_digest_api_spec using witness.md5Digest

/-- info: 'rind.mcu.md5_digest_api_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms md5_digest_api_spec

/-- info: rind.mcu.witness.md5Context witnesses rind.mcu.md5_context_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness md5_context_spec using witness.md5Context

/-- info: 'rind.mcu.md5_context_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms md5_context_spec

section
open rind.mcu.edwards

/-- info: rind.mcu.edwards.witness.ed25519Generate witnesses rind.mcu.edwards.ed25519_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness ed25519_generate using edwards.witness.ed25519Generate

/-- info: 'rind.mcu.edwards.ed25519_generate' depends on axioms: [propext, Classical.choice, Quot.sound, RustAx.subtle] -/
#guard_msgs in
#print axioms ed25519_generate

/-- info: rind.mcu.edwards.witness.ed25519Load witnesses rind.mcu.edwards.ed25519_from_seed_and_public_key; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness ed25519_from_seed_and_public_key using edwards.witness.ed25519Load

/-- info: 'rind.mcu.edwards.ed25519_from_seed_and_public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle] -/
#guard_msgs in
#print axioms ed25519_from_seed_and_public_key

/-- info: rind.mcu.edwards.witness.ed25519Sign witnesses rind.mcu.edwards.ed25519_sign; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness ed25519_sign using edwards.witness.ed25519Sign

/-- info: 'rind.mcu.edwards.ed25519_sign' depends on axioms: [propext, Classical.choice, Quot.sound, RustAx.subtle] -/
#guard_msgs in
#print axioms ed25519_sign

/-- info: rind.mcu.edwards.witness.ed25519Public witnesses rind.mcu.edwards.ed25519_key_pair_public_key; outside facts: []; additional axioms: [RustAx.subtle] -/
#guard_msgs in
#check_witness ed25519_key_pair_public_key using edwards.witness.ed25519Public
  with [RustAx.subtle]

/-- info: 'rind.mcu.edwards.ed25519_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ed25519_key_pair_public_key

/-- info: rind.mcu.edwards.witness.ed25519Verify witnesses rind.mcu.edwards.ed25519_key_pair_verify; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness ed25519_key_pair_verify using edwards.witness.ed25519Verify

/-- info: 'rind.mcu.edwards.ed25519_key_pair_verify' depends on axioms: [propext, Classical.choice, Quot.sound, RustAx.subtle] -/
#guard_msgs in
#print axioms ed25519_key_pair_verify

/-- info: rind.mcu.edwards.witness.ed25519Parse witnesses rind.mcu.edwards.ed25519_public_key_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness ed25519_public_key_new using edwards.witness.ed25519Parse

/-- info: 'rind.mcu.edwards.ed25519_public_key_new' depends on axioms: [propext, Classical.choice, Quot.sound, RustAx.subtle] -/
#guard_msgs in
#print axioms ed25519_public_key_new

/-- info: rind.mcu.edwards.witness.ed25519Parse witnesses rind.mcu.edwards.ed25519_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness ed25519_pkcs8_panic_free using edwards.witness.ed25519Parse

/-- info: 'rind.mcu.edwards.ed25519_pkcs8_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound, RustAx.subtle] -/
#guard_msgs (whitespace := lax) in
#print axioms ed25519_pkcs8_panic_free

/-- info: rind.mcu.edwards.witness.ed25519Parse witnesses rind.mcu.edwards.ed25519_spki_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness ed25519_spki_panic_free using edwards.witness.ed25519Parse

/-- info: 'rind.mcu.edwards.ed25519_spki_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound, RustAx.subtle] -/
#guard_msgs (whitespace := lax) in
#print axioms ed25519_spki_panic_free

/-- info: rind.mcu.edwards.witness.ed25519Parse witnesses rind.mcu.edwards.ed25519_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness ed25519_verify_panic_free using edwards.witness.ed25519Parse

/-- info: 'rind.mcu.edwards.ed25519_verify_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound, RustAx.subtle] -/
#guard_msgs (whitespace := lax) in
#print axioms ed25519_verify_panic_free

end

/-- info: rind.mcu.witness.rsaPkcs1 witnesses rind.mcu.rsa_pkcs1_sha256_verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_pkcs1_sha256_verify_spec using witness.rsaPkcs1

/-- info: 'rind.mcu.rsa_pkcs1_sha256_verify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_pkcs1_sha256_verify_spec

/-- info: rind.mcu.witness.rsaPss witnesses rind.mcu.rsa_pss_sha256_verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_pss_sha256_verify_spec using witness.rsaPss

/-- info: 'rind.mcu.rsa_pss_sha256_verify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_pss_sha256_verify_spec

/-- info: rind.mcu.witness.rsaVerify witnesses rind.mcu.pkcs1_sha256_verify; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness pkcs1_sha256_verify using witness.rsaVerify

/-- info: 'rind.mcu.pkcs1_sha256_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pkcs1_sha256_verify

/-- info: rind.mcu.witness.rsaVerifyPss witnesses rind.mcu.pss_sha256_verify; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness pss_sha256_verify using witness.rsaVerifyPss

/-- info: 'rind.mcu.pss_sha256_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pss_sha256_verify

/-- info: rind.mcu.witness.rsaVerifyLong witnesses rind.mcu.rsa_pkcs1_sha384_verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_pkcs1_sha384_verify_spec using witness.rsaVerifyLong

/-- info: 'rind.mcu.rsa_pkcs1_sha384_verify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_pkcs1_sha384_verify_spec

/-- info: rind.mcu.witness.rsaVerifyLong witnesses rind.mcu.rsa_pkcs1_sha512_verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_pkcs1_sha512_verify_spec using witness.rsaVerifyLong

/-- info: 'rind.mcu.rsa_pkcs1_sha512_verify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_pkcs1_sha512_verify_spec

/-- info: rind.mcu.witness.rsaVerifyLong witnesses rind.mcu.rsa_pss_sha384_verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_pss_sha384_verify_spec using witness.rsaVerifyLong

/-- info: 'rind.mcu.rsa_pss_sha384_verify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_pss_sha384_verify_spec

/-- info: rind.mcu.witness.rsaVerifyLong witnesses rind.mcu.rsa_pss_sha512_verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_pss_sha512_verify_spec using witness.rsaVerifyLong

/-- info: 'rind.mcu.rsa_pss_sha512_verify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_pss_sha512_verify_spec

/-- info: rind.mcu.witness.rsa2048Mont witnesses rind.mcu.rsa2048_mont_products; outside facts: [] -/
#guard_msgs in
#check_witness rsa2048_mont_products using witness.rsa2048Mont

/-- info: 'rind.mcu.rsa2048_mont_products' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa2048_mont_products

/-- info: rind.mcu.witness.rsaVerifySafe witnesses rind.mcu.rsa_sha256_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_sha256_verify_panic_free using witness.rsaVerifySafe

/-- info: 'rind.mcu.rsa_sha256_verify_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_sha256_verify_panic_free

/-- info: rind.mcu.witness.rsaVerifySafe witnesses rind.mcu.rsa_sha256_any_salt_1024_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_sha256_any_salt_1024_verify_panic_free using witness.rsaVerifySafe

/-- info: 'rind.mcu.rsa_sha256_any_salt_1024_verify_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_sha256_any_salt_1024_verify_panic_free

/-- info: rind.mcu.witness.rsaSha1VerifySafe witnesses rind.mcu.rsa_sha1_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_sha1_verify_panic_free using witness.rsaSha1VerifySafe

/-- info: 'rind.mcu.rsa_sha1_verify_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_sha1_verify_panic_free

/-- info: rind.mcu.witness.rsaSha512VerifySafe witnesses rind.mcu.rsa_sha512_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_sha512_verify_panic_free using witness.rsaSha512VerifySafe

/-- info: 'rind.mcu.rsa_sha512_verify_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_sha512_verify_panic_free

/-! RSA key loading and DER verification on 32-bit limbs, with compiled
witnesses for each public entry point. -/

/-- info: rind.mcu.witness.rsaFromPkcs1 witnesses rind.mcu.rsa_signature_from_pkcs1_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_pkcs1_spec using witness.rsaFromPkcs1

/-- info: 'rind.mcu.rsa_signature_from_pkcs1_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_signature_from_pkcs1_spec

/-- info: rind.mcu.witness.rsaSpki witnesses rind.mcu.rsa_signature_from_spki_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_spki_spec using witness.rsaSpki

/-- info: 'rind.mcu.rsa_signature_from_spki_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_signature_from_spki_spec

/-- info: rind.mcu.witness.rsaComponents witnesses rind.mcu.rsa_signature_from_components_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_components_spec using witness.rsaComponents

/-- info: 'rind.mcu.rsa_signature_from_components_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_signature_from_components_spec

/-- info: rind.mcu.witness.rsaLoad witnesses rind.mcu.rsa_signature_from_pkcs1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_pkcs1_panic_free using witness.rsaLoad

/-- info: 'rind.mcu.rsa_signature_from_pkcs1_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_signature_from_pkcs1_panic_free

/-- info: rind.mcu.witness.rsaLoad witnesses rind.mcu.rsa_signature_from_spki_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_spki_panic_free using witness.rsaLoad

/-- info: 'rind.mcu.rsa_signature_from_spki_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_signature_from_spki_panic_free

/-- info: rind.mcu.witness.rsaComponentsSafe witnesses rind.mcu.rsa_signature_from_components_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_components_panic_free using witness.rsaComponentsSafe

/-- info: 'rind.mcu.rsa_signature_from_components_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_signature_from_components_panic_free

/-- info: rind.mcu.witness.rsaLoadVerifySafe witnesses rind.mcu.rsa_spki_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_spki_verify_panic_free using witness.rsaLoadVerifySafe

/-- info: 'rind.mcu.rsa_spki_verify_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_spki_verify_panic_free

/-- info: rind.mcu.witness.rsaLoadVerifySafe witnesses rind.mcu.rsa_pkcs1_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_pkcs1_verify_panic_free using witness.rsaLoadVerifySafe

/-- info: 'rind.mcu.rsa_pkcs1_verify_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_pkcs1_verify_panic_free
