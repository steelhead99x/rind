module
import all Rind.FunsExternal
import all Rind.Armv7.FunsExternal
import all Rind.Armv7.Curve25519.FunsExternal
public import Rind.Armv7.Ed25519Witnesses
public import Rind.Armv7.X25519Witnesses
public import Rind.Armv7.DigestWitnesses
public import Rind.Armv7.Sha3Witnesses
public import Rind.Armv7.MlKemApiWitnesses
public import Rind.Armv7.MlKem
public import Rind.Armv7.MlDsaApiWitnesses
public import Rind.Armv7.SlhDsaWitnesses
public import Rind.Armv7.PanicFree
public import Rind.Armv7.ChaChaWitnesses
public import Rind.Armv7.ChaChaCipherWitnesses
import Rind.BvAxioms
-- Inspect the private bv_decide declarations behind the exported proofs.
import all Rind.Aes
import all Rind.AesInverse
import all Rind.AesRoundtrip
import all Rind.Armv7.AesGcm
import all Rind.Armv7.AesHw
import all Rind.Armv7.AesNohw
import all Rind.Armv7.AesNohwCtr
import all Rind.Armv7.AesNohwKey
import all Rind.Armv7.AesNohwLanes
import all Rind.Armv7.AesNohwRound
import all Rind.Armv7.GhashFold
import all Rind.Armv7.GhashNohw
import all Rind.Armv7.HaclPoly1305Block
import all Rind.Armv7.Poly1305Bytes
import all Rind.Armv7.Poly1305Key
public import Rind.Armv7.Md5
public import Rind.Armv7.ChaCha20
public import Rind.Armv7.ChaCha20Api
public import Rind.Armv7.ChaCha20Cipher
public import Rind.Armv7.ChaCha20Poly1305Api
public import Rind.Armv7.ChaCha20Poly1305
public import Rind.Armv7.XChaCha20Poly1305
public import Rind.Armv7.HaclPoly1305Buffer
public import Rind.Armv7.X25519Agreement
public import Rind.Armv7.Ed25519
public import Rind.Armv7.AeadWitnesses
public import Rind.Armv7.AesWitnesses
public import Rind.Armv7.AesScheduleWitnesses
public import Rind.Armv7.AesModes
public import Rind.Armv7.AesModesApi
public import Rind.Armv7.AesCtr128
public import Rind.Armv7.GcmKey
public import Rind.Armv7.GhashNeon
public import Rind.Armv7.DigestApi
public import Rind.Armv7.EcdsaPanicFree
public import Rind.Armv7.Sha512
public import Rind.Armv7.HmacApi
public import Rind.Armv7.Poly1305Mac
@[expose] public section
open rind.armv7.aes rind.armv7.chacha20 rind.armv7.symmetric rind.armv7.curve25519 rind.armv7.curves
set_option rind.requireWitness true
open rind.armv7

private abbrev ecdsaSigningEmptyBytes : Aeneas.Std.Slice Aeneas.Std.U8 :=
  (Aeneas.Std.Array.repeat 0#usize 0#u8).to_slice

namespace rind.armv7.witness

theorem p256SigningPkcs8 (h : Runs) (held : Held) :
    hypotheses_of% p256_signing_pkcs8_panic_free :=
  ⟨(fun signing => .P256Sha256Fixed signing), (fun key => .P256Sha256Fixed key), h, held, ecdsaSigningEmptyBytes, trivial⟩
theorem p256SigningSec1 (h : Runs) (held : Held) :
    hypotheses_of% p256_signing_sec1_panic_free :=
  ⟨(fun signing => .P256Sha256Fixed signing), (fun key => .P256Sha256Fixed key), h, held, ecdsaSigningEmptyBytes, trivial⟩
theorem p256SigningScalar (h : Runs) (held : Held) :
    hypotheses_of% p256_signing_scalar_panic_free :=
  ⟨(fun signing => .P256Sha256Fixed signing), (fun key => .P256Sha256Fixed key), h, held,
    ecdsaSigningEmptyBytes, ecdsaSigningEmptyBytes, trivial⟩
theorem p384SigningPkcs8 (h : Runs) (held : Held) :
    hypotheses_of% p384_signing_pkcs8_panic_free :=
  ⟨(fun signing => .P384Sha384Fixed signing), (fun key => .P384Sha384Fixed key), h, held, ecdsaSigningEmptyBytes, trivial⟩
theorem p384SigningSec1 (h : Runs) (held : Held) :
    hypotheses_of% p384_signing_sec1_panic_free :=
  ⟨(fun signing => .P384Sha384Fixed signing), (fun key => .P384Sha384Fixed key), h, held, ecdsaSigningEmptyBytes, trivial⟩
theorem p384SigningScalar (h : Runs) (held : Held) :
    hypotheses_of% p384_signing_scalar_panic_free :=
  ⟨(fun signing => .P384Sha384Fixed signing), (fun key => .P384Sha384Fixed key), h, held,
    ecdsaSigningEmptyBytes, ecdsaSigningEmptyBytes, trivial⟩
theorem p521SigningPkcs8 (h : Runs) (held : Held) :
    hypotheses_of% p521_signing_pkcs8_panic_free :=
  ⟨(fun signing => .P521Sha512Fixed signing), (fun key => .P521Sha512Fixed key), h, held, ecdsaSigningEmptyBytes, trivial⟩
theorem p521SigningSec1 (h : Runs) (held : Held) :
    hypotheses_of% p521_signing_sec1_panic_free :=
  ⟨(fun signing => .P521Sha512Fixed signing), (fun key => .P521Sha512Fixed key), h, held, ecdsaSigningEmptyBytes, trivial⟩
theorem p521SigningScalar (h : Runs) (held : Held) :
    hypotheses_of% p521_signing_scalar_panic_free :=
  ⟨(fun signing => .P521Sha512Fixed signing), (fun key => .P521Sha512Fixed key), h, held,
    ecdsaSigningEmptyBytes, ecdsaSigningEmptyBytes, trivial⟩
theorem ecdsaSigningPkcs8 (h : Runs) (held : Held) :
    hypotheses_of% ecdsa_signing_pkcs8_panic_free :=
  ⟨h, held, ecdsaSigningEmptyBytes, trivial⟩
theorem ecdsaSigningSec1 (h : Runs) (held : Held) :
    hypotheses_of% ecdsa_signing_sec1_panic_free :=
  ⟨h, held, ecdsaSigningEmptyBytes, trivial⟩
theorem ecdsaSigningScalar (h : Runs) (held : Held) :
    hypotheses_of% ecdsa_signing_scalar_panic_free :=
  ⟨h, held, ecdsaSigningEmptyBytes, ecdsaSigningEmptyBytes, trivial⟩

end rind.armv7.witness

-- Keep the private names in the #print axioms pins fully qualified.
set_option pp.privateNames true

/-!
The axioms each theorem rests on, beyond Lean's own. X25519's and
Ed25519's use Beneficial AI Foundation's checked curve25519-dalek proofs
with the external contracts pinned in `Rind.Armv7.Dalek`.
X25519's agreement also uses the generated NEON ladder axiom. Ed25519,
the digest API and HMAC use the SHA wrapper theorems derived from
`Rind.Armv7.Generated.HolLight`. The generator reads three HOL Light
statements each for SHA-1 and SHA-256 and two each for SHA-512 and Keccak-f. HMAC verification
also uses the constant-time comparison contracts. ML-KEM, the portable
backend's Rust over SHA-3 and SHAKE, uses the Keccak-f wrapper theorems at
every rank, and decapsulation key parsing and decapsulation the comparison
contracts too.
ML-DSA, the portable backend's Rust too, uses the Keccak-f wrapper theorems
in key generation, signing and verification, and verification and loading a
private key the comparison contracts too.
The AES and GHASH
axioms are below.
MD5's digest API rests on no axiom, only on `Rind.Hide`'s hand model of
the optimiser barrier its steps run; `RunsMd5`, its hypothesis, states only
its entry checks.
A change here is a change to the trust base.
-/

/-- info: rind.armv7.witness.chachaKey witnesses rind.armv7.chacha20_new; outside facts: [] -/
#guard_msgs in
#check_witness chacha20_new using witness.chachaKey

/-- info: 'rind.armv7.chacha20_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_new

/-- info: rind.armv7.witness.mask witnesses rind.armv7.chacha20_mask; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness chacha20_mask using witness.mask

/-- info: 'rind.armv7.chacha20_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_mask

/-- info: rind.armv7.witness.chachaCtr32 witnesses rind.armv7.chacha.ctr32_spec; outside facts: [] -/
#guard_msgs in
#check_witness chacha.ctr32_spec using witness.chachaCtr32

/-- info: 'rind.armv7.chacha.ctr32_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 chacha_neon_spec_generated,
 chacha_nohw_spec_generated] -/
#guard_msgs in
#print axioms chacha.ctr32_spec

/-- info: rind.armv7.witness.chachaCipher witnesses rind.armv7.chacha.cipher_spec; outside facts: [] -/
#guard_msgs in
#check_witness chacha.cipher_spec using witness.chachaCipher

/-- info: 'rind.armv7.chacha.cipher_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 chacha_neon_spec_generated,
 chacha_nohw_spec_generated] -/
#guard_msgs in
#print axioms chacha.cipher_spec

/-- info: rind.armv7.witness.chachaCipherOtk witnesses rind.armv7.chacha.cipher_otk_spec; outside facts: [] -/
#guard_msgs in
#check_witness chacha.cipher_otk_spec using witness.chachaCipherOtk

/-- info: 'rind.armv7.chacha.cipher_otk_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 chacha_neon_spec_generated,
 chacha_nohw_spec_generated] -/
#guard_msgs in
#print axioms chacha.cipher_otk_spec

/-- info: rind.armv7.witness.chachaCheckCounter witnesses rind.armv7.chacha20poly1305.check_counter_spec; outside facts: [] -/
#guard_msgs in
#check_witness chacha20poly1305.check_counter_spec using witness.chachaCheckCounter

/-- info: 'rind.armv7.chacha20poly1305.check_counter_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20poly1305.check_counter_spec

/-- info: rind.armv7.witness.polyMacAfterBlocks witnesses rind.armv7.hacl.mac_after_blocks; outside facts: [] -/
#guard_msgs in
#check_witness hacl.mac_after_blocks using witness.polyMacAfterBlocks

/-- info: 'rind.armv7.hacl.mac_after_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hacl.mac_after_blocks

/-- info: rind.armv7.witness.sha1Compress witnesses rind.armv7.sha1_compress_blocks_spec; outside facts: [∃ o,
   low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok o,
 ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness sha1_compress_blocks_spec using witness.sha1Compress

/-- info: 'rind.armv7.sha1_compress_blocks_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha1_block_data_order_hw_spec_generated,
 sha1_block_data_order_neon_spec_generated,
 sha1_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms sha1_compress_blocks_spec

/-- info: rind.armv7.witness.sha256HashSpec witnesses rind.armv7.sha1_hashSpec; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t,
 ∃ t, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness sha1_hashSpec using witness.sha256HashSpec

/-- info: 'rind.armv7.sha1_hashSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha1_block_data_order_hw_spec_generated,
 sha1_block_data_order_neon_spec_generated,
 sha1_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms sha1_hashSpec

/-- info: rind.armv7.witness.sha256Context witnesses rind.armv7.sha1_context; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t,
 ∃ t, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness sha1_context using witness.sha256Context

/-- info: 'rind.armv7.sha1_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha1_block_data_order_hw_spec_generated,
 sha1_block_data_order_neon_spec_generated,
 sha1_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms sha1_context

/-- info: rind.armv7.witness.sha256Compress witnesses rind.armv7.sha256_compress_blocks_spec; outside facts: [∃ o,
   low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok o,
 ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness sha256_compress_blocks_spec using witness.sha256Compress

/-- info: 'rind.armv7.sha256_compress_blocks_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_neon_spec_generated,
 sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms sha256_compress_blocks_spec

/-- info: rind.armv7.witness.sha256HashSpec witnesses rind.armv7.sha256_hashSpec; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t,
 ∃ t, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness sha256_hashSpec using witness.sha256HashSpec

/-- info: 'rind.armv7.sha256_hashSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_neon_spec_generated,
 sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms sha256_hashSpec

/-- info: rind.armv7.witness.sha256Context witnesses rind.armv7.sha256_context; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t,
 ∃ t, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness sha256_context using witness.sha256Context

/-- info: 'rind.armv7.sha256_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_neon_spec_generated,
 sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms sha256_context

/-- info: rind.armv7.witness.digest witnesses rind.armv7.sha512_family_digest; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness sha512_family_digest using witness.digest

/-- info: 'rind.armv7.sha512_family_digest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha512_block_data_order_neon_spec_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms sha512_family_digest

/-- info: rind.armv7.witness.digestContext witnesses rind.armv7.sha512_family_context; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness sha512_family_context using witness.digestContext

/-- info: 'rind.armv7.sha512_family_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha512_block_data_order_neon_spec_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms sha512_family_context

/-- info: rind.armv7.witness.sha3Digest witnesses rind.armv7.sha3_family_digest; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness sha3_family_digest using witness.sha3Digest

/-- info: 'rind.armv7.sha3_family_digest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms sha3_family_digest

/-- info: rind.armv7.witness.sha3Context witnesses rind.armv7.sha3_family_context; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness sha3_family_context using witness.sha3Context

/-- info: 'rind.armv7.sha3_family_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms sha3_family_context

/-- info: rind.armv7.witness.sha3FinishReset witnesses rind.armv7.sha3_family_finish_reset; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness sha3_family_finish_reset using witness.sha3FinishReset

/-- info: 'rind.armv7.sha3_family_finish_reset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms sha3_family_finish_reset

/-- info: rind.witness.noArguments witnesses rind.armv7.sha3Family_fips202; outside facts: [] -/
#guard_msgs in
#check_witness sha3Family_fips202 using rind.witness.noArguments

/-- info: 'rind.armv7.sha3Family_fips202' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha3Family_fips202

/-- info: rind.armv7.witness.spongeNew witnesses rind.armv7.sponge_new_spec; outside facts: [] -/
#guard_msgs in
#check_witness sponge_new_spec using witness.spongeNew

/-- info: 'rind.armv7.sponge_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sponge_new_spec

/-- info: rind.armv7.witness.absorb witnesses rind.armv7.sponge_absorb_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness sponge_absorb_spec using witness.absorb

/-- info: 'rind.armv7.sponge_absorb_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms sponge_absorb_spec

/-- info: rind.armv7.witness.spongeFinish witnesses rind.armv7.sponge_finish_spec; outside facts: [] -/
#guard_msgs in
#check_witness sponge_finish_spec using witness.spongeFinish

/-- info: 'rind.armv7.sponge_finish_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sponge_finish_spec

/-- info: rind.armv7.witness.squeeze witnesses rind.armv7.squeezing_squeeze_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness squeezing_squeeze_spec using witness.squeeze

/-- info: 'rind.armv7.squeezing_squeeze_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms squeezing_squeeze_spec

/-- info: rind.armv7.witness.shake128New witnesses rind.armv7.shake128x4_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness shake128x4_new_spec using witness.shake128New

/-- info: 'rind.armv7.shake128x4_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms shake128x4_new_spec

/-- info: rind.armv7.witness.shake128Squeeze witnesses rind.armv7.shake128x4_squeeze_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness shake128x4_squeeze_spec using witness.shake128Squeeze

/-- info: 'rind.armv7.shake128x4_squeeze_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms shake128x4_squeeze_spec

/-- info: rind.armv7.witness.shake256Batch witnesses rind.armv7.shake256_batch_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness shake256_batch_spec using witness.shake256Batch

/-- info: 'rind.armv7.shake256_batch_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms shake256_batch_spec

/-- info: rind.armv7.witness.kem.dispatch witnesses rind.armv7.MlKemApi.portable_dispatch; outside facts: [] -/
#guard_msgs in
#check_witness MlKemApi.portable_dispatch using witness.kem.dispatch

/-- info: 'rind.armv7.MlKemApi.portable_dispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.portable_dispatch

/-- info: rind.armv7.witness.kem.fromSeed witnesses rind.armv7.MlKemApi.from_seed_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness MlKemApi.from_seed_fips using witness.kem.fromSeed

/-- info: 'rind.armv7.MlKemApi.from_seed_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlKemApi.from_seed_fips

/-- info: rind.armv7.witness.kem.generate witnesses rind.armv7.MlKemApi.generate_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 64#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlKemApi.generate_fips using witness.kem.generate

/-- info: 'rind.armv7.MlKemApi.generate_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlKemApi.generate_fips

/-- info: rind.armv7.witness.kem.newKey witnesses rind.armv7.MlKemApi.new_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness MlKemApi.new_fips using witness.kem.newKey

/-- info: 'rind.armv7.MlKemApi.new_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlKemApi.new_fips

/-- info: rind.armv7.witness.kem.decapsulate witnesses rind.armv7.MlKemApi.decapsulate_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness MlKemApi.decapsulate_fips using witness.kem.decapsulate

/-- info: 'rind.armv7.MlKemApi.decapsulate_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlKemApi.decapsulate_fips

/-- info: rind.armv7.witness.kem.newKey witnesses rind.armv7.MlKemApi.encapsulation_key_new_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness MlKemApi.encapsulation_key_new_fips using witness.kem.newKey

/-- info: 'rind.armv7.MlKemApi.encapsulation_key_new_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlKemApi.encapsulation_key_new_fips

/-- info: rind.armv7.witness.kem.encapsulate witnesses rind.armv7.MlKemApi.encapsulate_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlKemApi.encapsulate_fips using witness.kem.encapsulate

/-- info: 'rind.armv7.MlKemApi.encapsulate_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlKemApi.encapsulate_fips

/-- info: rind.armv7.witness.kem.message witnesses rind.armv7.MlKemApi.message_encapsulate_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness MlKemApi.message_encapsulate_fips using witness.kem.message

/-- info: 'rind.armv7.MlKemApi.message_encapsulate_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlKemApi.message_encapsulate_fips

/-- info: rind.armv7.witness.kem.toBytes witnesses rind.armv7.MlKemApi.to_bytes_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlKemApi.to_bytes_spec using witness.kem.toBytes

/-- info: 'rind.armv7.MlKemApi.to_bytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.to_bytes_spec

/-- info: rind.armv7.witness.kem.toSeed witnesses rind.armv7.MlKemApi.to_seed_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_secret_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness MlKemApi.to_seed_spec using witness.kem.toSeed

/-- info: 'rind.armv7.MlKemApi.to_seed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.to_seed_spec

/-- info: rind.armv7.witness.kem.publicKey witnesses rind.armv7.MlKemApi.public_key_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemApi.public_key_spec using witness.kem.publicKey

/-- info: 'rind.armv7.MlKemApi.public_key_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.public_key_spec

/-- info: rind.armv7.witness.kem.keyRef witnesses rind.armv7.MlKemApi.encapsulation_key_as_ref_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemApi.encapsulation_key_as_ref_spec using witness.kem.keyRef

/-- info: 'rind.armv7.MlKemApi.encapsulation_key_as_ref_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.encapsulation_key_as_ref_spec

/-- info: rind.armv7.witness.kem.ciphertextNew witnesses rind.armv7.MlKemApi.ciphertext_new_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemApi.ciphertext_new_spec using witness.kem.ciphertextNew

/-- info: 'rind.armv7.MlKemApi.ciphertext_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.ciphertext_new_spec

/-- info: rind.armv7.witness.kem.cipherRef witnesses rind.armv7.MlKemApi.ciphertext_as_ref_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemApi.ciphertext_as_ref_spec using witness.kem.cipherRef

/-- info: 'rind.armv7.MlKemApi.ciphertext_as_ref_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.ciphertext_as_ref_spec

/-- info: rind.armv7.witness.kem.secretRef witnesses rind.armv7.MlKemApi.shared_secret_as_ref_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemApi.shared_secret_as_ref_spec using witness.kem.secretRef

/-- info: 'rind.armv7.MlKemApi.shared_secret_as_ref_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemApi.shared_secret_as_ref_spec

/-- info: rind.armv7.witness.kem.ciphertextNew witnesses rind.armv7.mlkem_ciphertext_new_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness mlkem_ciphertext_new_panic_free using witness.kem.ciphertextNew

/-- info: 'rind.armv7.mlkem_ciphertext_new_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mlkem_ciphertext_new_panic_free

/-- info: rind.armv7.witness.kem.loadSafe witnesses rind.armv7.mlkem_encapsulation_key_new_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness mlkem_encapsulation_key_new_panic_free using witness.kem.loadSafe

/-- info: 'rind.armv7.mlkem_encapsulation_key_new_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms mlkem_encapsulation_key_new_panic_free

/-- info: rind.armv7.witness.kem.loadSafe witnesses rind.armv7.mlkem_decapsulation_key_new_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness mlkem_decapsulation_key_new_panic_free using witness.kem.loadSafe

/-- info: 'rind.armv7.mlkem_decapsulation_key_new_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms mlkem_decapsulation_key_new_panic_free

/-- info: rind.armv7.witness.kem.decapsulateSafe witnesses rind.armv7.mlkem_decapsulate_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness mlkem_decapsulate_panic_free using witness.kem.decapsulateSafe

/-- info: 'rind.armv7.mlkem_decapsulate_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms mlkem_decapsulate_panic_free

/-- info: rind.armv7.witness.dsa.keygen44 witnesses rind.armv7.MlDsaKeygen.keygen_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaKeygen.keygen_44 using witness.dsa.keygen44

/-- info: 'rind.armv7.MlDsaKeygen.keygen_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeygen.keygen_44

/-- info: rind.armv7.witness.dsa.keygen65 witnesses rind.armv7.MlDsaKeygen.keygen_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaKeygen.keygen_65 using witness.dsa.keygen65

/-- info: 'rind.armv7.MlDsaKeygen.keygen_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeygen.keygen_65

/-- info: rind.armv7.witness.dsa.keygen87 witnesses rind.armv7.MlDsaKeygen.keygen_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaKeygen.keygen_87 using witness.dsa.keygen87

/-- info: 'rind.armv7.MlDsaKeygen.keygen_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeygen.keygen_87

/-- info: rind.armv7.witness.dsa.seeded44 witnesses rind.armv7.MlDsaKeyPair.from_seed_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_44 using witness.dsa.seeded44

/-- info: 'rind.armv7.MlDsaKeyPair.from_seed_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_44

/-- info: rind.armv7.witness.dsa.seeded65 witnesses rind.armv7.MlDsaKeyPair.from_seed_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_65 using witness.dsa.seeded65

/-- info: 'rind.armv7.MlDsaKeyPair.from_seed_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_65

/-- info: rind.armv7.witness.dsa.seeded87 witnesses rind.armv7.MlDsaKeyPair.from_seed_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_87 using witness.dsa.seeded87

/-- info: 'rind.armv7.MlDsaKeyPair.from_seed_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_87

/-- info: rind.armv7.witness.dsa.generateExact44 witnesses rind.armv7.MlDsaKeyPair.generate_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_44 using witness.dsa.generateExact44

/-- info: 'rind.armv7.MlDsaKeyPair.generate_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_44

/-- info: rind.armv7.witness.dsa.generateExact65 witnesses rind.armv7.MlDsaKeyPair.generate_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_65 using witness.dsa.generateExact65

/-- info: 'rind.armv7.MlDsaKeyPair.generate_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_65

/-- info: rind.armv7.witness.dsa.generateExact87 witnesses rind.armv7.MlDsaKeyPair.generate_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_87 using witness.dsa.generateExact87

/-- info: 'rind.armv7.MlDsaKeyPair.generate_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_87

/-- info: rind.armv7.witness.dsa.fromSeed44 witnesses rind.armv7.MlDsaKeyPair.from_seed_44_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_44_returns using witness.dsa.fromSeed44

/-- info: 'rind.armv7.MlDsaKeyPair.from_seed_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_44_returns

/-- info: rind.armv7.witness.dsa.fromSeed65 witnesses rind.armv7.MlDsaKeyPair.from_seed_65_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_65_returns using witness.dsa.fromSeed65

/-- info: 'rind.armv7.MlDsaKeyPair.from_seed_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_65_returns

/-- info: rind.armv7.witness.dsa.fromSeed87 witnesses rind.armv7.MlDsaKeyPair.from_seed_87_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_87_returns using witness.dsa.fromSeed87

/-- info: 'rind.armv7.MlDsaKeyPair.from_seed_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_87_returns

/-- info: rind.armv7.witness.dsa.generate44 witnesses rind.armv7.MlDsaKeyPair.generate_44_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_44_returns using witness.dsa.generate44

/-- info: 'rind.armv7.MlDsaKeyPair.generate_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_44_returns

/-- info: rind.armv7.witness.dsa.generate65 witnesses rind.armv7.MlDsaKeyPair.generate_65_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_65_returns using witness.dsa.generate65

/-- info: 'rind.armv7.MlDsaKeyPair.generate_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_65_returns

/-- info: rind.armv7.witness.dsa.generate87 witnesses rind.armv7.MlDsaKeyPair.generate_87_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_87_returns using witness.dsa.generate87

/-- info: 'rind.armv7.MlDsaKeyPair.generate_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_87_returns

/-- info: rind.armv7.witness.dsa.loadSecret44 witnesses rind.armv7.MlDsaLoad.from_secret_key_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_44 using witness.dsa.loadSecret44

/-- info: 'rind.armv7.MlDsaLoad.from_secret_key_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_44

/-- info: rind.armv7.witness.dsa.loadSecret65 witnesses rind.armv7.MlDsaLoad.from_secret_key_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_65 using witness.dsa.loadSecret65

/-- info: 'rind.armv7.MlDsaLoad.from_secret_key_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_65

/-- info: rind.armv7.witness.dsa.loadSecret87 witnesses rind.armv7.MlDsaLoad.from_secret_key_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_87 using witness.dsa.loadSecret87

/-- info: 'rind.armv7.MlDsaLoad.from_secret_key_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_87

/-- info: rind.armv7.witness.dsa.fromSecret44 witnesses rind.armv7.MlDsaLoad.from_secret_key_44_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_44_returns using witness.dsa.fromSecret44

/-- info: 'rind.armv7.MlDsaLoad.from_secret_key_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_44_returns

/-- info: rind.armv7.witness.dsa.fromSecret65 witnesses rind.armv7.MlDsaLoad.from_secret_key_65_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_65_returns using witness.dsa.fromSecret65

/-- info: 'rind.armv7.MlDsaLoad.from_secret_key_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_65_returns

/-- info: rind.armv7.witness.dsa.fromSecret87 witnesses rind.armv7.MlDsaLoad.from_secret_key_87_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_87_returns using witness.dsa.fromSecret87

/-- info: 'rind.armv7.MlDsaLoad.from_secret_key_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_87_returns

/-- info: rind.armv7.witness.dsa.loadsKey witnesses rind.armv7.MlDsaLoad.keyGen_loads; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaLoad.keyGen_loads using witness.dsa.loadsKey

/-- info: 'rind.armv7.MlDsaLoad.keyGen_loads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaLoad.keyGen_loads

/-- info: rind.armv7.witness.dsa.wrongLength witnesses rind.armv7.MlDsaStream.wrong_length; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness MlDsaStream.wrong_length using witness.dsa.wrongLength

/-- info: 'rind.armv7.MlDsaStream.wrong_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaStream.wrong_length

/-- info: rind.armv7.witness.dsa.streamSign witnesses rind.armv7.MlDsaStream.sign_mu; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaStream.sign_mu using witness.dsa.streamSign

/-- info: 'rind.armv7.MlDsaStream.sign_mu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaStream.sign_mu

/-- info: rind.armv7.witness.dsa.streamVerify witnesses rind.armv7.MlDsaStream.verify_mu; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaStream.verify_mu using witness.dsa.streamVerify

/-- info: 'rind.armv7.MlDsaStream.verify_mu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaStream.verify_mu

/-- info: rind.armv7.witness.dsa.streamSignEq witnesses rind.armv7.MlDsaStream.sign_eq; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaStream.sign_eq using witness.dsa.streamSignEq

/-- info: 'rind.armv7.MlDsaStream.sign_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaStream.sign_eq

/-- info: rind.armv7.witness.dsa.streamEq witnesses rind.armv7.MlDsaStream.verify_eq; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaStream.verify_eq using witness.dsa.streamEq

/-- info: 'rind.armv7.MlDsaStream.verify_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaStream.verify_eq

/-- info: rind.armv7.witness.dsa.pkcs44 witnesses rind.armv7.MlDsaPkcs8.from_pkcs8_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaPkcs8.from_pkcs8_44 using witness.dsa.pkcs44

/-- info: 'rind.armv7.MlDsaPkcs8.from_pkcs8_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaPkcs8.from_pkcs8_44

/-- info: rind.armv7.witness.dsa.pkcs65 witnesses rind.armv7.MlDsaPkcs8.from_pkcs8_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaPkcs8.from_pkcs8_65 using witness.dsa.pkcs65

/-- info: 'rind.armv7.MlDsaPkcs8.from_pkcs8_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaPkcs8.from_pkcs8_65

/-- info: rind.armv7.witness.dsa.pkcs87 witnesses rind.armv7.MlDsaPkcs8.from_pkcs8_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaPkcs8.from_pkcs8_87 using witness.dsa.pkcs87

/-- info: 'rind.armv7.MlDsaPkcs8.from_pkcs8_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaPkcs8.from_pkcs8_87

/-- info: rind.armv7.witness.dsa.spki44 witnesses rind.armv7.MlDsaSpki.from_spki_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaSpki.from_spki_44 using witness.dsa.spki44

/-- info: 'rind.armv7.MlDsaSpki.from_spki_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSpki.from_spki_44

/-- info: rind.armv7.witness.dsa.spki65 witnesses rind.armv7.MlDsaSpki.from_spki_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaSpki.from_spki_65 using witness.dsa.spki65

/-- info: 'rind.armv7.MlDsaSpki.from_spki_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSpki.from_spki_65

/-- info: rind.armv7.witness.dsa.spki87 witnesses rind.armv7.MlDsaSpki.from_spki_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaSpki.from_spki_87 using witness.dsa.spki87

/-- info: 'rind.armv7.MlDsaSpki.from_spki_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSpki.from_spki_87

/-- info: rind.armv7.witness.dsa.loadsDer witnesses rind.armv7.MlDsaSpki.loads_der; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaSpki.loads_der using witness.dsa.loadsDer

/-- info: 'rind.armv7.MlDsaSpki.loads_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaSpki.loads_der

/-- info: rind.armv7.witness.dsa.holdsVerifies witnesses rind.armv7.MlDsaSpki.holds_verifies; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaSpki.holds_verifies using witness.dsa.holdsVerifies

/-- info: 'rind.armv7.MlDsaSpki.holds_verifies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaSpki.holds_verifies

/-- info: rind.armv7.witness.dsa.signMuExact44 witnesses rind.armv7.MlDsaSignFips.sign_mu_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_44 using witness.dsa.signMuExact44

/-- info: 'rind.armv7.MlDsaSignFips.sign_mu_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_44

/-- info: rind.armv7.witness.dsa.signMuExact65 witnesses rind.armv7.MlDsaSignFips.sign_mu_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_65 using witness.dsa.signMuExact65

/-- info: 'rind.armv7.MlDsaSignFips.sign_mu_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_65

/-- info: rind.armv7.witness.dsa.signMuExact87 witnesses rind.armv7.MlDsaSignFips.sign_mu_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_87 using witness.dsa.signMuExact87

/-- info: 'rind.armv7.MlDsaSignFips.sign_mu_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_87

/-- info: rind.armv7.witness.dsa.signMuReturns44 witnesses rind.armv7.MlDsaSignFips.sign_mu_44_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_44_returns using witness.dsa.signMuReturns44

/-- info: 'rind.armv7.MlDsaSignFips.sign_mu_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_44_returns

/-- info: rind.armv7.witness.dsa.signMuReturns65 witnesses rind.armv7.MlDsaSignFips.sign_mu_65_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_65_returns using witness.dsa.signMuReturns65

/-- info: 'rind.armv7.MlDsaSignFips.sign_mu_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_65_returns

/-- info: rind.armv7.witness.dsa.signMuReturns87 witnesses rind.armv7.MlDsaSignFips.sign_mu_87_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_87_returns using witness.dsa.signMuReturns87

/-- info: 'rind.armv7.MlDsaSignFips.sign_mu_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_87_returns

/-- info: rind.armv7.witness.dsa.signContext44 witnesses rind.armv7.MlDsaSignApi.sign_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_44 using witness.dsa.signContext44

/-- info: 'rind.armv7.MlDsaSignApi.sign_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_44

/-- info: rind.armv7.witness.dsa.signContext65 witnesses rind.armv7.MlDsaSignApi.sign_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_65 using witness.dsa.signContext65

/-- info: 'rind.armv7.MlDsaSignApi.sign_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_65

/-- info: rind.armv7.witness.dsa.signContext87 witnesses rind.armv7.MlDsaSignApi.sign_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_87 using witness.dsa.signContext87

/-- info: 'rind.armv7.MlDsaSignApi.sign_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_87

/-- info: rind.armv7.witness.dsa.signReturns44 witnesses rind.armv7.MlDsaSignApi.sign_44_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_44_returns using witness.dsa.signReturns44

/-- info: 'rind.armv7.MlDsaSignApi.sign_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_44_returns

/-- info: rind.armv7.witness.dsa.signReturns65 witnesses rind.armv7.MlDsaSignApi.sign_65_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_65_returns using witness.dsa.signReturns65

/-- info: 'rind.armv7.MlDsaSignApi.sign_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_65_returns

/-- info: rind.armv7.witness.dsa.signReturns87 witnesses rind.armv7.MlDsaSignApi.sign_87_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_87_returns using witness.dsa.signReturns87

/-- info: 'rind.armv7.MlDsaSignApi.sign_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_87_returns

/-- info: rind.armv7.witness.dsa.verifyMu44 witnesses rind.armv7.MlDsaVerifyFips.verify_mu_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_mu_44 using witness.dsa.verifyMu44

/-- info: 'rind.armv7.MlDsaVerifyFips.verify_mu_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_mu_44

/-- info: rind.armv7.witness.dsa.verifyMu65 witnesses rind.armv7.MlDsaVerifyFips.verify_mu_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_mu_65 using witness.dsa.verifyMu65

/-- info: 'rind.armv7.MlDsaVerifyFips.verify_mu_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_mu_65

/-- info: rind.armv7.witness.dsa.verifyMu87 witnesses rind.armv7.MlDsaVerifyFips.verify_mu_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_mu_87 using witness.dsa.verifyMu87

/-- info: 'rind.armv7.MlDsaVerifyFips.verify_mu_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_mu_87

/-- info: rind.armv7.witness.dsa.internal44 witnesses rind.armv7.MlDsaVerifyFips.verify_internal_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_44 using witness.dsa.internal44

/-- info: 'rind.armv7.MlDsaVerifyFips.verify_internal_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_44

/-- info: rind.armv7.witness.dsa.internalReturns44 witnesses rind.armv7.MlDsaVerifyFips.verify_internal_44_returns; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_44_returns using witness.dsa.internalReturns44

/-- info: 'rind.armv7.MlDsaVerifyFips.verify_internal_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_44_returns

/-- info: rind.armv7.witness.dsa.internal65 witnesses rind.armv7.MlDsaVerifyFips.verify_internal_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_65 using witness.dsa.internal65

/-- info: 'rind.armv7.MlDsaVerifyFips.verify_internal_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_65

/-- info: rind.armv7.witness.dsa.internalReturns65 witnesses rind.armv7.MlDsaVerifyFips.verify_internal_65_returns; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_65_returns using witness.dsa.internalReturns65

/-- info: 'rind.armv7.MlDsaVerifyFips.verify_internal_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_65_returns

/-- info: rind.armv7.witness.dsa.internal87 witnesses rind.armv7.MlDsaVerifyFips.verify_internal_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_87 using witness.dsa.internal87

/-- info: 'rind.armv7.MlDsaVerifyFips.verify_internal_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_87

/-- info: rind.armv7.witness.dsa.internalReturns87 witnesses rind.armv7.MlDsaVerifyFips.verify_internal_87_returns; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_87_returns using witness.dsa.internalReturns87

/-- info: 'rind.armv7.MlDsaVerifyFips.verify_internal_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_87_returns

/-- info: rind.armv7.witness.dsa.verify44 witnesses rind.armv7.MlDsaApi.verify_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_44 using witness.dsa.verify44

/-- info: 'rind.armv7.MlDsaApi.verify_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaApi.verify_44

/-- info: rind.armv7.witness.dsa.verifyReturns44 witnesses rind.armv7.MlDsaApi.verify_44_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_44_returns using witness.dsa.verifyReturns44

/-- info: 'rind.armv7.MlDsaApi.verify_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaApi.verify_44_returns

/-- info: rind.armv7.witness.dsa.verify65 witnesses rind.armv7.MlDsaApi.verify_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_65 using witness.dsa.verify65

/-- info: 'rind.armv7.MlDsaApi.verify_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaApi.verify_65

/-- info: rind.armv7.witness.dsa.verifyReturns65 witnesses rind.armv7.MlDsaApi.verify_65_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_65_returns using witness.dsa.verifyReturns65

/-- info: 'rind.armv7.MlDsaApi.verify_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaApi.verify_65_returns

/-- info: rind.armv7.witness.dsa.verify87 witnesses rind.armv7.MlDsaApi.verify_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_87 using witness.dsa.verify87

/-- info: 'rind.armv7.MlDsaApi.verify_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaApi.verify_87

/-- info: rind.armv7.witness.dsa.verifyReturns87 witnesses rind.armv7.MlDsaApi.verify_87_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_87_returns using witness.dsa.verifyReturns87

/-- info: 'rind.armv7.MlDsaApi.verify_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaApi.verify_87_returns

/-- info: rind.armv7.witness.dsa.newKey witnesses rind.armv7.MlDsaApi.new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.new_spec using witness.dsa.newKey

/-- info: 'rind.armv7.MlDsaApi.new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms MlDsaApi.new_spec

/-- info: rind.armv7.witness.dsa.newKey witnesses rind.armv7.mldsa_public_key_new_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa_public_key_new_panic_free using witness.dsa.newKey

/-- info: 'rind.armv7.mldsa_public_key_new_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms mldsa_public_key_new_panic_free

/-- info: rind.armv7.witness.dsa.spkiPanicFree witnesses rind.armv7.mldsa_public_key_from_spki_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa_public_key_from_spki_panic_free using witness.dsa.spkiPanicFree

/-- info: 'rind.armv7.mldsa_public_key_from_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms mldsa_public_key_from_spki_panic_free

/-- info: rind.armv7.witness.dsa.verifyReturns44 witnesses rind.armv7.mldsa44_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa44_verify_panic_free using witness.dsa.verifyReturns44

/-- info: 'rind.armv7.mldsa44_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms mldsa44_verify_panic_free

/-- info: rind.armv7.witness.dsa.verifyReturns65 witnesses rind.armv7.mldsa65_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa65_verify_panic_free using witness.dsa.verifyReturns65

/-- info: 'rind.armv7.mldsa65_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms mldsa65_verify_panic_free

/-- info: rind.armv7.witness.dsa.verifyReturns87 witnesses rind.armv7.mldsa87_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa87_verify_panic_free using witness.dsa.verifyReturns87

/-- info: 'rind.armv7.mldsa87_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms mldsa87_verify_panic_free

/-- info: rind.armv7.witness.dsa.streamSafe44 witnesses rind.armv7.mldsa44_stream_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa44_stream_verify_panic_free using witness.dsa.streamSafe44

/-- info: 'rind.armv7.mldsa44_stream_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms mldsa44_stream_verify_panic_free

/-- info: rind.armv7.witness.dsa.streamSafe65 witnesses rind.armv7.mldsa65_stream_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa65_stream_verify_panic_free using witness.dsa.streamSafe65

/-- info: 'rind.armv7.mldsa65_stream_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms mldsa65_stream_verify_panic_free

/-- info: rind.armv7.witness.dsa.streamSafe87 witnesses rind.armv7.mldsa87_stream_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa87_stream_verify_panic_free using witness.dsa.streamSafe87

/-- info: 'rind.armv7.mldsa87_stream_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms mldsa87_stream_verify_panic_free

/-- info: rind.armv7.witness.dsa.fromSecret44 witnesses rind.armv7.mldsa44_from_secret_key_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa44_from_secret_key_panic_free using witness.dsa.fromSecret44

/-- info: 'rind.armv7.mldsa44_from_secret_key_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms mldsa44_from_secret_key_panic_free

/-- info: rind.armv7.witness.dsa.fromSecret65 witnesses rind.armv7.mldsa65_from_secret_key_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa65_from_secret_key_panic_free using witness.dsa.fromSecret65

/-- info: 'rind.armv7.mldsa65_from_secret_key_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms mldsa65_from_secret_key_panic_free

/-- info: rind.armv7.witness.dsa.fromSecret87 witnesses rind.armv7.mldsa87_from_secret_key_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa87_from_secret_key_panic_free using witness.dsa.fromSecret87

/-- info: 'rind.armv7.mldsa87_from_secret_key_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms mldsa87_from_secret_key_panic_free

/-- info: rind.armv7.witness.dsa.pkcs44 witnesses rind.armv7.mldsa44_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa44_from_pkcs8_panic_free using witness.dsa.pkcs44

/-- info: 'rind.armv7.mldsa44_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms mldsa44_from_pkcs8_panic_free

/-- info: rind.armv7.witness.dsa.pkcs65 witnesses rind.armv7.mldsa65_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa65_from_pkcs8_panic_free using witness.dsa.pkcs65

/-- info: 'rind.armv7.mldsa65_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms mldsa65_from_pkcs8_panic_free

/-- info: rind.armv7.witness.dsa.pkcs87 witnesses rind.armv7.mldsa87_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa87_from_pkcs8_panic_free using witness.dsa.pkcs87

/-- info: 'rind.armv7.mldsa87_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated] -/
#guard_msgs in
#print axioms mldsa87_from_pkcs8_panic_free

/-- info: rind.armv7.witness.slh.verify witnesses rind.armv7.SlhDsaApi.api_verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness SlhDsaApi.api_verify_spec using witness.slh.verify

/-- info: 'rind.armv7.SlhDsaApi.api_verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_neon_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha512_block_data_order_neon_spec_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms SlhDsaApi.api_verify_spec

/-- info: rind.armv7.witness.slh.sign witnesses rind.armv7.SlhDsaSign.api_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 16#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness SlhDsaSign.api_sign_spec using witness.slh.sign

/-- info: 'rind.armv7.SlhDsaSign.api_sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_neon_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha512_block_data_order_neon_spec_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms SlhDsaSign.api_sign_spec

/-- info: rind.armv7.witness.slh.generate witnesses rind.armv7.SlhDsaSign.api_generate_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 48#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness SlhDsaSign.api_generate_spec using witness.slh.generate

/-- info: 'rind.armv7.SlhDsaSign.api_generate_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_neon_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha512_block_data_order_neon_spec_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms SlhDsaSign.api_generate_spec

/-- info: rind.armv7.witness.slh.load witnesses rind.armv7.SlhDsaSign.from_secret_key_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness SlhDsaSign.from_secret_key_spec using witness.slh.load

/-- info: 'rind.armv7.SlhDsaSign.from_secret_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_neon_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha512_block_data_order_neon_spec_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms SlhDsaSign.from_secret_key_spec

/-- info: rind.armv7.witness.slh.pkcs8 witnesses rind.armv7.SlhDsaSign.pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness SlhDsaSign.pkcs8_panic_free using witness.slh.pkcs8

/-- info: 'rind.armv7.SlhDsaSign.pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_neon_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha512_block_data_order_neon_spec_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms SlhDsaSign.pkcs8_panic_free

/-- info: rind.armv7.witness.slh.spki witnesses rind.armv7.SlhDsaSign.spki_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness SlhDsaSign.spki_panic_free using witness.slh.spki

/-- info: 'rind.armv7.SlhDsaSign.spki_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SlhDsaSign.spki_panic_free

/-- info: rind.armv7.witness.slh.newKey witnesses rind.armv7.SlhDsaSign.new_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness SlhDsaSign.new_panic_free using witness.slh.newKey

/-- info: 'rind.armv7.SlhDsaSign.new_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SlhDsaSign.new_panic_free

/-- info: rind.armv7.witness.slh.verify witnesses rind.armv7.slhdsa_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness slhdsa_verify_panic_free using witness.slh.verify

/-- info: 'rind.armv7.slhdsa_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 permute_interleaved_spec_generated,
 permute_neon_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_neon_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha512_block_data_order_neon_spec_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms slhdsa_verify_panic_free

/-- info: rind.armv7.witness.hmacHash witnesses rind.armv7.hmac_sha1_sign; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness hmac_sha1_sign using witness.hmacHash

/-- info: 'rind.armv7.hmac_sha1_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha1_block_data_order_hw_spec_generated,
 sha1_block_data_order_neon_spec_generated,
 sha1_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms hmac_sha1_sign

/-- info: rind.armv7.witness.hmacHash witnesses rind.armv7.hmac_sha256_sign; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness hmac_sha256_sign using witness.hmacHash

/-- info: 'rind.armv7.hmac_sha256_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_neon_spec_generated,
 sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms hmac_sha256_sign

/-- info: rind.armv7.witness.newKey witnesses rind.armv7.key_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness key_new_spec using witness.newKey

/-- info: 'rind.armv7.key_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha1_block_data_order_hw_spec_generated,
 sha1_block_data_order_neon_spec_generated,
 sha1_block_data_order_nohw_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_neon_spec_generated,
 sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms key_new_spec

/-- info: rind.armv7.witness.sign witnesses rind.armv7.sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness sign_spec using witness.sign

/-- info: 'rind.armv7.sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha1_block_data_order_hw_spec_generated,
 sha1_block_data_order_neon_spec_generated,
 sha1_block_data_order_nohw_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_neon_spec_generated,
 sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms sign_spec

/-- info: rind.armv7.witness.withKey witnesses rind.armv7.context_with_key_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness context_with_key_spec using witness.withKey

/-- info: 'rind.armv7.context_with_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha1_block_data_order_hw_spec_generated,
 sha1_block_data_order_neon_spec_generated,
 sha1_block_data_order_nohw_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_neon_spec_generated,
 sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms context_with_key_spec

/-- info: rind.armv7.witness.update witnesses rind.armv7.context_update_spec'; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness context_update_spec' using witness.update

/-- info: 'rind.armv7.context_update_spec'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha1_block_data_order_hw_spec_generated,
 sha1_block_data_order_neon_spec_generated,
 sha1_block_data_order_nohw_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_neon_spec_generated,
 sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms context_update_spec'

/-- info: rind.armv7.witness.finish witnesses rind.armv7.context_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness context_sign_spec using witness.finish

/-- info: 'rind.armv7.context_sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha1_block_data_order_hw_spec_generated,
 sha1_block_data_order_neon_spec_generated,
 sha1_block_data_order_nohw_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_neon_spec_generated,
 sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms context_sign_spec

/-- info: rind.armv7.witness.clone witnesses rind.armv7.stream_clone_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness stream_clone_spec using witness.clone

/-- info: 'rind.armv7.stream_clone_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha1_block_data_order_hw_spec_generated,
 sha1_block_data_order_neon_spec_generated,
 sha1_block_data_order_nohw_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_neon_spec_generated,
 sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms stream_clone_spec

/-- info: rind.armv7.witness.hmac witnesses rind.armv7.hmac_sign; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness hmac_sign using witness.hmac

/-- info: 'rind.armv7.hmac_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha1_block_data_order_hw_spec_generated,
 sha1_block_data_order_neon_spec_generated,
 sha1_block_data_order_nohw_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_neon_spec_generated,
 sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms hmac_sign

/-- info: rind.armv7.witness.verify witnesses rind.armv7.verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness verify_spec using witness.verify

/-- info: 'rind.armv7.verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha1_block_data_order_hw_spec_generated,
 sha1_block_data_order_neon_spec_generated,
 sha1_block_data_order_nohw_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_neon_spec_generated,
 sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms verify_spec

/-- info: rind.armv7.witness.x25519Generate witnesses rind.armv7.x25519_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness x25519_generate using witness.x25519Generate

/-- info: 'rind.armv7.x25519_generate' depends on axioms: [propext, Classical.choice, Quot.sound, RustAx.subtle] -/
#guard_msgs in
#print axioms x25519_generate

/-- info: rind.armv7.witness.x25519FromScalar witnesses rind.armv7.x25519_from_scalar; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness x25519_from_scalar using witness.x25519FromScalar

/-- info: 'rind.armv7.x25519_from_scalar' depends on axioms: [propext, Classical.choice, Quot.sound, RustAx.subtle] -/
#guard_msgs in
#print axioms x25519_from_scalar

/-- info: rind.armv7.witness.x25519FromScalar witnesses rind.armv7.x25519_from_scalar_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs (whitespace := lax) in
#check_witness x25519_from_scalar_panic_free using witness.x25519FromScalar

/-- info: 'rind.armv7.x25519_from_scalar_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound, RustAx.subtle] -/
#guard_msgs (whitespace := lax) in
#print axioms x25519_from_scalar_panic_free

/-- info: rind.armv7.witness.x25519FromScalar witnesses rind.armv7.x25519_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs (whitespace := lax) in
#check_witness x25519_pkcs8_panic_free using witness.x25519FromScalar

/-- info: 'rind.armv7.x25519_pkcs8_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound, RustAx.subtle] -/
#guard_msgs (whitespace := lax) in
#print axioms x25519_pkcs8_panic_free

/-- info: rind.armv7.witness.x25519Public witnesses rind.armv7.x25519_public_key; outside facts: [] -/
#guard_msgs in
#check_witness x25519_public_key using witness.x25519Public

/-- info: 'rind.armv7.x25519_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms x25519_public_key

/-- info: rind.armv7.witness.x25519Agree witnesses rind.armv7.x25519_agree; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness x25519_agree using witness.x25519Agree

/-- info: 'rind.armv7.x25519_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 RustAx.zeroize,
 ladder_neon_spec_generated] -/
#guard_msgs in
#print axioms x25519_agree

/-- info: rind.armv7.witness.bytes32 witnesses rind.armv7.x25519_shared_secret; outside facts: [] -/
#guard_msgs in
#check_witness x25519_shared_secret using witness.bytes32

/-- info: 'rind.armv7.x25519_shared_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms x25519_shared_secret

/-- info: rind.armv7.witness.ed25519Generate witnesses rind.armv7.ed25519_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness ed25519_generate using witness.ed25519Generate

/-- info: 'rind.armv7.ed25519_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 sha512_block_data_order_neon_spec_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms ed25519_generate

/-- info: rind.armv7.witness.ed25519Load witnesses rind.armv7.ed25519_from_seed_and_public_key; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness ed25519_from_seed_and_public_key using witness.ed25519Load

/-- info: 'rind.armv7.ed25519_from_seed_and_public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 sha512_block_data_order_neon_spec_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms ed25519_from_seed_and_public_key

/-- info: rind.armv7.witness.ed25519Sign witnesses rind.armv7.ed25519_sign; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness ed25519_sign using witness.ed25519Sign

/-- info: 'rind.armv7.ed25519_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 sha512_block_data_order_neon_spec_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms ed25519_sign

/-- info: rind.armv7.witness.ed25519Public witnesses rind.armv7.ed25519_key_pair_public_key; outside facts: []; additional axioms: [RustAx.subtle] -/
#guard_msgs in
#check_witness ed25519_key_pair_public_key using witness.ed25519Public
  with [RustAx.subtle]

/-- info: 'rind.armv7.ed25519_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ed25519_key_pair_public_key

/-- info: rind.armv7.witness.ed25519Verify witnesses rind.armv7.ed25519_key_pair_verify; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness ed25519_key_pair_verify using witness.ed25519Verify

/-- info: 'rind.armv7.ed25519_key_pair_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 sha512_block_data_order_neon_spec_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms ed25519_key_pair_verify

/-- info: rind.armv7.witness.ed25519Parse witnesses rind.armv7.ed25519_public_key_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness ed25519_public_key_new using witness.ed25519Parse

/-- info: 'rind.armv7.ed25519_public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 sha512_block_data_order_neon_spec_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms ed25519_public_key_new

/-- info: rind.armv7.witness.ed25519Parse witnesses rind.armv7.ed25519_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs (whitespace := lax) in
#check_witness ed25519_pkcs8_panic_free using witness.ed25519Parse

/-- info: 'rind.armv7.ed25519_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 sha512_block_data_order_neon_spec_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs (whitespace := lax) in
#print axioms ed25519_pkcs8_panic_free

/-- info: rind.armv7.witness.ed25519Parse witnesses rind.armv7.ed25519_spki_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs (whitespace := lax) in
#check_witness ed25519_spki_panic_free using witness.ed25519Parse

/-- info: 'rind.armv7.ed25519_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 sha512_block_data_order_neon_spec_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs (whitespace := lax) in
#print axioms ed25519_spki_panic_free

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

/-- info: rind.witness.noArguments witnesses rind.armv7.sha256_context_new; outside facts: [] -/
#guard_msgs in
#check_witness sha256_context_new using rind.witness.noArguments
#bv_axioms sha256_context_new

/-- info: rind.armv7.witness.sha256Digest witnesses rind.armv7.sha256_digest; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness sha256_digest using witness.sha256Digest
#bv_axioms sha256_digest sha256_block_data_order_hw_spec_generated sha256_block_data_order_neon_spec_generated
  sha256_block_data_order_nohw_spec_generated

/-- info: rind.armv7.witness.sha256Update witnesses rind.armv7.sha256_context_update; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness sha256_context_update using witness.sha256Update
#bv_axioms sha256_context_update sha256_block_data_order_hw_spec_generated sha256_block_data_order_neon_spec_generated
  sha256_block_data_order_nohw_spec_generated

/-- info: rind.armv7.witness.sha256Finish witnesses rind.armv7.sha256_context_finish; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness sha256_context_finish using witness.sha256Finish
#bv_axioms sha256_context_finish sha256_block_data_order_hw_spec_generated sha256_block_data_order_neon_spec_generated
  sha256_block_data_order_nohw_spec_generated

/-- info: rind.armv7.witness.schedule.new witnesses rind.armv7.aes_key_new_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes_key_new_spec using witness.schedule.new
#bv_axioms aes_key_new_spec

/-- info: rind.armv7.witness.schedule.decNew witnesses rind.armv7.aes_dec_key_new_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes_dec_key_new_spec using witness.schedule.decNew
#bv_axioms aes_dec_key_new_spec

/-- info: rind.armv7.witness.schedule.encrypt witnesses rind.armv7.aes_key_encrypt_block_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes_key_encrypt_block_spec using witness.schedule.encrypt
#bv_axioms aes_key_encrypt_block_spec

/-- info: rind.armv7.witness.schedule.decrypt witnesses rind.armv7.aes_dec_key_decrypt_block_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes_dec_key_decrypt_block_spec using witness.schedule.decrypt
#bv_axioms aes_dec_key_decrypt_block_spec

/-- info: rind.armv7.witness.schedule.ctr32 witnesses rind.armv7.aes_key_ctr32_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes_key_ctr32_spec using witness.schedule.ctr32
#bv_axioms aes_key_ctr32_spec

/-- info: rind.armv7.witness.schedule.cbcEncrypt witnesses rind.armv7.aes_key_cbc_encrypt_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes_key_cbc_encrypt_spec using witness.schedule.cbcEncrypt
#bv_axioms aes_key_cbc_encrypt_spec

/-- info: rind.armv7.witness.schedule.cbcDecrypt witnesses rind.armv7.aes_dec_key_cbc_decrypt_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes_dec_key_cbc_decrypt_spec using witness.schedule.cbcDecrypt
#bv_axioms aes_dec_key_cbc_decrypt_spec

/-- info: rind.armv7.witness.aesGcmNewSpec witnesses rind.armv7.aes_gcm_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ((∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)) ∨
     low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok none ∧
       ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o)] -/
#guard_msgs in
#check_witness aes_gcm_new_spec using witness.aesGcmNewSpec
#bv_axioms aes_gcm_new_spec aes_hw_key_new_spec_generated aes_hw_encrypt_block_spec_generated
  aes_hw_ctr32_spec_generated gcm_init_v8_spec_generated gcm_ghash_v8_spec_generated vpaes_set_encrypt_key_128_generated
  vpaes_set_encrypt_key_192_generated vpaes_set_encrypt_key_256_generated vpaes_encrypt_key_to_bsaes_generated
  neon_encrypt_block_spec_generated neon_ctr32_bsaes_spec_generated neon_ctr32_vpaes_spec_generated gcm_init_neon_spec_generated
  gcm_ghash_neon_spec_generated

/-- info: rind.armv7.witness.aesGcmEncrypt witnesses rind.armv7.aes_gcm_encrypt_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     low.arm.cpu.HaveCryptoExt.check =
       Aeneas.Std.Result.ok
         (some
           t)]; additional axioms: [rind.armv7.aes_hw_ctr32_spec_generated,
 rind.armv7.aes_hw_encrypt_block_spec_generated,
 rind.armv7.aes_hw_key_new_spec_generated,
 rind.armv7.gcm_ghash_v8_spec_generated,
 rind.armv7.gcm_init_v8_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness aes_gcm_encrypt_spec using witness.aesGcmEncrypt
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated, rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6, rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]
#bv_axioms aes_gcm_encrypt_spec

/-- info: rind.armv7.witness.aesGcmDecrypt witnesses rind.armv7.aes_gcm_decrypt_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t),
 low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok
     ()]; additional axioms: [rind.armv7.aes_hw_ctr32_spec_generated,
 rind.armv7.aes_hw_encrypt_block_spec_generated,
 rind.armv7.aes_hw_key_new_spec_generated,
 rind.armv7.gcm_ghash_v8_spec_generated,
 rind.armv7.gcm_init_v8_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness aes_gcm_decrypt_spec using witness.aesGcmDecrypt
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated, rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6, rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]
#bv_axioms aes_gcm_decrypt_spec ct_compare_16_spec_generated ct_compare_bytes_spec_generated

/-- info: rind.armv7.witness.aesGcmEncryptAny witnesses rind.armv7.aes_gcm_encrypt_any_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     low.arm.cpu.HaveCryptoExt.check =
       Aeneas.Std.Result.ok
         (some
           t)]; additional axioms: [rind.armv7.aes_hw_ctr32_spec_generated,
 rind.armv7.aes_hw_encrypt_block_spec_generated,
 rind.armv7.aes_hw_key_new_spec_generated,
 rind.armv7.gcm_ghash_v8_spec_generated,
 rind.armv7.gcm_init_v8_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness aes_gcm_encrypt_any_spec using witness.aesGcmEncryptAny
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated, rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6, rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]
#bv_axioms aes_gcm_encrypt_any_spec

/-- info: rind.armv7.witness.aesGcmDecryptAny witnesses rind.armv7.aes_gcm_decrypt_any_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t),
 low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok
     ()]; additional axioms: [rind.armv7.aes_hw_ctr32_spec_generated,
 rind.armv7.aes_hw_encrypt_block_spec_generated,
 rind.armv7.aes_hw_key_new_spec_generated,
 rind.armv7.gcm_ghash_v8_spec_generated,
 rind.armv7.gcm_init_v8_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness aes_gcm_decrypt_any_spec using witness.aesGcmDecryptAny
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated, rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6, rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]
#bv_axioms aes_gcm_decrypt_any_spec ct_compare_16_spec_generated ct_compare_bytes_spec_generated

/-- info: rind.armv7.witness.aesGcmNew witnesses rind.armv7.aes_gcm_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ((∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)) ∨
     low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok none ∧
       ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o)] -/
#guard_msgs in
#check_witness aes_gcm_new using witness.aesGcmNew
#bv_axioms aes_gcm_new aes_hw_key_new_spec_generated aes_hw_encrypt_block_spec_generated aes_hw_ctr32_spec_generated
  gcm_init_v8_spec_generated gcm_ghash_v8_spec_generated vpaes_set_encrypt_key_128_generated
  vpaes_set_encrypt_key_192_generated vpaes_set_encrypt_key_256_generated vpaes_encrypt_key_to_bsaes_generated
  neon_encrypt_block_spec_generated neon_ctr32_bsaes_spec_generated neon_ctr32_vpaes_spec_generated gcm_init_neon_spec_generated
  gcm_ghash_neon_spec_generated

/-- info: rind.armv7.witness.aesGcmSealer witnesses rind.armv7.aes_gcm_sealer; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ((∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)) ∨
     low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok none ∧
       ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o)] -/
#guard_msgs in
#check_witness aes_gcm_sealer using witness.aesGcmSealer
#bv_axioms aes_gcm_sealer aes_hw_key_new_spec_generated aes_hw_encrypt_block_spec_generated aes_hw_ctr32_spec_generated
  gcm_init_v8_spec_generated gcm_ghash_v8_spec_generated vpaes_set_encrypt_key_128_generated
  vpaes_set_encrypt_key_192_generated vpaes_set_encrypt_key_256_generated vpaes_encrypt_key_to_bsaes_generated
  neon_encrypt_block_spec_generated neon_ctr32_bsaes_spec_generated neon_ctr32_vpaes_spec_generated gcm_init_neon_spec_generated
  gcm_ghash_neon_spec_generated

/-- info: rind.armv7.witness.aesGcmSeal witnesses rind.armv7.aes_gcm_seal; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     low.arm.cpu.HaveCryptoExt.check =
       Aeneas.Std.Result.ok
         (some
           t)]; additional axioms: [rind.armv7.aes_hw_ctr32_spec_generated,
 rind.armv7.aes_hw_encrypt_block_spec_generated,
 rind.armv7.aes_hw_key_new_spec_generated,
 rind.armv7.gcm_ghash_v8_spec_generated,
 rind.armv7.gcm_init_v8_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness aes_gcm_seal using witness.aesGcmSeal
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated, rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6, rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]
#bv_axioms aes_gcm_seal

/-- info: rind.armv7.witness.aesGcmAppend witnesses rind.armv7.aes_gcm_seal_append_tag; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     low.arm.cpu.HaveCryptoExt.check =
       Aeneas.Std.Result.ok
         (some
           t)]; additional axioms: [rind.armv7.aes_hw_ctr32_spec_generated,
 rind.armv7.aes_hw_encrypt_block_spec_generated,
 rind.armv7.aes_hw_key_new_spec_generated,
 rind.armv7.gcm_ghash_v8_spec_generated,
 rind.armv7.gcm_init_v8_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness aes_gcm_seal_append_tag using witness.aesGcmAppend
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated, rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6, rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]
#bv_axioms aes_gcm_seal_append_tag

/-- info: rind.armv7.witness.aesGcmOpenTag witnesses rind.armv7.aes_gcm_open_separate_tag; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t),
 low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok
     ()]; additional axioms: [rind.armv7.aes_hw_ctr32_spec_generated,
 rind.armv7.aes_hw_encrypt_block_spec_generated,
 rind.armv7.aes_hw_key_new_spec_generated,
 rind.armv7.gcm_ghash_v8_spec_generated,
 rind.armv7.gcm_init_v8_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness aes_gcm_open_separate_tag using witness.aesGcmOpenTag
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated, rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6, rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]
#bv_axioms aes_gcm_open_separate_tag ct_compare_16_spec_generated ct_compare_bytes_spec_generated

/-- info: rind.armv7.witness.aesGcmOpen witnesses rind.armv7.aes_gcm_open; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t),
 low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok
     ()]; additional axioms: [rind.armv7.aes_hw_ctr32_spec_generated,
 rind.armv7.aes_hw_encrypt_block_spec_generated,
 rind.armv7.aes_hw_key_new_spec_generated,
 rind.armv7.gcm_ghash_v8_spec_generated,
 rind.armv7.gcm_init_v8_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness aes_gcm_open using witness.aesGcmOpen
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated, rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6, rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]
#bv_axioms aes_gcm_open ct_compare_16_spec_generated ct_compare_bytes_spec_generated

/-- info: rind.armv7.witness.gcmNew witnesses rind.armv7.gcm_key_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ((∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)) ∨
     low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok none ∧
       ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o)] -/
#guard_msgs in
#check_witness gcm_key_new using witness.gcmNew
#bv_axioms gcm_key_new aes_hw_key_new_spec_generated aes_hw_encrypt_block_spec_generated aes_hw_ctr32_spec_generated
  gcm_init_v8_spec_generated gcm_ghash_v8_spec_generated vpaes_set_encrypt_key_128_generated
  vpaes_set_encrypt_key_192_generated vpaes_set_encrypt_key_256_generated vpaes_encrypt_key_to_bsaes_generated
  neon_encrypt_block_spec_generated neon_ctr32_bsaes_spec_generated neon_ctr32_vpaes_spec_generated gcm_init_neon_spec_generated
  gcm_ghash_neon_spec_generated

/-- info: rind.armv7.witness.gcmSeal witnesses rind.armv7.gcm_key_seal; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     low.arm.cpu.HaveCryptoExt.check =
       Aeneas.Std.Result.ok
         (some
           t)]; additional axioms: [rind.armv7.aes_hw_ctr32_spec_generated,
 rind.armv7.aes_hw_encrypt_block_spec_generated,
 rind.armv7.aes_hw_key_new_spec_generated,
 rind.armv7.gcm_ghash_v8_spec_generated,
 rind.armv7.gcm_init_v8_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness gcm_key_seal using witness.gcmSeal
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated, rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6, rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]
#bv_axioms gcm_key_seal

/-- info: rind.armv7.witness.gcmAppend witnesses rind.armv7.gcm_key_seal_append_tag; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     low.arm.cpu.HaveCryptoExt.check =
       Aeneas.Std.Result.ok
         (some
           t)]; additional axioms: [rind.armv7.aes_hw_ctr32_spec_generated,
 rind.armv7.aes_hw_encrypt_block_spec_generated,
 rind.armv7.aes_hw_key_new_spec_generated,
 rind.armv7.gcm_ghash_v8_spec_generated,
 rind.armv7.gcm_init_v8_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness gcm_key_seal_append_tag using witness.gcmAppend
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated, rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6, rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]
#bv_axioms gcm_key_seal_append_tag

/-- info: rind.armv7.witness.gcmOpenTag witnesses rind.armv7.gcm_key_open_separate_tag; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t),
 low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok
     ()]; additional axioms: [rind.armv7.aes_hw_ctr32_spec_generated,
 rind.armv7.aes_hw_encrypt_block_spec_generated,
 rind.armv7.aes_hw_key_new_spec_generated,
 rind.armv7.gcm_ghash_v8_spec_generated,
 rind.armv7.gcm_init_v8_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness gcm_key_open_separate_tag using witness.gcmOpenTag
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated, rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6, rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]
#bv_axioms gcm_key_open_separate_tag ct_compare_16_spec_generated ct_compare_bytes_spec_generated

/-- info: rind.armv7.witness.gcmOpen witnesses rind.armv7.gcm_key_open; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t),
 low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok
     ()]; additional axioms: [rind.armv7.aes_hw_ctr32_spec_generated,
 rind.armv7.aes_hw_encrypt_block_spec_generated,
 rind.armv7.aes_hw_key_new_spec_generated,
 rind.armv7.gcm_ghash_v8_spec_generated,
 rind.armv7.gcm_init_v8_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness gcm_key_open using witness.gcmOpen
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated, rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6, rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]
#bv_axioms gcm_key_open ct_compare_16_spec_generated ct_compare_bytes_spec_generated

/-!
NEON GHASH's theorems also rest on `Rind.Armv7.GhashNeon`'s restatements of
rind's HOL Light proofs of `gcm_init_neon` and `gcm_ghash_neon`.
-/

/-- info: rind.armv7.witness.aes.neonGhash witnesses rind.armv7.neon_ghashFor; outside facts: [∃ t,
   low.arm.cpu.HaveNeon.check =
     Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.armv7.gcm_init_neon_spec_generated] -/
#guard_msgs in
#check_witness neon_ghashFor using witness.aes.neonGhash
  with [gcm_init_neon_spec_generated]
#bv_axioms neon_ghashFor gcm_ghash_neon_spec_generated

/-- info: rind.armv7.witness.aes.neonNewGhash witnesses rind.armv7.neon_new_ghashFor; outside facts: [∃ t,
   low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness neon_new_ghashFor using witness.aes.neonNewGhash
#bv_axioms neon_new_ghashFor gcm_init_neon_spec_generated gcm_ghash_neon_spec_generated

/-!
NEON AES's theorems also rest on the axioms `admin/hol-axioms-armv7`
generates from rind's HOL Light proofs of `vpaes_set_encrypt_key`,
`vpaes_encrypt_key_to_bsaes`, `vpaes_encrypt`, `vpaes_ctr32_encrypt_blocks`,
`bsaes_ctr32_encrypt_blocks`, `vpaes_set_decrypt_key`,
`vpaes_decrypt_key_to_bsaes`, `vpaes_decrypt`, and `bsaes_cbc_encrypt`,
which `Rind.Armv7.AesNeon` restates; the
transliterations of their specs are proven Vale's with none.
-/

/-- info: rind.armv7.witness.aes.neonNew witnesses rind.armv7.neon_key_new_spec; outside facts: [∃ t,
   low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness neon_key_new_spec using witness.aes.neonNew
#bv_axioms neon_key_new_spec vpaes_set_encrypt_key_128_generated vpaes_set_encrypt_key_192_generated
  vpaes_set_encrypt_key_256_generated vpaes_encrypt_key_to_bsaes_generated

/-- info: rind.armv7.witness.aes.neonEncrypt witnesses rind.armv7.neon_encrypt_block_spec; outside facts: [∃ t,
   low.arm.cpu.HaveNeon.check =
     Aeneas.Std.Result.ok
       (some
         t)]; additional axioms: [rind.armv7.vpaes_encrypt_key_to_bsaes_generated,
 rind.armv7.vpaes_set_encrypt_key_128_generated,
 rind.armv7.vpaes_set_encrypt_key_192_generated,
 rind.armv7.vpaes_set_encrypt_key_256_generated] -/
#guard_msgs in
#check_witness neon_encrypt_block_spec using witness.aes.neonEncrypt
  with [vpaes_encrypt_key_to_bsaes_generated, vpaes_set_encrypt_key_128_generated,
    vpaes_set_encrypt_key_192_generated, vpaes_set_encrypt_key_256_generated]
#bv_axioms neon_encrypt_block_spec neon_encrypt_block_spec_generated

/-- info: rind.armv7.witness.aes.bsaesCtr witnesses rind.armv7.neon_ctr32_bsaes_spec; outside facts: [∃ t,
   low.arm.cpu.HaveNeon.check =
     Aeneas.Std.Result.ok
       (some
         t)]; additional axioms: [rind.armv7.vpaes_encrypt_key_to_bsaes_generated,
 rind.armv7.vpaes_set_encrypt_key_128_generated,
 rind.armv7.vpaes_set_encrypt_key_192_generated,
 rind.armv7.vpaes_set_encrypt_key_256_generated] -/
#guard_msgs in
#check_witness neon_ctr32_bsaes_spec using witness.aes.bsaesCtr
  with [vpaes_encrypt_key_to_bsaes_generated, vpaes_set_encrypt_key_128_generated,
    vpaes_set_encrypt_key_192_generated, vpaes_set_encrypt_key_256_generated]
#bv_axioms neon_ctr32_bsaes_spec neon_ctr32_bsaes_spec_generated

/-- info: rind.armv7.witness.aes.vpaesCtr witnesses rind.armv7.neon_ctr32_vpaes_spec; outside facts: [∃ t,
   low.arm.cpu.HaveNeon.check =
     Aeneas.Std.Result.ok
       (some
         t)]; additional axioms: [rind.armv7.vpaes_encrypt_key_to_bsaes_generated,
 rind.armv7.vpaes_set_encrypt_key_128_generated,
 rind.armv7.vpaes_set_encrypt_key_192_generated,
 rind.armv7.vpaes_set_encrypt_key_256_generated] -/
#guard_msgs in
#check_witness neon_ctr32_vpaes_spec using witness.aes.vpaesCtr
  with [vpaes_encrypt_key_to_bsaes_generated, vpaes_set_encrypt_key_128_generated,
    vpaes_set_encrypt_key_192_generated, vpaes_set_encrypt_key_256_generated]
#bv_axioms neon_ctr32_vpaes_spec neon_ctr32_vpaes_spec_generated

/-- info: rind.armv7.witness.aes.fipsCipher witnesses rind.armv7.aesFipsCipher_eq; outside facts: [] -/
#guard_msgs in
#check_witness aesFipsCipher_eq using witness.aes.fipsCipher
#bv_axioms aesFipsCipher_eq

/-- info: rind.armv7.witness.aes.keyExpansion witnesses rind.armv7.fipsKeyExpansion_eq; outside facts: [] -/
#guard_msgs in
#check_witness fipsKeyExpansion_eq using witness.aes.keyExpansion
#bv_axioms fipsKeyExpansion_eq

/-- info: rind.armv7.witness.aes.neonNewVale witnesses rind.armv7.neon_key_new_vale; outside facts: [∃ t,
   low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness neon_key_new_vale using witness.aes.neonNewVale
#bv_axioms neon_key_new_vale vpaes_set_encrypt_key_128_generated vpaes_set_encrypt_key_192_generated
  vpaes_set_encrypt_key_256_generated vpaes_encrypt_key_to_bsaes_generated

/-- info: rind.armv7.witness.aes.neonEncryptVale witnesses rind.armv7.neon_encrypt_block_vale; outside facts: [∃ t,
   low.arm.cpu.HaveNeon.check =
     Aeneas.Std.Result.ok
       (some
         t)]; additional axioms: [rind.armv7.vpaes_encrypt_key_to_bsaes_generated,
 rind.armv7.vpaes_set_encrypt_key_128_generated,
 rind.armv7.vpaes_set_encrypt_key_192_generated,
 rind.armv7.vpaes_set_encrypt_key_256_generated] -/
#guard_msgs in
#check_witness neon_encrypt_block_vale using witness.aes.neonEncryptVale
  with [vpaes_encrypt_key_to_bsaes_generated, vpaes_set_encrypt_key_128_generated,
    vpaes_set_encrypt_key_192_generated, vpaes_set_encrypt_key_256_generated]
#bv_axioms neon_encrypt_block_vale neon_encrypt_block_spec_generated

/-- info: rind.armv7.witness.aes.bsaesCtrVale witnesses rind.armv7.neon_ctr32_bsaes_vale; outside facts: [∃ t,
   low.arm.cpu.HaveNeon.check =
     Aeneas.Std.Result.ok
       (some
         t)]; additional axioms: [rind.armv7.vpaes_encrypt_key_to_bsaes_generated,
 rind.armv7.vpaes_set_encrypt_key_128_generated,
 rind.armv7.vpaes_set_encrypt_key_192_generated,
 rind.armv7.vpaes_set_encrypt_key_256_generated] -/
#guard_msgs in
#check_witness neon_ctr32_bsaes_vale using witness.aes.bsaesCtrVale
  with [vpaes_encrypt_key_to_bsaes_generated, vpaes_set_encrypt_key_128_generated,
    vpaes_set_encrypt_key_192_generated, vpaes_set_encrypt_key_256_generated]
#bv_axioms neon_ctr32_bsaes_vale neon_ctr32_bsaes_spec_generated

/-- info: rind.armv7.witness.aes.vpaesCtrVale witnesses rind.armv7.neon_ctr32_vpaes_vale; outside facts: [∃ t,
   low.arm.cpu.HaveNeon.check =
     Aeneas.Std.Result.ok
       (some
         t)]; additional axioms: [rind.armv7.vpaes_encrypt_key_to_bsaes_generated,
 rind.armv7.vpaes_set_encrypt_key_128_generated,
 rind.armv7.vpaes_set_encrypt_key_192_generated,
 rind.armv7.vpaes_set_encrypt_key_256_generated] -/
#guard_msgs in
#check_witness neon_ctr32_vpaes_vale using witness.aes.vpaesCtrVale
  with [vpaes_encrypt_key_to_bsaes_generated, vpaes_set_encrypt_key_128_generated,
    vpaes_set_encrypt_key_192_generated, vpaes_set_encrypt_key_256_generated]
#bv_axioms neon_ctr32_vpaes_vale neon_ctr32_vpaes_spec_generated

/-- info: rind.armv7.witness.aes.fipsDecKeys witnesses rind.armv7.aesFipsDecKeys_eq; outside facts: [] -/
#guard_msgs in
#check_witness aesFipsDecKeys_eq using witness.aes.fipsDecKeys
#bv_axioms aesFipsDecKeys_eq

/-- info: rind.armv7.witness.aes.neonNew witnesses rind.armv7.neon_dec_key_new_spec; outside facts: [∃ t,
   low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness neon_dec_key_new_spec using witness.aes.neonNew
#bv_axioms neon_dec_key_new_spec vpaes_set_decrypt_key_128_generated vpaes_set_decrypt_key_192_generated
  vpaes_set_decrypt_key_256_generated vpaes_decrypt_key_to_bsaes_generated

/-- info: rind.armv7.witness.aes.neonDecrypt witnesses rind.armv7.neon_decrypt_block_spec; outside facts: [∃ t,
   low.arm.cpu.HaveNeon.check =
     Aeneas.Std.Result.ok
       (some
         t)]; additional axioms: [rind.armv7.vpaes_decrypt_key_to_bsaes_generated,
 rind.armv7.vpaes_set_decrypt_key_128_generated,
 rind.armv7.vpaes_set_decrypt_key_192_generated,
 rind.armv7.vpaes_set_decrypt_key_256_generated] -/
#guard_msgs in
#check_witness neon_decrypt_block_spec using witness.aes.neonDecrypt
  with [vpaes_decrypt_key_to_bsaes_generated, vpaes_set_decrypt_key_128_generated,
    vpaes_set_decrypt_key_192_generated, vpaes_set_decrypt_key_256_generated]
#bv_axioms neon_decrypt_block_spec neon_decrypt_block_spec_generated

/-- info: rind.armv7.witness.aes.bsaesCbc witnesses rind.armv7.neon_cbc_decrypt_bsaes_spec; outside facts: [∃ t,
   low.arm.cpu.HaveNeon.check =
     Aeneas.Std.Result.ok
       (some
         t)]; additional axioms: [rind.armv7.vpaes_decrypt_key_to_bsaes_generated,
 rind.armv7.vpaes_set_decrypt_key_128_generated,
 rind.armv7.vpaes_set_decrypt_key_192_generated,
 rind.armv7.vpaes_set_decrypt_key_256_generated] -/
#guard_msgs in
#check_witness neon_cbc_decrypt_bsaes_spec using witness.aes.bsaesCbc
  with [vpaes_decrypt_key_to_bsaes_generated, vpaes_set_decrypt_key_128_generated,
    vpaes_set_decrypt_key_192_generated, vpaes_set_decrypt_key_256_generated]
#bv_axioms neon_cbc_decrypt_bsaes_spec neon_cbc_decrypt_bsaes_spec_generated

/-- info: rind.armv7.witness.aes.neonNewVale witnesses rind.armv7.neon_dec_key_new_vale; outside facts: [∃ t,
   low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness neon_dec_key_new_vale using witness.aes.neonNewVale
#bv_axioms neon_dec_key_new_vale vpaes_set_decrypt_key_128_generated vpaes_set_decrypt_key_192_generated
  vpaes_set_decrypt_key_256_generated vpaes_decrypt_key_to_bsaes_generated

/-- info: rind.armv7.witness.aes.neonDecryptVale witnesses rind.armv7.neon_decrypt_block_vale; outside facts: [∃ t,
   low.arm.cpu.HaveNeon.check =
     Aeneas.Std.Result.ok
       (some
         t)]; additional axioms: [rind.armv7.vpaes_decrypt_key_to_bsaes_generated,
 rind.armv7.vpaes_set_decrypt_key_128_generated,
 rind.armv7.vpaes_set_decrypt_key_192_generated,
 rind.armv7.vpaes_set_decrypt_key_256_generated] -/
#guard_msgs in
#check_witness neon_decrypt_block_vale using witness.aes.neonDecryptVale
  with [vpaes_decrypt_key_to_bsaes_generated, vpaes_set_decrypt_key_128_generated,
    vpaes_set_decrypt_key_192_generated, vpaes_set_decrypt_key_256_generated]
#bv_axioms neon_decrypt_block_vale neon_decrypt_block_spec_generated

/-- info: rind.armv7.witness.aes.bsaesCbcVale witnesses rind.armv7.neon_cbc_decrypt_bsaes_vale; outside facts: [∃ t,
   low.arm.cpu.HaveNeon.check =
     Aeneas.Std.Result.ok
       (some
         t)]; additional axioms: [rind.armv7.vpaes_decrypt_key_to_bsaes_generated,
 rind.armv7.vpaes_set_decrypt_key_128_generated,
 rind.armv7.vpaes_set_decrypt_key_192_generated,
 rind.armv7.vpaes_set_decrypt_key_256_generated] -/
#guard_msgs in
#check_witness neon_cbc_decrypt_bsaes_vale using witness.aes.bsaesCbcVale
  with [vpaes_decrypt_key_to_bsaes_generated, vpaes_set_decrypt_key_128_generated,
    vpaes_set_decrypt_key_192_generated, vpaes_set_decrypt_key_256_generated]
#bv_axioms neon_cbc_decrypt_bsaes_vale neon_cbc_decrypt_bsaes_spec_generated

/-- info: rind.armv7.witness.aes.batchSize witnesses rind.armv7.bsaes_blocks_spec; outside facts: [] -/
#guard_msgs in
#check_witness bsaes_blocks_spec using witness.aes.batchSize
#bv_axioms bsaes_blocks_spec

/-- info: rind.armv7.witness.aes.add32 witnesses rind.armv7.vpaes_add32_spec; outside facts: [] -/
#guard_msgs in
#check_witness vpaes_add32_spec using witness.aes.add32
#bv_axioms vpaes_add32_spec

/-- info: rind.armv7.witness.aes.vpaesCtrVale witnesses rind.armv7.neon_ctr32_vale; outside facts: [∃ t,
   low.arm.cpu.HaveNeon.check =
     Aeneas.Std.Result.ok
       (some
         t)]; additional axioms: [rind.armv7.vpaes_encrypt_key_to_bsaes_generated,
 rind.armv7.vpaes_set_encrypt_key_128_generated,
 rind.armv7.vpaes_set_encrypt_key_192_generated,
 rind.armv7.vpaes_set_encrypt_key_256_generated] -/
#guard_msgs in
#check_witness neon_ctr32_vale using witness.aes.vpaesCtrVale
  with [vpaes_encrypt_key_to_bsaes_generated, vpaes_set_encrypt_key_128_generated,
    vpaes_set_encrypt_key_192_generated, vpaes_set_encrypt_key_256_generated]
#bv_axioms neon_ctr32_vale neon_ctr32_bsaes_spec_generated neon_ctr32_vpaes_spec_generated

/-- info: rind.armv7.witness.aes.neonParts witnesses rind.armv7.neon_partsFor; outside facts: [∃ t,
   low.arm.cpu.HaveNeon.check =
     Aeneas.Std.Result.ok
       (some
         t)]; additional axioms: [rind.armv7.gcm_ghash_neon_spec_generated,
 rind.armv7.gcm_init_neon_spec_generated,
 rind.armv7.vpaes_encrypt_key_to_bsaes_generated,
 rind.armv7.vpaes_set_encrypt_key_128_generated,
 rind.armv7.vpaes_set_encrypt_key_192_generated,
 rind.armv7.vpaes_set_encrypt_key_256_generated] -/
#guard_msgs in
#check_witness neon_partsFor using witness.aes.neonParts
  with [gcm_ghash_neon_spec_generated, gcm_init_neon_spec_generated, vpaes_encrypt_key_to_bsaes_generated,
    vpaes_set_encrypt_key_128_generated, vpaes_set_encrypt_key_192_generated, vpaes_set_encrypt_key_256_generated]
#bv_axioms neon_partsFor neon_encrypt_block_spec_generated neon_ctr32_bsaes_spec_generated
  neon_ctr32_vpaes_spec_generated

/-- info: rind.armv7.witness.aes.neonNewVale witnesses rind.armv7.neon_new_spec; outside facts: [∃ t,
   low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness neon_new_spec using witness.aes.neonNewVale
#bv_axioms neon_new_spec vpaes_set_encrypt_key_128_generated vpaes_set_encrypt_key_192_generated
  vpaes_set_encrypt_key_256_generated vpaes_encrypt_key_to_bsaes_generated neon_encrypt_block_spec_generated
  gcm_init_neon_spec_generated gcm_ghash_neon_spec_generated

/-!
The crypto extension's AES and GHASH theorems also rest on the axioms
`admin/hol-axioms-armv7` generates from rind's HOL Light proofs of
`aes_hw_set_encrypt_key`, `aes_hw_encrypt`, and `aes_hw_ctr32_encrypt_blocks`,
which `Rind.Armv7.AesHw` restates, and `Rind.Armv7.GhashV8`'s restatements of
those of `gcm_init_v8` and `gcm_ghash_v8`; the transliterations of their specs
are proven Vale's with none.
-/

/-- info: rind.armv7.witness.aes.hwNew witnesses rind.armv7.aes_hw_key_new_spec; outside facts: [∃ t,
   low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness aes_hw_key_new_spec using witness.aes.hwNew
#bv_axioms aes_hw_key_new_spec aes_hw_key_new_spec_generated

/-- info: rind.armv7.witness.aes.hwEncrypt witnesses rind.armv7.aes_hw_encrypt_block_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes_hw_encrypt_block_spec using witness.aes.hwEncrypt
#bv_axioms aes_hw_encrypt_block_spec aes_hw_encrypt_block_spec_generated

/-- info: rind.armv7.witness.aes.hwCtr witnesses rind.armv7.aes_hw_ctr32_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes_hw_ctr32_spec using witness.aes.hwCtr
#bv_axioms aes_hw_ctr32_spec aes_hw_ctr32_spec_generated

/-- info: rind.armv7.witness.aes.hwNew witnesses rind.armv7.aes_hw_dec_key_new_spec; outside facts: [∃ t,
   low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness aes_hw_dec_key_new_spec using witness.aes.hwNew
#bv_axioms aes_hw_dec_key_new_spec aes_hw_dec_key_new_spec_generated

/-- info: rind.armv7.witness.aes.hwDecrypt witnesses rind.armv7.aes_hw_decrypt_block_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes_hw_decrypt_block_spec using witness.aes.hwDecrypt
#bv_axioms aes_hw_decrypt_block_spec aes_hw_decrypt_block_spec_generated

/-- info: rind.armv7.witness.aes.hwCbcEncrypt witnesses rind.armv7.aes_hw_cbc_encrypt_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes_hw_cbc_encrypt_spec using witness.aes.hwCbcEncrypt
#bv_axioms aes_hw_cbc_encrypt_spec aes_hw_cbc_encrypt_spec_generated

/-- info: rind.armv7.witness.aes.hwCbcDecrypt witnesses rind.armv7.aes_hw_cbc_decrypt_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes_hw_cbc_decrypt_spec using witness.aes.hwCbcDecrypt
#bv_axioms aes_hw_cbc_decrypt_spec aes_hw_cbc_decrypt_spec_generated

/-- info: rind.armv7.witness.aes.rounds witnesses rind.armv7.aesv8Encrypt_eq; outside facts: [] -/
#guard_msgs in
#check_witness aesv8Encrypt_eq using witness.aes.rounds
#bv_axioms aesv8Encrypt_eq

/-- info: rind.armv7.witness.aes.keyExpansion witnesses rind.armv7.aesv8KeySchedule_eq; outside facts: [] -/
#guard_msgs in
#check_witness aesv8KeySchedule_eq using witness.aes.keyExpansion
#bv_axioms aesv8KeySchedule_eq

/-- info: rind.armv7.witness.aes.rounds witnesses rind.armv7.aesv8Decrypt_eq; outside facts: [] -/
#guard_msgs in
#check_witness aesv8Decrypt_eq using witness.aes.rounds
#bv_axioms aesv8Decrypt_eq

/-- info: rind.armv7.witness.aes.keyExpansion witnesses rind.armv7.aesv8DecKeySchedule_eq; outside facts: [] -/
#guard_msgs in
#check_witness aesv8DecKeySchedule_eq using witness.aes.keyExpansion
#bv_axioms aesv8DecKeySchedule_eq

/-- info: rind.armv7.witness.aes.decryptSchedule witnesses rind.armv7.aesv8Decrypt_schedule_eq; outside facts: [] -/
#guard_msgs in
#check_witness aesv8Decrypt_schedule_eq using witness.aes.decryptSchedule
#bv_axioms aesv8Decrypt_schedule_eq

/-- info: rind.armv7.witness.aes.ctrBlock witnesses rind.armv7.aesCtr32Block_rev; outside facts: [] -/
#guard_msgs in
#check_witness aesCtr32Block_rev using witness.aes.ctrBlock
#bv_axioms aesCtr32Block_rev

/-- info: rind.armv7.witness.aes.hwNewVale witnesses rind.armv7.aes_hw_key_new_vale; outside facts: [∃ t,
   low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness aes_hw_key_new_vale using witness.aes.hwNewVale
#bv_axioms aes_hw_key_new_vale aes_hw_key_new_spec_generated

/-- info: rind.armv7.witness.aes.hwEncryptVale witnesses rind.armv7.aes_hw_encrypt_block_vale; outside facts: [∃ t,
   low.arm.cpu.HaveCryptoExt.check =
     Aeneas.Std.Result.ok
       (some
         t)]; additional axioms: [rind.armv7.aes_hw_key_new_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness aes_hw_encrypt_block_vale using witness.aes.hwEncryptVale
  with [aes_hw_key_new_spec_generated, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#bv_axioms aes_hw_encrypt_block_vale aes_hw_encrypt_block_spec_generated

/-- info: rind.armv7.witness.aes.hwCtrVale witnesses rind.armv7.aes_hw_ctr32_vale; outside facts: [∃ t,
   low.arm.cpu.HaveCryptoExt.check =
     Aeneas.Std.Result.ok
       (some
         t)]; additional axioms: [rind.armv7.aes_hw_key_new_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness aes_hw_ctr32_vale using witness.aes.hwCtrVale
  with [aes_hw_key_new_spec_generated, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#bv_axioms aes_hw_ctr32_vale aes_hw_ctr32_spec_generated

/-- info: rind.armv7.witness.aes.armParts witnesses rind.armv7.arm_partsFor; outside facts: [∃ t,
   low.arm.cpu.HaveCryptoExt.check =
     Aeneas.Std.Result.ok
       (some
         t)]; additional axioms: [rind.armv7.aes_hw_ctr32_spec_generated,
 rind.armv7.aes_hw_encrypt_block_spec_generated,
 rind.armv7.aes_hw_key_new_spec_generated,
 rind.armv7.gcm_ghash_v8_spec_generated,
 rind.armv7.gcm_init_v8_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness arm_partsFor using witness.aes.armParts
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated, rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6, rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]
#bv_axioms arm_partsFor

/-- info: rind.armv7.witness.aes.hwGhash witnesses rind.armv7.hw_ghashFor; outside facts: [∃ t,
   low.arm.cpu.HaveCryptoExt.check =
     Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.armv7.gcm_init_v8_spec_generated] -/
#guard_msgs in
#check_witness hw_ghashFor using witness.aes.hwGhash
  with [gcm_init_v8_spec_generated]
#bv_axioms hw_ghashFor gcm_ghash_v8_spec_generated

/-- info: rind.armv7.witness.aes.hwParts witnesses rind.armv7.hw_partsFor; outside facts: [∃ t,
   low.arm.cpu.HaveCryptoExt.check =
     Aeneas.Std.Result.ok
       (some
         t)]; additional axioms: [rind.armv7.aes_hw_key_new_spec_generated,
 rind.armv7.gcm_init_v8_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness hw_partsFor using witness.aes.hwParts
  with [aes_hw_key_new_spec_generated, gcm_init_v8_spec_generated, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#bv_axioms hw_partsFor aes_hw_encrypt_block_spec_generated aes_hw_ctr32_spec_generated gcm_ghash_v8_spec_generated

/-- info: rind.armv7.witness.aes.hwNewVale witnesses rind.armv7.hw_new_spec; outside facts: [∃ t,
   low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness hw_new_spec using witness.aes.hwNewVale
#bv_axioms hw_new_spec aes_hw_key_new_spec_generated aes_hw_encrypt_block_spec_generated gcm_init_v8_spec_generated

/-! The AES block and modes APIs compose the same crypto-extension and NEON
contracts for decryption as for encryption, and on a CPU with neither the
bitsliced AES's theorems, which need no contract. NEON's CBC decryption needs
the bulk contract and the single-block contract for the tail. -/

/-- info: rind.armv7.witness.aes.newKey witnesses rind.armv7.aes_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ((∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)) ∨
     low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok none ∧
       ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o)] -/
#guard_msgs in
#check_witness aes_new using witness.aes.newKey
#bv_axioms aes_new aes_hw_key_new_spec_generated vpaes_set_encrypt_key_128_generated vpaes_set_encrypt_key_192_generated
  vpaes_set_encrypt_key_256_generated vpaes_encrypt_key_to_bsaes_generated

/-- info: rind.armv7.witness.aes.cipherBlock witnesses rind.armv7.aes_encrypt_block; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ t,
   low.arm.cpu.HaveCryptoExt.check =
     Aeneas.Std.Result.ok
       (some
         t)]; additional axioms: [rind.armv7.aes_hw_key_new_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness aes_encrypt_block using witness.aes.cipherBlock
  with [aes_hw_key_new_spec_generated, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#bv_axioms aes_encrypt_block aes_hw_encrypt_block_spec_generated neon_encrypt_block_spec_generated

/-- info: rind.armv7.witness.aes.headerNew witnesses rind.armv7.aes_header_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ((∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)) ∨
     low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok none ∧
       ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o)] -/
#guard_msgs in
#check_witness aes_header_new using witness.aes.headerNew
#bv_axioms aes_header_new aes_hw_key_new_spec_generated vpaes_set_encrypt_key_128_generated vpaes_set_encrypt_key_192_generated
  vpaes_set_encrypt_key_256_generated vpaes_encrypt_key_to_bsaes_generated

/-- info: rind.armv7.witness.aes.cipherBlock witnesses rind.armv7.aes_header_mask; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ t,
   low.arm.cpu.HaveCryptoExt.check =
     Aeneas.Std.Result.ok
       (some
         t)]; additional axioms: [rind.armv7.aes_hw_key_new_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness aes_header_mask using witness.aes.cipherBlock
  with [aes_hw_key_new_spec_generated, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#bv_axioms aes_header_mask aes_hw_encrypt_block_spec_generated neon_encrypt_block_spec_generated

/-- info: rind.armv7.witness.aes.modeNew witnesses rind.armv7.mode_key_new; outside facts: [(∃ t,
     low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)) ∨
   low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok none ∧
     ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness mode_key_new using witness.aes.modeNew
#bv_axioms mode_key_new aes_hw_key_new_spec_generated vpaes_set_encrypt_key_128_generated vpaes_set_encrypt_key_192_generated
  vpaes_set_encrypt_key_256_generated vpaes_encrypt_key_to_bsaes_generated

/-- info: rind.armv7.witness.aes.modeNew witnesses rind.armv7.mode_dec_key_new; outside facts: [(∃ t,
     low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)) ∨
   low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok none ∧
     ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness mode_dec_key_new using witness.aes.modeNew
#bv_axioms mode_dec_key_new aes_hw_dec_key_new_spec_generated vpaes_set_decrypt_key_128_generated vpaes_set_decrypt_key_192_generated
  vpaes_set_decrypt_key_256_generated vpaes_decrypt_key_to_bsaes_generated

/-- info: rind.armv7.witness.aes.expandDec witnesses rind.armv7.expand_dec_key_spec; outside facts: [(∃ t,
     low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)) ∨
   low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok none ∧
     ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness expand_dec_key_spec using witness.aes.expandDec
#bv_axioms expand_dec_key_spec aes_hw_dec_key_new_spec_generated vpaes_set_decrypt_key_128_generated vpaes_set_decrypt_key_192_generated
  vpaes_set_decrypt_key_256_generated vpaes_decrypt_key_to_bsaes_generated

/-- info: rind.armv7.witness.aes.modeDecrypt witnesses rind.armv7.mode_decrypt_block; outside facts: [∃ t,
   low.arm.cpu.HaveCryptoExt.check =
     Aeneas.Std.Result.ok
       (some
         t)]; additional axioms: [rind.armv7.aes_hw_dec_key_new_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness mode_decrypt_block using witness.aes.modeDecrypt
  with [aes_hw_dec_key_new_spec_generated, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#bv_axioms mode_decrypt_block aes_hw_decrypt_block_spec_generated neon_decrypt_block_spec_generated

/-- info: rind.armv7.witness.aes.hwNewVale witnesses rind.armv7.aes_hw_dec_key_new_vale; outside facts: [∃ t,
   low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness aes_hw_dec_key_new_vale using witness.aes.hwNewVale
#bv_axioms aes_hw_dec_key_new_vale aes_hw_dec_key_new_spec_generated

/-- info: rind.armv7.witness.aes.hwDecryptVale witnesses rind.armv7.aes_hw_decrypt_block_vale; outside facts: [∃ t,
   low.arm.cpu.HaveCryptoExt.check =
     Aeneas.Std.Result.ok
       (some
         t)]; additional axioms: [rind.armv7.aes_hw_dec_key_new_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness aes_hw_decrypt_block_vale using witness.aes.hwDecryptVale
  with [aes_hw_dec_key_new_spec_generated, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#bv_axioms aes_hw_decrypt_block_vale aes_hw_decrypt_block_spec_generated

/-- info: rind.armv7.witness.aes.ctrBlocks witnesses rind.armv7.ctr_blocks_spec; outside facts: [∃ t,
   low.arm.cpu.HaveCryptoExt.check =
     Aeneas.Std.Result.ok
       (some
         t)]; additional axioms: [rind.armv7.aes_hw_ctr32_spec_generated,
 rind.armv7.aes_hw_key_new_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness ctr_blocks_spec using witness.aes.ctrBlocks
  with [aes_hw_ctr32_spec_generated, aes_hw_key_new_spec_generated,
    rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#bv_axioms ctr_blocks_spec

/-- info: rind.armv7.witness.aes.ctr witnesses rind.armv7.aes_ctr_apply_spec; outside facts: [∃ t,
   low.arm.cpu.HaveCryptoExt.check =
     Aeneas.Std.Result.ok
       (some
         t)]; additional axioms: [rind.armv7.aes_hw_key_new_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness aes_ctr_apply_spec using witness.aes.ctr
  with [aes_hw_key_new_spec_generated, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#bv_axioms aes_ctr_apply_spec aes_hw_ctr32_spec_generated neon_ctr32_bsaes_spec_generated
  neon_ctr32_vpaes_spec_generated

/-- info: rind.armv7.witness.aes.neonCbcEncrypt witnesses rind.armv7.neon_cbc_encrypt_vale; outside facts: [∃ t,
   low.arm.cpu.HaveNeon.check =
     Aeneas.Std.Result.ok
       (some
         t)]; additional axioms: [rind.armv7.vpaes_encrypt_key_to_bsaes_generated,
 rind.armv7.vpaes_set_encrypt_key_128_generated,
 rind.armv7.vpaes_set_encrypt_key_192_generated,
 rind.armv7.vpaes_set_encrypt_key_256_generated] -/
#guard_msgs in
#check_witness neon_cbc_encrypt_vale using witness.aes.neonCbcEncrypt
  with [vpaes_encrypt_key_to_bsaes_generated, vpaes_set_encrypt_key_128_generated,
    vpaes_set_encrypt_key_192_generated, vpaes_set_encrypt_key_256_generated]
#bv_axioms neon_cbc_encrypt_vale neon_encrypt_block_spec_generated

/-- info: rind.armv7.witness.aes.cbcEncrypt witnesses rind.armv7.aes_cbc_encrypt_spec; outside facts: [∃ t,
   low.arm.cpu.HaveCryptoExt.check =
     Aeneas.Std.Result.ok
       (some
         t)]; additional axioms: [rind.armv7.aes_hw_key_new_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness aes_cbc_encrypt_spec using witness.aes.cbcEncrypt
  with [aes_hw_key_new_spec_generated, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#bv_axioms aes_cbc_encrypt_spec aes_hw_cbc_encrypt_spec_generated neon_encrypt_block_spec_generated

/-- info: rind.armv7.witness.aes.neonCbcDecrypt witnesses rind.armv7.neon_cbc_decrypt_vale; outside facts: [∃ t,
   low.arm.cpu.HaveNeon.check =
     Aeneas.Std.Result.ok
       (some
         t)]; additional axioms: [rind.armv7.vpaes_decrypt_key_to_bsaes_generated,
 rind.armv7.vpaes_set_decrypt_key_128_generated,
 rind.armv7.vpaes_set_decrypt_key_192_generated,
 rind.armv7.vpaes_set_decrypt_key_256_generated] -/
#guard_msgs in
#check_witness neon_cbc_decrypt_vale using witness.aes.neonCbcDecrypt
  with [vpaes_decrypt_key_to_bsaes_generated, vpaes_set_decrypt_key_128_generated,
    vpaes_set_decrypt_key_192_generated, vpaes_set_decrypt_key_256_generated]
#bv_axioms neon_cbc_decrypt_vale neon_cbc_decrypt_bsaes_spec_generated neon_decrypt_block_spec_generated

/-- info: rind.armv7.witness.aes.cbcDecrypt witnesses rind.armv7.aes_cbc_decrypt_spec; outside facts: [∃ t,
   low.arm.cpu.HaveCryptoExt.check =
     Aeneas.Std.Result.ok
       (some
         t)]; additional axioms: [rind.armv7.aes_hw_dec_key_new_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness aes_cbc_decrypt_spec using witness.aes.cbcDecrypt
  with [aes_hw_dec_key_new_spec_generated, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#bv_axioms aes_cbc_decrypt_spec aes_hw_cbc_decrypt_spec_generated neon_cbc_decrypt_bsaes_spec_generated
  neon_decrypt_block_spec_generated

/-! The cipher API's CTR and CBC theorems, padding included, cover every tier,
and rest on the contracts of the routines the crypto extension's and NEON's call. -/

/-- info: rind.armv7.witness.aes.ctrNew witnesses rind.armv7.aes_ctr_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ((∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)) ∨
     low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok none ∧
       ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o)] -/
#guard_msgs in
#check_witness aes_ctr_new_spec using witness.aes.ctrNew
#bv_axioms aes_ctr_new_spec aes_hw_key_new_spec_generated vpaes_set_encrypt_key_128_generated vpaes_set_encrypt_key_192_generated
  vpaes_set_encrypt_key_256_generated vpaes_encrypt_key_to_bsaes_generated

/-- info: rind.armv7.witness.aes.ctrApi witnesses rind.armv7.aes_ctr_apply_keystream_spec; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ t,
   low.arm.cpu.HaveCryptoExt.check =
     Aeneas.Std.Result.ok
       (some
         t)]; additional axioms: [rind.armv7.aes_hw_key_new_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness aes_ctr_apply_keystream_spec using witness.aes.ctrApi
  with [aes_hw_key_new_spec_generated, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#bv_axioms aes_ctr_apply_keystream_spec aes_hw_ctr32_spec_generated neon_ctr32_bsaes_spec_generated
  neon_ctr32_vpaes_spec_generated

/-- info: rind.armv7.witness.aes.ctr128Api witnesses rind.armv7.aes_ctr128_apply_keystream_spec; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ t,
   low.arm.cpu.HaveCryptoExt.check =
     Aeneas.Std.Result.ok
       (some
         t)]; additional axioms: [rind.armv7.aes_hw_key_new_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness aes_ctr128_apply_keystream_spec using witness.aes.ctr128Api
  with [aes_hw_key_new_spec_generated, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#bv_axioms aes_ctr128_apply_keystream_spec aes_hw_ctr32_spec_generated neon_ctr32_bsaes_spec_generated
  neon_ctr32_vpaes_spec_generated

/-- info: rind.armv7.witness.aes.cbcNew witnesses rind.armv7.aes_cbc_encrypting_key_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ((∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)) ∨
     low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok none ∧
       ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o)] -/
#guard_msgs in
#check_witness aes_cbc_encrypting_key_new_spec using witness.aes.cbcNew
#bv_axioms aes_cbc_encrypting_key_new_spec aes_hw_key_new_spec_generated vpaes_set_encrypt_key_128_generated vpaes_set_encrypt_key_192_generated
  vpaes_set_encrypt_key_256_generated vpaes_encrypt_key_to_bsaes_generated

/-- info: rind.armv7.witness.aes.cbcNew witnesses rind.armv7.aes_cbc_decrypting_key_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ((∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)) ∨
     low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok none ∧
       ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o)] -/
#guard_msgs in
#check_witness aes_cbc_decrypting_key_new_spec using witness.aes.cbcNew
#bv_axioms aes_cbc_decrypting_key_new_spec aes_hw_dec_key_new_spec_generated vpaes_set_decrypt_key_128_generated vpaes_set_decrypt_key_192_generated
  vpaes_set_decrypt_key_256_generated vpaes_decrypt_key_to_bsaes_generated

/-- info: rind.armv7.witness.aes.cbcEncryptBlocks witnesses rind.armv7.aes_cbc_encrypt_blocks_spec; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ t,
   low.arm.cpu.HaveCryptoExt.check =
     Aeneas.Std.Result.ok
       (some
         t)]; additional axioms: [rind.armv7.aes_hw_key_new_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness aes_cbc_encrypt_blocks_spec using witness.aes.cbcEncryptBlocks
  with [aes_hw_key_new_spec_generated, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#bv_axioms aes_cbc_encrypt_blocks_spec aes_hw_cbc_encrypt_spec_generated neon_encrypt_block_spec_generated

/-- info: rind.armv7.witness.aes.cbcEncryptVec witnesses rind.armv7.aes_cbc_encrypt_vec_spec; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ t,
   low.arm.cpu.HaveCryptoExt.check =
     Aeneas.Std.Result.ok
       (some
         t)]; additional axioms: [rind.armv7.aes_hw_key_new_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness aes_cbc_encrypt_vec_spec using witness.aes.cbcEncryptVec
  with [aes_hw_key_new_spec_generated, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#bv_axioms aes_cbc_encrypt_vec_spec aes_hw_cbc_encrypt_spec_generated neon_encrypt_block_spec_generated

/-- info: rind.armv7.witness.aes.cbcDecryptBlocks witnesses rind.armv7.aes_cbc_decrypt_blocks_spec; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ t,
   low.arm.cpu.HaveCryptoExt.check =
     Aeneas.Std.Result.ok
       (some
         t)]; additional axioms: [rind.armv7.aes_hw_dec_key_new_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness aes_cbc_decrypt_blocks_spec using witness.aes.cbcDecryptBlocks
  with [aes_hw_dec_key_new_spec_generated, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#bv_axioms aes_cbc_decrypt_blocks_spec aes_hw_cbc_decrypt_spec_generated neon_cbc_decrypt_bsaes_spec_generated
  neon_decrypt_block_spec_generated

/-- info: rind.armv7.witness.aes.cbcDecryptBlocks witnesses rind.armv7.aes_cbc_decrypting_key_decrypt_spec; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ t,
   low.arm.cpu.HaveCryptoExt.check =
     Aeneas.Std.Result.ok
       (some
         t)]; additional axioms: [rind.armv7.aes_hw_dec_key_new_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness aes_cbc_decrypting_key_decrypt_spec using witness.aes.cbcDecryptBlocks
  with [aes_hw_dec_key_new_spec_generated, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#bv_axioms aes_cbc_decrypting_key_decrypt_spec aes_hw_cbc_decrypt_spec_generated neon_cbc_decrypt_bsaes_spec_generated
  neon_decrypt_block_spec_generated

/-! The constructor, streaming updates, and finalizer use the armv7 HOL
Light contracts for the two assembly routines, including the in-place
add-multiply and its separate-output squaring call. -/

/-- info: rind.armv7.witness.polyMac witnesses rind.armv7.poly1305.mac_spec; outside facts: [∃ t,
   low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness poly1305.mac_spec using witness.polyMac
#bv_axioms poly1305.mac_spec poly1305.square_spec poly1305.addmulmod_spec poly1305.neon2_blocks_spec

/-! HACL*'s streaming Poly1305, which runs without NEON, rests on no other
axiom. ChaCha20-Poly1305's API theorems also rest on the HOL Light contracts
of `ChaCha20_ctr32_nohw` and `ChaCha20_ctr32_neon` and, through the NEON branch
of `Poly1305::new`, on the NEON Poly1305 contracts above; opening also rests on
the constant-time compares'. -/

/-- info: rind.armv7.witness.bytes32 witnesses rind.armv7.hacl.new_spec; outside facts: [] -/
#guard_msgs in
#check_witness hacl.new_spec using witness.bytes32
#bv_axioms hacl.new_spec

/-- info: rind.armv7.witness.haclAdd witnesses rind.armv7.hacl.add_bytes_spec; outside facts: [] -/
#guard_msgs in
#check_witness hacl.add_bytes_spec using witness.haclAdd
#bv_axioms hacl.add_bytes_spec

/-- info: rind.armv7.witness.haclFinish witnesses rind.armv7.hacl.finish_spec; outside facts: [] -/
#guard_msgs in
#check_witness hacl.finish_spec using witness.haclFinish
#bv_axioms hacl.finish_spec

/-- info: rind.armv7.witness.chachaKey witnesses rind.armv7.chacha20poly1305.chacha20_poly1305_new; outside facts: [] -/
#guard_msgs in
#check_witness chacha20poly1305.chacha20_poly1305_new using witness.chachaKey
#bv_axioms chacha20poly1305.chacha20_poly1305_new

/-- info: rind.armv7.witness.chachaSeal witnesses rind.armv7.chacha20poly1305.chacha20_poly1305_seal; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness chacha20poly1305.chacha20_poly1305_seal using witness.chachaSeal
#bv_axioms chacha20poly1305.chacha20_poly1305_seal chacha_nohw_spec_generated chacha_neon_spec_generated poly1305.square_spec poly1305.addmulmod_spec
  poly1305.neon2_blocks_spec

/-- info: rind.armv7.witness.chachaAppend witnesses rind.armv7.chacha20poly1305.chacha20_poly1305_seal_append_tag; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness chacha20poly1305.chacha20_poly1305_seal_append_tag using witness.chachaAppend
#bv_axioms chacha20poly1305.chacha20_poly1305_seal_append_tag chacha_nohw_spec_generated chacha_neon_spec_generated poly1305.square_spec
  poly1305.addmulmod_spec poly1305.neon2_blocks_spec

/-- info: rind.armv7.witness.chachaOpenTag witnesses rind.armv7.chacha20poly1305.chacha20_poly1305_open_separate_tag; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness chacha20poly1305.chacha20_poly1305_open_separate_tag using witness.chachaOpenTag
#bv_axioms chacha20poly1305.chacha20_poly1305_open_separate_tag chacha_nohw_spec_generated chacha_neon_spec_generated poly1305.square_spec
  poly1305.addmulmod_spec poly1305.neon2_blocks_spec ct_compare_16_spec_generated ct_compare_bytes_spec_generated

/-- info: rind.armv7.witness.chachaOpen witnesses rind.armv7.chacha20poly1305.chacha20_poly1305_open; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness chacha20poly1305.chacha20_poly1305_open using witness.chachaOpen
#bv_axioms chacha20poly1305.chacha20_poly1305_open chacha_nohw_spec_generated chacha_neon_spec_generated poly1305.square_spec poly1305.addmulmod_spec
  poly1305.neon2_blocks_spec ct_compare_16_spec_generated ct_compare_bytes_spec_generated

/-! `cipher::ChaCha20` rests on the two ChaCha20 contracts alone, and
XChaCha20-Poly1305's theorems on what ChaCha20-Poly1305's do: HChaCha20 is
HACL*'s Rust, proven with no axiom. -/

/-- info: rind.armv7.witness.keystream witnesses rind.armv7.chacha.apply_keystream_spec; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness chacha.apply_keystream_spec using witness.keystream
#bv_axioms chacha.apply_keystream_spec chacha_nohw_spec_generated chacha_neon_spec_generated

/-- info: rind.armv7.witness.hChaCha witnesses rind.armv7.chacha.hchacha20_spec; outside facts: [] -/
#guard_msgs in
#check_witness chacha.hchacha20_spec using witness.hChaCha
#bv_axioms chacha.hchacha20_spec

/-- info: rind.armv7.witness.bytes32 witnesses rind.armv7.chacha20poly1305.randomized_nonce_key_new; outside facts: [] -/
#guard_msgs in
#check_witness chacha20poly1305.randomized_nonce_key_new using witness.bytes32
#bv_axioms chacha20poly1305.randomized_nonce_key_new

/-- info: rind.armv7.witness.randomAppend witnesses rind.armv7.chacha20poly1305.randomized_nonce_key_seal_append_tag; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 24#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness chacha20poly1305.randomized_nonce_key_seal_append_tag using witness.randomAppend
#bv_axioms chacha20poly1305.randomized_nonce_key_seal_append_tag chacha_nohw_spec_generated chacha_neon_spec_generated
  poly1305.square_spec poly1305.addmulmod_spec poly1305.neon2_blocks_spec

/-- info: rind.armv7.witness.randomAppendVec witnesses rind.armv7.chacha20poly1305.randomized_nonce_key_seal_append_tag_vec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 24#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness chacha20poly1305.randomized_nonce_key_seal_append_tag_vec using witness.randomAppendVec
#bv_axioms chacha20poly1305.randomized_nonce_key_seal_append_tag_vec chacha_nohw_spec_generated chacha_neon_spec_generated
  poly1305.square_spec poly1305.addmulmod_spec poly1305.neon2_blocks_spec

/-- info: rind.armv7.witness.randomNonceOpen witnesses rind.armv7.chacha20poly1305.randomized_nonce_key_open; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness chacha20poly1305.randomized_nonce_key_open using witness.randomNonceOpen
#bv_axioms chacha20poly1305.randomized_nonce_key_open chacha_nohw_spec_generated chacha_neon_spec_generated poly1305.square_spec
  poly1305.addmulmod_spec poly1305.neon2_blocks_spec ct_compare_16_spec_generated ct_compare_bytes_spec_generated

/-- info: rind.armv7.witness.x25519Agree witnesses rind.armv7.x25519_agree_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness x25519_agree_panic_free using witness.x25519Agree

/-- info: 'rind.armv7.x25519_agree_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 RustAx.zeroize,
 ladder_neon_spec_generated] -/
#guard_msgs in
#print axioms x25519_agree_panic_free

/-- info: rind.armv7.witness.ed25519Parse witnesses rind.armv7.ed25519_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness ed25519_verify_panic_free using witness.ed25519Parse

/-- info: 'rind.armv7.ed25519_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 sha512_block_data_order_neon_spec_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms ed25519_verify_panic_free

/-- info: rind.armv7.witness.aesGcmOpen witnesses rind.armv7.aes_gcm_open_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t),
 low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok
     ()]; additional axioms: [rind.armv7.aes_hw_ctr32_spec_generated,
 rind.armv7.aes_hw_encrypt_block_spec_generated,
 rind.armv7.aes_hw_key_new_spec_generated,
 rind.armv7.gcm_ghash_v8_spec_generated,
 rind.armv7.gcm_init_v8_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness aes_gcm_open_panic_free using witness.aesGcmOpen
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated,
    rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]

/-- info: 'rind.armv7.aes_gcm_open_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 _private.Rind.Armv7.AesGcm.0.rind.armv7.add32_bv._native.bv_decide.ax_1_5] -/
#guard_msgs in
#print axioms aes_gcm_open_panic_free

/-- info: rind.armv7.witness.aesGcmOpenTag witnesses rind.armv7.aes_gcm_open_separate_tag_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t),
 low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok
     ()]; additional axioms: [rind.armv7.aes_hw_ctr32_spec_generated,
 rind.armv7.aes_hw_encrypt_block_spec_generated,
 rind.armv7.aes_hw_key_new_spec_generated,
 rind.armv7.gcm_ghash_v8_spec_generated,
 rind.armv7.gcm_init_v8_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness aes_gcm_open_separate_tag_panic_free using witness.aesGcmOpenTag
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated,
    rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]

/-- info: 'rind.armv7.aes_gcm_open_separate_tag_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 _private.Rind.Armv7.AesGcm.0.rind.armv7.add32_bv._native.bv_decide.ax_1_5] -/
#guard_msgs in
#print axioms aes_gcm_open_separate_tag_panic_free

/-- info: rind.armv7.witness.gcmOpen witnesses rind.armv7.gcm_key_open_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t),
 low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok
     ()]; additional axioms: [rind.armv7.aes_hw_ctr32_spec_generated,
 rind.armv7.aes_hw_encrypt_block_spec_generated,
 rind.armv7.aes_hw_key_new_spec_generated,
 rind.armv7.gcm_ghash_v8_spec_generated,
 rind.armv7.gcm_init_v8_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness gcm_key_open_panic_free using witness.gcmOpen
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated,
    rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]

/-- info: 'rind.armv7.gcm_key_open_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 _private.Rind.Armv7.AesGcm.0.rind.armv7.add32_bv._native.bv_decide.ax_1_5] -/
#guard_msgs in
#print axioms gcm_key_open_panic_free

/-- info: rind.armv7.witness.gcmOpenTag witnesses rind.armv7.gcm_key_open_separate_tag_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t),
 low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok
     ()]; additional axioms: [rind.armv7.aes_hw_ctr32_spec_generated,
 rind.armv7.aes_hw_encrypt_block_spec_generated,
 rind.armv7.aes_hw_key_new_spec_generated,
 rind.armv7.gcm_ghash_v8_spec_generated,
 rind.armv7.gcm_init_v8_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness gcm_key_open_separate_tag_panic_free using witness.gcmOpenTag
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated,
    rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]

/-- info: 'rind.armv7.gcm_key_open_separate_tag_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 _private.Rind.Armv7.AesGcm.0.rind.armv7.add32_bv._native.bv_decide.ax_1_5] -/
#guard_msgs in
#print axioms gcm_key_open_separate_tag_panic_free

/-- info: rind.armv7.witness.chachaOpen witnesses rind.armv7.chacha20_poly1305_open_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness chacha20_poly1305_open_panic_free using witness.chachaOpen

/-- info: 'rind.armv7.chacha20_poly1305_open_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 chacha_neon_spec_generated,
 chacha_nohw_spec_generated,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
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

/-- info: rind.armv7.witness.chachaOpenTag witnesses rind.armv7.chacha20_poly1305_open_separate_tag_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness chacha20_poly1305_open_separate_tag_panic_free using witness.chachaOpenTag

/-- info: 'rind.armv7.chacha20_poly1305_open_separate_tag_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 chacha_neon_spec_generated,
 chacha_nohw_spec_generated,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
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

/-- info: rind.armv7.witness.randomNonceOpen witnesses rind.armv7.randomized_nonce_key_open_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness randomized_nonce_key_open_panic_free using witness.randomNonceOpen

/-- info: 'rind.armv7.randomized_nonce_key_open_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 chacha_neon_spec_generated,
 chacha_nohw_spec_generated,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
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

/-- info: rind.armv7.witness.md5Digest witnesses rind.armv7.md5_digest_api_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness md5_digest_api_spec using witness.md5Digest

/-- info: 'rind.armv7.md5_digest_api_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms md5_digest_api_spec

/-- info: rind.armv7.witness.md5Context witnesses rind.armv7.md5_context_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness md5_context_spec using witness.md5Context

/-- info: 'rind.armv7.md5_context_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms md5_context_spec

/- ECDSA signing loader panic-freedom pins. -/
/-- info: rind.armv7.witness.p256SigningPkcs8 witnesses rind.armv7.p256_signing_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p256_signing_pkcs8_panic_free using witness.p256SigningPkcs8
/-- info: 'rind.armv7.p256_signing_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 nist.fiat_p256_add_spec,
 nist.fiat_p256_from_montgomery_spec,
 nist.fiat_p256_nonzero_spec,
 nist.fiat_p256_opp_spec,
 nist.fiat_p256_selectznz_spec,
 nist.fiat_p256_set_one_spec,
 nist.fiat_p256_sub_spec,
 nist.fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms p256_signing_pkcs8_panic_free
/-- info: rind.armv7.witness.p256SigningSec1 witnesses rind.armv7.p256_signing_sec1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p256_signing_sec1_panic_free using witness.p256SigningSec1
/-- info: 'rind.armv7.p256_signing_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 nist.fiat_p256_add_spec,
 nist.fiat_p256_from_montgomery_spec,
 nist.fiat_p256_nonzero_spec,
 nist.fiat_p256_opp_spec,
 nist.fiat_p256_selectznz_spec,
 nist.fiat_p256_set_one_spec,
 nist.fiat_p256_sub_spec,
 nist.fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms p256_signing_sec1_panic_free
/-- info: rind.armv7.witness.p256SigningScalar witnesses rind.armv7.p256_signing_scalar_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p256_signing_scalar_panic_free using witness.p256SigningScalar
/-- info: 'rind.armv7.p256_signing_scalar_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 nist.fiat_p256_add_spec,
 nist.fiat_p256_from_montgomery_spec,
 nist.fiat_p256_nonzero_spec,
 nist.fiat_p256_opp_spec,
 nist.fiat_p256_selectznz_spec,
 nist.fiat_p256_set_one_spec,
 nist.fiat_p256_sub_spec,
 nist.fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms p256_signing_scalar_panic_free
/-- info: rind.armv7.witness.p384SigningPkcs8 witnesses rind.armv7.p384_signing_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p384_signing_pkcs8_panic_free using witness.p384SigningPkcs8
/-- info: 'rind.armv7.p384_signing_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 nist.P384.fiat_p384_add_spec,
 nist.P384.fiat_p384_from_montgomery_spec,
 nist.P384.fiat_p384_nonzero_spec,
 nist.P384.fiat_p384_opp_spec,
 nist.P384.fiat_p384_selectznz_spec,
 nist.P384.fiat_p384_set_one_spec,
 nist.P384.fiat_p384_sub_spec,
 nist.P384.fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms p384_signing_pkcs8_panic_free
/-- info: rind.armv7.witness.p384SigningSec1 witnesses rind.armv7.p384_signing_sec1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p384_signing_sec1_panic_free using witness.p384SigningSec1
/-- info: 'rind.armv7.p384_signing_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 nist.P384.fiat_p384_add_spec,
 nist.P384.fiat_p384_from_montgomery_spec,
 nist.P384.fiat_p384_nonzero_spec,
 nist.P384.fiat_p384_opp_spec,
 nist.P384.fiat_p384_selectznz_spec,
 nist.P384.fiat_p384_set_one_spec,
 nist.P384.fiat_p384_sub_spec,
 nist.P384.fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms p384_signing_sec1_panic_free
/-- info: rind.armv7.witness.p384SigningScalar witnesses rind.armv7.p384_signing_scalar_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p384_signing_scalar_panic_free using witness.p384SigningScalar
/-- info: 'rind.armv7.p384_signing_scalar_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 nist.P384.fiat_p384_add_spec,
 nist.P384.fiat_p384_from_montgomery_spec,
 nist.P384.fiat_p384_nonzero_spec,
 nist.P384.fiat_p384_opp_spec,
 nist.P384.fiat_p384_selectznz_spec,
 nist.P384.fiat_p384_set_one_spec,
 nist.P384.fiat_p384_sub_spec,
 nist.P384.fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms p384_signing_scalar_panic_free
/-- info: rind.armv7.witness.p521SigningPkcs8 witnesses rind.armv7.p521_signing_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p521_signing_pkcs8_panic_free using witness.p521SigningPkcs8
/-- info: 'rind.armv7.p521_signing_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 nist.P521.fiat_p521_add_spec,
 nist.P521.fiat_p521_carry_mul_spec,
 nist.P521.fiat_p521_carry_spec,
 nist.P521.fiat_p521_carry_square_spec,
 nist.P521.fiat_p521_opp_spec,
 nist.P521.fiat_p521_relax_spec,
 nist.P521.fiat_p521_sub_spec] -/
#guard_msgs in
#print axioms p521_signing_pkcs8_panic_free
/-- info: rind.armv7.witness.p521SigningSec1 witnesses rind.armv7.p521_signing_sec1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p521_signing_sec1_panic_free using witness.p521SigningSec1
/-- info: 'rind.armv7.p521_signing_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 nist.P521.fiat_p521_add_spec,
 nist.P521.fiat_p521_carry_mul_spec,
 nist.P521.fiat_p521_carry_spec,
 nist.P521.fiat_p521_carry_square_spec,
 nist.P521.fiat_p521_opp_spec,
 nist.P521.fiat_p521_relax_spec,
 nist.P521.fiat_p521_sub_spec] -/
#guard_msgs in
#print axioms p521_signing_sec1_panic_free
/-- info: rind.armv7.witness.p521SigningScalar witnesses rind.armv7.p521_signing_scalar_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p521_signing_scalar_panic_free using witness.p521SigningScalar
/-- info: 'rind.armv7.p521_signing_scalar_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 nist.P521.fiat_p521_add_spec,
 nist.P521.fiat_p521_carry_mul_spec,
 nist.P521.fiat_p521_carry_spec,
 nist.P521.fiat_p521_carry_square_spec,
 nist.P521.fiat_p521_opp_spec,
 nist.P521.fiat_p521_relax_spec,
 nist.P521.fiat_p521_sub_spec] -/
#guard_msgs in
#print axioms p521_signing_scalar_panic_free
/-- info: rind.armv7.witness.ecdsaSigningPkcs8 witnesses rind.armv7.ecdsa_signing_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness ecdsa_signing_pkcs8_panic_free using witness.ecdsaSigningPkcs8
/-- info: 'rind.armv7.ecdsa_signing_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 nist.fiat_p256_add_spec,
 nist.fiat_p256_from_montgomery_spec,
 nist.fiat_p256_nonzero_spec,
 nist.fiat_p256_opp_spec,
 nist.fiat_p256_selectznz_spec,
 nist.fiat_p256_set_one_spec,
 nist.fiat_p256_sub_spec,
 nist.fiat_p256_to_montgomery_spec,
 nist.P384.fiat_p384_add_spec,
 nist.P384.fiat_p384_from_montgomery_spec,
 nist.P384.fiat_p384_nonzero_spec,
 nist.P384.fiat_p384_opp_spec,
 nist.P384.fiat_p384_selectznz_spec,
 nist.P384.fiat_p384_set_one_spec,
 nist.P384.fiat_p384_sub_spec,
 nist.P384.fiat_p384_to_montgomery_spec,
 nist.P521.fiat_p521_add_spec,
 nist.P521.fiat_p521_carry_mul_spec,
 nist.P521.fiat_p521_carry_spec,
 nist.P521.fiat_p521_carry_square_spec,
 nist.P521.fiat_p521_opp_spec,
 nist.P521.fiat_p521_relax_spec,
 nist.P521.fiat_p521_sub_spec] -/
#guard_msgs in
#print axioms ecdsa_signing_pkcs8_panic_free
/-- info: rind.armv7.witness.ecdsaSigningSec1 witnesses rind.armv7.ecdsa_signing_sec1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness ecdsa_signing_sec1_panic_free using witness.ecdsaSigningSec1
/-- info: 'rind.armv7.ecdsa_signing_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 nist.fiat_p256_add_spec,
 nist.fiat_p256_from_montgomery_spec,
 nist.fiat_p256_nonzero_spec,
 nist.fiat_p256_opp_spec,
 nist.fiat_p256_selectznz_spec,
 nist.fiat_p256_set_one_spec,
 nist.fiat_p256_sub_spec,
 nist.fiat_p256_to_montgomery_spec,
 nist.P384.fiat_p384_add_spec,
 nist.P384.fiat_p384_from_montgomery_spec,
 nist.P384.fiat_p384_nonzero_spec,
 nist.P384.fiat_p384_opp_spec,
 nist.P384.fiat_p384_selectznz_spec,
 nist.P384.fiat_p384_set_one_spec,
 nist.P384.fiat_p384_sub_spec,
 nist.P384.fiat_p384_to_montgomery_spec,
 nist.P521.fiat_p521_add_spec,
 nist.P521.fiat_p521_carry_mul_spec,
 nist.P521.fiat_p521_carry_spec,
 nist.P521.fiat_p521_carry_square_spec,
 nist.P521.fiat_p521_opp_spec,
 nist.P521.fiat_p521_relax_spec,
 nist.P521.fiat_p521_sub_spec] -/
#guard_msgs in
#print axioms ecdsa_signing_sec1_panic_free
/-- info: rind.armv7.witness.ecdsaSigningScalar witnesses rind.armv7.ecdsa_signing_scalar_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness ecdsa_signing_scalar_panic_free using witness.ecdsaSigningScalar
/-- info: 'rind.armv7.ecdsa_signing_scalar_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 nist.fiat_p256_add_spec,
 nist.fiat_p256_from_montgomery_spec,
 nist.fiat_p256_nonzero_spec,
 nist.fiat_p256_opp_spec,
 nist.fiat_p256_selectznz_spec,
 nist.fiat_p256_set_one_spec,
 nist.fiat_p256_sub_spec,
 nist.fiat_p256_to_montgomery_spec,
 nist.P384.fiat_p384_add_spec,
 nist.P384.fiat_p384_from_montgomery_spec,
 nist.P384.fiat_p384_nonzero_spec,
 nist.P384.fiat_p384_opp_spec,
 nist.P384.fiat_p384_selectznz_spec,
 nist.P384.fiat_p384_set_one_spec,
 nist.P384.fiat_p384_sub_spec,
 nist.P384.fiat_p384_to_montgomery_spec,
 nist.P521.fiat_p521_add_spec,
 nist.P521.fiat_p521_carry_mul_spec,
 nist.P521.fiat_p521_carry_spec,
 nist.P521.fiat_p521_carry_square_spec,
 nist.P521.fiat_p521_opp_spec,
 nist.P521.fiat_p521_relax_spec,
 nist.P521.fiat_p521_sub_spec] -/
#guard_msgs in
#print axioms ecdsa_signing_scalar_panic_free
