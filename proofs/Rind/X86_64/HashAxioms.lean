module
import Rind.X86_64.Generated.Sha256Avx
import Rind.X86_64.Generated.Sha256Nohw
import Rind.X86_64.Generated.Sha256Ssse3
import Rind.X86_64.Generated.S2nBignum
public import Rind.X86_64.Hmac
public import Rind.X86_64.DigestApi
import Rind.HypothesisWitness
import all Rind.FunsExternal
import all Rind.X86_64.FunsExternal
import Rind.X86_64.HashWitnesses
import Rind.X86_64.Sha256Witnesses
@[expose] public section
set_option rind.requireWitness true
open rind.x86_64

/-!
The axioms the SHA-1, SHA-256, HMAC, and digest API theorems rest on, beyond
Lean's own. The generated axioms for SHA extensions and AVX2 come
from rind's HOL Light proofs. The scalar, SSSE3 and AVX SHA-256 axioms
come from `Sha2Proof`. `admin/apple-bytes` checks the Apple copies. `Axioms` pins the theorems over every HMAC
algorithm, which rest on SHA-512's. A change here is a change to the trust base.
-/

/-- info: rind.x86_64.witness.sha256Hash witnesses rind.x86_64.sha256_hash; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness sha256_hash using witness.sha256Hash

/-- info: 'rind.x86_64.sha256_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms sha256_hash

/-- info: rind.x86_64.witness.sha1Hash witnesses rind.x86_64.sha1_hash; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ p, low.x86_64.sha1_mux.path = Aeneas.Std.Result.ok p) ∧
       low.x86_64.sha1.sha1_compress_blocks_shaext = witness.sha1Model ∧
         low.x86_64.sha1.sha1_compress_blocks_avx2 = witness.sha1Model ∧
           low.x86_64.sha1.sha1_compress_blocks_avx = witness.sha1Model ∧
             low.x86_64.sha1.sha1_compress_blocks_ssse3 = witness.sha1Model ∧
               low.x86_64.sha1.sha1_compress_padded_shaext = witness.sha1PaddedModel] -/
#guard_msgs in
#check_witness sha1_hash using witness.sha1Hash

/-- info: 'rind.x86_64.sha1_hash' depends on axioms: [propext, Classical.choice, Quot.sound, sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms sha1_hash

/-- info: rind.x86_64.witness.sha256Sign witnesses rind.x86_64.hmac_sha256_sign; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness hmac_sha256_sign using witness.sha256Sign

/-- info: 'rind.x86_64.hmac_sha256_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha256_block_data_order_avx2_generated,
 sha256_block_data_order_avx_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha256_block_data_order_ssse3_spec_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms hmac_sha256_sign

/-- info: rind.x86_64.witness.sha1Sign witnesses rind.x86_64.hmac_sha1_sign; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ p, low.x86_64.sha1_mux.path = Aeneas.Std.Result.ok p) ∧
       low.x86_64.sha1.sha1_compress_blocks_shaext = witness.sha1Model ∧
         low.x86_64.sha1.sha1_compress_blocks_avx2 = witness.sha1Model ∧
           low.x86_64.sha1.sha1_compress_blocks_avx = witness.sha1Model ∧
             low.x86_64.sha1.sha1_compress_blocks_ssse3 = witness.sha1Model ∧
               low.x86_64.sha1.sha1_compress_padded_shaext = witness.sha1PaddedModel] -/
#guard_msgs in
#check_witness hmac_sha1_sign using witness.sha1Sign

/-- info: 'rind.x86_64.hmac_sha1_sign' depends on axioms: [propext, Classical.choice, Quot.sound, sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms hmac_sha1_sign

/-- info: rind.x86_64.witness.hmacStart witnesses rind.x86_64.hmac_start_spec; outside facts: [(∃ e,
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
#check_witness hmac_start_spec using witness.hmacStart with [rind.x86_64.sha256_block_data_order_avx2_generated,
 rind.x86_64.sha256_block_data_order_avx_spec_generated,
 rind.x86_64.sha256_block_data_order_nohw_spec_generated,
 rind.x86_64.sha256_block_data_order_ssse3_spec_generated,
 rind.x86_64.sha256_compress_blocks_shaext_generated,
 rind.x86_64.sha256_finish_shaext_generated]

/-- info: 'rind.x86_64.hmac_start_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hmac_start_spec

/-- info: rind.x86_64.witness.hmacUpdate witnesses rind.x86_64.hmac_update_spec; outside facts: [(∃ e,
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
#check_witness hmac_update_spec using witness.hmacUpdate with [rind.x86_64.sha256_block_data_order_avx2_generated,
 rind.x86_64.sha256_block_data_order_avx_spec_generated,
 rind.x86_64.sha256_block_data_order_nohw_spec_generated,
 rind.x86_64.sha256_block_data_order_ssse3_spec_generated,
 rind.x86_64.sha256_compress_blocks_shaext_generated,
 rind.x86_64.sha256_finish_shaext_generated]

/-- info: 'rind.x86_64.hmac_update_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hmac_update_spec

/-- info: rind.x86_64.witness.hmacFinish witnesses rind.x86_64.hmac_finish_spec; outside facts: [(∃ e,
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
#check_witness hmac_finish_spec using witness.hmacFinish with [rind.x86_64.sha256_block_data_order_avx2_generated,
 rind.x86_64.sha256_block_data_order_avx_spec_generated,
 rind.x86_64.sha256_block_data_order_nohw_spec_generated,
 rind.x86_64.sha256_block_data_order_ssse3_spec_generated,
 rind.x86_64.sha256_compress_blocks_shaext_generated,
 rind.x86_64.sha256_finish_shaext_generated]

/-- info: 'rind.x86_64.hmac_finish_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hmac_finish_spec

/-- info: rind.x86_64.witness.digest256 witnesses rind.x86_64.digest_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness digest_spec using witness.digest256

/-- info: 'rind.x86_64.digest_spec' depends on axioms: [propext,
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
#print axioms digest_spec

/-- info: rind.x86_64.witness.digestNew witnesses rind.x86_64.digest_ctx_new_spec; outside facts: [] -/
#guard_msgs in
#check_witness digest_ctx_new_spec using witness.digestNew

/-- info: 'rind.x86_64.digest_ctx_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms digest_ctx_new_spec

/-- info: rind.x86_64.witness.digestUpdate witnesses rind.x86_64.digest_ctx_update_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness digest_ctx_update_spec using witness.digestUpdate

/-- info: 'rind.x86_64.digest_ctx_update_spec' depends on axioms: [propext,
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
#print axioms digest_ctx_update_spec

/-- info: rind.x86_64.witness.digestFinish witnesses rind.x86_64.digest_ctx_finish_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ p, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness digest_ctx_finish_spec using witness.digestFinish

/-- info: 'rind.x86_64.digest_ctx_finish_spec' depends on axioms: [propext,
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
#print axioms digest_ctx_finish_spec

