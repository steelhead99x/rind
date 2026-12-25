module
-- `#check_spec_boundary` reads the Sail lift's `bv_decide` certificates in these modules.
import all ArmPilot.Bignum
import all ArmPilot.Carry
import all ArmPilot.Copy
import all ArmPilot.CopyWords
import all ArmPilot.Data
import all ArmPilot.DataWords
import all ArmPilot.Encode
import all ArmPilot.Frame
import all ArmPilot.ImmediateWords
import all ArmPilot.Lanes
import all ArmPilot.Link
import all ArmPilot.Mix
import all ArmPilot.PairWords
import all ArmPilot.Permute
import all ArmPilot.Sha
import all ArmPilot.Shift
import all ArmPilot.Simd
import all ArmPilot.Tables
import all ArmPilot.TransferWords
import all ArmPilot.Vector
import all ArmPilot.VectorWords
import Rind.Aarch64.Aapcs64Proof
import Rind.Aarch64.CallBoundary
import all Rind.Aarch64.Abi
import all Rind.Aarch64.AesBlock
import all Rind.Aarch64.AesCbc
import all Rind.Aarch64.AesCtr8
import all Rind.Aarch64.AesGcm8x192Asm
import all Rind.Aarch64.AesGcm8x192Kernel
import all Rind.Aarch64.AesGcm8x192Sail
import all Rind.Aarch64.AesGcm8x192Witness
import all Rind.Aarch64.AesGcmShortSail
import all Rind.Aarch64.AesSail
import all Rind.Aarch64.Argon2Sail
import all Rind.Aarch64.BignumCmpLtCt
import all Rind.Aarch64.BignumEqCt
import all Rind.Aarch64.BignumModAddCt
import all Rind.Aarch64.BignumModSubCt
import all Rind.Aarch64.BignumMuxCt
import all Rind.Aarch64.BnMul4xMont
import all Rind.Aarch64.BnMulMont
import all Rind.Aarch64.BnMulMontJoin
import all Rind.Aarch64.ChaCha20Poly1305Asm
import all Rind.Aarch64.ChaCha20Poly1305Open
import all Rind.Aarch64.ChaCha20Poly1305Sail
import all Rind.Aarch64.ChaCha20Poly1305Seal
import all Rind.Aarch64.CompareSail
import all Rind.Aarch64.GhashNeon
import all Rind.Aarch64.GhashNeonCt
import all Rind.Aarch64.GhashNeonInit
import all Rind.Aarch64.GhashNeonSail
import all Rind.Aarch64.GhashPmullAsm
import all Rind.Aarch64.GhashPmullSail
import all Rind.Aarch64.MixSail
import all Rind.Aarch64.MlDsaAccSail
import all Rind.Aarch64.PointSelectSail
import all Rind.Aarch64.Sha256HwAsm
import all Rind.Aarch64.Sha256ScalarAsm
import all Rind.Aarch64.Sha256Sail
import all Rind.Aarch64.Sha1NohwRoutine
import all Rind.Aarch64.Sha1HwRoutine
import all Rind.Aarch64.Sha1Sail
import all Rind.Aarch64.VgWitness
import all Rind.Aarch64.VpaesBlock
import all Rind.Aarch64.VpaesCt
import all Rind.Aarch64.VpaesModes
import all Rind.Aarch64.VpaesSetKey
import all Rind.Aarch64.VpaesBinding
import all Rind.Aarch64.VpaesCallsSail
import all Rind.Aarch64.VpaesWitness

-- Each calling rule names the theorem that its calls are possible, or has a
-- line in `Rind.CallBoundary`'s `exemptions`.
theorem rind.aarch64.gcm8x192.possible {α} {c : ArmPilot.Routine.SailCall α} (h : rind.aarch64.AesGcmLinked c) :
    rind.abi.Possible c := ⟨linked_entry h, fun s u _ _ => linked_output h s u⟩
theorem rind.aarch64.vpaes.possible {α} {c : ArmPilot.Routine.CallsCall α} (h : rind.aarch64.VpaesLinked c) :
    rind.abi.Possible c := by
  refine ⟨(linked_entry h).imp fun s entry => ⟨entry, ?_⟩, fun s u _ _ => linked_output h s u⟩
  cases h <;> exact ⟨entry.1, entry.2.1, entry.2.2.1⟩
theorem rind.aarch64.mixadd_possible {α} {c : ArmPilot.Routine.SailBlockCall α} :
    rind.aarch64.MixAddLinked c → rind.abi.Possible c := by
  rintro ⟨⟩ <;> exact (rind.aarch64.aapcs64.sailBlock_possible _).imp_right fun h s u _ _ => h s u
theorem rind.aarch64.compare_possible {α} {c : ArmPilot.Routine.SailBlockCall α} :
    rind.aarch64.CompareLinked c → rind.abi.Possible c := by
  rintro ⟨⟩; exact rind.aarch64.aapcs64.sailBlockUsize_possible.imp_right fun h s u _ _ => h s u
theorem rind.aarch64.rsamont_possible {α} {c : ArmPilot.Routine.MachineCall α} :
    rind.aarch64.RsaMontLinked c → rind.abi.Possible c := by
  rintro ⟨⟩; exact (rind.aarch64.aapcs64.words_possible _).imp_right fun h s u _ _ => h s u
theorem rind.aarch64.argon2_possible {α} {c : ArmPilot.Routine.SailCall α} :
    rind.aarch64.Argon2Linked c → rind.abi.Possible c := by
  rintro ⟨⟩ <;> exact (rind.aarch64.aapcs64.sail_possible _).imp_right fun h s u _ _ => h s u
theorem rind.aarch64.mldsa_possible {α} {c : ArmPilot.Routine.SailBlockCall α} :
    rind.aarch64.MlDsaLinked c → rind.abi.Possible c := by
  rintro ⟨⟩ <;> exact (rind.aarch64.aapcs64.sailBlock_possible _).imp_right fun h s u _ _ => h s u
theorem rind.aarch64.pointSelect_possible {α} {c : ArmPilot.Routine.SailCall α} :
    rind.aarch64.PointSelectLinked c → rind.abi.Possible c := by
  rintro ⟨⟩; exact (rind.aarch64.aapcs64.sail_possible _).imp_right fun h s u _ _ => h s u
theorem rind.aarch64.aes_possible {α} {c : ArmPilot.Routine.SailCall α} :
    rind.aarch64.AesLinked c → rind.abi.Possible c := by
  rintro ⟨⟩ <;> exact (rind.aarch64.aapcs64.sail_possible _).imp_right fun h s u _ _ => h s u
theorem rind.aarch64.sha256_possible {α} {c : ArmPilot.Routine.SailCall α} :
    rind.aarch64.Sha256Linked c → rind.abi.Possible c := by
  rintro ⟨⟩ <;> exact (rind.aarch64.aapcs64.sail_possible _).imp_right fun h s u _ _ => h s u
theorem rind.aarch64.sha1_possible {α} {c : ArmPilot.Routine.MachineCall α} :
    rind.aarch64.Sha1Linked c → rind.abi.Possible c := by
  rintro ⟨⟩ <;> exact (rind.aarch64.aapcs64.words_possible _).imp_right fun h s u _ _ => h s u

-- Standalone assembly contracts pinned outside the Rust witness inventories.
#check_spec_boundary rind.aarch64.aapcs64_call.chacha20poly1305
#check_spec_boundary rind.aarch64.aapcs64_call.compare using rind.aarch64.compare_possible
#check_spec_boundary rind.aarch64.aapcs64_call.mixadd using rind.aarch64.mixadd_possible
#check_spec_boundary rind.aarch64.aapcs64_call.mldsa using rind.aarch64.mldsa_possible
#check_spec_boundary rind.aarch64.aapcs64_call.vgchacha20 using rind.aarch64.VgChaCha20Linked.possible
#check_spec_boundary rind.aarch64.aapcs64_call.vgchacha20poly1305 using rind.aarch64.VgChaCha20Poly1305Linked.possible
#check_spec_boundary rind.aarch64.aapcs64_call.vgrsa using rind.aarch64.VgRsaLinked.possible
#check_spec_boundary rind.aarch64.aapcs64_call.vgsha512 using rind.aarch64.VgSha512Linked.possible
#check_spec_boundary rind.aarch64.aapcs64_call.vgpbkdf2 using rind.aarch64.VgPbkdf2Linked.possible
#check_spec_boundary rind.aarch64.aapcs64_call.vgp256 using rind.aarch64.VgP256Linked.possible
#check_spec_boundary rind.aarch64.aapcs64_call.vgp384 using rind.aarch64.VgP384Linked.possible
#check_spec_boundary rind.aarch64.aapcs64_call.aes using rind.aarch64.aes_possible
#check_spec_boundary rind.aarch64.aapcs64_call.aesgcm using rind.aarch64.gcm8x192.possible
#check_spec_boundary rind.aarch64.aapcs64_call.aesgcmshort
#check_spec_boundary rind.aarch64.aapcs64_call.argon2 using rind.aarch64.argon2_possible
#check_spec_boundary rind.aarch64.aapcs64_call.pointselect using rind.aarch64.pointSelect_possible
#check_spec_boundary rind.aarch64.aapcs64_call.ghashneon
#check_spec_boundary rind.aarch64.aapcs64_call.ghashpmull
#check_spec_boundary rind.aarch64.aapcs64_call.rsamont using rind.aarch64.rsamont_possible
#check_spec_boundary rind.aarch64.aapcs64_call.sha1 using rind.aarch64.sha1_possible
#check_spec_boundary rind.aarch64.aapcs64_call.sha256 using rind.aarch64.sha256_possible
#check_spec_boundary rind.aarch64.aapcs64_call.vpaes using rind.aarch64.vpaes.possible
#check_spec_boundary rind.aarch64.aesBlock.correct
#check_spec_boundary rind.aarch64.aesBlock.constant_time
#check_spec_boundary rind.aarch64.aesBlock.expand_correct
#check_spec_boundary rind.aarch64.aesBlock.expand_constant_time
#check_spec_boundary rind.aarch64.aesBlock.expand192_correct
#check_spec_boundary rind.aarch64.aesBlock.expand192_constant_time
#check_spec_boundary rind.aarch64.aesBlock.expand256_correct
#check_spec_boundary rind.aarch64.aesBlock.expand256_constant_time
#check_spec_boundary rind.aarch64.aesBlock.ctr8_correct
#check_spec_boundary rind.aarch64.aesBlock.ctr8_constant_time
#check_spec_boundary rind.aarch64.aesBlock.cbcEnc_correct
#check_spec_boundary rind.aarch64.aesBlock.cbcEnc_constant_time
#check_spec_boundary rind.aarch64.aesBlock.cbcDec_correct
#check_spec_boundary rind.aarch64.aesBlock.cbcDec_constant_time
#check_spec_boundary rind.aarch64.aesBlock.block_sail
#check_spec_boundary rind.aarch64.aesBlock.expand_sail
#check_spec_boundary rind.aarch64.aesBlock.ctr8_sail
#check_spec_boundary rind.aarch64.aesBlock.cbc_sail
#check_spec_boundary rind.aarch64.gcm8x192.enc_constant_time
#check_spec_boundary rind.aarch64.gcm8x192.dec_constant_time
#check_spec_boundary rind.aarch64.gcm8x192.enc_correct
#check_spec_boundary rind.aarch64.gcm8x192.dec_correct
#check_spec_boundary rind.aarch64.gcm8x192.sail
#check_spec_boundary rind.aarch64.gcm8x192.linked_entry
#check_spec_boundary rind.aarch64.gcm8x192.linked_output
#check_spec_boundary rind.aarch64.gcmShort.correct
#check_spec_boundary rind.aarch64.gcmShort.constant_time
#check_spec_boundary rind.aarch64.gcmShort.sail
#check_spec_boundary rind.aarch64.bignumCmpLt.constant_time
#check_spec_boundary rind.aarch64.bignumEq.constant_time
#check_spec_boundary rind.aarch64.bignumModAdd.constant_time
#check_spec_boundary rind.aarch64.bignumModSub.constant_time
#check_spec_boundary rind.aarch64.bignumMux.constant_time
#check_spec_boundary rind.aarch64.bn.bn_mul4x_mont_correct
#check_spec_boundary rind.aarch64.bn.bn_mul_mont_correct
#check_spec_boundary rind.aarch64.bn.bn_mul_mont_sail
#check_spec_boundary rind.aarch64.bn.bn_mul_mont_generic_correct
#check_spec_boundary rind.aarch64.chacha20poly1305asm.seal_constant_time
#check_spec_boundary rind.aarch64.chacha20poly1305asm.open_constant_time
#check_spec_boundary rind.aarch64.chacha20poly1305asm.open_correct
#check_spec_boundary rind.aarch64.chacha20poly1305asm.seal_correct
#check_spec_boundary rind.aarch64.chacha20poly1305asm.open_sail
#check_spec_boundary rind.aarch64.chacha20poly1305asm.seal_sail
#check_spec_boundary rind.aarch64.compare.ct_compare_16_sail
#check_spec_boundary rind.aarch64.compare.ct_compare_bytes_sail
#check_spec_boundary rind.aarch64.ghashNeon.gcm_ghash_neon_correct
#check_spec_boundary rind.aarch64.ghashNeon.init_constant_time
#check_spec_boundary rind.aarch64.ghashNeon.constant_time
#check_spec_boundary rind.aarch64.ghashNeon.init_correct
#check_spec_boundary rind.aarch64.ghashNeon.init_sail
#check_spec_boundary rind.aarch64.ghashNeon.ghash_sail
#check_spec_boundary rind.aarch64.ghashPmull.init_correct
#check_spec_boundary rind.aarch64.ghashPmull.init_constant_time
#check_spec_boundary rind.aarch64.ghashPmull.gcm_ghash_pmull_correct
#check_spec_boundary rind.aarch64.ghashPmull.constant_time
#check_spec_boundary rind.aarch64.ghashPmull.init_sail
#check_spec_boundary rind.aarch64.ghashPmull.ghash_sail
#check_spec_boundary rind.aarch64.pointSelect.sail
#check_spec_boundary rind.aarch64.mix.p256_sail
#check_spec_boundary rind.aarch64.mix.p384_sail
#check_spec_boundary rind.aarch64.argon2.sail
#check_spec_boundary rind.aarch64.sha256hw.sha256_block_data_order_hw_correct
#check_spec_boundary rind.aarch64.sha256Scalar.sha256_block_data_order_nohw_correct
#check_spec_boundary rind.aarch64.sha256hw.sha256_block_data_order_hw_sail
#check_spec_boundary rind.aarch64.sha256Scalar.sha256_block_data_order_nohw_sail
#check_spec_boundary rind.aarch64.sha256x4.sha256_compress_x4_sail
#check_spec_boundary rind.aarch64.sha1Nohw.contract
#check_spec_boundary rind.aarch64.sha1Hw.contract
#check_spec_boundary rind.aarch64.sha1.nohw_constant_time
#check_spec_boundary rind.aarch64.sha1.hw_constant_time
#check_spec_boundary rind.aarch64.vpaes.block_correct
#check_spec_boundary rind.aarch64.vpaes.setKey_constant_time
#check_spec_boundary rind.aarch64.vpaes.core_constant_time
#check_spec_boundary rind.aarch64.vpaes.encrypt_constant_time
#check_spec_boundary rind.aarch64.vpaes.decrypt_constant_time
#check_spec_boundary rind.aarch64.vpaes.mode_constant_time
#check_spec_boundary rind.aarch64.vpaes.empty_constant_time
#check_spec_boundary rind.aarch64.vpaes.setKey_correct
#check_spec_boundary rind.aarch64.vpaes.ModePre.run
#check_spec_boundary rind.aarch64.vpaes.empty_run
#check_spec_boundary rind.aarch64.vpaes.block_direct
#check_spec_boundary rind.aarch64.vpaes.linked_entry
#check_spec_boundary rind.aarch64.vpaes.linked_output
#check_spec_boundary ArmPilot.Routine.vpaesSetKeyDirect
#check_spec_boundary ArmPilot.Routine.vpaesModeDirect
#check_spec_boundary ArmPilot.Routine.vpaesEmptyDirect

-- The calls' timing depends on the stack pointer, their pointers and any length alone.
namespace rind.aarch64
open VG
def pointers (rs : List AArch64.Reg) (s t : asm.S) : Prop :=
  (∀ r ∈ rs, s.vg.gpr r = t.vg.gpr r) ∧ s.vg.sp = t.vg.sp
theorem acc.pointers {n p} (h : ArmPilot.Routine.SailBlockCT p (Pre n) Pub) :
    ArmPilot.Routine.SailBlockCT p (Pre n) (pointers [.x0, .x1, .x2]) :=
  fun loaded pc hs ht ⟨regs, sp⟩ => h loaded pc hs ht
    ⟨regs _ (by simp), regs _ (by simp), regs _ (by simp), sp⟩
theorem acc.l4_constant_time : ArmPilot.Routine.SailBlockCT (registered_sail_block%
    "rind::low::aarch64::mldsa_pointwise_acc_l4::mldsa_pointwise_acc_l4") (Pre 4) (rind.aarch64.pointers [.x0, .x1, .x2]) :=
  acc.pointers l4_sail.2.1
theorem acc.l5_constant_time : ArmPilot.Routine.SailBlockCT (registered_sail_block%
    "rind::low::aarch64::mldsa_pointwise_acc_l5::mldsa_pointwise_acc_l5") (Pre 5) (rind.aarch64.pointers [.x0, .x1, .x2]) :=
  acc.pointers l5_sail.2.1
theorem acc.l7_constant_time : ArmPilot.Routine.SailBlockCT (registered_sail_block%
    "rind::low::aarch64::mldsa_pointwise_acc_l7::mldsa_pointwise_acc_l7") (Pre 7) (rind.aarch64.pointers [.x0, .x1, .x2]) :=
  acc.pointers l7_sail.2.1
theorem pointSelect.sail_constant_time : ArmPilot.Routine.SailCT (registered_sail_program%
    "rind::low::aarch64::bignum_point_select::bignum_aff_point_select_p521_neon") Pre (pointers [.x0, .x1]) :=
  fun loaded pc hs ht ⟨regs, sp⟩ => sail.constant_time loaded pc ⟨(), hs⟩ ⟨(), ht⟩
    ⟨fun r hr => regs r (by revert hr; cases r <;> decide), nofun, sp, by simp⟩

-- SHA-256's proofs name K256's address public too, which the loaded image fixes.
theorem sha256.pointers {p Pre} (h : ArmPilot.Routine.SailCT p Pre sha256hw.Pub) :
    ArmPilot.Routine.SailCT p Pre (rind.aarch64.pointers [.x0, .x1, .x2]) :=
  fun loaded pc hs ht ⟨regs, sp⟩ rel rel' syms syms' => h loaded pc hs ht
    ⟨regs _ (by simp), regs _ (by simp), regs _ (by simp), sp, by rw [syms, syms']⟩ rel rel' syms syms'
theorem sha256hw.sail_constant_time : ArmPilot.Routine.SailCT
    (registered_sail_program% "rind::low::aarch64::sha256::sha256_block_data_order_hw") Pre
    (pointers [.x0, .x1, .x2]) := sha256.pointers sha256_block_data_order_hw_sail.2.1
theorem sha256Scalar.sail_constant_time : ArmPilot.Routine.SailCT
    (registered_sail_program% "rind::low::aarch64::sha256::sha256_block_data_order_nohw") Pre
    (pointers [.x0, .x1, .x2]) := sha256.pointers sha256_block_data_order_nohw_sail.2.1
theorem sha256x4.sail_constant_time : ArmPilot.Routine.SailCT
    (registered_sail_program% "rind::low::aarch64::sha256x8::sha256_compress_x4") Pre
    (pointers [.x0, .x1, .x2, .x3, .x4, .x5]) :=
  fun loaded pc hs ht ⟨regs, sp⟩ rel rel' syms syms' => sha256_compress_x4_sail.2.1 loaded pc hs ht
    ⟨regs _ (by simp), regs _ (by simp), regs _ (by simp), regs _ (by simp), regs _ (by simp), regs _ (by simp), sp,
      by rw [syms, syms']⟩ rel rel' syms syms'

-- The AES calls' entries leave the keys, blocks and CTR's counter to differ.
namespace aesBlock
open ArmPilot.Routine Rind.AArch64.AesBlock
theorem timing (c : Prog asm.I) {β : Type} {m} {Pre : β → asm.S → Prop} {Post} (rs : List AArch64.Reg)
    (h : SailContract c (taint.Agree [] ⟨m, false⟩) Pre Post)
    (pub : ((List.range 31).map taint.regOf).all (fun r => (⟨m, false⟩ : taint.Taint).pub r → r ∈ rs) = true := by
      decide) :
    SailCT c (fun s => ∃ x, Pre x s) (pointers rs) := fun loaded pc hs ht ⟨regs, sp⟩ =>
  h.constant_time loaded pc hs ht ⟨fun r hr => regs r (of_decide_eq_true (List.all_eq_true.mp pub r
    (by cases r <;> decide)) hr), nofun, sp, by simp⟩
local macro "timed " thm:ident code:term:max pre:term:max rs:term:max sail:term:max : command =>
  `(theorem $thm : SailCT $code (fun s => ∃ x, $pre x s) (pointers $rs) := timing $code $rs $sail)
timed encrypt128 (prog false 10) (BlockPre false 10) [.x0, .x1, .x2] (block_sail false (by simp))
timed encrypt192 (prog false 12) (BlockPre false 12) [.x0, .x1, .x2] (block_sail false (by simp))
timed encrypt256 (prog false 14) (BlockPre false 14) [.x0, .x1, .x2] (block_sail false (by simp))
timed decrypt128 (prog true 10) (BlockPre true 10) [.x0, .x1] (block_sail true (by simp))
timed decrypt192 (prog true 12) (BlockPre true 12) [.x0, .x1] (block_sail true (by simp))
timed decrypt256 (prog true 14) (BlockPre true 14) [.x0, .x1] (block_sail true (by simp))
timed expand128 (schedule128 false) (ExpandPre .AES_128) [.x0, .x1] (expand_sail false .AES_128)
timed expandInverse128 (schedule128 true) (ExpandPre .AES_128) [.x0, .x1] (expand_sail true .AES_128)
timed expand192 (schedule192 false) (ExpandPre .AES_192) [.x0, .x1] (expand_sail false .AES_192)
timed expandInverse192 (schedule192 true) (ExpandPre .AES_192) [.x0, .x1] (expand_sail true .AES_192)
timed expand256 (schedule256 false) (ExpandPre .AES_256) [.x0, .x1] (expand_sail false .AES_256)
timed expandInverse256 (schedule256 true) (ExpandPre .AES_256) [.x0, .x1] (expand_sail true .AES_256)
timed ctr128 (ctr8 10) (Ctr8Entry 10) [.x0, .x1, .x2, .x3] (ctr8_sail (by simp))
timed ctr192 (ctr8 12) (Ctr8Entry 12) [.x0, .x1, .x2, .x3] (ctr8_sail (by simp))
timed ctr256 (ctr8 14) (Ctr8Entry 14) [.x0, .x1, .x2, .x3] (ctr8_sail (by simp))
timed cbcEnc128 (cbcEnc 10) (CbcEntry 10) [.x0, .x1, .x2, .x3] (cbc_sail false (by simp))
timed cbcEnc192 (cbcEnc 12) (CbcEntry 12) [.x0, .x1, .x2, .x3] (cbc_sail false (by simp))
timed cbcEnc256 (cbcEnc 14) (CbcEntry 14) [.x0, .x1, .x2, .x3] (cbc_sail false (by simp))
timed cbcDec128 (cbcDec 10) (CbcEntry 10) [.x0, .x1, .x2, .x3] (cbc_sail true (by simp))
timed cbcDec192 (cbcDec 12) (CbcEntry 12) [.x0, .x1, .x2, .x3] (cbc_sail true (by simp))
timed cbcDec256 (cbcDec 14) (CbcEntry 14) [.x0, .x1, .x2, .x3] (cbc_sail true (by simp))
end aesBlock
open rind.argon2.low.generic.argon2 in
abbrev argon2.Blocks := Argon2Block × Argon2Block × Option Argon2Block
theorem argon2.sha3_constant_time : ArmPilot.Routine.SailCT
    (registered_sail_program% "rind::low::aarch64::argon2::sha3") (fun s => ∃ b : Blocks, Layout true b.1 b.2.1 b.2.2 s)
    (pointers [.x0, .x1, .x2, .x3]) := aesBlock.timing _ [.x0, .x1, .x2, .x3] (argon2.sail true)
theorem argon2.neon_constant_time : ArmPilot.Routine.SailCT
    (registered_sail_program% "rind::low::aarch64::argon2::neon") (fun s => ∃ b : Blocks, Layout false b.1 b.2.1 b.2.2 s)
    (pointers [.x0, .x1, .x2, .x3]) := aesBlock.timing _ [.x0, .x1, .x2, .x3] (argon2.sail false)

-- The limbs, the compared bytes and the product's words may differ.
theorem mix.pointers {p Pre} (h : ArmPilot.Routine.SailBlockCT p Pre Pub) :
    ArmPilot.Routine.SailBlockCT p Pre (rind.aarch64.pointers [.x0, .x1, .x2]) :=
  fun loaded pc hs ht ⟨regs, sp⟩ => h loaded pc hs ht
    ⟨regs _ (by simp), regs _ (by simp), regs _ (by simp), sp⟩
theorem mix.p256_constant_time : ArmPilot.Routine.SailBlockCT (registered_sail_block%
    "rind::low::aarch64::p256_montjmixadd::p256_montjmixadd") (Pre .p256) (rind.aarch64.pointers [.x0, .x1, .x2]) :=
  mix.pointers p256_sail.2.1
theorem mix.p384_constant_time : ArmPilot.Routine.SailBlockCT (registered_sail_block%
    "rind::low::aarch64::p384_montjmixadd::p384_montjmixadd") (Pre .p384) (rind.aarch64.pointers [.x0, .x1, .x2]) :=
  mix.pointers p384_sail.2.1
theorem compare.ct_compare_16_constant_time : ArmPilot.Routine.SailBlockCT (registered_sail_block%
    "rind::low::aarch64::cpu::ct_compare_16") FixedPre (rind.aarch64.pointers []) :=
  fun loaded pc hs ht _ => ct_compare_16_sail.2.1 loaded pc hs ht trivial
theorem bn.bn_mul_mont_constant_time : ArmPilot.Routine.MachineCT ArmPilot.Routine.Mont.object
    (fun s => ∃ rd wr, DispatchPre (seen s rd wr)) Public := bn_mul_mont_sail.2
end rind.aarch64

namespace rind.aarch64
meta def timings : List Lean.Name :=
  [``acc.l4_constant_time, ``acc.l5_constant_time, ``acc.l7_constant_time, ``pointSelect.sail_constant_time,
   ``aesBlock.encrypt128, ``aesBlock.encrypt192, ``aesBlock.encrypt256, ``aesBlock.decrypt128,
   ``aesBlock.decrypt192, ``aesBlock.decrypt256, ``aesBlock.expandInverse128, ``aesBlock.expandInverse192,
   ``aesBlock.expandInverse256, ``aesBlock.expand128, ``aesBlock.expand192, ``aesBlock.expand256, ``aesBlock.ctr128,
   ``aesBlock.ctr192, ``aesBlock.ctr256, ``aesBlock.cbcEnc128, ``aesBlock.cbcEnc192, ``aesBlock.cbcEnc256,
   ``aesBlock.cbcDec128, ``aesBlock.cbcDec192, ``aesBlock.cbcDec256, ``sha256hw.sail_constant_time,
   ``sha256Scalar.sail_constant_time, ``sha256x4.sail_constant_time, ``sha1.nohw_constant_time,
   ``sha1.hw_constant_time, ``argon2.sha3_constant_time, ``argon2.neon_constant_time, ``mix.p256_constant_time,
   ``mix.p384_constant_time, ``compare.ct_compare_16_constant_time, ``bn.bn_mul_mont_constant_time]

meta def checkCalls (claims : List Lean.Name) : Lean.Elab.Command.CommandElabM Unit :=
  Lean.Elab.Command.liftTermElabM <| rind.checkTimed `Rind.Aarch64.Generated.AssemblyLinked
    [(``aapcs64.CallDesc.sail, ``ArmPilot.Routine.SailCT, 0),
      (``aapcs64.CallDesc.sailBlock, ``ArmPilot.Routine.SailBlockCT, 0),
      (``aapcs64.CallDesc.sailBlockUsize, ``ArmPilot.Routine.SailBlockCT, 0),
      (``aapcs64.CallDesc.words, ``ArmPilot.Routine.MachineCT, 0)] claims

run_cmd checkCalls timings

-- A constant-time proof over RindIsa's `Exec` does not time a call on Arm's Sail model.
/-- error: rind.aarch64.pointSelectCall has no constant-time theorem -/
#guard_msgs in
run_cmd checkCalls (``pointSelect.constant_time :: timings.erase ``pointSelect.sail_constant_time)
/-- error: rind.aarch64.l7Call has no constant-time theorem -/
#guard_msgs in
run_cmd checkCalls (``MlDsaCt.pointwise_acc_l7_ct :: timings.erase ``acc.l7_constant_time)

-- Neither does a claim about other words time a call on the words it names.
/-- error: rind.aarch64.sha1HwCall has no constant-time theorem -/
#guard_msgs in
run_cmd checkCalls (timings.erase ``sha1.hw_constant_time)
end rind.aarch64

-- An axiom pin alone cannot detect extra constructors hidden in its type.
-- Check a binding from each of the three former tables.
open rind.aarch64 in
run_cmd do
  let deps ← Lean.Elab.Command.liftCoreM <| rind.checkSpecBoundary ``aapcs64_call.mldsa {}
  for other in [``compare16Call, ``chacha20_init_call, ``gcm8x192.invocation] do
    if deps.contains other then throwError "ML-DSA depends on unrelated binding {other}"
