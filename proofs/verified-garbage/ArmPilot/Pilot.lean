module
public import ArmPilot.Rust
public import ArmPilot.Data
public import ArmPilot.Pair
public import ArmPilot.Group
public import ArmPilot.Sha
public import ArmPilot.Compare
public import ArmPilot.Copy
public import ArmPilot.Masks
public import ArmPilot.Mix
public import ArmPilot.Mixed
public import ArmPilot.Mont
public import ArmPilot.Bignum
public import ArmPilot.Products
public import ArmPilot.Shift
public import ArmPilot.Symbol
public import ArmPilot.Tables

public section
namespace ArmPilot
open VG.AArch64

/-- For each marked form and every legal operand, the emitted word refines
one successful step of either model in the EL0 projection. -/
theorem pilot (i : Instr) (hc : covered i) (hl : Legal i) :
    Refines execute i ∧ RindRefines execute (.vg i) := by
  suffices Refines execute i from ⟨this, this.rind⟩
  unfold covered at hc
  split at hc
  · exact add_refines _ _ _ _ hl
  · exact subImm_refines _ _ _ _ hl
  · exact addSp_refines _ _ hl
  · exact (reg_refines _ _ _ _).1
  · exact (reg_refines _ _ _ _).2
  · exact adds_refines _ _ _ _
  · exact subs_refines _ _ _ _
  · exact (carry_refines _ _ _ _).1
  · exact (carry_refines _ _ _ _).2.1
  · exact (carry_refines _ _ _ _).2.2.1
  · exact (carry_refines _ _ _ _).2.2.2
  · exact ldr_refines _ _ _ _ hl
  · exact str_refines _ _ _ _ hl
  · exact ldrSp_refines _ _ hl
  · exact strSp_refines _ _ hl
  · exact csel_refines _ _ _ _
  · exact cselc_refines _ _ _ _ _
  · exact csneg_refines _ _ _ _ _
  · exact ccmp_refines _ _ _ _ _ hl
  · exact tst_refines _ _ _
  · exact (multiply _ _ _ _ .x0).1
  · exact (multiply _ _ _ _ _).2
  · exact high_refines _ _ _
  · exact umull_refines _ _ _
  · exact clz_refines _ _ _
  · exact (wide_refines _ _ _ _ hl).1
  · exact (wide_refines _ _ _ _ hl).2.1
  · exact (wide_refines _ _ _ _ hl).2.2
  · exact (reverse_refines _ _).2
  · exact (reverse_refines _ _).1
  · exact reg_logic _ _ _ _ _
  · exact (shifts _ _ _ _ _ hl).2.2.2 _
  · exact (shifts _ _ _ _ _ hl).2.2.1
  · exact (shifts _ _ _ .x0 _ hl).2.1
  · exact (shifts _ _ _ _ _ hl).1
  · exact (bytes_refine _ _ _ hl).1
  · exact (bytes_refine _ _ _ hl).2
  · exact (quad_refines _ _ _ hl).1
  · exact (quad_refines _ _ _ hl).2
  · exact umov_refines _ _ _ _ hl
  · exact (vector_sum _ _ _ _).1
  · exact (vector_sum _ _ _ _).2
  · exact (vector_product _ _ _).1
  · exact (vector_product _ _ _).2.1
  · exact (vector_product _ _ _).2.2
  · exact not_refines _ _
  · exact ext_refines _ _ _ _ hl
  · exact mov_refines _ _
  · exact logic_refines _ _ _ _
  · exact bsel_refines _ _ _ _
  · exact eor3_refines _ _ _ _
  · exact bcax_refines _ _ _ _
  · exact rax1_refines _ _ _
  · exact xarD_refines _ _ _ _ hl
  · exact aese_refines _ _
  · exact aesd_refines _ _
  · exact xar_refines _ _ _ hl
  · exact pair_load _ _ _ _ hl
  · exact pair_store _ _ _ _ hl
  · exact quad_store _ _ _ _ hl
  · exact (sha1_ops _ _ _).1 _
  · exact (sha1_ops _ _ .v0).2.1
  · exact (sha1_ops _ _ _).2.2.1
  · exact (sha1_ops _ _ .v0).2.2.2
  · exact (sha256_ops _ _ _).1
  · exact (sha256_ops _ _ _).2.1
  · exact (sha256_ops _ _ .v0).2.2.1
  · exact (sha256_ops _ _ _).2.2.2
  · exact (sha512_ops _ _ _).1
  · exact (sha512_ops _ _ _).2.1
  · exact (sha512_ops _ _ .v0).2.2.1
  · exact (sha512_ops _ _ _).2.2.2
  · exact (scalar_shifts _ _ _ _ hl).2
  · exact (scalar_shifts _ _ _ _ hl).1
  · exact (movi_refines _).1
  · exact dup_refines _ _ _
  · exact ins_refines _ _ _ _ hl
  · exact dupS_refines _ _ _ hl
  · exact dupE_refines _ _ _ _ hl
  · exact insE_refines _ _ _ _ _ hl
  · exact (compare_refines _ _ _ _).1
  · exact (compare_refines _ _ _ _).2 _
  · exact umin_refines _ _ _
  · exact (reduce_refines _ _ _ hl).1
  · exact (reduce_refines _ _ _ hl).2
  · exact shift_refines _ _ _ _ _ hl
  · exact rev_refines _ _ _
  · exact perm_refines _ _ _ _ _
  · exact (tables_refine _ _ _).1
  · exact (tables_refine _ _ _).2 _ _ hl
  · exact (unsigned_long_refines _ _ _ _).1
  · exact (unsigned_long_refines _ _ _ _).2
  · exact umlalH_refines _ _ _ _
  · exact sqdmulh_refines _ _ _
  · exact (mulH_refines _ _ _ _).1
  · exact (mulH_refines _ _ _ _).2 _ hl
  · exact (poly_refines _ _ _ _).1
  · exact (poly_refines _ _ _ _).2
  · exact aesmc_refines _ _
  · exact aesimc_refines _ _
  · contradiction

theorem framePilot (i : Instr) (hc : frame i) (hl : Legal i) :
    match i with
    | .push _ => Enters i 16
    | .pop _ => Leaves i 16
    | .alloc n => Enters i n
    | .free n => Leaves i n
    | _ => False := by
  unfold frame at hc
  split at hc
  · exact push_refines _
  · exact pop_refines _
  · exact alloc_refines _ hl.2.1
  · exact free_refines _ hl.2.1
  · contradiction

theorem rindPilot (i : Rind.AArch64.Instr) (hc : rindCovered i) (hl : RindLegal i) :
    RindRefines execute i := by
  -- Case on the constructor instead of splitting the long `rindCovered` match, which
  -- exceeds the recursion depth. Uncovered forms reduce `hc` to `false = true`.
  cases i
  case movFp => exact movFp_refines
  case ldrFp => exact ldrFp_refines
  case cmpImm => exact cmpImm_refines _ _ hl
  case cmpReg => exact cmpReg_refines _ _
  case addsImm => exact (flags_refine _ _ _ hl).1
  case subsImm => exact (flags_refine _ _ _ hl).2
  case neg => exact neg_refines _ _
  case addLsr => exact (shifted_add _ _ _ _).1
  case adcZr => exact adcZr_refines _ _
  case eor8 => exact eor8_refines _ _ _
  case cselZr => exact cselZr_refines _ _ _
  case movReg => exact (rind_logic _ .x0 _).2.1
  case mvnZr => exact (rind_logic _ .x0 .x0).2.2
  case lsrv => exact (rind_logic _ _ _).1
  case lslv => exact lslv_refines _ _ _
  case ldrbReg => exact byte_register _ _ _
  case ldrbPreDec => exact (byte_update _ _ hl).1
  case strbPostInc => exact (byte_update _ _ hl).2
  case ldrD => exact ldrD_refines _ _
  case ldrQPost => exact (quad_post _ _ _).1
  case strQPost => exact (quad_post _ _ _).2
  case umovB => exact umovB_refines _ _ _ hl
  case ext8 => exact ext8_refines _ _ _ _
  case ldpPost => exact pair_post _ _ _ _ hl
  case stpZr => exact pair_zero _ _ hl
  case stpFrame => exact pair_frame
  case ldpD => exact double_load _ _ _ hl
  case ldpDPost => exact double_post _ _ _ hl
  case stpD => exact double_store _ _ _ hl
  case stpDPre => exact double_pre _ _ _ hl
  case ldpQ => exact signed_quad _ _ _ _ hl
  case ldpQPost => exact (quad_pair_post _ _ _ _ hl.2).1 hl.1
  case stpQPost => exact (quad_pair_post _ _ _ _ hl).2
  case ld1 => exact (blocks_refine _ _ _ _ _ hl).1
  case st1 => exact (blocks_refine _ _ _ _ _ hl).2
  case ld1D => exact load_d _ _ _
  case st1B8Post => exact store_bytes _ _
  case ld2Post => exact interleaved _ _ _
  case ld4r => exact replicated _ _ _
  case andImm => exact (mask_refines _ _ _ _ hl).1
  case moviB => exact (movi_refines _).2.2 _
  case moviZero8 => exact (movi_refines _).2.1
  case smulLong => exact smulLong_refines _ _ _ _ _
  case sqrdmulhS => exact sqrdmulhS_refines _ _ _
  case bicW => exact (word_logic _ _ _ 0).1
  case eorLsrW => exact (word_logic _ _ _ _).2
  case addLsl => exact (shifted_add _ _ _ _).2
  case cmpImmW => exact cmpImmW_refines _ _
  case eorImm => exact (mask_refines _ _ _ _ hl).2
  case tstBit => exact tstBit_refines _ _
  case ldrWPost => exact load_word_post _ _ hl
  case ldpW => exact word_load _ _ _ _ hl
  case ldpWPost => exact word_post _ _ _ hl
  case stpW => exact word_store _ _ _ _
  case ldrFrame => exact (frame_single _ _ _ _).1
  case strFrame => exact (frame_single _ _ _ _).2
  case ldpFrame => exact frame_load _ _ _ _ hl
  case stpFrameAt => exact frame_store _ _ _ _
  case saveFrame128 => exact save_frame
  case restoreFrame128 => exact restore_frame.1
  case restoreFrame16 => exact restore_frame.2
  case subSp16 => exact (adjust_sp 16).1
  case addSp16 => exact (adjust_sp 16).2
  case subSp => exact (adjust_sp _).1
  case addSp => exact (adjust_sp _).2
  case ldpSp => exact stack_load _ _ _ hl
  case stpSp => exact stack_store _ _ _
  case savePair => exact save_pair _ _
  case restorePair => exact restore_pair _ _ hl
  case addsLsl => exact adds_lsl _ _ _ _
  case movMask => exact (constants _ 0 _ _).2
  case movn => exact (constants _ _ 0 0).1
  case csetCs => exact (zero_select _ .x0 .eq).2.1
  case adcZero => exact (zero_carry _ .x0).1
  case csetmCc => exact (zero_select _ .x0 .eq).2.2
  case cselZeroLeft => exact (zero_select _ _ _).1
  case adcsZr => exact (zero_carry _ _).2.1
  case sbcsZr => exact (zero_carry _ _).2.2.1
  case sbcZr => exact (zero_carry _ _).2.2.2.1
  case sbcsFlags => exact (zero_carry .x0 _).2.2.2.2.1
  case cmpZr => exact (zero_carry .x0 _).2.2.2.2.2
  case tstLow => exact tstLow_refines _ _
  case nop => exact nop_refines
  case saveFp => exact saveFp_refines _
  case loadFp => exact loadFp_refines _
  case movSp => exact movSp_refines _
  case subToSp => exact subToSp_refines _ _
  case addFromSp => exact addFromSp_refines _ _
  case subFromSp => exact subFromSp_refines _ _ _
  case cmpFp => exact cmpFp_refines _
  case adcsZeroLeft => exact adcsZeroLeft_refines _ _
  case extrZeroLeft => exact extrZeroLeft_refines _ _ _
  case movZero => exact movZero_refines _
  case ldrPost => exact load_post_x _ _ _ hl
  case ldrPre => exact load_pre_x _ _ _ hl
  case strPost => exact store_post_x _ _ _ hl
  case ldur => exact load_unscaled _ _ _
  case stur t n back => cases t with
    | none => exact store_unscaled_zero _ _
    | some t => exact store_unscaled _ _ _
  case stpPost => exact pair_post_store _ _ _ _ hl
  case stpBack => exact stpBack_refines _ _ _ _
  case stpZeros => exact stpZeros_refines _ _
  case stpQ => exact stpQ_refines _ _ _ _
  case negW => exact negW_refines _ _
  case ldrbSp => exact ldrbSp_refines _ _
  case ldrSSp => exact ldrSSp_refines _ _
  case ubfxW => exact ubfxW_refines _ _ _
  case andImmW => exact andImmW_refines _ _ _
  case strQRegShl => exact strQReg_refines _ _ _
  case ld1S => exact ld1S_refines _ _ _
  case subhnS => exact subhn_refines _ _ _ _
  case csetEq => exact (bignum_refines _ .x0 .x0).1
  case csetCc => exact (bignum_refines _ .x0 .x0).2.1
  case sbcsCmp => exact (bignum_refines .x0 _ _).2.2.1
  case sbcsCmpZeroLeft => exact (bignum_refines .x0 .x0 _).2.2.2.1
  case addsZr => exact (bignum_refines _ _ .x0).2.2.2.2.1
  case addsZeros => exact (bignum_refines _ .x0 .x0).2.2.2.2.2.1
  case subsZeros => exact (bignum_refines _ .x0 .x0).2.2.2.2.2.2.1
  case mvnReg => exact (bignum_refines _ .x0 _).2.2.2.2.2.2.2
  case ldrRegShl => exact (register_transfers _ _ _).1
  case strRegShl => exact (register_transfers _ _ _).2.1
  case strReg => exact (register_transfers _ _ _).2.2
  case ldrReg => exact direct_register_transfer _ _ _
  case adcZeroLeft => exact (montgomery_refines _ .x0 _).1
  case csetmCs => exact (montgomery_refines _ .x0 .x0).2.1
  case strZeroRegShl => exact (montgomery_refines .x0 _ _).2.2
  case ccmpReg => exact ccmpReg_refines _ _ _ _
  case csetmNe => exact csetmNe_refines _
  case addsFlags => exact addsFlags_refines _ _
  case negs => exact negs_refines _ _
  all_goals exact absurd (show false = true from hc) (by decide)

end ArmPilot
