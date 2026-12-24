module
public import Rind.Drop.Explore
public import Rind.Aarch64.SailCall
public import RindIsa.AArch64.Zero
import VerifiedGarbage.Proof.Framework.Inline
import VerifiedGarbage.Proof.Framework.Mem
import ArmPilot.Branch
import ArmPilot.Link
import ArmPilot.Frame
import all ArmPilot.Scope
@[expose] public section

/-!
# The instructions of release drop glue on Arm's Sail model

A `Fun` is a function as the release ELF holds it: its words, and the
relocations a linker resolves. Each `step_` theorem is what sail-arm's own
decoder and `execute` do on one form of word, and `zero_bytes` what they do on
the release wipe.
-/

namespace Rind.Drop.AArch64
open VG ArmPilot ArmPilot.Routine

/-- A function of the release build: its name, its words and its relocations. -/
structure Fun where
  name : String
  words : List Nat
  relocs : List Rind.AArch64.Reloc := []
  deriving DecidableEq

def Fun.object (f : Fun) : Object := ⟨some (f.words, f.relocs)⟩

/-- `f` is linked at its symbol: its plain words are as emitted, and each call
or tail branch encodes its callee's address, without a linker veneer. -/
structure Linked (im : Image) (f : Fun) : Prop where
  plain : ∀ i w, site f.object i = some (w, none) → im.fetch (wordPc (im.symbols f.name) i) = some (.ofNat 32 w)
  jump : ∀ i name, site f.object i = some (0x14000000, some ⟨4*i, "R_AARCH64_JUMP26", name, 0⟩) →
    ∃ off : BitVec 26, im.fetch (wordPc (im.symbols f.name) i) = some (0b000101#6 ++ off) ∧
      wordPc (im.symbols f.name) i + (off ++ 0#2).signExtend 64 = im.symbols name
  call : ∀ i name, site f.object i = some (0x94000000, some ⟨4*i, "R_AARCH64_CALL26", name, 0⟩) →
    ∃ off : BitVec 26, im.fetch (wordPc (im.symbols f.name) i) = some (0b100101#6 ++ off) ∧
      wordPc (im.symbols f.name) i + (off ++ 0#2).signExtend 64 = im.symbols name

/-- One step of sail-arm on the word the image holds at the PC. -/
def trans (im : Image) (a : Machine) (post : Machine → Prop) : Prop :=
  ∃ w b, im.fetch a.pc = some w ∧ ArmPilot.step execute w a = some b ∧ post b

theorem runs {im : Image} {a : Machine} {post : Machine → Prop} (h : Eventually (trans im) post a) :
    ∃ pcs z, im.Runs a pcs z ∧ post z := by
  induction h with
  | done a h => exact ⟨[], a, rfl, h⟩
  | step a _ go _ ih =>
    obtain ⟨w, b, fetch, ok, mid⟩ := go
    obtain ⟨pcs, z, run, h⟩ := ih b mid
    refine ⟨a.pc :: pcs, z, ?_, h⟩
    simp only [Image.Runs, List.length_cons, Image.run, fetch, ok, Option.bind_some]
    rw [show im.run pcs.length b = some (pcs, z) from run]
    rfl

theorem eventually {im : Image} {pcs : List Addr} : ∀ {a z : Machine} {post : Machine → Prop},
    im.Runs a pcs z → post z → Eventually (trans im) post a := by
  induction pcs with
  | nil =>
    intro a z post run h
    obtain rfl := (Prod.mk.inj (Option.some.inj run)).2
    exact .done _ h
  | cons p pcs ih =>
    intro a z post run h
    simp only [Image.Runs, List.length_cons, Image.run, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at run
    obtain ⟨w, fetch, b, ok, ⟨xs, y⟩, rest, eq⟩ := run
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj eq
    exact .step _ (· = b) ⟨w, b, fetch, ok, rfl⟩ fun _ e => e ▸ ih rest h

/-- A branch's field is a signed count of words. -/
private theorem words (off : BitVec 26) : (-2^25 ≤ off.toInt ∧ off.toInt < 2^25) ∧
    (off.toInt % 2^26).toNat = off.toNat ∧ BitVec.ofInt 64 (4 * off.toInt) = (off ++ 0#2).signExtend 64 := by
  have lo := off.le_toInt
  have hi := off.toInt_lt
  have eq := off.toInt_eq_toNat_cond
  have lt := off.isLt
  refine ⟨by omega, by split at eq <;> omega, congrArg (BitVec.ofInt 64) ?_⟩
  have nat : (off ++ 0#2).toNat = 4 * off.toNat := by
    simp [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm]
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, nat]
  split <;> split <;> omega

/-- `B` moves the PC by its field. -/
theorem step_b (off : BitVec 26) (a : Machine) :
    ArmPilot.step execute (0b000101#6 ++ off) a =
      some { a with pc := a.pc + (off ++ 0#2).signExtend 64 } := by
  obtain ⟨fits, nat, bytes⟩ := words off
  obtain ⟨w, enc, go⟩ := ArmPilot.jump off.toInt fits
  have word : w = 0b000101#6 ++ off := by
    rw [Rind.AArch64.jumpWord, ite_eq_left fits, nat] at enc
    refine BitVec.eq_of_toNat_eq ?_
    rw [← Option.some.inj enc, BitVec.toNat_append]
    rfl
  rw [← word, go, ArmPilot.target, ite_eq_left rfl, bytes]

/-- `BL` does too, and links. -/
theorem step_bl (off : BitVec 26) (a : Machine) :
    ArmPilot.step execute (0b100101#6 ++ off) a =
      some { a.writeX 30 (a.pc + 4) with pc := a.pc + (off ++ 0#2).signExtend 64 } := by
  obtain ⟨fits, nat, bytes⟩ := words off
  obtain ⟨w, enc, go⟩ := (ArmPilot.direct off.toInt fits).2
  have word : w = 0b100101#6 ++ off := by
    rw [ArmPilot.callWord, ite_eq_left fits, nat] at enc
    refine BitVec.eq_of_toNat_eq ?_
    rw [← Option.some.inj enc, BitVec.toNat_append]
    rfl
  rw [← word, go, ArmPilot.linked, bytes]

/-- `MOVZ Wd, #imm`. -/
theorem step_movz {w : BitVec 32} {d : BitVec 5} {imm : BitVec 16} (dec : dispatch w = some (.movz d imm 0 2 0))
    (nz : d ≠ 31) (a : Machine) : ArmPilot.step execute w a =
      some { a.writeX d.toNat (imm.setWidth 64) with pc := a.pc + 4 } := by
  have h : (d.toNat == 31) = false := beq_eq_false_iff_ne.mpr fun h => nz (BitVec.eq_of_toNat_eq h)
  have run : execute (.movz d imm 0 2 0) a = some (a.writeX d.toNat (imm.setWidth 64)) := by
    simp only [execute, ArmPilot.run, decode_movk_aarch64_instrs_integer_ins_ext_insert_movewide,
      execute_aarch64_instrs_integer_ins_ext_insert_movewide, X_set, h]
    refine Eq.trans (b := some (a.writeX d.toNat
      ((0#32 &&& ~~~(0xffff#32 <<< 0) ||| imm.setWidth 32 <<< 0).setWidth 64))) rfl ?_
    simp
  exact stepped dec rfl run

private theorem reg31 {d : BitVec 5} (nz : d ≠ 31) : (d.toNat == 31) = false :=
  beq_eq_false_iff_ne.mpr fun h => nz (BitVec.eq_of_toNat_eq h)

/-- `LDRB Wt, [Xn], #imm`. -/
theorem step_ldrb {w : BitVec 32} {t n : BitVec 5} {imm : BitVec 9} (dec : dispatch w = some (.ldrbPost t n imm 1 0))
    (nt : t ≠ 31) (nn : n ≠ 31) (ne : n ≠ t) (a : Machine) : ArmPilot.step execute w a =
      some { ({ a with trace := a.trace ++ [a.x n.toNat] }.writeX t.toNat ((a.mem (a.x n.toNat)).setWidth 64)).writeX
        n.toNat (a.x n.toNat + imm.signExtend 64) with pc := a.pc + 4 } := by
  have ne : (n.toNat == t.toNat) = false := beq_eq_false_iff_ne.mpr fun h => ne (BitVec.eq_of_toNat_eq h)
  have byte : ((readLE a.mem (a.x n.toNat) 1).setWidth 32).setWidth 64 = (a.mem (a.x n.toNat)).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    have := (a.mem (a.x n.toNat)).isLt
    simp [readLE]
  refine stepped dec rfl ?_
  rw [← byte]
  simp only [execute, ArmPilot.run, decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx,
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, X_read, X_set, reg31 nt, reg31 nn, ne]
  rfl

/-- Subtracting as Arm does sets Z where the operands are equal. -/
private theorem zero_flag (x y : BitVec 32) :
    (AddWithCarry x (~~~y) 1).2.extractLsb' 2 1 = BitVec.ofBool (x == y) := by
  have sum : BitVec.ofNat 32 (x.toNat + (~~~y).toNat + (1 : BitVec 1).toNat) = x - y := by
    apply BitVec.eq_of_toNat_eq
    have := y.isLt
    simp only [BitVec.toNat_ofNat, BitVec.toNat_not, BitVec.toNat_sub, show (1 : BitVec 1).toNat = 1 from rfl]
    omega
  have bit (n z c v : BitVec 1) : (((n ++ z) ++ c) ++ v).extractLsb' 2 1 = z := by
    revert n z c v; decide
  simp only [AddWithCarry, sum]
  refine (bit _ _ _ _).trans ?_
  rw [show (x - y == 0) = (x == y) by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, BitVec.sub_eq_iff_eq_add]
    simp]
  cases x == y <;> rfl

/-- Comparing a byte as a word is comparing the byte. -/
theorem byte_eq (x : BitVec 8) (imm : BitVec 12) (h : imm.toNat < 256) :
    ((x.setWidth 64).setWidth 32 == imm.setWidth 32) = (x == imm.setWidth 8) := by
  have := x.isLt
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_setWidth]
  omega

/-- `CMP Wn, #imm`, of which only Z matters here. -/
theorem step_cmp {w : BitVec 32} {n : BitVec 5} {imm : BitVec 12} (dec : dispatch w = some (.subsImm 31 n imm 0 1 1 0))
    (nn : n ≠ 31) (a : Machine) : ∃ f : BitVec 4, f.extractLsb' 2 1 = BitVec.ofBool ((a.x n.toNat).setWidth 32 == imm.setWidth 32) ∧
      ArmPilot.step execute w a = some { a with nzcv := f, pc := a.pc + 4 } := by
  let f := (AddWithCarry ((a.x n.toNat).setWidth 32) (~~~(imm.setWidth 32)) 1).2
  refine ⟨f, zero_flag _ _, stepped (b := { a with nzcv := f }) dec rfl ?_⟩
  simp only [execute, ArmPilot.run, decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate,
    execute_aarch64_instrs_integer_arithmetic_add_sub_immediate, X_read, reg31 nn]
  rfl

/-- `CSEL Xd, Xn, XZR, EQ`. -/
theorem step_csel {w : BitVec 32} {d n : BitVec 5} (dec : dispatch w = some (.csel d n 0 0 31 0 1))
    (nd : d ≠ 31) (nn : n ≠ 31) (a : Machine) : ArmPilot.step execute w a =
      some { a.writeX d.toNat (if a.nzcv.extractLsb' 2 1 = 1#1 then a.x n.toNat else 0) with pc := a.pc + 4 } := by
  refine stepped dec rfl ?_
  have holds : (ConditionHolds 0).run a = some (a.nzcv.extractLsb' 2 1 == 1#1, a) := rfl
  simp only [execute, ArmPilot.run, decode_csel_aarch64_instrs_integer_conditional_select,
    execute_aarch64_instrs_integer_conditional_select, X_read, X_set, reg31 nd, reg31 nn, StateT.run_bind, holds,
    Option.bind_eq_bind, Option.bind_some]
  by_cases z : a.nzcv.extractLsb' 2 1 = 1#1
  · simp only [z]
    rfl
  · simp only [beq_eq_false_iff_ne.mpr z, z]
    rfl

/-- `STP Xt, Xu, [SP, #off]!`. -/
theorem step_stp {w : BitVec 32} {t u : BitVec 5} {off : BitVec 7} (dec : dispatch w = some (.stpPre t 31 u off 0 2))
    (nt : t ≠ 31) (nu : u ≠ 31) {a : Machine} (al : a.sp.toNat % 16 = 0) {p : Addr} (at' : a.sp + off.signExtend 64 <<< 3 = p) :
    ArmPilot.step execute w a = some { a with
      sp := p, mem := (Mem.write a.mem p 8 (a.x t.toNat)).write (p + 8) 8 (a.x u.toNat)
      trace := (a.trace ++ [p]) ++ [p + 8], pc := a.pc + 4 } := by
  have run : execute (.stpPre t 31 u off 0 2) a = some { a with
      sp := p, mem := (Mem.write a.mem p 8 (a.x t.toNat)).write (p + 8) 8 (a.x u.toNat)
      trace := (a.trace ++ [p]) ++ [p + 8] } := by
    subst p
    simp only [execute, ArmPilot.run, decode_stp_gen_aarch64_instrs_memory_pair_general_pre_idx,
      execute_aarch64_instrs_memory_pair_general_post_idx, X_read, reg31 nt, reg31 nu]
    simp [-List.append_assoc, StateT.run_bind, sp_ok al, sign_extend]
    rfl
  exact stepped dec rfl run

/-- `LDP Xt, Xu, [SP], #off`. -/
theorem step_ldp {w : BitVec 32} {t u : BitVec 5} {off : BitVec 7} (dec : dispatch w = some (.ldpPost t 31 u off 1 2))
    (nt : t ≠ 31) (nu : u ≠ 31) (ne : t ≠ u) {a : Machine} (al : a.sp.toNat % 16 = 0) :
    ArmPilot.step execute w a = some { (a.writeX t.toNat (Mem.read a.mem a.sp 8)).writeX u.toNat (Mem.read a.mem (a.sp + 8) 8) with
      sp := a.sp + off.signExtend 64 <<< 3, trace := (a.trace ++ [a.sp]) ++ [a.sp + 8], pc := a.pc + 4 } := by
  have ne : (t.toNat == u.toNat) = false := beq_eq_false_iff_ne.mpr fun h => ne (BitVec.eq_of_toNat_eq h)
  have run : execute (.ldpPost t 31 u off 1 2) a = some
      { (a.writeX t.toNat (Mem.read a.mem a.sp 8)).writeX u.toNat (Mem.read a.mem (a.sp + 8) 8) with
        sp := a.sp + off.signExtend 64 <<< 3, trace := (a.trace ++ [a.sp]) ++ [a.sp + 8] } := by
    simp only [execute, ArmPilot.run, decode_ldp_gen_aarch64_instrs_memory_pair_general_post_idx,
      execute_aarch64_instrs_memory_pair_general_post_idx, X_set, reg31 nt, reg31 nu, ne]
    simp [-List.append_assoc, StateT.run_bind, sp_ok al, sign_extend]
    rfl
  exact stepped dec rfl run

/-- `STR Xt, [SP, #8*imm]`. -/
theorem step_str {w : BitVec 32} {t : BitVec 5} {imm : BitVec 12} (dec : dispatch w = some (.str t 31 imm 0 3))
    (nt : t ≠ 31) {a : Machine} (al : a.sp.toNat % 16 = 0) {p : Addr} (at' : a.sp + imm.setWidth 64 <<< 3 = p) :
    ArmPilot.step execute w a = some { a with
      mem := Mem.write a.mem p 8 (a.x t.toNat), trace := a.trace ++ [p], pc := a.pc + 4 } := by
  have run : execute (.str t 31 imm 0 3) a = some { a with
      mem := Mem.write a.mem p 8 (a.x t.toNat), trace := a.trace ++ [p] } := by
    subst p
    simp only [execute, ArmPilot.run, decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned,
      execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, X_read, reg31 nt]
    simp [StateT.run_bind, sp_ok al]
    rfl
  exact stepped dec rfl run

/-- `LDR Xt, [SP, #8*imm]`. -/
theorem step_ldr {w : BitVec 32} {t : BitVec 5} {imm : BitVec 12} (dec : dispatch w = some (.ldr t 31 imm 1 3))
    (nt : t ≠ 31) {a : Machine} (al : a.sp.toNat % 16 = 0) {p : Addr} (at' : a.sp + imm.setWidth 64 <<< 3 = p) :
    ArmPilot.step execute w a = some { a.writeX t.toNat (Mem.read a.mem p 8) with
      trace := a.trace ++ [p], pc := a.pc + 4 } := by
  have run : execute (.ldr t 31 imm 1 3) a = some { a.writeX t.toNat (Mem.read a.mem p 8) with
      trace := a.trace ++ [p] } := by
    subst p
    simp only [execute, ArmPilot.run, decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned,
      execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, X_set, reg31 nt]
    simp [StateT.run_bind, sp_ok al]
    rfl
  exact stepped dec rfl run

/-- `ADD Xd, Xn, #imm`, where register 31 is SP. -/
theorem step_add {w : BitVec 32} {d n : BitVec 5} {imm : BitVec 12} (dec : dispatch w = some (.add d n imm 0 0 0 1))
    (nd : d ≠ 31) (a : Machine) : ArmPilot.step execute w a =
      some { a.writeX d.toNat ((if n = 31 then a.sp else a.x n.toNat) + imm.setWidth 64) with pc := a.pc + 4 } := by
  have run : execute (.add d n imm 0 0 0 1) a =
      some (a.writeX d.toNat ((if n = 31 then a.sp else a.x n.toNat) + imm.setWidth 64)) := by
    by_cases h : n = 31
    · subst h
      simp only [execute, ArmPilot.run, decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate,
        execute_aarch64_instrs_integer_arithmetic_add_sub_immediate, X_set, reg31 nd]
      change some (a.writeX d.toNat ((AddWithCarry (a.sp.setWidth 64) (extend imm 64) 0).1.setWidth 64)) = _
      rw [plus, BitVec.setWidth_eq, BitVec.setWidth_eq]
      rfl
    · simp only [execute, ArmPilot.run, decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate,
        execute_aarch64_instrs_integer_arithmetic_add_sub_immediate, X_set, X_read, reg31 nd, reg31 h, h]
      change some (a.writeX d.toNat ((AddWithCarry ((a.x n.toNat).setWidth 64) (extend imm 64) 0).1.setWidth 64)) = _
      rw [plus, BitVec.setWidth_eq, BitVec.setWidth_eq]
      rfl
  exact stepped dec rfl run

/-- `ADD Xd, Xn, Xm`, whose second operand is shifted by nothing. -/
theorem step_addReg {w : BitVec 32} {d n m : BitVec 5} (dec : dispatch w = some (.addReg d n 0 m 0 0 0 1))
    (nd : d ≠ 31) (nn : n ≠ 31) (nm : m ≠ 31) (a : Machine) : ArmPilot.step execute w a =
      some { a.writeX d.toNat (a.x n.toNat + a.x m.toNat) with pc := a.pc + 4 } := by
  have run : execute (.addReg d n 0 m 0 0 0 1) a = some (a.writeX d.toNat (a.x n.toNat + a.x m.toNat)) := by
    simp only [execute, ArmPilot.run, decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg,
      execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, X_set, reg31 nd]
    simp only [DecodeShift, ShiftReg, X_read, reg31 nn, reg31 nm]
    refine Eq.trans (b := some (a.writeX d.toNat
      ((AddWithCarry ((a.x n.toNat).setWidth 64) ((a.x m.toNat).setWidth 64 <<< 0) 0).1.setWidth 64))) rfl ?_
    rw [plus, BitVec.shiftLeft_zero, BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.setWidth_eq]
  exact stepped dec rfl run

/-- `MOV Xd, Xm`, an `ORR` with XZR. -/
theorem step_mov {w : BitVec 32} {d m : BitVec 5} (dec : dispatch w = some (.orrR d 31 0 m 0 0 1 1))
    (nd : d ≠ 31) (nm : m ≠ 31) (a : Machine) : ArmPilot.step execute w a =
      some { a.writeX d.toNat (a.x m.toNat) with pc := a.pc + 4 } := by
  have run : execute (.orrR d 31 0 m 0 0 1 1) a = some (a.writeX d.toNat (a.x m.toNat)) := by
    simp only [execute, ArmPilot.run, decode_and_log_shift_aarch64_instrs_integer_logical_shiftedreg,
      execute_aarch64_instrs_integer_logical_shiftedreg, X_set, reg31 nd]
    simp only [DecodeShift, ShiftReg, X_read, reg31 nm]
    refine Eq.trans (b := some (a.writeX d.toNat ((0#64 ||| (a.x m.toNat).setWidth 64 <<< 0).setWidth 64))) rfl ?_
    simp
  exact stepped dec rfl run

/-- `LDRB Wt, [Xn, #imm]`. -/
theorem step_ldrbOff {w : BitVec 32} {t n : BitVec 5} {imm : BitVec 12} (dec : dispatch w = some (.ldrb t n imm 1 0))
    (nt : t ≠ 31) (nn : n ≠ 31) (a : Machine) :
    ArmPilot.step execute w a = some { a.writeX t.toNat ((a.mem (a.x n.toNat + imm.setWidth 64)).setWidth 64) with
      trace := a.trace ++ [a.x n.toNat + imm.setWidth 64], pc := a.pc + 4 } := by
  have run : execute (.ldrb t n imm 1 0) a = some { a.writeX t.toNat ((a.mem (a.x n.toNat + imm.setWidth 64)).setWidth 64) with
      trace := a.trace ++ [a.x n.toNat + imm.setWidth 64] } := by
    have byte (p : Addr) : ((readLE a.mem p 1).setWidth 32).setWidth 64 = (a.mem p).setWidth 64 := by
      apply BitVec.eq_of_toNat_eq
      have := (a.mem p).isLt
      simp [readLE]
    rw [← byte]
    simp only [execute, ArmPilot.run, decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned,
      execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, X_read, X_set, reg31 nt, reg31 nn]
    refine Eq.trans (b := some { a.writeX t.toNat
      (((readLE a.mem (a.x n.toNat + imm.setWidth 64 <<< 0) 1).setWidth 32).setWidth 64) with
      trace := a.trace ++ [a.x n.toNat + imm.setWidth 64 <<< 0] }) ?_ (by rw [BitVec.shiftLeft_zero])
    rfl
  exact stepped dec rfl run

/-- `CBZ Wt, #off`. -/
theorem step_cbz {w : BitVec 32} {t : BitVec 5} {off : BitVec 19} (dec : dispatch w = some (.cbz t off 0 0))
    (nt : t ≠ 31) (a : Machine) : ArmPilot.step execute w a =
      some { a with pc := a.pc + if (a.x t.toNat).setWidth 32 = 0 then (off ++ 0#2).signExtend 64 else 4 } := by
  have go (z : Bool) : ((if z == true then do
        let pc ← PC_read ()
        BranchTo (pc + (off ++ 0#2).signExtend 64) .BranchType_DIR true
      else BranchNotTaken .BranchType_DIR true).run a).map Prod.snd =
      some { a with pc := a.pc + if z = true then (off ++ 0#2).signExtend 64 else 4 } := by cases z <;> rfl
  have run : execute (.cbz t off 0 0) a =
      some { a with pc := a.pc + if (a.x t.toNat).setWidth 32 = 0 then (off ++ 0#2).signExtend 64 else 4 } := by
    simp only [execute, ArmPilot.run, decode_cbnz_aarch64_instrs_branch_conditional_compare,
      execute_aarch64_instrs_branch_conditional_compare, X_read, reg31 nt]
    refine (go ((a.x t.toNat).setWidth 32 == 0)).trans ?_
    simp only [beq_iff_eq]
  simp only [ArmPilot.step, dec, Fields.branch, Option.bind_eq_bind, Option.bind_some, run]
  rfl

/-- `TBZ Wt, #bit, #off`. -/
theorem step_tbz {w : BitVec 32} {t bit : BitVec 5} {off : BitVec 14} (dec : dispatch w = some (.tbz t off bit 0 0))
    (nt : t ≠ 31) (a : Machine) : ArmPilot.step execute w a =
      some { a with pc := a.pc + if ((a.x t.toNat).setWidth 32).extractLsb' bit.toNat 1 = 0 then
        (off ++ 0#2).signExtend 64 else 4 } := by
  have go (z : Bool) : ((if z = true then do
        let pc ← PC_read ()
        BranchTo (pc + (off ++ 0#2).signExtend 64) .BranchType_DIR true
      else BranchNotTaken .BranchType_DIR true).run a).map Prod.snd =
      some { a with pc := a.pc + if z = true then (off ++ 0#2).signExtend 64 else 4 } := by cases z <;> rfl
  have run : execute (.tbz t off bit 0 0) a =
      some { a with pc := a.pc + if ((a.x t.toNat).setWidth 32).extractLsb' bit.toNat 1 = 0 then
        (off ++ 0#2).signExtend 64 else 4 } := by
    have pos : ((0 : BitVec 1) ++ bit).toNat = bit.toNat := by simp
    have fits : (bit.toNat < if ((0 : BitVec 1) == 1#1) = true then 64 else 32) = True := eq_true bit.isLt
    simp only [execute, ArmPilot.run, decode_tbnz_aarch64_instrs_branch_conditional_test,
      execute_aarch64_instrs_branch_conditional_test, X_read, reg31 nt, pos, fits, ite_true]
    refine (go (((a.x t.toNat).setWidth 32).extractLsb' bit.toNat 1 == 0)).trans ?_
    simp only [beq_iff_eq]
  simp only [ArmPilot.step, dec, Fields.branch, Option.bind_eq_bind, Option.bind_some, run]
  rfl

/-! ## Loads, stores and branches that read the value's heap -/

/-- `LDR Xt, [Xn, #8*imm]`. -/
theorem step_ldrOff {w : BitVec 32} {t n : BitVec 5} {imm : BitVec 12} (dec : dispatch w = some (.ldr t n imm 1 3))
    (nt : t ≠ 31) (nn : n ≠ 31) (a : Machine) : ArmPilot.step execute w a =
      some { a.writeX t.toNat (Mem.read a.mem (a.x n.toNat + imm.setWidth 64 <<< 3) 8) with
        trace := a.trace ++ [a.x n.toNat + imm.setWidth 64 <<< 3], pc := a.pc + 4 } := by
  refine stepped (b := { a.writeX t.toNat (Mem.read a.mem (a.x n.toNat + imm.setWidth 64 <<< 3) 8) with
    trace := a.trace ++ [a.x n.toNat + imm.setWidth 64 <<< 3] }) dec rfl ?_
  simp only [execute, ArmPilot.run, decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned,
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, X_read, X_set, reg31 nt, reg31 nn]
  simp [StateT.run_bind]
  rfl

/-- `STR XZR, [Xn, #8*imm]`. -/
theorem step_strz {w : BitVec 32} {n : BitVec 5} {imm : BitVec 12} (dec : dispatch w = some (.str 31 n imm 0 3))
    (nn : n ≠ 31) (a : Machine) : ArmPilot.step execute w a =
      some { a with mem := Rind.Zero.wipe a.mem (a.x n.toNat + imm.setWidth 64 <<< 3) 8
                    trace := a.trace ++ [a.x n.toNat + imm.setWidth 64 <<< 3], pc := a.pc + 4 } := by
  refine stepped (b := { a with mem := Rind.Zero.wipe a.mem (a.x n.toNat + imm.setWidth 64 <<< 3) 8
                                trace := a.trace ++ [a.x n.toNat + imm.setWidth 64 <<< 3] }) dec rfl ?_
  rw [← write_zero]
  simp only [execute, ArmPilot.run, decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned,
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, X_read, reg31 nn]
  simp [StateT.run_bind]
  rfl

/-- `STR WZR, [Xn, #4*imm]`. -/
theorem step_strzW {w : BitVec 32} {n : BitVec 5} {imm : BitVec 12} (dec : dispatch w = some (.str 31 n imm 0 2))
    (nn : n ≠ 31) (a : Machine) : ArmPilot.step execute w a =
      some { a with mem := Rind.Zero.wipe a.mem (a.x n.toNat + imm.setWidth 64 <<< 2) 4
                    trace := a.trace ++ [a.x n.toNat + imm.setWidth 64 <<< 2], pc := a.pc + 4 } := by
  refine stepped (b := { a with mem := Rind.Zero.wipe a.mem (a.x n.toNat + imm.setWidth 64 <<< 2) 4
                                trace := a.trace ++ [a.x n.toNat + imm.setWidth 64 <<< 2] }) dec rfl ?_
  rw [← write_zero]
  simp only [execute, ArmPilot.run, decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned,
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, X_read, reg31 nn]
  simp [StateT.run_bind]
  rfl

/-- `STP Xt, Xu, [SP, #off]`. -/
theorem step_stpOff {w : BitVec 32} {t u : BitVec 5} {off : BitVec 7} (dec : dispatch w = some (.stp t 31 u off 0 2))
    (nt : t ≠ 31) (nu : u ≠ 31) {a : Machine} (al : a.sp.toNat % 16 = 0) {p : Addr} (at' : a.sp + off.signExtend 64 <<< 3 = p) :
    ArmPilot.step execute w a = some { a with
      mem := (Mem.write a.mem p 8 (a.x t.toNat)).write (p + 8) 8 (a.x u.toNat)
      trace := (a.trace ++ [p]) ++ [p + 8], pc := a.pc + 4 } := by
  refine stepped (b := { a with mem := (Mem.write a.mem p 8 (a.x t.toNat)).write (p + 8) 8 (a.x u.toNat)
                                trace := (a.trace ++ [p]) ++ [p + 8] }) dec rfl ?_
  subst p
  simp only [execute, ArmPilot.run, decode_ldp_gen_aarch64_instrs_memory_pair_general_offset,
    execute_aarch64_instrs_memory_pair_general_post_idx, X_read, reg31 nt, reg31 nu]
  simp [-List.append_assoc, StateT.run_bind, sp_ok al, sign_extend]
  rfl

/-- `LDP Xt, Xu, [SP, #off]`. -/
theorem step_ldpOff {w : BitVec 32} {t u : BitVec 5} {off : BitVec 7} (dec : dispatch w = some (.ldp t 31 u off 1 2))
    (nt : t ≠ 31) (nu : u ≠ 31) (ne : t ≠ u) {a : Machine} (al : a.sp.toNat % 16 = 0) {p : Addr}
    (at' : a.sp + off.signExtend 64 <<< 3 = p) : ArmPilot.step execute w a =
      some { (a.writeX t.toNat (Mem.read a.mem p 8)).writeX u.toNat (Mem.read a.mem (p + 8) 8) with
        trace := (a.trace ++ [p]) ++ [p + 8], pc := a.pc + 4 } := by
  have ne : (t.toNat == u.toNat) = false := beq_eq_false_iff_ne.mpr fun h => ne (BitVec.eq_of_toNat_eq h)
  refine stepped (b := { (a.writeX t.toNat (Mem.read a.mem p 8)).writeX u.toNat (Mem.read a.mem (p + 8) 8) with
    trace := (a.trace ++ [p]) ++ [p + 8] }) dec rfl ?_
  subst p
  simp only [execute, ArmPilot.run, decode_ldp_gen_aarch64_instrs_memory_pair_general_offset,
    execute_aarch64_instrs_memory_pair_general_post_idx, X_set, reg31 nt, reg31 nu, ne]
  simp [-List.append_assoc, StateT.run_bind, sp_ok al, sign_extend]
  rfl

/-- `LDP Xt, Xu, [Xn, #off]`. -/
theorem step_ldpReg {w : BitVec 32} {t n u : BitVec 5} {off : BitVec 7} (dec : dispatch w = some (.ldp t n u off 1 2))
    (nt : t ≠ 31) (nu : u ≠ 31) (nn : n ≠ 31) (ne : t ≠ u) {a : Machine} {p : Addr}
    (at' : a.x n.toNat + off.signExtend 64 <<< 3 = p) : ArmPilot.step execute w a =
      some { (a.writeX t.toNat (Mem.read a.mem p 8)).writeX u.toNat (Mem.read a.mem (p + 8) 8) with
        trace := (a.trace ++ [p]) ++ [p + 8], pc := a.pc + 4 } := by
  have ne : (t.toNat == u.toNat) = false := beq_eq_false_iff_ne.mpr fun h => ne (BitVec.eq_of_toNat_eq h)
  refine stepped (b := { (a.writeX t.toNat (Mem.read a.mem p 8)).writeX u.toNat (Mem.read a.mem (p + 8) 8) with
    trace := (a.trace ++ [p]) ++ [p + 8] }) dec rfl ?_
  subst p
  simp only [execute, ArmPilot.run, decode_ldp_gen_aarch64_instrs_memory_pair_general_offset,
    execute_aarch64_instrs_memory_pair_general_post_idx, X_read, X_set, reg31 nt, reg31 nu, reg31 nn, ne]
  simp [-List.append_assoc, StateT.run_bind, sign_extend]
  rfl

/-- `ADD Xd, Xn, #imm, LSL #12`. -/
theorem step_addHigh {w : BitVec 32} {d n : BitVec 5} {imm : BitVec 12} (dec : dispatch w = some (.add d n imm 1 0 0 1))
    (nd : d ≠ 31) (nn : n ≠ 31) (a : Machine) : ArmPilot.step execute w a =
      some { a.writeX d.toNat (a.x n.toNat + (imm ++ 0#12).setWidth 64) with pc := a.pc + 4 } := by
  refine stepped (b := a.writeX d.toNat (a.x n.toNat + (imm ++ 0#12).setWidth 64)) dec rfl ?_
  simp only [execute, ArmPilot.run, decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate,
    execute_aarch64_instrs_integer_arithmetic_add_sub_immediate, X_set, X_read, reg31 nd, reg31 nn]
  change some (a.writeX d.toNat ((AddWithCarry ((a.x n.toNat).setWidth 64) (extend (imm ++ 0#12) 64) 0).1.setWidth 64)) = _
  rw [plus, BitVec.setWidth_eq, BitVec.setWidth_eq]

/-- `UBFM` with these fields shifts left by 10. -/
private theorem shift10 (x : BitVec 64) :
    (0#64 &&& ~~~(BitVec.ofNat 64 (2 ^ 64 - 1)) |||
      ((0#64 &&& ~~~(ROR (BitVec.ofNat 64 (2 ^ 54 - 1)) 54) ||| ROR x 54 &&& ROR (BitVec.ofNat 64 (2 ^ 54 - 1)) 54) &&&
        BitVec.ofNat 64 (2 ^ 64 - 1))) = x <<< 10 := by
  have mask : ROR (BitVec.ofNat 64 (2 ^ 54 - 1)) 54 = 0xfffffffffffffc00 := by decide
  have ones : BitVec.ofNat 64 (2 ^ 64 - 1) = BitVec.allOnes 64 := by decide
  have low : ∀ i : Fin 64, (0xfffffffffffffc00 : BitVec 64).getLsbD i = decide (10 ≤ i.val) := by decide
  rw [mask, ones, BitVec.and_allOnes, BitVec.zero_and, BitVec.zero_or, BitVec.zero_and, BitVec.zero_or]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have bit : (ROR x 54).getLsbD i = (x.getLsbD (54 + i) || (decide (10 ≤ i) && x.getLsbD (i - 10))) := by
    simp only [ROR, show ((54 : Nat) == 0) = false from rfl, show Nat.mod 54 64 = 54 from rfl, Bool.false_eq_true, ↓reduceIte,
      BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and,
      show 64 - 54 = 10 from rfl]
    by_cases h : i < 10
    · simp [h, Nat.not_le.mpr h]
    · simp [h, Nat.not_lt.mp h]
  rw [BitVec.getLsbD_and, low ⟨i, hi⟩, bit, BitVec.getLsbD_shiftLeft]
  by_cases h : 10 ≤ i
  · simp [h, hi, BitVec.getLsbD_of_ge x (54 + i) (by omega)]
  · simp [h]

/-- `LSL Xd, Xn, #10`. -/
theorem step_lsl {w : BitVec 32} {d n : BitVec 5} (dec : dispatch w = some (.ubfm d n 53 54 1 2 1))
    (nd : d ≠ 31) (nn : n ≠ 31) (a : Machine) : ArmPilot.step execute w a =
      some { a.writeX d.toNat (a.x n.toNat <<< 10) with pc := a.pc + 4 } := by
  refine stepped (b := a.writeX d.toNat (a.x n.toNat <<< 10)) dec rfl ?_
  rw [← shift10]
  simp only [execute, ArmPilot.run, decode_ubfm_aarch64_instrs_integer_bitfield, X_set, reg31 nd,
    execute_aarch64_instrs_integer_bitfield, X_read, reg31 nn]
  refine Eq.trans (b := some (a.writeX d.toNat ((0#64 &&& ~~~(BitVec.ofNat 64 (2 ^ 64 - 1)) |||
      ((0#64 &&& ~~~(ROR (BitVec.ofNat 64 (2 ^ 54 - 1)) 54) |||
        ROR ((a.x n.toNat).setWidth 64) 54 &&& ROR (BitVec.ofNat 64 (2 ^ 54 - 1)) 54) &&&
        BitVec.ofNat 64 (2 ^ 64 - 1))).setWidth 64))) rfl ?_
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq]

/-- `CBZ Xt, #off`. -/
theorem step_cbzX {w : BitVec 32} {t : BitVec 5} {off : BitVec 19} (dec : dispatch w = some (.cbz t off 0 1))
    (nt : t ≠ 31) (a : Machine) : ArmPilot.step execute w a =
      some { a with pc := a.pc + if a.x t.toNat = 0 then (off ++ 0#2).signExtend 64 else 4 } := by
  have go (z : Bool) : ((if z == true then do
        let pc ← PC_read ()
        BranchTo (pc + (off ++ 0#2).signExtend 64) .BranchType_DIR true
      else BranchNotTaken .BranchType_DIR true).run a).map Prod.snd =
      some { a with pc := a.pc + if z = true then (off ++ 0#2).signExtend 64 else 4 } := by cases z <;> rfl
  have run : execute (.cbz t off 0 1) a =
      some { a with pc := a.pc + if a.x t.toNat = 0 then (off ++ 0#2).signExtend 64 else 4 } := by
    simp only [execute, ArmPilot.run, decode_cbnz_aarch64_instrs_branch_conditional_compare,
      execute_aarch64_instrs_branch_conditional_compare, X_read, reg31 nt]
    refine (go ((a.x t.toNat).setWidth 64 == 0)).trans ?_
    simp only [beq_iff_eq, BitVec.setWidth_eq]
  simp only [ArmPilot.step, dec, Fields.branch, Option.bind_eq_bind, Option.bind_some, run]
  rfl

/-- `B.EQ #off`. -/
theorem step_beq {w : BitVec 32} {off : BitVec 19} (dec : dispatch w = some (.bcond 0 off)) (a : Machine) :
    ArmPilot.step execute w a =
      some { a with pc := a.pc + if a.nzcv.extractLsb' 2 1 = 1#1 then (off ++ 0#2).signExtend 64 else 4 } := by
  have holds : (ConditionHolds 0).run a = some (a.nzcv.extractLsb' 2 1 == 1#1, a) := rfl
  have run : execute (.bcond 0 off) a =
      some { a with pc := a.pc + if a.nzcv.extractLsb' 2 1 = 1#1 then (off ++ 0#2).signExtend 64 else 4 } := by
    simp only [execute, ArmPilot.run, decode_b_cond_aarch64_instrs_branch_conditional_cond,
      execute_aarch64_instrs_branch_conditional_cond, StateT.run_bind, holds, Option.bind_eq_bind, Option.bind_some]
    by_cases z : a.nzcv.extractLsb' 2 1 = 1#1
    · simp only [z]
      rfl
    · simp only [beq_eq_false_iff_ne.mpr z, z]
      rfl
  simp only [ArmPilot.step, dec, Fields.branch, Option.bind_eq_bind, Option.bind_some, run]
  rfl

/-- `TBNZ Wt, #bit, #off`. -/
theorem step_tbnz {w : BitVec 32} {t bit : BitVec 5} {off : BitVec 14} (dec : dispatch w = some (.tbnz t off bit 1 0))
    (nt : t ≠ 31) (a : Machine) : ArmPilot.step execute w a =
      some { a with pc := a.pc + if ((a.x t.toNat).setWidth 32).extractLsb' bit.toNat 1 = 0 then 4
        else (off ++ 0#2).signExtend 64 } := by
  have go (z : Bool) : ((if z = true then do
        let pc ← PC_read ()
        BranchTo (pc + (off ++ 0#2).signExtend 64) .BranchType_DIR true
      else BranchNotTaken .BranchType_DIR true).run a).map Prod.snd =
      some { a with pc := a.pc + if z = true then (off ++ 0#2).signExtend 64 else 4 } := by cases z <;> rfl
  have run : execute (.tbnz t off bit 1 0) a =
      some { a with pc := a.pc + if ((a.x t.toNat).setWidth 32).extractLsb' bit.toNat 1 = 0 then 4
        else (off ++ 0#2).signExtend 64 } := by
    have pos : ((0 : BitVec 1) ++ bit).toNat = bit.toNat := by simp
    have fits : (bit.toNat < if ((0 : BitVec 1) == 1#1) = true then 64 else 32) = True := eq_true bit.isLt
    simp only [execute, ArmPilot.run, decode_tbnz_aarch64_instrs_branch_conditional_test,
      execute_aarch64_instrs_branch_conditional_test, X_read, reg31 nt, pos, fits, ite_true]
    refine (go (((a.x t.toNat).setWidth 32).extractLsb' bit.toNat 1 == 1)).trans ?_
    have bool : ∀ b : BitVec 1, (b == 1) = !(b == 0) := by decide
    rw [bool]
    by_cases z : ((a.x t.toNat).setWidth 32).extractLsb' bit.toNat 1 = 0 <;> simp [z]
  simp only [ArmPilot.step, dec, Fields.branch, Option.bind_eq_bind, Option.bind_some, run]
  rfl

/-- `RET`. -/
theorem step_ret {w : BitVec 32} (dec : dispatch w = some (.ret 0 30 0 0 2 0)) (a : Machine) :
    ArmPilot.step execute w a = some { a with pc := a.x 30 } := by
  simp only [ArmPilot.step, dec]
  rfl

section Wipe
open Rind.AArch64

/-- What the AAPCS64 has a callee keep. -/
abbrev Kept := (AArch64.Reg → BitVec 64) × BitVec 64 × BitVec 64 × (AArch64.VReg → BitVec 128)

def kept (s : Rind.AArch64.State) : Kept :=
  (fun r => if r ∈ AArch64.preserved then s.vg.gpr r else 0, s.x29, s.vg.sp,
    fun r => if r ∈ AArch64.preservedV then s.vg.v r else 0)

private theorem write_kept (s : VG.AArch64.State) (x : BitVec 64) (sz : AArch64.Size) (d : AArch64.Reg) (v : BitVec sz.bits)
    (h : d ∉ AArch64.preserved) : kept ⟨s.write sz d v, x⟩ = kept ⟨s, x⟩ := by
  refine congrArg (·, _) (funext fun r => ?_)
  dsimp only [VG.AArch64.State.write]
  by_cases e : r = d
  · subst e; simp [h]
  · simp [e]

private theorem store_kept {s t : VG.AArch64.State} {x a : BitVec 64} {n : Nat} {v : BitVec (8 * n)}
    (h : s.store a n v = some t) : kept ⟨t, x⟩ = kept ⟨s, x⟩ := by
  unfold VG.AArch64.State.store at h
  split at h <;> cases h
  rfl

private theorem zero_kept {s t : Rind.AArch64.State} {l} (e : Exec isa Zero.prog s l t) : kept t = kept s := by
  refine e.keep kept (ok := fun i => (∀ s s', isa.exec i s = some s' → kept s' = kept s) ∧ ∀ s s', isa.pop i s s' = none)
    (fun h e => h.1 _ _ e) (fun h _ p _ => by rw [h.2] at p; cases p) ?_ (.inl rfl)
  intro i hi
  simp only [Zero.prog, Rind.Zero.program, Rind.Zero.Phase.prog, Rind.Zero.Phase.body, Zero.start, Zero.wide,
    Zero.word, Zero.byte, Zero.phase, instrs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  have x0 : AArch64.Reg.x0 ∉ AArch64.preserved := by decide
  have x1 : AArch64.Reg.x1 ∉ AArch64.preserved := by decide
  have x2 : AArch64.Reg.x2 ∉ AArch64.preserved := by decide
  have flags (n : Nat) : ∀ s s', isa.exec (.cmpImm .x1 n) s = some s' → kept s' = kept s := by
    intro s s' h
    simp only [isa, Rind.AArch64.exec] at h
    split at h <;> cases h
    rfl
  have vg {i : VG.AArch64.Instr} (step : ∀ s t x, VG.AArch64.exec i s = some t → kept ⟨t, x⟩ = kept ⟨s, x⟩) :
      ∀ s s', isa.exec (.vg i) s = some s' → kept s' = kept s := by
    intro s s' h
    obtain ⟨t, h, eq⟩ := Option.map_eq_some_iff.mp (show (VG.AArch64.exec i s.vg).map (⟨·, s.x29⟩) = some s' from h)
    rw [← eq]
    exact step s.vg t s.x29 h
  have zero : ∀ s t x, VG.AArch64.exec (.vop (.movi0 .v0)) s = some t → kept ⟨t, x⟩ = kept ⟨s, x⟩ := by
    intro s t x h
    simp only [VG.AArch64.exec, AArch64.VOp.eval, Option.map_some, Option.some.injEq] at h
    subst t
    refine congrArg (fun v => ((_, _, _, v) : Kept)) (funext fun r => ?_)
    dsimp only [VG.AArch64.State.setV]
    cases r <;> rfl
  have eor : ∀ s t x, VG.AArch64.exec (.logic .eor .x .x2 .x2 .x2) s = some t → kept ⟨t, x⟩ = kept ⟨s, x⟩ := by
    intro s t x h
    cases h
    exact write_kept _ _ _ _ _ x2
  have add (n : Nat) : ∀ s t x, VG.AArch64.exec (.addImm .x .x0 .x0 n) s = some t → kept ⟨t, x⟩ = kept ⟨s, x⟩ := by
    intro s t x h
    simp only [VG.AArch64.exec] at h
    split at h <;> cases h
    exact write_kept _ _ _ _ _ x0
  have sub (n : Nat) : ∀ s t x, VG.AArch64.exec (.subImm .x .x1 .x1 n) s = some t → kept ⟨t, x⟩ = kept ⟨s, x⟩ := by
    intro s t x h
    simp only [VG.AArch64.exec] at h
    split at h <;> cases h
    exact write_kept _ _ _ _ _ x1
  have strq : ∀ s t x, VG.AArch64.exec (.strq .v0 .x0 0) s = some t → kept ⟨t, x⟩ = kept ⟨s, x⟩ := by
    intro s t x h
    simp only [VG.AArch64.exec] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact store_kept h
  have str : ∀ s t x, VG.AArch64.exec (.str .x .x2 .x0 0) s = some t → kept ⟨t, x⟩ = kept ⟨s, x⟩ := by
    intro s t x h
    simp only [VG.AArch64.exec] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact store_kept h
  have strb : ∀ s t x, VG.AArch64.exec (.strb .x2 .x0 0) s = some t → kept ⟨t, x⟩ = kept ⟨s, x⟩ := by
    intro s t x h
    simp only [VG.AArch64.exec] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact store_kept h
  simp only [or_assoc, false_or] at hi
  rcases hi with rfl | hi
  · exact ⟨vg zero, fun _ _ => rfl⟩
  rcases hi with rfl | hi
  · exact ⟨vg eor, fun _ _ => rfl⟩
  repeat' rcases hi with rfl | hi
  all_goals first
    | exact ⟨flags _, fun _ _ => rfl⟩
    | exact ⟨vg (add _), fun _ _ => rfl⟩
    | exact ⟨vg (sub _), fun _ _ => rfl⟩
    | exact ⟨vg strq, fun _ _ => rfl⟩
    | exact ⟨vg str, fun _ _ => rfl⟩
    | exact ⟨vg strb, fun _ _ => rfl⟩

/-- The machine's registers and memory as RindIsa sees them, with only the
wiped range writable. -/
private def stateOf (im : Image) (a : Machine) : Rind.AArch64.State where
  vg := { gpr := fun r => a.x r.index, sp := a.sp, nf := a.nzcv[3], zf := a.nzcv[2], c := a.nzcv[1],
          vf := a.nzcv[0], dit := a.dit, v := fun r => (a.z r.index).setWidth 128, mem := a.mem, rd := [],
          wr := [⟨a.x 0, (a.x 1).toNat⟩], syms := im.symbols }
  x29 := a.x 29

private theorem stateOf_related (im : Image) (a : Machine) : RindRelated (stateOf im a) a where
  gpr _ := rfl
  sp := rfl
  nzcv := by
    change a.nzcv = BitVec.ofBool a.nzcv[3] ++ BitVec.ofBool a.nzcv[2] ++ BitVec.ofBool a.nzcv[1] ++ BitVec.ofBool a.nzcv[0]
    generalize a.nzcv = v
    revert v; decide
  dit := rfl
  low _ := rfl
  mem := rfl
  fp := rfl

/-- What a routine returning to `a`'s link leaves as the AAPCS64 says. -/
structure Returned (a z : Machine) : Prop where
  pc : z.pc = a.x 30
  sp : z.sp = a.sp
  saved : ∀ r, 19 ≤ r → r ≤ 29 → z.x r = a.x r
  savedV : ∀ r, 8 ≤ r → r < 16 → (z.z r).setWidth 64 = (a.z r).setWidth 64

/-- The release `zero_bytes`, at its symbol, wipes `x1` bytes at `x0` and returns. -/
theorem zero_bytes {im : Image} {a : Machine} (load : LoadedCode im Zero.prog a.pc) :
    ∃ pcs z, im.Runs a pcs z ∧ Returned a z ∧ z.mem = Rind.Zero.wipe a.mem (a.x 0) (a.x 1).toNat := by
  have rel := stateOf_related im a
  obtain ⟨t, l, run, mem, _⟩ := Zero.correct (stateOf im a) rfl
  have same := zero_kept run
  simp only [kept, Prod.mk.injEq] at same
  obtain ⟨gpr, fp, sp, v⟩ := same
  have gpr (r : AArch64.Reg) (h : r ∈ AArch64.preserved) : t.vg.gpr r = (stateOf im a).vg.gpr r := by
    simpa only [ite_eq_left h] using congrFun gpr r
  have link := gpr .x30 (by decide)
  obtain ⟨pcs, z, path, rz, pc⟩ :=
    sailRun (by decide +kernel) (by decide +kernel) (by decide +kernel) run link load rel rfl
  refine ⟨pcs, z, path, ⟨pc, rz.sp.trans sp, fun r lo hi => ?_, fun r lo hi => ?_⟩, rz.mem.trans mem⟩
  · have x (q : AArch64.Reg) (h : q ∈ AArch64.preserved) (e : q.index = r) : z.x r = a.x r := by
      rw [← e]; exact (rz.gpr q).trans (gpr q h)
    have : r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28 ∨ r = 29 := by
      omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact x .x19 (by decide) rfl
    · exact x .x20 (by decide) rfl
    · exact x .x21 (by decide) rfl
    · exact x .x22 (by decide) rfl
    · exact x .x23 (by decide) rfl
    · exact x .x24 (by decide) rfl
    · exact x .x25 (by decide) rfl
    · exact x .x26 (by decide) rfl
    · exact x .x27 (by decide) rfl
    · exact x .x28 (by decide) rfl
    · exact rz.fp.trans fp
  · have y (q : AArch64.VReg) (h : q ∈ AArch64.preservedV) (e : q.index = r) :
        (z.z r).setWidth 64 = (a.z r).setWidth 64 := by
      have low := congrFun v q
      simp only [ite_eq_left h] at low
      have low := congrArg (BitVec.setWidth 64) ((rz.low q).trans low)
      rw [e] at low
      simpa only [stateOf, e, BitVec.setWidth_setWidth_of_le _ (show 64 ≤ 128 by decide)] using low
    have : r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact y .v8 (by decide) rfl
    · exact y .v9 (by decide) rfl
    · exact y .v10 (by decide) rfl
    · exact y .v11 (by decide) rfl
    · exact y .v12 (by decide) rfl
    · exact y .v13 (by decide) rfl
    · exact y .v14 (by decide) rfl
    · exact y .v15 (by decide) rfl
end Wipe

end Rind.Drop.AArch64
