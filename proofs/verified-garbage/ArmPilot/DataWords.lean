module
public import ArmPilot.Encode
import Std.Tactic.BVDecide

@[expose] public section
namespace ArmPilot
open VG.AArch64

abbrev width (sz : Size) : BitVec 1 := if sz == .x then 1 else 0
abbrev ccBits (c : CondCode) := BitVec.ofNat 4 (Enc.cond c)

set_option maxHeartbeats 1200000

theorem arithmetic_words (d n m a : Reg) :
    Decodes (.rev32 d n) (.rev (reg d) (reg n) 2 0) ∧
    Decodes (.rev d n) (.rev (reg d) (reg n) 3 1) ∧
    Decodes (.umulh d n m) (.umulh (reg d) (reg n) 31 (reg m) 1) ∧
    RindDecodes (.lsrv d n m) (.lsrv (reg d) (reg n) 1 (reg m) 1) ∧
    RindDecodes (.movReg d m) (.orrR (reg d) 31 0 (reg m) 0 0 1 1) ∧
    RindDecodes (.mvnZr d) (.ornR (reg d) 31 0 31 1 0 1 1) ∧
    ∀ sz, Decodes (.mul sz d n m) (.madd (reg d) (reg n) 31 0 (reg m) (width sz)) ∧
      Decodes (.madd sz d n m a) (.madd (reg d) (reg n) (reg a) 0 (reg m) (width sz)) ∧
      Decodes (.tst sz n m) (.andsR 31 (reg n) 0 (reg m) 0 0 3 (width sz)) := by
  have := reg_lt d
  have := reg_lt n
  have := reg_lt m
  have := reg_lt a
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun sz => ⟨?_, ?_, ?_⟩⟩
  all_goals try cases sz
  all_goals
    simp only [Decodes, RindDecodes, Rind.AArch64.Instr.encode, Instr.encode,
      Enc.r31, Enc.rdnm, Enc.sf, Option.some.injEq, List.cons.injEq, and_true]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr]
      simp [dispatch, ite_eq_iff, reg, width]
      bv_decide

theorem umull_word (d n m : Reg) :
    Decodes (.umull d n m) (.umaddl (reg d) (reg n) 31 0 (reg m) 1) := by
  have := reg_lt d
  have := reg_lt n
  have := reg_lt m
  simp only [Decodes, Instr.encode, Enc.r31, Enc.rdnm, Option.some.injEq, List.cons.injEq, and_true]
  apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr]
      simp [dispatch, ite_eq_iff, reg]
      bv_decide

theorem movZero_word (d : Reg) :
    RindDecodes (.movZero d) (.orrR (reg d) 31 0 31 0 0 1 1) := by
  have := reg_lt d
  simp only [RindDecodes, Rind.AArch64.Instr.encode, Enc.rdnm, Option.some.injEq,
    List.cons.injEq, and_true]
  apply pack
  · repeat' first | apply Nat.or_lt_two_pow | omega
  · simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr]
    simp [dispatch, ite_eq_iff, reg]
    bv_decide

theorem select_words (sz : Size) (d n m : Reg) (cc : CondCode) :
    Decodes (.cselc sz d n m cc) (.csel (reg d) (reg n) 0 (ccBits cc) (reg m) 0 (width sz)) ∧
    Decodes (.csneg sz d n m cc) (.csneg (reg d) (reg n) 1 (ccBits cc) (reg m) 1 (width sz)) ∧
    RindDecodes (.cselZr d n cc) (.csel (reg d) (reg n) 0 (ccBits cc) 31 0 1) := by
  have := reg_lt d
  have := reg_lt n
  have := reg_lt m
  have hc : Enc.cond cc < 2^4 := by cases cc <;> decide
  refine ⟨?_, ?_, ?_⟩
  all_goals try clear sz
  all_goals try cases sz
  all_goals
    simp only [Decodes, RindDecodes, Rind.AArch64.Instr.encode, Instr.encode, Nat.shiftLeft_eq,
      Enc.r31, Enc.rdnm, Enc.sf, Option.some.injEq, List.cons.injEq, and_true]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr, widen hc]
      simp [dispatch, ite_eq_iff, reg, width, ccBits]
      bv_decide

theorem ccmp_word (sz : Size) (n : Reg) (imm flags : Nat) (cc : CondCode)
    (h : imm < 32 ∧ flags < 16) :
    Decodes (.ccmp sz n imm flags cc)
      (.ccmp (.ofNat 4 flags) (reg n) (ccBits cc) (.ofNat 5 imm) 1 (width sz)) := by
  have := reg_lt n
  have hc : Enc.cond cc < 2^4 := by cases cc <;> decide
  cases sz <;>
    simp only [Decodes, Instr.encode, Enc.sf, ite_eq_left h, Option.some.injEq, List.cons.injEq, and_true] <;>
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr, widen hc, widen (k := 4) h.2, widen (k := 5) h.1]
      simp [dispatch, ite_eq_iff, reg, width, ccBits]
      bv_decide

theorem wide_words (sz : Size) (d : Reg) (imm : BitVec 16) (hw : Nat) (h : 16 * hw < sz.bits) :
    Decodes (.movk sz d imm hw) (.movk (reg d) imm (.ofNat 2 hw) 3 (width sz)) ∧
    Decodes (.movz sz d imm hw) (.movz (reg d) imm (.ofNat 2 hw) 2 (width sz)) ∧
    Decodes (.movn sz d imm hw) (.movn (reg d) imm (.ofNat 2 hw) 0 (width sz)) := by
  have := reg_lt d
  have hi := imm.isLt
  have hh : hw < 2^2 := by cases sz <;> simp [Size.bits] at h <;> omega
  cases sz <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Decodes, Instr.encode, Enc.sf, ite_eq_left h, Option.some.injEq, List.cons.injEq, and_true] <;>
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr, widen hh, widen hi]
      simp [dispatch, ite_eq_iff, reg, width]
      bv_decide

def bitwise (op : LogicOp) (d n m : Reg) (amount : BitVec 6) (shift : BitVec 2) (sf : BitVec 1) : Fields :=
  match op with
  | .and => .andR (reg d) (reg n) amount (reg m) 0 shift 0 sf
  | .orr => .orrR (reg d) (reg n) amount (reg m) 0 shift 1 sf
  | .eor => .eorR (reg d) (reg n) amount (reg m) 0 shift 2 sf

theorem logic_word (op : LogicOp) (sz : Size) (d n m : Reg) :
    Decodes (.logic op sz d n m) (bitwise op d n m 0 0 (width sz)) := by
  have := reg_lt d
  have := reg_lt n
  have := reg_lt m
  cases sz <;> cases op <;>
    simp only [Decodes, Instr.encode, Enc.sf, Enc.rdnm, Option.some.injEq, List.cons.injEq, and_true] <;>
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr]
      simp [dispatch, ite_eq_iff, reg, bitwise, width]
      bv_decide

theorem shift_words (sz : Size) (d n m : Reg) (sh : Nat) (h : sh < sz.bits) :
    let k := BitVec.ofNat 6 sh
    let b := width sz
    Decodes (.extr sz d n m sh) (.extr (reg d) (reg n) k (reg m) b b) ∧
    Decodes (.bicRor sz d n m sh) (.bicR (reg d) (reg n) k (reg m) 1 3 0 b) ∧
    ∀ op, Decodes (.logicRor op sz d n m sh) (bitwise op d n m k 3 b) := by
  have := reg_lt d
  have := reg_lt n
  have := reg_lt m
  have hh : sh < 2^6 := by cases sz <;> simp [Size.bits] at h <;> omega
  refine ⟨?_, ?_, fun op => ?_⟩
  all_goals try cases op
  all_goals
    cases sz <;>
      simp only [Decodes, Instr.encode, Enc.sf, Enc.nBit, Enc.rdnm, ite_eq_left h, Option.some.injEq,
        List.cons.injEq, and_true] <;> apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr, widen hh]
      simp [dispatch, ite_eq_iff, reg, bitwise, width]
      bv_decide

end ArmPilot
