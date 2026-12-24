module
public import ArmPilot.DataWords
public import ArmPilot.Branch
public import ArmPilot.Rind
import Std.Tactic.BVDecide

public section
namespace ArmPilot
open VG.AArch64

private theorem select {sz : Size} {d n m : Reg} {cc : CondCode} (s : State) (a : Machine)
    (h : Related s a) (negate : Bool) :
    let v := if cc.holds s then s.read sz n else if negate then -s.read sz m else s.read sz m
    let f := if negate then Fields.csneg (reg d) (reg n) 1 (ccBits cc) (reg m) 1 (width sz)
             else Fields.csel (reg d) (reg n) 0 (ccBits cc) (reg m) 0 (width sz)
    execute f a = some (a.writeX d.index (v.setWidth 64)) := by
  have hc := condition cc s a h.nzcv
  cases negate <;>
    simp only [execute, run, decode_csel_aarch64_instrs_integer_conditional_select,
      execute_aarch64_instrs_integer_conditional_select, ccBits, StateT.run_bind, hc,
      Option.bind_eq_bind, Option.bind_some, reg_nat, X_read, X_set, normal, State.read, ← h.gpr,
      Bool.false_eq_true, ↓reduceIte, BitVec.neg_eq_not_add]
  all_goals cases sz <;> cases cc.holds s <;> rfl

theorem cselc_refines (sz : Size) (d n m : Reg) (cc : CondCode) :
    Refines execute (.cselc sz d n m cc) := by
  apply (select_words sz d n m cc).1.refines rfl
  intro s a t h _ ok
  simp only [exec, Option.some.injEq] at ok
  subst t
  exact ⟨_, select (sz := sz) (d := d) (n := n) (m := m) (cc := cc) s a h false,
    h.write sz d (if cc.holds s then s.read sz n else s.read sz m)⟩

theorem csel_refines (sz : Size) (d n m : Reg) : Refines execute (.csel sz d n m) := by
  obtain ⟨w, enc, run⟩ := cselc_refines sz d n m .hs
  exact ⟨w, enc, run⟩

theorem csneg_refines (sz : Size) (d n m : Reg) (cc : CondCode) :
    Refines execute (.csneg sz d n m cc) := by
  apply (select_words sz d n m cc).2.1.refines rfl
  intro s a t h _ ok
  simp only [exec, Option.some.injEq] at ok
  subst t
  exact ⟨_, select (sz := sz) (d := d) (n := n) (m := m) (cc := cc) s a h true,
    h.write sz d (if cc.holds s then s.read sz n else -s.read sz m)⟩

theorem cselZr_refines (d n : Reg) (cc : CondCode) : RindRefines execute (.cselZr d n cc) := by
  apply (select_words .x d n d cc).2.2.refines rfl
  intro s a t h ok
  simp only [Rind.AArch64.exec, Option.some.injEq] at ok
  subst t
  refine ⟨_, ?_, liftResult h (h.write .x d (if cc.holds s.vg then s.vg.gpr n else 0))⟩
  have hc := condition cc s.vg a h.nzcv
  simp only [execute, run, decode_csel_aarch64_instrs_integer_conditional_select,
    execute_aarch64_instrs_integer_conditional_select, ccBits, StateT.run_bind, hc,
    Option.bind_eq_bind, Option.bind_some, reg_nat, X_read, X_set, normal, ← h.gpr]
  cases cc.holds s.vg <;> rfl

private theorem set_flags {s a} (h : Related s a) (t : State) (bits : BitVec 4)
    (eq : bits = flags t) (g : t.gpr = s.gpr := by rfl) (sp : t.sp = s.sp := by rfl)
    (v : t.v = s.v := by rfl) (dit : t.dit = s.dit := by rfl) (mem : t.mem = s.mem := by rfl) :
    Result t a { a with nzcv := bits } [] :=
  ⟨⟨g.symm ▸ h.gpr, h.sp.trans sp.symm, eq, h.dit.trans dit.symm,
    v.symm ▸ h.low, h.mem.trans mem.symm⟩, ⟨rfl, rfl, rfl, by simp⟩, rfl⟩

theorem ccmp_refines (sz : Size) (n : Reg) (imm nzcv : Nat) (cc : CondCode)
    (hl : imm < 32 ∧ nzcv < 16) : Refines execute (.ccmp sz n imm nzcv cc) := by
  apply (ccmp_word sz n imm nzcv cc hl).refines rfl
  intro s a t h _ ok
  have hc := condition cc s a h.nzcv
  have hi : extend (BitVec.ofNat 5 imm) sz.bits = BitVec.ofNat sz.bits imm :=
    BitVec.setWidth_ofNat_of_le_of_lt (by cases sz <;> decide) hl.1
  simp only [exec, ite_eq_left hl, Option.some.injEq] at ok
  cases hc' : cc.holds s <;> simp only [hc', Bool.false_eq_true, ↓reduceIte] at ok <;> subst t
  · refine ⟨_, ?_, set_flags h _ (.ofNat 4 nzcv) ?_⟩
    · simp only [execute, run, decode_ccmp_imm_aarch64_instrs_integer_conditional_compare_immediate,
        execute_aarch64_instrs_integer_conditional_compare_immediate, ccBits, StateT.run_bind, hc,
        Option.bind_eq_bind, Option.bind_some, hc']
      rfl
    · have bits : ∀ n : Fin 16, BitVec.ofNat 4 n.val =
          BitVec.ofBool (n.val.testBit 3) ++ BitVec.ofBool (n.val.testBit 2) ++
          BitVec.ofBool (n.val.testBit 1) ++ BitVec.ofBool (n.val.testBit 0) := by decide +kernel
      exact bits ⟨nzcv, hl.2⟩
  · refine ⟨_, ?_, set_flags h _ _ (nzcv_sum s _ _ true)⟩
    simp only [execute, run, decode_ccmp_imm_aarch64_instrs_integer_conditional_compare_immediate,
      execute_aarch64_instrs_integer_conditional_compare_immediate, ccBits, StateT.run_bind, hc,
      Option.bind_eq_bind, Option.bind_some, hc', reg_nat, X_read, normal, State.read, ← h.gpr, ← hi]
    cases sz <;> rfl

private theorem product {w} (r x y : BitVec w) :
    BitVec.ofNat w (r.toNat + x.toNat * y.toNat) = r + x * y := by
  simp [BitVec.ofNat_add, BitVec.ofNat_mul]

theorem multiply (sz : Size) (d n m r : Reg) :
    Refines execute (.mul sz d n m) ∧ Refines execute (.madd sz d n m r) := by
  obtain ⟨_, _, _, _, _, _, words⟩ := arithmetic_words d n m r
  refine ⟨(words sz).1.refines rfl ?_, (words sz).2.1.refines rfl ?_⟩
  all_goals
    intro s a t h _ ok
    simp only [exec, Option.some.injEq] at ok
    subst t
  · refine ⟨_, ?_, h.write sz d (s.read sz n * s.read sz m)⟩
    rw [← BitVec.zero_add (s.read sz n * s.read sz m), ← product]
    simp only [execute, run, decode_madd_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub,
      execute_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub, reg_nat, X_read, X_set, normal,
      State.read, ← h.gpr]
    cases sz <;> rfl
  · refine ⟨_, ?_, h.write sz d (s.read sz r + s.read sz n * s.read sz m)⟩
    simp only [← product, execute, run, decode_madd_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub,
      execute_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub, reg_nat, X_read, X_set, normal,
      State.read, ← h.gpr]
    cases sz <;> rfl

theorem high_refines (d n m : Reg) : Refines execute (.umulh d n m) := by
  apply (arithmetic_words d n m d).2.2.1.refines rfl
  intro s a t h _ ok
  simp only [exec, Option.some.injEq] at ok
  subst t
  refine ⟨_, ?_, h.write .x d (BitVec.ofNat 64 ((s.gpr n).toNat * (s.gpr m).toNat / 2^64))⟩
  simp only [execute, run, decode_umulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi,
    execute_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi, reg_nat, X_read, X_set, normal,
    ← h.gpr]
  rfl

/-- UMULL is UMADDL with the zero register as its addend. -/
theorem umull_refines (d n m : Reg) : Refines execute (.umull d n m) := by
  apply (umull_word d n m).refines rfl
  intro s a t h _ ok
  simp only [exec, Option.some.injEq] at ok
  subst t
  refine ⟨_, ?_, h.write .x d ((s.read .w n).setWidth 64 * (s.read .w m).setWidth 64)⟩
  have wide (x y : BitVec 32) :
      BitVec.ofNat 64 ((0 : BitVec 64).toNat + x.toNat * y.toNat) = x.setWidth 64 * y.setWidth 64 := by
    simp [BitVec.ofNat_mul, BitVec.ofNat_toNat]
  rw [← wide]
  simp only [execute, run, decode_umaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64,
    execute_aarch64_instrs_integer_arithmetic_mul_widening_32_64, reg_nat, X_read, X_set, normal,
    State.read, ← h.gpr]
  rfl

theorem reverse_refines (d n : Reg) : Refines execute (.rev32 d n) ∧ Refines execute (.rev d n) := by
  obtain ⟨w, x, _⟩ := arithmetic_words d n n d
  refine ⟨w.refines rfl ?_, x.refines rfl ?_⟩
  all_goals
    intro s a t h _ ok
    simp only [exec, Option.some.injEq] at ok
    subst t
  · refine ⟨_, ?_, h.write .w d (rev32 (s.read .w n))⟩
    have bytes (v : BitVec 32) : lanes (fun i => v.extractLsb' ((3-i)*8) 8) 3 = rev32 v := by
      simp [lanes, rev32]; bv_decide
    rw [← bytes]
    simp only [execute, run, decode_rev_aarch64_instrs_integer_arithmetic_rev,
      execute_aarch64_instrs_integer_arithmetic_rev, reg_nat, X_read, X_set, normal, State.read, ← h.gpr]
    rfl
  · refine ⟨_, ?_, h.write .x d (rev64 (s.read .x n))⟩
    have bytes (v : BitVec 64) : lanes (fun i => v.extractLsb' ((7-i)*8) 8) 7 = rev64 v := by
      simp [lanes, rev64]; bv_decide
    rw [← bytes]
    simp only [execute, run, decode_rev_aarch64_instrs_integer_arithmetic_rev,
      execute_aarch64_instrs_integer_arithmetic_rev, reg_nat, X_read, X_set, normal, State.read, ← h.gpr]
    rfl

theorem wide_refines (sz : Size) (d : Reg) (imm : BitVec 16) (hw : Nat) (hl : 16 * hw < sz.bits) :
    Refines execute (.movk sz d imm hw) ∧ Refines execute (.movz sz d imm hw) ∧
    Refines execute (.movn sz d imm hw) := by
  obtain ⟨k, z, n⟩ := wide_words sz d imm hw hl
  refine ⟨k.refines rfl ?_, z.refines rfl ?_, n.refines rfl ?_⟩
  all_goals
    intro s a t h _ ok
    simp only [exec, ite_eq_left hl, Option.some.injEq] at ok
    subst t
  · refine ⟨_, ?_, h.write sz d ((s.read sz d &&& ~~~((0xffff : BitVec sz.bits) <<< (16*hw))) |||
      (imm.setWidth sz.bits <<< (16*hw)))⟩
    simp only [execute, run, decode_movk_aarch64_instrs_integer_ins_ext_insert_movewide,
      execute_aarch64_instrs_integer_ins_ext_insert_movewide, reg_nat, X_read, X_set, normal, State.read, ← h.gpr]
    cases sz <;> simp only [Size.bits] at hl <;>
      have : hw = 0 ∨ hw = 1 ∨ hw = 2 ∨ hw = 3 := by omega
    all_goals rcases this with rfl | rfl | rfl | rfl <;> first | rfl | omega
  all_goals first
    | refine ⟨_, ?_, h.write sz d (imm.setWidth sz.bits <<< (16 * hw))⟩
    | refine ⟨_, ?_, h.write sz d (~~~(imm.setWidth sz.bits <<< (16 * hw)))⟩
  all_goals
    have clear (v : BitVec sz.bits) :
        (0#sz.bits &&& ~~~((0xffff : BitVec sz.bits) <<< (16 * hw))) ||| v = v := by simp
    rw [← clear (imm.setWidth sz.bits <<< (16 * hw))]
    simp only [execute, run, decode_movk_aarch64_instrs_integer_ins_ext_insert_movewide,
      execute_aarch64_instrs_integer_ins_ext_insert_movewide, reg_nat, X_set, normal]
    cases sz <;> simp only [Size.bits] at hl <;>
      have : hw = 0 ∨ hw = 1 ∨ hw = 2 ∨ hw = 3 := by omega
    all_goals rcases this with rfl | rfl | rfl | rfl <;> first | rfl | omega

private theorem test_flags (s : State) (v : BitVec w) :
    BitVec.ofBool v.msb ++ BitVec.ofBool (v == 0) ++ 0#2 =
      flags { s with nf := v.msb, zf := decide (v = 0), c := false, vf := false } := by
  have pack (n z : Bool) : BitVec.ofBool n ++ BitVec.ofBool z ++ 0#2 =
        BitVec.ofBool n ++ BitVec.ofBool z ++ BitVec.ofBool false ++ BitVec.ofBool false := by
      cases n <;> cases z <;> decide
  rw [pack, show (v == 0) = decide (v = 0) by apply Bool.eq_iff_iff.mpr; simp]
  rfl

theorem tst_refines (sz : Size) (n m : Reg) : Refines execute (.tst sz n m) := by
  obtain ⟨_, _, _, _, _, _, words⟩ := arithmetic_words n n m n
  apply (words sz).2.2.refines rfl
  intro s a t h _ ok
  simp only [exec, Option.some.injEq] at ok
  subst t
  let v := s.read sz n &&& s.read sz m
  refine ⟨_, ?_, set_flags h _ (BitVec.ofBool v.msb ++ BitVec.ofBool (v == 0) ++ 0#2) ?_⟩
  · unfold v
    rw [← BitVec.shiftLeft_zero (s.read sz m)]
    simp only [execute, run, decode_and_log_shift_aarch64_instrs_integer_logical_shiftedreg,
      execute_aarch64_instrs_integer_logical_shiftedreg, ShiftReg, reg_nat, X_read, X_set, normal,
      State.read, ← h.gpr]
    cases sz <;> rfl
  · exact test_flags s v

theorem tstBit_refines (n : Reg) (bit : Fin 64) : RindRefines execute (.tstBit n bit) := by
  apply (test_words n 0 bit).2.refines rfl
  intro s a t h ok
  simp only [Rind.AArch64.exec, Option.some.injEq] at ok
  subst t
  let v := s.vg.gpr n &&& (1#64 <<< bit.val)
  refine ⟨_, ?_, liftResult h (set_flags h.toRelated _ _ (test_flags s.vg v))⟩
  have mask : ∀ i : Fin 64,
      ROR 1#64 ((BitVec.ofNat 6 ((64 - i.val) % 64)).toNat % 64) = 1#64 <<< i.val := by
    decide +kernel
  simp only [execute, run, decode_and_log_imm_aarch64_instrs_integer_logical_immediate,
    execute_aarch64_instrs_integer_logical_immediate, reg_nat, DecodeBitMasks, X_read, X_set, normal,
    v, ← h.gpr, ← mask bit]
  rfl

theorem tstLow_refines (n : Reg) (k : Fin 63) : RindRefines execute (.tstLow n k) := by
  apply (mont_imms n n n k 0 0).1.refines rfl
  intro s a t h ok
  simp only [Rind.AArch64.exec, Option.some.injEq] at ok
  subst t
  let v := s.vg.gpr n &&& Rind.AArch64.bitMask (k.val + 1) 0
  refine ⟨_, ?_, liftResult h (set_flags h.toRelated _ _ (test_flags s.vg v))⟩
  have hs : (BitVec.ofNat 6 k.val).toNat = k.val := Nat.mod_eq_of_lt (by omega)
  have ne : (k.val == 63) = false := by simp; omega
  simp only [execute, run, decode_and_log_imm_aarch64_instrs_integer_logical_immediate,
    execute_aarch64_instrs_integer_logical_immediate, reg_nat, DecodeBitMasks, X_read, X_set, normal,
    hs, show ((1 : BitVec 1) == 1#1) = true by decide, ↓reduceIte,
    Nat.mod_eq_of_lt (show k.val < 64 by omega), show 64 - 1 = 63 by decide, ne,
    v, Rind.AArch64.bitMask, ← rotate, ← h.gpr]
  rfl

theorem reg_logic (op : LogicOp) (sz : Size) (d n m : Reg) : Refines execute (.logic op sz d n m) := by
  apply (logic_word op sz d n m).refines (by cases op <;> rfl)
  intro s a t h _ ok
  simp only [exec, Option.some.injEq] at ok
  subst t
  refine ⟨_, ?_, h.write sz d _⟩
  cases op <;> rw [← BitVec.shiftLeft_zero (s.read sz m)] <;>
    simp only [execute, run, bitwise, decode_and_log_shift_aarch64_instrs_integer_logical_shiftedreg,
      execute_aarch64_instrs_integer_logical_shiftedreg, ShiftReg, reg_nat, X_read, X_set, normal,
      State.read, ← h.gpr] <;>
    cases sz <;> rfl

private theorem sh_low (sh : Nat) (h : sh < 32) : (BitVec.ofNat 6 sh).extractLsb' 5 1 = 0 := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  omega

theorem word_logic (d n m : Reg) (k : Fin 32) :
    RindRefines execute (.bicW d n m) ∧ RindRefines execute (.eorLsrW d n m k) := by
  obtain ⟨bic, eor, _⟩ := shifted_words d n m k 0
  refine ⟨bic.refines rfl ?_, eor.refines rfl ?_⟩
  all_goals
    intro s a t h ok
    simp only [Rind.AArch64.exec, Option.some.injEq] at ok
    subst t
    refine ⟨_, ?_, liftResult h (h.write .w d _)⟩
  · rw [← BitVec.shiftLeft_zero (s.vg.read .w m)]
    simp only [execute, run, decode_and_log_shift_aarch64_instrs_integer_logical_shiftedreg,
      execute_aarch64_instrs_integer_logical_shiftedreg, ShiftReg, reg_nat, X_read, X_set, normal,
      State.read, ← h.gpr]
    rfl
  · have lo : (BitVec.ofNat 6 k.val).toNat = k.val := Nat.mod_eq_of_lt (by omega)
    simp only [execute, run, decode_and_log_shift_aarch64_instrs_integer_logical_shiftedreg,
      execute_aarch64_instrs_integer_logical_shiftedreg, ShiftReg, reg_nat, X_read, X_set, normal,
      lo, sh_low _ k.isLt, State.read, ← h.gpr]
    rfl

private theorem extract_rotate {w} (v : BitVec w) (sh : Nat) (h : sh < w) :
    (v ++ v).extractLsb' sh w = v.rotateRight sh := by
  ext i hi
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_rotateRight_of_lt h]
  simp only [hi, decide_true, Bool.true_and]
  split <;> split <;> first | rfl | omega | congr 1; omega

theorem shifts (sz : Size) (d n m : Reg) (sh : Nat) (hl : sh < sz.bits) :
    Refines execute (.extr sz d n m sh) ∧ Refines execute (.ror sz d n sh) ∧
    Refines execute (.bicRor sz d n m sh) ∧ ∀ op, Refines execute (.logicRor op sz d n m sh) := by
  have lo : (BitVec.ofNat 6 sh).toNat = sh := Nat.mod_eq_of_lt (by
    cases sz <;> simp [Size.bits] at hl <;> omega)
  obtain ⟨e, b, l⟩ := shift_words sz d n m sh hl
  have r : Decodes (.ror sz d n sh) (.extr (reg d) (reg n) (.ofNat 6 sh) (reg n) (width sz) (width sz)) := by
    obtain ⟨w, hw, dec⟩ := (shift_words sz d n n sh hl).1
    exact ⟨w, by simpa only [Instr.encode] using hw, dec⟩
  refine ⟨e.refines rfl ?_, r.refines rfl ?_, b.refines rfl ?_,
    fun op => (l op).refines (by cases op <;> rfl) ?_⟩
  all_goals
    intro s a t h _ ok
    simp only [exec, ite_eq_left hl, Option.some.injEq] at ok
    subst t
    refine ⟨_, ?_, h.write sz d _⟩
  · simp only [execute, run, decode_extr_aarch64_instrs_integer_ins_ext_extract_immediate,
      execute_aarch64_instrs_integer_ins_ext_extract_immediate, reg_nat, X_read, X_set, normal,
      lo, State.read, ← h.gpr]
    cases sz
    · rw [sh_low sh hl]; rfl
    · rfl
  · rw [← extract_rotate _ _ hl]
    simp only [execute, run, decode_extr_aarch64_instrs_integer_ins_ext_extract_immediate,
      execute_aarch64_instrs_integer_ins_ext_extract_immediate, reg_nat, X_read, X_set, normal,
      lo, State.read, ← h.gpr]
    cases sz
    · rw [sh_low sh hl]; rfl
    · rfl
  all_goals try cases op
  all_goals
    simp only [execute, run, bitwise, decode_and_log_shift_aarch64_instrs_integer_logical_shiftedreg,
      execute_aarch64_instrs_integer_logical_shiftedreg, ShiftReg, reg_nat, X_read, X_set, normal,
      lo, State.read, ← h.gpr, ← rotate]
    cases sz
    · rw [sh_low sh hl]; rfl
    · rfl

theorem rind_logic (d n m : Reg) : RindRefines execute (.lsrv d n m) ∧
    RindRefines execute (.movReg d m) ∧ RindRefines execute (.mvnZr d) := by
  obtain ⟨_, _, _, l, o, z, _⟩ := arithmetic_words d n m d
  refine ⟨l.refines rfl ?_, o.refines rfl ?_, z.refines rfl ?_⟩
  all_goals
    intro s a t h ok
    simp only [Rind.AArch64.exec, Option.some.injEq] at ok
    subst t
    refine ⟨_, ?_, liftResult h (h.write .x d _)⟩
  · simp only [execute, run, decode_lslv_aarch64_instrs_integer_shift_variable,
      execute_aarch64_instrs_integer_shift_variable, ShiftReg, reg_nat, X_read, X_set, normal, ← h.gpr]
    rfl
  · rw [← BitVec.zero_or (x := s.vg.gpr m), ← BitVec.shiftLeft_zero (s.vg.gpr m)]
    simp only [execute, run, decode_and_log_shift_aarch64_instrs_integer_logical_shiftedreg,
      execute_aarch64_instrs_integer_logical_shiftedreg, ShiftReg, reg_nat, X_read, X_set, normal, ← h.gpr]
    rfl
  · simp only [execute, run, decode_and_log_shift_aarch64_instrs_integer_logical_shiftedreg,
      execute_aarch64_instrs_integer_logical_shiftedreg, reg_nat, X_set, normal]
    rfl

theorem movZero_refines (d : Reg) : RindRefines execute (.movZero d) := by
  apply (movZero_word d).refines rfl
  intro s a t h ok
  simp only [Rind.AArch64.exec, Option.some.injEq] at ok
  subst t
  refine ⟨_, ?_, liftResult h (h.write .x d 0)⟩
  simp only [execute, run, decode_and_log_shift_aarch64_instrs_integer_logical_shiftedreg,
    execute_aarch64_instrs_integer_logical_shiftedreg, reg_nat, X_set, normal]
  rfl

end ArmPilot
