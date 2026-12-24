module
public import Rind.X86_64.Kraken.Address
public import Rind.X86_64.Kraken.Alu
public import Rind.X86_64.Kraken.Cmov
public import Rind.X86_64.Kraken.Shift

/-! Scalar register forms only RindIsa models, and VG's SHLD and shifts by CL. -/

@[expose] public section
namespace Rind.X86_64.Ground

open VG.X86_64 (arithFlags addOverflow subOverflow)

theorem incOverflow {w : Nat} (hw : w = 32 ∨ w = 64) (a : BitVec w) :
    ((a + 1).signed != a.signed + 1) = addOverflow a 1 (a + 1) := by
  have f := (addFlags hw a 1 false).2
  rcases hw with rfl | rfl <;>
  · simp only [Bool.toNat_false, BitVec.ofNat_eq_ofNat, BitVec.add_zero, Int.natCast_zero, Int.add_zero] at f
    exact f

theorem decOverflow {w : Nat} (hw : w = 32 ∨ w = 64) (a : BitVec w) :
    ((a - 1).signed != a.signed - 1) = subOverflow a 1 (a - 1) := by
  have f := (subFlags hw a 1 false).2
  rcases hw with rfl | rfl <;>
  · simp only [Bool.toNat_false, BitVec.ofNat_eq_ofNat, BitVec.sub_zero, Int.natCast_zero, Int.sub_zero] at f
    exact f

/-- INC and DEC leave the carry flag alone. -/
theorem Related.keepCarry {s : Cpu} {k : MachineData} (h : Related s k) {w}
    (v : BitVec w) (af of : Bool) :
    Related { arithFlags s v false of with cf := s.cf }
      { k with status := .from_result v ⟨k.status.cf, af, of⟩ } :=
  { h with
    of := fun _ e => Option.some.inj e
    zf := fun _ e => Option.some.inj e
    sf := fun _ e => Option.some.inj e }

theorem inc (d : Gpr) : RindRefines (.inc d) (.regular .W64 .W64 (.inc (.reg (g d)))) := by
  intro s t k h e
  simp only [exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, Operation.interp, RegOrMem.interp,
    MachineData.set, h.read64, true_and]
  erw [incOverflow (.inr rfl)]
  exact ⟨rfl, rfl, (h.keepCarry _ _ _).write d _⟩

theorem dec (d : Gpr) : RindRefines (.dec d) (.regular .W64 .W64 (.dec (.reg (g d)))) := by
  intro s t k h e
  simp only [exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, Operation.interp, RegOrMem.interp,
    MachineData.set, h.read64, true_and]
  erw [decOverflow (.inr rfl)]
  exact ⟨rfl, rfl, (h.keepCarry _ _ _).write d _⟩

theorem dec32 (d : Gpr) :
    RindRefines (.dec32 d) (.regular .W64 .W32 (.dec (.reg (g d .W32)))) := by
  intro s t k h e
  simp only [exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, Operation.interp, RegOrMem.interp,
    MachineData.set, h.read, true_and]
  erw [decOverflow (.inl rfl)]
  exact ⟨rfl, rfl, (h.keepCarry _ _ _).write32 d _⟩

private theorem count64 {n : Nat} (hi : n ≤ 63) :
    ((Int64.ofNat n).toBitVec.take 8).toNat &&& 63 = n := by
  rw [Nat.and_two_pow_sub_one_eq_mod _ 6]; simp [BitVec.take]; omega

private theorem count32 {n : Nat} (hi : n ≤ 31) :
    ((Int64.ofNat n).toBitVec.take 8).toNat &&& 31 = n := by
  rw [Nat.and_two_pow_sub_one_eq_mod _ 5]; simp [BitVec.take]; omega

/-- A shift's flags. VG leaves OF undefined for a count above one. -/
theorem Related.shifted {s : Cpu} {k : MachineData} (h : Related s k) {w} (v : BitVec w)
    {cf af of : Bool} {o : Option Bool} (ho : ∀ b, o = some b → of = b) :
    Related (s.setFlags (some cf) o (some (v == 0)) (some v.msb))
      { k with status := .from_result v { cf, af, of } } :=
  { h with
    cf := fun _ e => Option.some.inj e
    of := ho
    zf := fun _ e => Option.some.inj e
    sf := fun _ e => Option.some.inj e }

/-- A rotate leaves ZF and SF alone. VG leaves OF undefined for a count above one. -/
theorem Related.rotated {s : Cpu} {k : MachineData} (h : Related s k)
    {cf of : Bool} {o : Option Bool} (ho : ∀ b, o = some b → of = b) :
    Related (s.setFlags (some cf) o s.zf s.sf) { k with status := { k.status with cf, of } } :=
  { h with
    cf := fun _ e => Option.some.inj e
    of := ho }

theorem rol (d : Gpr) (n : Nat) : RindRefines (.rol d n)
    (.regular .W64 .W64 (.rol (.reg (g d)) (.imm8 (.int64 (.ofNat n))))) := by
  intro s t k h e
  simp only [exec] at e
  split at e <;> cases e
  rename_i bounds
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro _ p
  have nz : (n == 0) = false := by simp; omega
  simp only [Instr.interp, Kraken.Effects.All, Operation.interp, RegOrMem.interp, MachineData.set,
    ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ConstExpr.interp!, h.read64,
    count64 bounds.2.2, nz, Bool.false_eq_true, ↓reduceIte]
  by_cases one : n = 1
  · subst n
    simp only [BEq.rfl, ↓reduceIte, Kraken.Effects.All]
    refine ⟨trivial, rfl, rfl, Related.write (h.rotated ?_) d _⟩
    intro b eq
    obtain rfl := Option.some.inj eq
    have low : ((s.vg.gpr d).rotateLeft 1).getLsbD 0 = (s.vg.gpr d).msb := by
      simp [BitVec.msb_eq_getLsbD_last]
    rw [low]
  · simp only [beq_eq_false_iff_ne.mpr one, one, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    intro of
    refine ⟨trivial, rfl, rfl, Related.write (h.rotated ?_) d _⟩
    exact fun _ e => by cases e

theorem rol32 (d : Gpr) (n : Nat) : RindRefines (.rol32 d n)
    (.regular .W64 .W32 (.rol (.reg (g d .W32)) (.imm8 (.int64 (.ofNat n))))) := by
  intro s t k h e
  simp only [exec] at e
  split at e <;> cases e
  rename_i bounds
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro _ p
  have nz : (n == 0) = false := by simp; omega
  simp only [Instr.interp, Kraken.Effects.All, Operation.interp, RegOrMem.interp, MachineData.set,
    ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ConstExpr.interp!, h.read,
    count32 bounds.2.2, nz, Bool.false_eq_true, ↓reduceIte]
  by_cases one : n = 1
  · subst n
    simp only [BEq.rfl, ↓reduceIte, Kraken.Effects.All]
    refine ⟨trivial, rfl, rfl, Related.write32 (h.rotated ?_) d _⟩
    intro b eq
    obtain rfl := Option.some.inj eq
    have low : (((s.vg.gpr d).setWidth 32).rotateLeft 1).getLsbD 0 = ((s.vg.gpr d).setWidth 32).msb := by
      simp [BitVec.msb_eq_getLsbD_last]
    rw [low]
  · simp only [beq_eq_false_iff_ne.mpr one, one, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    intro of
    refine ⟨trivial, rfl, rfl, Related.write32 (h.rotated ?_) d _⟩
    exact fun _ e => by cases e

theorem sar (d : Gpr) (n : Nat) : RindRefines (.sar d n)
    (.regular .W64 .W64 (.sar (.reg (g d)) (.imm8 (.int64 (.ofNat n))))) := by
  intro s t k h e
  simp only [exec] at e
  split at e <;> cases e
  rename_i bounds
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro _ p
  have nz : (n == 0) = false := by simp; omega
  have carry : ((s.vg.gpr d).sshiftRight (n - 1)).getLsbD 0 = (s.vg.gpr d).getLsbD (n - 1) := by
    rw [BitVec.getLsbD_sshiftRight]
    simp [show n - 1 < 64 by omega]
  simp only [Instr.interp, Kraken.Effects.All, Operation.interp, RegOrMem.interp, MachineData.set,
    ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ConstExpr.interp!, h.read64,
    count64 bounds.2, nz, Bool.false_eq_true, ↓reduceIte]
  erw [carry]
  intro af
  by_cases one : n = 1
  · subst n
    refine ⟨rfl, rfl, rfl, Related.write (h.shifted _ ?_) d _⟩
    exact fun _ e => Option.some.inj e
  · simp only [beq_eq_false_iff_ne.mpr one, one, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    intro of
    refine ⟨trivial, rfl, rfl, Related.write (h.shifted _ ?_) d _⟩
    exact fun _ e => by cases e

private theorem shldValue (a b : BitVec 64) (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 63) :
    (((a.append b) <<< n).drop 64).setWidth 64 = (a <<< n) ||| (b >>> (64 - n)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  have ab (j : Nat) : (a.append b).getLsbD j = if j < 64 then b.getLsbD j else a.getLsbD (j - 64) :=
    BitVec.getLsbD_append
  simp only [BitVec.getLsbD_setWidth, BitVec.drop, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, ab]
  by_cases c : i < n
  · simp [hi', c, show 64 + i < 128 by omega, show ¬ 64 + i < n by omega,
      show 64 + i - n = 64 - n + i by omega, show ¬ 64 ≤ 64 - n + i by omega]
  · simp [hi', c, show 64 + i < 128 by omega, show ¬ 64 + i < n by omega,
      show ¬ 64 + i - n < 64 by omega, show 64 + i - n - 64 = i - n by omega,
      BitVec.getLsbD_of_ge b (64 - n + i) (by omega)]

theorem shld (d r : Gpr) (n : Nat) : Refines (.shld d r n)
    (.regular .W64 .W64 (.shld (.reg (g d)) (g r) (.imm8 (.int64 (.ofNat n))))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.execShld] at e
  split at e <;> cases e
  rename_i bounds
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  have nz : (n == 0) = false := by simp; omega
  have nover : ¬ n > Width.W64.bits := by simp; omega
  have carry : (s.gpr d <<< (n - 1)).msb = (s.gpr d).getLsbD (64 - n) := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft]
    simp [show n - 1 ≤ 63 by omega, show 63 - (n - 1) = 64 - n by omega]
  simp only [Instr.interp, Kraken.Effects.All, Operation.interp, RegOrMem.interp, Reg.interp,
    MachineData.set, ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ConstExpr.interp!,
    h.read64, count64 bounds.2, nz, nover, Bool.false_eq_true, ↓reduceIte]
  erw [shldValue _ _ n bounds.1 bounds.2, carry]
  intro af
  by_cases one : n = 1
  · subst n
    refine ⟨rfl, rfl, rfl, Related.write (h.shifted _ ?_) d _⟩
    exact fun _ e => Option.some.inj e
  · simp only [beq_eq_false_iff_ne.mpr one, one, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    intro of
    refine ⟨trivial, rfl, rfl, Related.write (h.shifted _ ?_) d _⟩
    exact fun _ e => by cases e

private theorem shrdSelf (a : BitVec 32) (n : Nat) (hi : n ≤ 31) :
    (((a.append a) >>> n).take 32).setWidth 32 = a.rotateRight n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  have aa (j : Nat) : (a.append a).getLsbD j = if j < 32 then a.getLsbD j else a.getLsbD (j - 32) :=
    BitVec.getLsbD_append
  simp only [BitVec.getLsbD_setWidth, BitVec.take, BitVec.getLsbD_extractLsb', Nat.zero_add,
    BitVec.getLsbD_ushiftRight, aa, BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt (show n < 32 by omega)]
  by_cases c : n + i < 32
  · simp [hi', c, show i < 32 - n by omega]
  · simp [hi', c, show ¬ i < 32 - n by omega, show n + i - 32 = i - (32 - n) by omega]

theorem shrd32Self (d : Gpr) (n : Nat) : RindRefines (.shrd32Self d n)
    (.regular .W64 .W32 (.shrd (.reg (g d .W32)) (g d .W32) (.imm8 (.int64 (.ofNat n))))) := by
  intro s t k h e
  simp only [exec] at e
  split at e <;> cases e
  rename_i bounds
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro _ p
  have nz : (n == 0) = false := by simp; omega
  have nover : ¬ n > Width.W32.bits := by simp; omega
  simp only [Instr.interp, Kraken.Effects.All, Operation.interp, RegOrMem.interp, Reg.interp,
    MachineData.set, ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ConstExpr.interp!,
    h.read, count32 bounds.2, nz, nover, Bool.false_eq_true, ↓reduceIte]
  erw [shrdSelf _ n bounds.2]
  intro af
  by_cases one : n = 1
  · subst n
    refine ⟨rfl, rfl, rfl, Related.write32 (h.shifted _ ?_) d _⟩
    exact fun _ e => Option.some.inj e
  · simp only [beq_eq_false_iff_ne.mpr one, one, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    intro of
    refine ⟨trivial, rfl, rfl, Related.write32 (h.shifted _ ?_) d _⟩
    exact fun _ e => by cases e

theorem lea32 (d : Gpr) (m : MemOp) (scale : Width) (hs : scale.bytes = m.scale) :
    RindRefines (.lea32 d m) (.regular .W64 .W32 (.lea (g d .W32) (address m scale))) := by
  intro s t k h e
  simp only [exec] at e
  split at e <;> cases e
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, Operation.interp, h.ea m scale hs p, true_and]
  exact ⟨rfl, rfl, h.write32 d _⟩

theorem vmovqR (d : Gpr) (r : Xmm) : RindRefines (.vmovqR d r)
    (.avx .W64 .W128 (.vmovOut .W64 (.reg (g d)) (x r))) := by
  intro s t k h e
  simp only [exec, VG.X86_64.exec, Option.map_some, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, MachineData.set, h.readX, true_and]
  exact ⟨rfl, rfl, h.write d _⟩

open VG.X86_64 (VarShiftOp ShiftOp)

def shiftCl (op : VarShiftOp) (d : Gpr) : _root_.Instr :=
  .regular .W64 .W64 <| match op with
    | .shl => .shl (.reg (g d)) .cl
    | .shr => .shr (.reg (g d)) .cl
    | .sar => .sar (.reg (g d)) .cl

theorem Related.count [Kraken.Labels] {s : Cpu} {k : MachineData} (h : Related s k)
    (p : Std.Rco Int64) :
    ShiftCountExpr.interpMasked .cl k p .W64 = (s.gpr .rcx).toNat % 64 := by
  have rcx : k.regs.rcx.toBitVec = s.gpr .rcx := h.gpr .rcx
  simp only [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, rcx]
  rw [Nat.and_two_pow_sub_one_eq_mod _ 6]
  simp only [BitVec.take, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  omega

/-- A zero count changes no flag. The destination may be RCX itself. -/
theorem shiftClRefines (op : VarShiftOp) (d : Gpr) : Refines (.shiftCl op d) (shiftCl op d) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.execShiftCl, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  have lt : (s.gpr .rcx).toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  have count := h.count p
  generalize (s.gpr .rcx).toNat % 64 = n at lt count
  by_cases zero : n = 0
  · obtain rfl := zero
    have same : ∀ r, r = s.gpr d → Related (s.setReg d r) (k.setReg (g d) (s.gpr d)) := by
      rintro _ rfl; exact h.write d _
    cases op <;>
      simp only [shiftCl, Instr.interp, Kraken.Effects.All, Operation.interp, RegOrMem.interp,
        MachineData.set, h.read64, count, BEq.rfl, ↓reduceIte, true_and] <;>
      refine ⟨rfl, rfl, same _ ?_⟩ <;>
      simp [VarShiftOp.eval]
  · have nz : (n == 0) = false := beq_eq_false_iff_ne.mpr zero
    have sarCarry : ((s.gpr d).sshiftRight (n - 1)).getLsbD 0 = (s.gpr d).getLsbD (n - 1) := by
      rw [BitVec.getLsbD_sshiftRight]
      simp [show n - 1 < 64 by omega]
    cases op <;>
      simp only [shiftCl, Instr.interp, Kraken.Effects.All, Operation.interp, RegOrMem.interp,
        MachineData.set, h.read64, count, nz, zero, lt, VarShiftOp.eval, Bool.false_eq_true, ↓reduceIte]
    case shl =>
      rw [leftCarry _ (Nat.pos_of_ne_zero zero) lt]
      intro af
      by_cases one : n = 1
      · obtain rfl := one
        simp only [BEq.rfl, ↓reduceIte, Kraken.Effects.All, true_and]
        refine ⟨rfl, rfl, Related.write (h.shifted _ ?_) d _⟩
        intro b eq
        obtain rfl := Option.some.inj eq
        rw [xorFlag, BitVec.msb_eq_getLsbD_last (s.gpr d)]
      · simp only [beq_eq_false_iff_ne.mpr one, one, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All, true_and]
        intro of
        exact ⟨rfl, rfl, Related.write (h.shifted _ fun _ e => by cases e) d _⟩
    case shr =>
      intro af
      by_cases one : n = 1
      · obtain rfl := one
        simp only [BEq.rfl, ↓reduceIte, Kraken.Effects.All, true_and]
        refine ⟨rfl, rfl, Related.write (h.shifted _ ?_) d _⟩
        intro b eq
        obtain rfl := Option.some.inj eq
        rfl
      · simp only [beq_eq_false_iff_ne.mpr one, one, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All, true_and]
        intro of
        exact ⟨rfl, rfl, Related.write (h.shifted _ fun _ e => by cases e) d _⟩
    case sar =>
      erw [sarCarry]
      intro af
      by_cases one : n = 1
      · obtain rfl := one
        simp only [BEq.rfl, ↓reduceIte, Kraken.Effects.All, true_and]
        refine ⟨rfl, rfl, Related.write (h.shifted _ ?_) d _⟩
        intro b eq
        obtain rfl := Option.some.inj eq
        rfl
      · simp only [beq_eq_false_iff_ne.mpr one, one, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All, true_and]
        intro of
        exact ⟨rfl, rfl, Related.write (h.shifted _ fun _ e => by cases e) d _⟩

/-- A shift by an immediate zero changes nothing. VG's `shift` leaves it out. -/
def shift0Ast (op : ShiftOp) (d : Gpr) : _root_.Instr := shift .W64 op d 0

theorem shift0 (op : ShiftOp) (d : Gpr) : RindRefines (.shift0 op d) (shift0Ast op d) := by
  intro s t k h e
  change some s = some t at e
  obtain rfl := Option.some.inj e
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro _ p
  have zero : (((Int64.ofNat 0).toBitVec.take 8).toNat &&& 63) = 0 := by decide
  cases op <;>
    simp only [shift0Ast, shift, Instr.interp, Kraken.Effects.All, Operation.interp, RegOrMem.interp,
      ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ConstExpr.interp!, MachineData.set, h.read64,
      zero, BEq.rfl, ↓reduceIte, true_and] <;>
    exact ⟨rfl, rfl, h.same d⟩

end Rind.X86_64.Ground
