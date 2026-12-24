module
public import Rind.X86_64.Kraken.Alu

@[expose] public section
namespace Rind.X86_64.Ground

open VG.X86_64 (ShiftOp)

def shift (w : Width) (op : ShiftOp) (d : Gpr) (n : Nat) : _root_.Instr :=
  let c := ShiftCountExpr.imm8 (.int64 (.ofNat n))
  .regular .W64 w <| match op with
    | .ror => .ror (.reg (g d w)) c
    | .shr => .shr (.reg (g d w)) c
    | .shl => .shl (.reg (g d w)) c

theorem leftCarry {w : Nat} (a : BitVec w) {n : Nat} (lo : 1 ≤ n) (hi : n < w) :
    (a <<< (n - 1)).msb = a.getLsbD (w - n) := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft]
  simp [show w - 1 < w by omega, show n - 1 ≤ w - 1 by omega, show w - 1 - (n - 1) = w - n by omega]

theorem xorFlag (a b : Bool) : (a != b) = (a ^^ b) := by cases a <;> cases b <;> rfl

theorem shiftImm (wide : Bool) (op : ShiftOp) (d : Gpr) (n : Nat) :
    Refines (if wide then .shift op d n else .shift32 op d n)
      (shift (if wide then .W64 else .W32) op d n) := by
  intro s t k h e
  cases wide <;> simp only [↓reduceIte, Bool.false_eq_true, VG.X86_64.exec,
    VG.X86_64.execShift, VG.X86_64.execShift32] at e ⊢
  all_goals
    split at e <;> try contradiction
    rename_i bounds
    have nz : (n == 0) = false := by simp; omega
    first
    | have hm : (((Int64.ofNat n).toBitVec.take 8).toNat &&& 31) = n := by
        rw [Nat.and_two_pow_sub_one_eq_mod _ 5]; simp [BitVec.take]; omega
    | have hm : (((Int64.ofNat n).toBitVec.take 8).toNat &&& 63) = n := by
        rw [Nat.and_two_pow_sub_one_eq_mod _ 6]; simp [BitVec.take]; omega
    cases op <;> cases e <;> refine ⟨rfl, rfl, ?_⟩
    all_goals
      intro _ p
      simp only [shift, Instr.interp, Kraken.Effects.All, Operation.interp, MachineData.set,
        RegOrMem.interp, ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ConstExpr.interp!,
        hm, nz, h.read, Bool.false_eq_true, ↓reduceIte, Width.bits, BitVec.setWidth_eq]
      try simp only [show n < 64 by omega, ↓reduceIte]
      try simp only [show n < 32 by omega, ↓reduceIte]
      try intro af
      by_cases one : n = 1
      all_goals
        first
        | subst n; simp only [BEq.rfl, ↓reduceIte, xorFlag, Kraken.Effects.All, true_and]
        | simp only [beq_eq_false_iff_ne.mpr one, Bool.false_eq_true, ↓reduceIte, one,
            Kraken.Effects.All, true_and]
          intro of
      all_goals
        refine ⟨rfl, rfl, ?_⟩
        first | apply Related.write32 | apply Related.write
        refine { h with cf := ?_, of := ?_, zf := ?_, sf := ?_ }
        all_goals first
          | exact h.zf
          | exact h.sf
          | exact fun _ eq => Option.some.inj eq
          | intro b eq; cases eq; try rfl
        all_goals
          dsimp only [StatusFlags.from_result]
          first
          | exact leftCarry _ bounds.1 (by omega)
          | simp [BitVec.msb_eq_getLsbD_last, BitVec.getMsbD]

end Rind.X86_64.Ground

@[expose] public section
namespace Rind.X86_64.Ground

private theorem shrdValue (a b : BitVec 64) (n : Nat) (hn1 : 1 ≤ n) (hn63 : n ≤ 63) :
    (((b.append a) >>> n).take 64).setWidth _ = (a >>> n) ||| (b <<< (64 - n)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.take, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  simp only [Nat.zero_add]
  have hba : (b.append a).getLsbD (n + i) =
      if n + i < 64 then a.getLsbD (n + i) else b.getLsbD (n + i - 64) :=
    BitVec.getLsbD_append
  rw [hba]
  by_cases hni : n + i < 64
  · have hdiff : i < 64 - n := by omega
    simp [hi, hni, hdiff]
  · have hdiff : ¬ i < 64 - n := by omega
    have hidx : n + i - 64 = i - (64 - n) := by omega
    rw [hidx, BitVec.getLsbD_of_ge _ _ (by omega)]
    simp only [hni, hi, hdiff, decide_true, decide_false, Bool.true_and, Bool.false_or,
      Bool.not_false, ite_false]

theorem shrd (d r : Gpr) (n : Nat) (bounds : 1 ≤ n ∧ n ≤ 63) :
    RindRefines (.shrd d r n)
      (.regular .W64 .W64 (.shrd (g d) (g r)
        (.imm8 (.int64 (.ofNat n))))) := by
  intro s t k h e
  simp only [exec] at e
  split at e <;> try contradiction
  obtain rfl := Option.some.inj e
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro _ p
  have hn : (((Int64.ofNat n).toBitVec.take 8).toNat &&& 63) = n := by
    rw [Nat.and_two_pow_sub_one_eq_mod _ 6]
    simp [BitVec.take]
    omega
  simp only [Instr.interp, Kraken.Effects.All, Operation.interp, RegOrMem.interp, Reg.interp,
    ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ConstExpr.interp!, h.read64, hn,
    true_and]
  have nz : (n == 0) = false := by simp; omega
  have nover : ¬ n > Width.W64.bits := by simp; omega
  simp only [nz, nover, Bool.false_eq_true, ↓reduceIte]
  have hv := shrdValue (s.vg.gpr d) (s.vg.gpr r) n bounds.1 bounds.2
  rw [hv]
  intro af
  by_cases one : n = 1
  · subst n
    simp only [BEq.rfl, ↓reduceIte]
    constructor
    · rfl
    constructor
    · rfl
    constructor
    · rfl
    · exact ((h.flags _ _ _) _).write d _
  · simp only [beq_eq_false_iff_ne.mpr one, if_neg one, ↓reduceIte]
    intro of
    constructor
    · rfl
    constructor
    · rfl
    constructor
    · rfl
    · let v := s.vg.gpr d >>> n ||| s.vg.gpr r <<< (64 - n)
      have hs : Related
          (s.vg.setFlags (some ((s.vg.gpr d).getLsbD (n - 1))) none
            (some (v == 0)) (some v.msb))
          { k with status := .from_result v { cf := (s.vg.gpr d).getLsbD (n - 1), af, of } } := by
        refine { h with cf := ?_, of := ?_, zf := ?_, sf := ?_ }
        · intro b hb; exact Option.some.inj hb
        · intro b hb; cases hb
        · intro b hb; exact Option.some.inj hb
        · intro b hb; exact Option.some.inj hb
      simpa [v] using hs.write d v

end Rind.X86_64.Ground
