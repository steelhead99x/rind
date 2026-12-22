module
public import ArmPilot.Address
public import ArmPilot.Link
import Std.Tactic.BVDecide

@[expose] public section
namespace ArmPilot
open VG.AArch64

/-- Both relocation sites refer to the same static and register. -/
theorem symbol_layout (d : Reg) (name : String) (o : Nat) :
    Rind.AArch64.layout (.block [.vg (.adrSym d name)]) o =
      some ([0x90000000 ||| d.index, 0x91000000 ||| d.index <<< 5 ||| d.index],
        [⟨4 * o, "R_AARCH64_ADR_PREL_PG_HI21", name, 0⟩, ⟨4 * (o+1), "R_AARCH64_ADD_ABS_LO12_NC", name, 0⟩]) ∧
    printer.symLines (.adrSym d name) = some [.sym s!"adrp {d.name .x}, " .page name,
      .sym s!"add {d.name .x}, {d.name .x}, " .pageOff name] ∧
    (0x90000000 ||| d.index) < 2^32 ∧ (0x91000000 ||| d.index <<< 5 ||| d.index) < 2^32 := by
  have := reg_lt d
  refine ⟨rfl, rfl, ?_, ?_⟩
  · repeat' first | apply Nat.or_lt_two_pow | omega
  · rw [Nat.shiftLeft_eq]
    repeat' first | apply Nat.or_lt_two_pow | omega

/-- Both sites carry the same byte addend, including when it crosses a page. -/
theorem adrOffset_layout (d : Reg) (name : String) (off o : Nat) :
    Rind.AArch64.layout (.block [.adrOffset d name off]) o =
      some ([0x90000000 ||| d.index, 0x91000000 ||| d.index <<< 5 ||| d.index],
        [⟨4 * o, "R_AARCH64_ADR_PREL_PG_HI21", name, off⟩,
         ⟨4 * (o+1), "R_AARCH64_ADD_ABS_LO12_NC", name, off⟩]) ∧
    (0x90000000 ||| d.index) < 2^32 ∧ (0x91000000 ||| d.index <<< 5 ||| d.index) < 2^32 :=
  ⟨rfl, (symbol_layout d name o).2.2⟩

private theorem adrp (d : Reg) (a : Machine) (p : VG.Addr)
    (fits : ((delta a.pc p).setWidth 21).signExtend 64 = delta a.pc p) :
    step execute (adrpWord d ((delta a.pc p).setWidth 21)) a =
      some { a.writeX d.index (page p) with pc := a.pc + 4 } := by
  let q := (delta a.pc p).setWidth 21
  have dec : dispatch (adrpWord d q) =
      some (.adrp (reg d) (q.extractLsb' 2 19) (q.extractLsb' 0 2) 1) := by
    simp only [adrpWord, BitVec.ofNat_or, gpr]
    simp [dispatch, ite_eq_iff, reg]
    bv_decide
  change step execute (adrpWord d q) a = _
  simp [step, dec, Fields.branch]
  simp only [execute, run, decode_adr_aarch64_instrs_integer_arithmetic_address_pc_rel,
    execute_aarch64_instrs_integer_arithmetic_address_pc_rel, reg_nat, X_set, normal]
  have addr : page a.pc + sign_extend (q.extractLsb' 2 19 ++ q.extractLsb' 0 2 ++ 0#12) 64 = page p := by
    unfold sign_extend page
    simp only [q, delta] at *
    bv_decide
  rw [← addr]
  rfl

/-- Sail's ADR adds the sign-extended immediate to its own PC. -/
private theorem adr (d : Reg) (a : Machine) (q : BitVec 21) :
    step execute (adrWord d q) a =
      some { a.writeX d.index (a.pc + q.signExtend 64) with pc := a.pc + 4 } := by
  have dec : dispatch (adrWord d q) =
      some (.adr (reg d) (q.extractLsb' 2 19) (q.extractLsb' 0 2) 0) := by
    simp only [adrWord, BitVec.ofNat_or, gpr]
    simp [dispatch, ite_eq_iff, reg]
    bv_decide
  simp [step, dec, Fields.branch]
  simp only [execute, run, decode_adr_aarch64_instrs_integer_arithmetic_address_pc_rel,
    execute_aarch64_instrs_integer_arithmetic_address_pc_rel, reg_nat, X_set, normal]
  have imm : sign_extend (q.extractLsb' 2 19 ++ q.extractLsb' 0 2) 64 = q.signExtend 64 := by
    unfold sign_extend
    bv_decide
  rw [← imm]
  rfl

private theorem low (d : Reg) (a : Machine) (v : BitVec 12) :
    step execute (loWord d v) a =
      some { a.writeX d.index (a.x d.index + v.setWidth 64) with pc := a.pc + 4 } := by
  have dec : dispatch (loWord d v) = some (.add (reg d) (reg d) v 0 0 0 1) := by
    simp only [loWord, Nat.shiftLeft_eq, BitVec.ofNat_or, BitVec.ofNat_mul, gpr]
    simp [dispatch, ite_eq_iff, reg]
    bv_decide
  simp [step, dec, Fields.branch]
  simp only [execute, run, decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate,
    execute_aarch64_instrs_integer_arithmetic_add_sub_immediate, reg_nat, X_read, X_set, normal]
  rw [← plus]
  rfl

/-! These names remain public for the SHA-1 routine proof, while the
    generalized linker-pair proof below uses the shorter private helpers. -/
theorem adrp_page (d : Reg) (a : Machine) (p : VG.Addr)
    (fits : ((delta a.pc p).setWidth 21).signExtend 64 = delta a.pc p) :
    step execute (adrpWord d ((delta a.pc p).setWidth 21)) a =
      some { a.writeX d.index (page p) with pc := a.pc + 4 } :=
  adrp d a p fits

theorem add_low (d : Reg) (a : Machine) (v : BitVec 12) :
    step execute (loWord d v) a =
      some { a.writeX d.index (a.x d.index + v.setWidth 64) with pc := a.pc + 4 } :=
  low d a v

/-- Either pair leaves only `d = p` and the PC eight bytes on, with no
data access. Only the PC of the middle state is observable. -/
theorem AddressWords.run {d : Reg} {p : VG.Addr} {hi lo : BitVec 32} (a : Machine)
    (w : AddressWords d a.pc p hi lo) :
    ∃ b, step execute hi a = some b ∧ b.pc = a.pc + 4 ∧
      step execute lo b = some { a.writeX d.index p with pc := a.pc + 8 } := by
  have eight : a.pc + 4 + 4 = a.pc + 8 := by rw [BitVec.add_assoc]; rfl
  cases w with
  | relocated fits =>
    refine ⟨_, adrp d a p fits, rfl, ?_⟩
    rw [low]
    have eq : page p + (p.setWidth 12).setWidth 64 = p := by
      simp only [page]
      bv_decide
    simp only [Machine.writeX, ↓reduceIte, eq, eight, Option.some.injEq]
    congr 1
    funext i
    by_cases e : i = d.index <;> simp [e]
  | relaxed fits =>
    refine ⟨_, (nop a).2, rfl, ?_⟩
    rw [adr, fits, show a.pc + 4 + (p - (a.pc + 4)) = p by bv_omega, eight]
    rfl

private theorem written {d : Reg} {p : VG.Addr} {s : State} {a : Machine} (h : Related s a) :
    VGEffects (s.write .x d p) a { a.writeX d.index p with pc := a.pc + 8 } [] (a.pc + 8) := by
  have r := h.write .x d p
  exact ⟨⟨r.gpr, r.sp, r.nzcv, r.dit, r.low, r.mem⟩, ⟨r.x18, r.vl, rfl, r.trace⟩, r.x29⟩

theorem symbol (d : Reg) (name : String) (s t : State) (a : Machine) {hi lo : BitVec 32}
    (h : Related s a) (ok : exec (.adrSym d name) s = some t)
    (w : AddressWords d a.pc (s.syms name) hi lo) :
    ∃ b c, step execute hi a = some b ∧ b.pc = a.pc + 4 ∧ step execute lo b = some c ∧
      VGEffects t a c (addrs (.adrSym d name) s) (a.pc + 8) := by
  simp only [exec, Option.some.injEq] at ok
  subst t
  obtain ⟨b, first, mid, second⟩ := w.run a
  exact ⟨b, _, first, mid, second, written h⟩

/-- The linker resolves S+A at both sites. The page delta, like ADR's
offset, uses the PC of its own word, before either instruction executes. -/
theorem adrOffset (d : Reg) (name : String) (off : Nat) (s t : Rind.AArch64.State) (a : Machine)
    {hi lo : BitVec 32} (h : RindRelated s a) (ok : Rind.AArch64.exec (.adrOffset d name off) s = some t)
    (w : AddressWords d a.pc (s.vg.syms name + BitVec.ofNat 64 off) hi lo) :
    ∃ b c, step execute hi a = some b ∧ b.pc = a.pc + 4 ∧ step execute lo b = some c ∧
      RindRelated t c ∧ Effects a c (Rind.AArch64.addrs (.adrOffset d name off) s) (a.pc + 8) := by
  simp only [Rind.AArch64.exec, Option.some.injEq] at ok
  subst t
  obtain ⟨b, first, mid, second⟩ := w.run a
  have rc := written (d := d) (p := s.vg.syms name + BitVec.ofNat 64 off) h.toRelated
  exact ⟨b, _, first, mid, second, ⟨rc.toRelated, rc.x29.trans h.fp⟩, rc.toEffects⟩

theorem rindSymbol (d : Reg) (name : String) (s t : Rind.AArch64.State) (a : Machine)
    {hi lo : BitVec 32} (h : RindRelated s a) (ok : Rind.AArch64.exec (.vg (.adrSym d name)) s = some t)
    (w : AddressWords d a.pc (s.vg.syms name) hi lo) :
    ∃ b c, step execute hi a = some b ∧ b.pc = a.pc + 4 ∧ step execute lo b = some c ∧
      RindRelated t c ∧ Effects a c (Rind.AArch64.addrs (.vg (.adrSym d name)) s) (a.pc + 8) := by
  simp only [Rind.AArch64.exec, Option.map_eq_some_iff] at ok
  obtain ⟨u, run, rfl⟩ := ok
  obtain ⟨b, c, first, mid, second, rc⟩ := symbol d name s.vg u a h.toRelated run w
  exact ⟨b, c, first, mid, second, ⟨rc.toRelated, rc.x29.trans h.fp⟩, rc.toEffects⟩

end ArmPilot
