module
public import Rind.X86_64.Kraken.Path

@[expose] public section
namespace Rind.X86_64.Ground

/-- The displacement in the linked text, measured from the end of the
instruction. Object-file placeholders are not runtime addresses. -/
def Linked (p : Std.Rco Int64) (disp : BitVec 32) (v : VG.Addr) : Prop :=
  p.upper.toBitVec + disp.signExtend 64 = v

variable [Kraken.Labels] {p : Std.Rco Int64} {base : DataMem} {s t : State}
    {disp : BitVec 32} {d : Gpr}

def rip (disp : BitVec 32) : AddrExpr := relative (.ofBitVec (disp.signExtend 64))

theorem Edge.leaSym {m : SymOp} (e : exec (.leaSym d m) s = some t)
    (link : Linked p disp ((Mem.sym m).ea s.vg)) :
    Edge base p (.regular .W64 .W64 (.lea (g d) (rip disp))) s [] t p.upper := by
  simp only [exec] at e
  split at e <;> cases e
  exact .symbol s _ link

theorem Edge.vgSym {name} (e : exec (.vg (.leaSym d name)) s = some t)
    (link : Linked p disp (s.vg.syms name)) :
    Edge base p (.regular .W64 .W64 (.lea (g d) (rip disp))) s [] t p.upper := by
  simp only [exec, VG.X86_64.exec, Option.map_some, Option.some.injEq] at e
  subst t
  exact .symbol s _ link

theorem Edge.movSym {m : SymOp} (e : exec (.movSym d m) s = some t)
    (link : Linked p disp ((Mem.sym m).ea s.vg)) :
    Edge base p (.regular .W64 .W64 (.mov (.reg (g d)) (.mem (rip disp)))) s
      [.addr ((Mem.sym m).ea s.vg)] t p.upper := by
  simp only [exec, VG.X86_64.State.load64] at e
  split at e <;> try contradiction
  split at e <;> cases e
  rename_i rd
  apply Edge.access (.symbol d _)
  intro k _ h
  have b := h.regions _ _ rd
  unfold Linked at link
  simp only [run, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, relative_eq,
    Int64.toBitVec_ofBitVec, link, MachineData.load, MachineData.set, Width.bytes,
    BitVec.zeroExtend, BitVec.setWidth_eq, h.bytes.load b, readBits]
  apply transfer (.inl rfl) b.bound
  exact ⟨rfl, rfl, fun _ => id, h.write d _, h.bytes, h.regions⟩

/-- The symbol an instruction names. VG's symbol LEA has no encoder, so
RindIsa's `Instr.sym`, which places relocations, leaves it out. -/
def symbol : Instr → Option SymOp
  | .vg (.leaSym _ name) => some ⟨name, 0⟩
  | i => i.sym

/-- A symbol operand has a step witness only at spans where its disp32 reaches the named operand. -/
def SymbolLoad (i : Instr) (j : _root_.Instr) (offset : BitVec 32) : Prop :=
  ∃ m, symbol i = some m ∧ ∀ [Kraken.Labels] {base p s t},
    exec i s = some t → Linked p offset ((Mem.sym m).ea s.vg) →
    Edge base p j s ((leaks i s).map .addr) t p.upper

omit [Kraken.Labels] in
theorem PackedRead.symbol {m : SymOp} {i j}
    (form : PackedRead (.sym m) (rip disp) i j) : SymbolLoad i j disp := by
  refine ⟨m, by cases form <;> rfl, ?_⟩
  intro _ base p s t e link
  rw [show leaks i s = Rind.X86_64.addrs i s by cases form <;> rfl, form.addrs]
  apply Edge.access (.packed form)
  intro k _ h
  apply form.transfer h e
  simpa only [rip, relative_eq, Int64.toBitVec_ofBitVec, Linked] using link

/-- Translate RIP-relative operands with the displacement from the linked text. -/
def translateLoad (offset : BitVec 32) : (i : Instr) → Option { j // SymbolLoad i j offset }
  | .leaSym d m =>
    some ⟨.regular .W64 .W64 (.lea (g d) (rip offset)), m, rfl, fun e link => .leaSym e link⟩
  | .vg (.leaSym d name) =>
    some ⟨.regular .W64 .W64 (.lea (g d) (rip offset)), ⟨name, 0⟩, rfl, fun e link =>
      .vgSym e (by simpa [Mem.ea] using link)⟩
  | .movSym d m =>
    some ⟨.regular .W64 .W64 (.mov (.reg (g d)) (.mem (rip offset))), m, rfl,
      fun e link => .movSym e link⟩
  | .xload .paddd d (.sym m) => some ⟨_, PackedRead.symbol (m := m) (.add d)⟩
  | .xload .paddw d (.sym m) => some ⟨_, PackedRead.symbol (m := m) (.addW d)⟩
  | .xload .pxor d (.sym m) => some ⟨_, PackedRead.symbol (m := m) (.xor d)⟩
  | .xload .por d (.sym m) => some ⟨_, PackedRead.symbol (m := m) (.or d)⟩
  | .xload .pand d (.sym m) => some ⟨_, PackedRead.symbol (m := m) (.and d)⟩
  | .xload .pandn d (.sym m) => some ⟨_, PackedRead.symbol (m := m) (.andn d)⟩
  | .xload .pshufb d (.sym m) => some ⟨_, PackedRead.symbol (m := m) (.shuffle d)⟩
  | .vbinSym .vpaddd l d r m => some ⟨_, PackedRead.symbol (m := m) (.vadd l d r)⟩
  | .vbinSym .vpaddw l d r m => some ⟨_, PackedRead.symbol (m := m) (.vaddW l d r)⟩
  | .vbinSym .vpxor l d r m => some ⟨_, PackedRead.symbol (m := m) (.vxor l d r)⟩
  | .vbinSym .vpor l d r m => some ⟨_, PackedRead.symbol (m := m) (.vor l d r)⟩
  | .vbinSym .vpand l d r m => some ⟨_, PackedRead.symbol (m := m) (.vand l d r)⟩
  | .vbinSym .vpandn l d r m => some ⟨_, PackedRead.symbol (m := m) (.vandn l d r)⟩
  | .vbinSym .vpshufb l d r m => some ⟨_, PackedRead.symbol (m := m) (.vshuffle l d r)⟩
  | .xload .movdqa r (.sym m) =>
    some ⟨.avx .W64 .W128 (.movdqa (.avx (x r)) (.mem (rip offset))), m, rfl, by
      intro _ base p s t e link
      apply Edge.access (.movdqa r _)
      intro k _ h
      apply movdqaRead h e
      simpa only [rip, relative_eq, Int64.toBitVec_ofBitVec, Linked] using link⟩
  | .vmovdqaLoad l r (.sym m) =>
    some ⟨.avx .W64 (wide l) (.vmovdqa (.avx (v l r)) (.mem (rip offset))), m, rfl, by
      intro _ base p s t e link
      apply Edge.access (.vmovdqa l r _)
      intro k _ h
      apply vmovdqaRead h e
      simpa only [rip, relative_eq, Int64.toBitVec_ofBitVec, Linked] using link⟩
  | _ => none

/-- info: 'Rind.X86_64.Ground.translateLoad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms translateLoad

omit [Kraken.Labels] in
/-- VG exposes the offset for table operands. Equal public symbol
addresses turn equal offsets into equal physical reads. -/
theorem table_address {s u : Cpu} (m : MemOp) (name : String)
    (first : s.gpr m.base = s.syms name) (second : u.gpr m.base = u.syms name)
    (publicBase : s.syms name = u.syms name)
    (same : s.ea m - s.gpr m.base = u.ea m - u.gpr m.base) :
    s.ea m = u.ea m := by
  rw [first, second, publicBase] at same
  simpa using congrArg (· + u.syms name) same

end Rind.X86_64.Ground
