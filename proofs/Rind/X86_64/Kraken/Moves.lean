module
public import Rind.X86_64.Kraken.Alu
public import Rind.X86_64.Kraken.Memory
public import Rind.X86_64.Kraken.Evex

@[expose] public section
namespace Rind.X86_64.Ground
theorem readBits {n} (v : BitVec n) (w : Nat) :
    BitVec.ofInt w (Int.ofNat v.toNat) = v.setWidth w := by
  change BitVec.ofInt w (↑v.toNat) = _
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]

/-- Memory forms, indexed by the source instruction and Kraken AST. -/
inductive Move (m : MemOp) (a : AddrExpr) : VG.X86_64.Instr → _root_.Instr → Prop
  | load (d : Gpr) : Move m a (.mov d (.mem m))
      (.regular .W64 .W64 (.mov (.reg (g d)) (.mem a)))
  | load32 (d : Gpr) : Move m a (.mov32 d (.mem m))
      (.regular .W64 .W32 (.mov (.reg (g d .W32)) (.mem a)))
  | load8 (d : Gpr) : Move m a (.movzx8 d m)
      (.regular .W64 .W32 (.movzx (.reg (g d .W32)) (.mem (w := .W8) a)))
  | load16 (d : Gpr) : Move m a (.movzx16 d m)
      (.regular .W64 .W32 (.movzx (.reg (g d .W32)) (.mem (w := .W16) a)))
  | loadX (d : Xmm) : Move m a (.movdquLoad d m)
      (.avx .W64 .W128 (.movdqu (.avx (x d)) (.mem a)))
  | loadV (d : Xmm) : Move m a (.vmovdquLoad .l128 d m)
      (.avx .W64 .W128 (.vmovdqu (.avx (x d)) (.mem a)))
  | loadY (d : Xmm) : Move m a (.vmovdquLoad .l256 d m)
      (.avx .W64 .W256 (.vmovdqu (.avx (y d)) (.mem a)))
  | store (r : Gpr) : Move m a (.store m r)
      (.regular .W64 .W64 (.mov (.mem a) (.reg (g r))))
  | store32 (r : Gpr) : Move m a (.store32 m r)
      (.regular .W64 .W32 (.mov (.mem a) (.reg (g r .W32))))
  | store8 (r : Gpr) : Move m a (.store8 m r)
      (.regular .W64 .W8 (.mov (.mem a) (.reg (g r .W8))))
  | store16 (r : Gpr) : Move m a (.store16 m r)
      (.regular .W64 .W16 (.mov (.mem a) (.reg (g r .W16))))
  | storeX (r : Xmm) : Move m a (.movdquStore m r)
      (.avx .W64 .W128 (.movdqu (.mem a) (.avx (x r))))
  | storeV (r : Xmm) : Move m a (.vmovdquStore .l128 m r)
      (.avx .W64 .W128 (.vmovdqu (.mem a) (.avx (x r))))
  | storeY (r : Xmm) : Move m a (.vmovdquStore .l256 m r)
      (.avx .W64 .W256 (.vmovdqu (.mem a) (.avx (y r))))
  | loadZ (d : Xmm) : Move m a (.vmovdqu32Load d m)
      (.avx .W64 .W512 (.vmovdqu32 (.avx (z d)) (.mem a)))
  | storeZ (r : Xmm) : Move m a (.vmovdqu32Store m r)
      (.avx .W64 .W512 (.vmovdqu32 (.mem a) (.avx (z r))))

/-! RindIsa's extension instructions have their own state wrapper. Keep these
forms separate from VG-backed moves so the translator cannot accidentally
erase the stack and opmask state. -/
inductive IsaMove (m : MemOp) (a : AddrExpr) : Rind.X86_64.Instr → _root_.Instr → Prop
  | movupsLoad (d : Xmm) : IsaMove m a (.ps (.movdquLoad d m))
      (.avx .W64 .W128 (.movups (.avx (x d)) (.mem a)))
  | movupsStore (r : Xmm) : IsaMove m a (.ps (.movdquStore m r))
      (.avx .W64 .W128 (.movups (.mem a) (.avx (x r))))
  | vmovdStore (r : Xmm) : IsaMove m a (.vmovdStore m r)
      (.avx .W64 .W128 (.vmovOut .W32 (.mem a) (x r)))
  /-- Kraken has no VMOVHPD, the store of the high quadword. -/
  | vmovqStore (r : Xmm) : IsaMove m a (.vstoreQ false m r)
      (.avx .W64 .W128 (.vmovOut .W64 (.mem a) (x r)))
  | imm (v : BitVec 32) : IsaMove m a (.storeImm m v)
      (.regular .W64 .W64 (.mov (.mem a) (.imm (immediate .W64 v))))

set_option exponentiation.threshold 512 in
theorem Move.access {m : MemOp} {w : Width} {i j}
    (move : Move m (address m w) i j) (hw : w.bytes = m.scale) : Access i j := by
  intro s t k h e _ p
  cases move <;>
    simp only [VG.X86_64.exec, VG.X86_64.readSrc, VG.X86_64.readSrc32,
      VG.X86_64.State.load8, VG.X86_64.State.load16, VG.X86_64.State.load32,
      VG.X86_64.State.load64, VG.X86_64.State.load128, VG.X86_64.State.load256,
      VG.X86_64.State.load512, VG.X86_64.State.store8, VG.X86_64.State.store16,
      VG.X86_64.State.store32, VG.X86_64.State.store64, VG.X86_64.State.store128,
      VG.X86_64.State.store256, VG.X86_64.State.store512] at e <;>
    split at e <;> cases e
  all_goals
    rename_i r hr
    first | have b := h.regions _ _ hr | have b := h.regions.write hr
    refine ⟨s.ea m, rfl, ?_⟩
    simp only [run, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
      AvxOperation.interp, AvxRegOrMem.interp, MachineData.loadAvx, MachineData.storeAvx,
      MachineData.setAvxLegacy, MachineData.setAvx, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      h.ea m w hw p, h.read, h.readX, h.readY, h.readZ, MachineData.load, MachineData.store,
      MachineData.set, Width.bytes, AvxWidth.bytes, BitVec.zeroExtend, BitVec.setWidth_eq,
      h.bytes.load b, readBits]
    first
    | apply transfer (.inr rfl) b.bound
      refine ⟨rfl, rfl, Extends.store _ _ _ _, { h.toRelated with }, ?_,
        h.regions.mono (Extends.store _ _ _ _)⟩
      apply h.bytes.store
      decide
    | apply transfer (.inl rfl) b.bound
      refine ⟨rfl, rfl, fun _ => id, ?_, h.bytes, h.regions⟩
  all_goals try first
    | exact h.write r _
    | exact h.writeX r _
    | exact h.writeV r _ 0 .l128
  case load8 =>
    have one : s.mem.read (s.ea m) 1 = s.mem (s.ea m) := by
      simp [VG.Mem.read]
      exact BitVec.zero_width_append _ _
    rw [one]
    exact h.write r _
  case loadY =>
    let v := s.mem.readW (s.ea m) 256
    have wr := h.writeV r (v.extractLsb' 0 128) (v.extractLsb' 128 128) .l256
    dsimp only at wr
    rw [BitVec.extractLsb'_append_extractLsb'] at wr
    exact wr
  case loadZ =>
    let v := s.mem.readW (s.ea m) 512
    have wr := h.setZ r (v.extractLsb' 0 128) (v.extractLsb' 128 128) (v.extractLsb' 256 128)
      (v.extractLsb' 384 128)
    rw [quad_extract] at wr
    exact wr

open VG.X86_64 (VReg)

inductive EvMove (m : MemOp) (a : AddrExpr) : VG.X86_64.Instr → _root_.Instr → Prop
  | load (d : VReg) : EvMove m a (.evLoad d m)
      (.avx .W64 .W256 (.vmovdqu (.avx (.ymm (vreg d))) (.mem a)))
  | store (r : VReg) : EvMove m a (.evStore m r)
      (.avx .W64 .W256 (.vmovdqu (.mem a) (.avx (.ymm (vreg r)))))
  | loadZ (d : VReg) : EvMove m a (.e5Load d m)
      (.avx .W64 .W512 (.vmovdqu (.avx (.zmm (vreg d))) (.mem a)))
  | storeZ (r : VReg) : EvMove m a (.e5Store m r)
      (.avx .W64 .W512 (.vmovdqu (.mem a) (.avx (.zmm (vreg r)))))
  | insert (d r : VReg) (n : BitVec 8) : EvMove m a (.e5InsertLoad d r m n)
      (.avx .W64 .W512 (.vinserti64x4 (.avx (.zmm (vreg d))) (.avx (.zmm (vreg r)))
        (.mem a) (imm8 n)))

private theorem Matches.setVy {s : Cpu} {k : MachineData} (h : Matches s k)
    (r : VReg) (v : BitVec 256) :
    Matches (s.setVy r v) (k.setAvxReg (.ymm (vreg r)) v) := by
  have rel := h.toRelated.setVy r v
  cases r <;> exact ⟨rel, h.bytes, h.regions⟩

private theorem Matches.setVzWhole {s : Cpu} {k : MachineData} (h : Matches s k)
    (r : VReg) (v : BitVec 512) :
    Matches (s.setVz r (v.extractLsb' 0 128) (v.extractLsb' 128 128)
      (v.extractLsb' 256 128) (v.extractLsb' 384 128)) (k.setAvxReg (.zmm (vreg r)) v) := by
  have rel := h.toRelated.setVzWhole r v
  cases r <;> exact ⟨rel, h.bytes, h.regions⟩

set_option exponentiation.threshold 512 in
theorem EvMove.access {m : MemOp} {w : Width} {i j}
    (move : EvMove m (address m w) i j) (hw : w.bytes = m.scale) : Access i j := by
  intro s t k h e _ p
  cases move <;>
    simp only [VG.X86_64.exec, VG.X86_64.State.load256, VG.X86_64.State.store256,
      VG.X86_64.State.load512, VG.X86_64.State.store512] at e <;>
    split at e <;> cases e
  all_goals
    rename_i r hr
    first | have b := h.regions _ _ hr | have b := h.regions.write hr
    refine ⟨s.ea m, rfl, ?_⟩
    simp only [run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
      MachineData.loadAvx, MachineData.storeAvx, MachineData.setAvx,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, h.ea m w hw p,
      AvxWidth.bytes, BitVec.zeroExtend, BitVec.setWidth_eq, h.bytes.load b, readBits,
      h.readVy, h.readVz, imm8_bits, ← quad_append]
    first
    | apply transfer (.inr rfl) b.bound
      refine ⟨rfl, rfl, Extends.store _ _ _ _, { h.toRelated with }, ?_,
        h.regions.mono (Extends.store _ _ _ _)⟩
      apply h.bytes.store
      decide
    | apply transfer (.inl rfl) b.bound
      refine ⟨rfl, rfl, fun _ => id, ?_⟩
  case load => exact h.setVy r _
  case loadZ => exact h.setVzWhole r _
  case insert d src =>
    rw [quad_insert (s.vz src)]
    cases d <;> exact ⟨h.toRelated.setVz _ _ _ _ _, h.bytes, h.regions⟩

/-! Aligned moves keep the alignment check explicit. VG returns no state for an
unaligned address, while Kraken reports the corresponding alignment fault. -/

inductive AlignedExtension (m : MemOp) (a : AddrExpr) : Rind.X86_64.Instr → _root_.Instr → Prop
  | load (d : Xmm) : AlignedExtension m a (.movdqaLoad d m)
      (.avx .W64 .W128 (.movdqa (.avx (x d)) (.mem a)))
  | xload (d : Xmm) : AlignedExtension m a (.xload .movdqa d (.op m))
      (.avx .W64 .W128 (.movdqa (.avx (x d)) (.mem a)))
  | store (r : Xmm) : AlignedExtension m a (.movdqaStore m r)
      (.avx .W64 .W128 (.movdqa (.mem a) (.avx (x r))))
  | loadV (l : VG.X86_64.VLen) (d : Xmm) : AlignedExtension m a (.vmovdqaLoad l d (.op m))
      (.avx .W64 (wide l) (.vmovdqa (.avx (v l d)) (.mem a)))
  | storeV (l : VG.X86_64.VLen) (r : Xmm) : AlignedExtension m a (.vmovdqaStore l m r)
      (.avx .W64 (wide l) (.vmovdqa (.mem a) (.avx (v l r))))

def Result (k : MachineData) (t : State) (pc : Int64) (out : MachineState) : Prop :=
  out.pc = pc ∧ out.data.df = k.df ∧ Extends k.dmem out.data.dmem ∧ Matches t.vg out.data

def ExtensionAccess (i : Rind.X86_64.Instr) (j : _root_.Instr) : Prop :=
  ∀ ⦃s t : Rind.X86_64.State⦄ ⦃k⦄, Matches s.vg k → Rind.X86_64.exec i s = some t →
    ∀ [Kraken.Labels] (p : Std.Rco Int64), ∃ a, Rind.X86_64.addrs i s = [a] ∧
      Transfer p (run j k p) a (Result k t p.upper)

set_option exponentiation.threshold 512 in
theorem IsaMove.access {m : MemOp} {w : Width} {i j}
    (move : IsaMove m (address m w) i j) (hw : w.bytes = m.scale) :
    ExtensionAccess i j := by
  intro s t k h e _ p
  cases move with
  | imm v =>
    simp only [Rind.X86_64.exec, VG.X86_64.State.store64] at e
    split at e <;> cases e
    rename_i hr
    have b := h.regions.write hr
    refine ⟨s.vg.ea m, rfl, ?_⟩
    simp only [run, Instr.interp, Operation.interp, Operand.interp, MachineData.set,
      MachineData.store, h.ea m w hw p, immediate, ConstExpr.interp!, ↓reduceIte,
      Int64.toBitVec_ofBitVec, BitVec.truncate, Width.bytes, BitVec.zeroExtend,
      BitVec.setWidth_eq, h.bytes.load b]
    apply transfer (.inr rfl) b.bound
    exact ⟨rfl, rfl, Extends.store _ _ _ _, { h.toRelated with }, h.bytes.store _ (n := 8) (by decide) _,
      h.regions.mono (Extends.store _ _ _ _)⟩
  | vmovqStore r =>
    simp only [Rind.X86_64.exec, VG.X86_64.State.store64] at e
    split at e <;> cases e
    rename_i hr
    have b := h.regions.write hr
    refine ⟨s.vg.ea m, rfl, ?_⟩
    simp only [run, Instr.interp, AvxOperation.interp, MachineData.set, MachineData.store,
      h.ea m w hw p, Width.bytes, BitVec.zeroExtend, BitVec.setWidth_eq, h.readX, h.bytes.load b]
    apply transfer (.inr rfl) b.bound
    exact ⟨rfl, rfl, Extends.store _ _ _ _, { h.toRelated with }, h.bytes.store _ (n := 8) (by decide) _,
      h.regions.mono (Extends.store _ _ _ _)⟩
  -- Kraken gives legacy MOVUPS and MOVDQU the same unaligned memory
  -- semantics. The witness still names the instruction encoded by .ps.
  | movupsLoad d =>
    simp only [Rind.X86_64.exec, Option.map_eq_some_iff] at e
    obtain ⟨g, hg, rfl⟩ := e
    exact (Move.loadX (m := m) (a := address m w) d).access hw h hg p
  | movupsStore r =>
    simp only [Rind.X86_64.exec, Option.map_eq_some_iff] at e
    obtain ⟨g, hg, rfl⟩ := e
    exact (Move.storeX (m := m) (a := address m w) r).access hw h hg p
  | vmovdStore r =>
    simp only [Rind.X86_64.exec, VG.X86_64.State.store32] at e
    split at e <;> cases e
    rename_i hr
    have b := h.regions.write hr
    refine ⟨s.vg.ea m, rfl, ?_⟩
    simp only [run, Instr.interp, AvxOperation.interp, RegOrMem.interp, MachineData.set]
    rw [h.ea m w hw p]
    simp only [MachineData.storeAvx, MachineData.store, Width.bytes, AvxWidth.bytes,
      BitVec.zeroExtend, BitVec.setWidth_eq, h.readX, readBits]
    have hb := h.bytes.load b
    rw [hb]
    apply transfer (.inr rfl) b.bound
    refine ⟨rfl, rfl, Extends.store _ _ _ _, { h.toRelated with }, ?_,
      h.regions.mono (Extends.store _ _ _ _)⟩
    apply h.bytes.store
    decide

/-- The effective address can come from a register operand or a linked RIP displacement. -/
theorem movdqaRead [Kraken.Labels] {s t : State} {k : MachineData} {d : Xmm} {m : Mem}
    {a : AddrExpr} {p : Std.Rco Int64} (h : Matches s.vg k)
    (e : exec (.xload .movdqa d m) s = some t)
    (ea : a.interp (address_size := ⟨.W64⟩) k.regs p = m.ea s.vg) :
    Transfer p (run (.avx .W64 .W128 (.movdqa (.avx (x d)) (.mem a))) k p)
      (m.ea s.vg) (Result k t p.upper) := by
  simp only [exec, VG.X86_64.XBinOp.eval, VG.X86_64.State.load128] at e
  split at e <;> try contradiction
  rename_i aligned
  split at e <;> cases e
  rename_i hr
  have b := h.regions _ _ hr
  simp only [run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.loadAvx,
    MachineData.setAvxLegacy, Bool.true_and, isAligned, aligned, ea, AvxWidth.bytes,
    BitVec.zeroExtend, BitVec.setWidth_eq, h.bytes.load b, readBits]
  apply transfer (.inl rfl) b.bound
  exact ⟨rfl, rfl, fun _ => id, h.toRelated.writeX d _, h.bytes, h.regions⟩

set_option exponentiation.threshold 512 in
/-- VEX loads clear the lanes above the loaded width. -/
theorem vmovdqaRead [Kraken.Labels] {s t : State} {k : MachineData} {d : Xmm} {m : Mem}
    {l : VG.X86_64.VLen} {a : AddrExpr} {p : Std.Rco Int64} (h : Matches s.vg k)
    (e : exec (.vmovdqaLoad l d m) s = some t)
    (ea : a.interp (address_size := ⟨.W64⟩) k.regs p = m.ea s.vg) :
    Transfer p (run (.avx .W64 (wide l) (.vmovdqa (.avx (v l d)) (.mem a))) k p)
      (m.ea s.vg) (Result k t p.upper) := by
  cases l <;> simp only [exec, VG.X86_64.State.load128, VG.X86_64.State.load256] at e
  all_goals
    split at e <;> try contradiction
    rename_i aligned
    split at e <;> cases e
    rename_i hr
    have b := h.regions _ _ hr
    simp only [run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.loadAvx,
      MachineData.setAvx, Bool.true_and, isAligned, aligned, ea, AvxWidth.bytes,
      BitVec.zeroExtend, BitVec.setWidth_eq, h.bytes.load b, readBits]
    apply transfer (.inl rfl) b.bound
    refine ⟨rfl, rfl, fun _ => id, ?_⟩
  · exact ⟨h.toRelated.setV .l128 d _ 0, h.bytes, h.regions⟩
  · let bits := s.vg.mem.readW (m.ea s.vg) 256
    have full : bits.extractLsb' 128 128 ++ bits.extractLsb' 0 128 = bits :=
      BitVec.extractLsb'_append_extractLsb'
    have rel := h.toRelated.setV .l256 d (bits.extractLsb' 0 128) (bits.extractLsb' 128 128)
    simp only [join, full] at rel
    exact ⟨rel, h.bytes, h.regions⟩

set_option exponentiation.threshold 512 in
theorem AlignedExtension.access {m : MemOp} {w : Width} {i j}
    (move : AlignedExtension m (address m w) i j) (hw : w.bytes = m.scale) : ExtensionAccess i j := by
  intro s t k h e _ p
  cases move with
  | xload d | load d =>
    exact ⟨_, rfl, movdqaRead (m := .op m) (d := d) h e (h.ea m w hw p)⟩
  | loadV l d =>
    exact ⟨_, rfl, vmovdqaRead (m := .op m) h e (h.ea m w hw p)⟩
  | store r =>
    by_cases aligned : (s.vg.ea m).toNat % 16 = 0
    ·
      have e' : Option.map (fun g => { s with vg := g })
          (s.vg.store128 (s.vg.ea m) (s.vg.xmm r)) = some t := by
        simpa [Rind.X86_64.exec, aligned] using e
      have e'' := Option.map_eq_some_iff.mp e'
      rcases e'' with ⟨g, hg, ht⟩
      simp only [VG.X86_64.State.store128] at hg
      split at hg
      · cases hg; rw [← ht]
        rename_i hr
        have b := h.regions.write hr
        refine ⟨s.vg.ea m, rfl, ?_⟩
        simp only [run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
          MachineData.loadAvx, MachineData.storeAvx, MachineData.setAvx, MachineData.setAvxLegacy,
          Bool.false_and, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isAligned, beq_iff_eq, aligned,
          h.ea m w hw p,
          AvxWidth.bytes, BitVec.zeroExtend, BitVec.setWidth_eq, h.bytes.load b, readBits,
          h.readX, h.readV]
        apply transfer (.inr rfl) b.bound
        refine ⟨rfl, rfl, Extends.store _ _ _ _, { h.toRelated with }, ?_,
          h.regions.mono (Extends.store _ _ _ _)⟩
        apply h.bytes.store
        decide
      · contradiction
    · simp [Rind.X86_64.exec, aligned] at e
  | storeV l r =>
    cases l with
    | l128 =>
      let a := s.vg.ea m
      by_cases aligned : a.toNat % 16 = 0
      · have e' : Option.map (fun g => { s with vg := g })
            (s.vg.store128 a (s.vg.xmm r)) = some t := by
          simpa [Rind.X86_64.exec, a, aligned] using e
        have e'' := Option.map_eq_some_iff.mp e'
        rcases e'' with ⟨g, hg, ht⟩
        have aligned'' : (s.vg.ea m).toNat % 16 = 0 := by simpa [a] using aligned
        have aligned' : (a.toNat % 16 == 0) = true := beq_iff_eq.mpr aligned
        simp only [VG.X86_64.State.store128] at hg
        split at hg
        · cases hg; rw [← ht]
          rename_i hr
          have b := h.regions.write hr
          have b' : Backed k.dmem (s.vg.ea m) 16 := by simpa [a] using b
          refine ⟨a, rfl, ?_⟩
          dsimp [a]
          simp only [run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
            MachineData.loadAvx, MachineData.storeAvx, MachineData.setAvx, MachineData.setAvxLegacy,
            Bool.false_and, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isAligned, beq_iff_eq, aligned'',
            h.ea m w hw p, AvxWidth.bytes, BitVec.zeroExtend, BitVec.setWidth_eq,
            h.bytes.load b', readBits, h.readX, h.readV]
          apply transfer (p := p) (a := s.vg.ea m) (n := 16) (.inr rfl) b'.bound
          refine ⟨rfl, rfl, Extends.store _ _ _ _, { h.toRelated with }, ?_,
            h.regions.mono (Extends.store _ _ _ _)⟩
          apply h.bytes.store
          decide
        · contradiction
      · simp [Rind.X86_64.exec, a, aligned] at e
    | l256 =>
      let a := s.vg.ea m
      by_cases aligned : a.toNat % 32 = 0
      · have e' : Option.map (fun g => { s with vg := g })
            (s.vg.store256 a (s.vg.ymm r)) = some t := by
          simpa [Rind.X86_64.exec, a, aligned] using e
        have e'' := Option.map_eq_some_iff.mp e'
        rcases e'' with ⟨g, hg, ht⟩
        have aligned'' : (s.vg.ea m).toNat % 32 = 0 := by simpa [a] using aligned
        have aligned' : (a.toNat % 32 == 0) = true := beq_iff_eq.mpr aligned
        simp only [VG.X86_64.State.store256] at hg
        split at hg
        · cases hg; rw [← ht]
          rename_i hr
          have b := h.regions.write hr
          have b' : Backed k.dmem (s.vg.ea m) 32 := by simpa [a] using b
          refine ⟨a, rfl, ?_⟩
          dsimp [a]
          simp only [run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
            MachineData.loadAvx, MachineData.storeAvx, MachineData.setAvx, MachineData.setAvxLegacy,
            Bool.false_and, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isAligned, beq_iff_eq, aligned'',
            h.ea m w hw p, AvxWidth.bytes, BitVec.zeroExtend, BitVec.setWidth_eq,
            h.bytes.load b', readBits, h.readX, h.readV]
          apply transfer (p := p) (a := s.vg.ea m) (n := 32) (.inr rfl) b'.bound
          refine ⟨rfl, rfl, Extends.store _ _ _ _, { h.toRelated with }, ?_,
            h.regions.mono (Extends.store _ _ _ _)⟩
          apply h.bytes.store
          decide
        · contradiction
      · simp [Rind.X86_64.exec, a, aligned] at e
end Rind.X86_64.Ground
