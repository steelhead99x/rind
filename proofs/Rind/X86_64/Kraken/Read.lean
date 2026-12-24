module
public import Rind.X86_64.Kraken.Moves
public import Rind.X86_64.Kraken.Alu
public import Rind.X86_64.Kraken.Adx
public import Rind.X86_64.Kraken.Cmov
public import Rind.X86_64.Kraken.Multiply

@[expose] public section
namespace Rind.X86_64.Ground

open VG.X86_64 (AluOp)

/-- TEST encodes the memory operand first, all other forms write or
compare the register on the left. -/
def aluMem (op : AluOp) (w : Width) (d : Gpr) (a : AddrExpr) : _root_.Instr :=
  match op with
  | .test => .regular .W64 w (.test (.mem a) (.reg (g d w)))
  | _ => aluOp op w d (.mem a)

theorem aluRead (wide : Bool) (op : AluOp) (d : Gpr) (m : MemOp) (scale : Width)
    (hs : scale.bytes = m.scale) :
    Access (if wide then .alu op d (.mem m) else .alu32 op d (.mem m))
      (aluMem op (if wide then .W64 else .W32) d (address m scale)) := by
  intro s t k h e _ p
  let n := if wide then 8 else 4
  let w := 8 * n
  have hw : w = 32 ∨ w = 64 := by cases wide <;> decide
  let a := (s.gpr d).setWidth w
  let b := s.mem.read (s.ea m) n
  have fadd := addFlags hw a b false
  have fsub := subFlags hw a b false
  simp [Bool.toNat] at fadd fsub
  cases wide <;> simp only [↓reduceIte, Bool.false_eq_true, VG.X86_64.exec, VG.X86_64.execAlu,
    VG.X86_64.execAlu32, VG.X86_64.readSrc, VG.X86_64.readSrc32, VG.X86_64.State.load64,
    VG.X86_64.State.load32] at e ⊢
  all_goals
    split at e <;> try contradiction
    rename_i rd
    have mapped := h.regions _ _ rd
    cases op <;> simp only [Option.bind_some, Option.some.injEq, Option.map_eq_some_iff] at e
    all_goals
      try obtain ⟨c, hc, e⟩ := e
          have carry := h.cf c hc
          have fadc := addFlags hw a b c
          have fsbb := subFlags hw a b c
      subst t
      refine ⟨s.ea m, rfl, ?_⟩
      simp only [run, aluMem, aluOp, Instr.interp, Operation.interp, Operand.interp,
        RegOrMem.interp, MachineData.set, MachineData.load, h.ea m scale hs p, h.read,
        Width.bytes, BitVec.zeroExtend, BitVec.setWidth_eq, h.bytes.load mapped, readBits]
      apply transferWith (.inl rfl) mapped.bound
      try apply Accesses.flag; intro af
      apply Accesses.done
      refine ⟨rfl, rfl, fun _ => id, ?_, h.bytes, h.regions⟩
      dsimp only
      try rw [carry]
      try erw [BitVec.add_comm b a, Int.add_comm b.unsigned a.unsigned, Int.add_comm b.signed a.signed]
      try erw [BitVec.and_comm b a]
      try erw [fadd.1, fadd.2]
      try erw [fsub.1, fsub.2]
      try erw [fadc.1, fadc.2]
      try erw [fsbb.1, fsbb.2]
      try rw [← BitVec.ofNat_toNat (x := BitVec.ofBool c), BitVec.toNat_ofBool]
      try first | apply Related.write32 | apply Related.write
      apply h.flags

inductive Read (m : MemOp) (a : AddrExpr) : VG.X86_64.Instr → _root_.Instr → Prop
  | alu (op : AluOp) (d : Gpr) : Read m a (.alu op d (.mem m)) (aluMem op .W64 d a)
  | alu32 (op : AluOp) (d : Gpr) : Read m a (.alu32 op d (.mem m)) (aluMem op .W32 d a)
  | adcx (d : Gpr) : Read m a (.adcx d (.mem m)) (.regular .W64 .W64 (.adcx (g d) (.mem a)))
  | adox (d : Gpr) : Read m a (.adox d (.mem m)) (.regular .W64 .W64 (.adox (g d) (.mem a)))
  | mulx (hi lo : Gpr) : Read m a (.mulx hi lo (.mem m))
      (.regular .W64 .W64 (.mulx (g hi) (g lo) (.mem a)))
  | cmov (c : VG.X86_64.Cond) (d : Gpr) : Read m a (.cmov c d (.mem m))
      (.regular .W64 .W64 (.cmovcc (vgCC c) (g d) (.mem a)))
  | vmovq (d : Xmm) : Read m a (.vmovqLoad d m)
      (.avx .W64 .W128 (.vmovIn .W64 (x d) (.mem a)))

theorem Read.access {m : MemOp} {w : Width} {i j}
    (form : Read m (address m w) i j) (hw : w.bytes = m.scale) : Access i j := by
  cases form with
  | alu op d => exact aluRead true op d m w hw
  | alu32 op d => exact aluRead false op d m w hw
  | _ =>
    intro s t k h e _ p
    simp only [VG.X86_64.exec, VG.X86_64.execAdcx, VG.X86_64.execAdox, VG.X86_64.execMulx,
      VG.X86_64.execCmov, VG.X86_64.readSrc, VG.X86_64.State.load64] at e
    split at e <;> try contradiction
    rename_i rd
    have b := h.regions _ _ rd
    simp only [Option.bind_some, Option.map_some, Option.some.injEq, Option.map_eq_some_iff] at e
    try obtain ⟨c, hc, e⟩ := e
    try subst t
    refine ⟨s.ea m, rfl, ?_⟩
    simp only [run, Instr.interp, Operation.interp, AvxOperation.interp, RegOrMem.interp,
      Reg.interp, h.ea m w hw p, h.read64, MachineData.load, Width.bytes, BitVec.zeroExtend,
      BitVec.setWidth_eq, h.bytes.load b, readBits]
    apply transfer (.inl rfl) b.bound
    try have ok := h.vgCC _ _ hc
        rw [ok]
        cases c
    all_goals
      refine ⟨rfl, rfl, fun _ => id, ?_, h.bytes, h.regions⟩
      try dsimp only
      first
      | rw [h.cf _ hc]; exact h.adcx _ _ c
      | rw [h.of _ hc]; exact h.adox _ _ c
      | exact h.write _ _
      | exact h.same _
      | have rdx : k.regs.get (.low .rdx .W64) = s.gpr .rdx := h.read64 .rdx
        simp only [rdx, BitVec.unsigned, Int.shiftRight_eq_div_pow, ← Int.natCast_mul,
          ← Int.natCast_ediv, BitVec.ofInt_natCast, Nat.mul_comm _ (s.gpr .rdx).toNat]
        exact (h.write _ _).write _ _
      | rw [BitVec.setWidth_eq_append (by decide)]
        exact h.writeV _ _ 0 .l128

open VG.X86_64 (VBinOp VLen)

/-- VG represents a VEX memory source by a base register. RindIsa adds
the corresponding RIP-relative form. -/
def vbinRead (op : VBinOp) (l : VLen) (d r : Xmm) : Mem → Instr
  | .op m => .vg (.vbinLoad op l d r m)
  | .sym m => .vbinSym op l d r m

/-- Legacy SSE reads the destination before writing it. VEX reads a
separate first source, which may alias the destination. -/
inductive PackedRead (m : Mem) (a : AddrExpr) : Instr → _root_.Instr → Prop
  | add (d : Xmm) : PackedRead m a (.xload .paddd d m)
      (.avx .W64 .W128 (.padd .W32 (.avx (x d)) (.mem a)))
  | addW (d : Xmm) : PackedRead m a (.xload .paddw d m)
      (.avx .W64 .W128 (.padd .W16 (.avx (x d)) (.mem a)))
  | xor (d : Xmm) : PackedRead m a (.xload .pxor d m)
      (.avx .W64 .W128 (.pxor (.avx (x d)) (.mem a)))
  | or (d : Xmm) : PackedRead m a (.xload .por d m)
      (.avx .W64 .W128 (.por (.avx (x d)) (.mem a)))
  | and (d : Xmm) : PackedRead m a (.xload .pand d m)
      (.avx .W64 .W128 (.pand (.avx (x d)) (.mem a)))
  | andn (d : Xmm) : PackedRead m a (.xload .pandn d m)
      (.avx .W64 .W128 (.pandn (.avx (x d)) (.mem a)))
  | shuffle (d : Xmm) : PackedRead m a (.xload .pshufb d m)
      (.avx .W64 .W128 (.pshufb (.avx (x d)) (.mem a)))
  | vadd (l : VLen) (d r : Xmm) : PackedRead m a (vbinRead .vpaddd l d r m)
      (.avx .W64 (wide l) (.vpadd .W32 (.avx (v l d)) (.avx (v l r)) (.mem a)))
  | vaddQ (l : VLen) (d r : Xmm) : PackedRead m a (vbinRead .vpaddq l d r m)
      (.avx .W64 (wide l) (.vpadd .W64 (.avx (v l d)) (.avx (v l r)) (.mem a)))
  | vaddW (l : VLen) (d r : Xmm) : PackedRead m a (vbinRead .vpaddw l d r m)
      (.avx .W64 (wide l) (.vpadd .W16 (.avx (v l d)) (.avx (v l r)) (.mem a)))
  | vxor (l : VLen) (d r : Xmm) : PackedRead m a (vbinRead .vpxor l d r m)
      (.avx .W64 (wide l) (.vpxor (.avx (v l d)) (.avx (v l r)) (.mem a)))
  | vor (l : VLen) (d r : Xmm) : PackedRead m a (vbinRead .vpor l d r m)
      (.avx .W64 (wide l) (.vpor (.avx (v l d)) (.avx (v l r)) (.mem a)))
  | vand (l : VLen) (d r : Xmm) : PackedRead m a (vbinRead .vpand l d r m)
      (.avx .W64 (wide l) (.vpand (.avx (v l d)) (.avx (v l r)) (.mem a)))
  | vandn (l : VLen) (d r : Xmm) : PackedRead m a (vbinRead .vpandn l d r m)
      (.avx .W64 (wide l) (.vpandn (.avx (v l d)) (.avx (v l r)) (.mem a)))
  | vshuffle (l : VLen) (d r : Xmm) : PackedRead m a (vbinRead .vpshufb l d r m)
      (.avx .W64 (wide l) (.vpshufb (.avx (v l d)) (.avx (v l r)) (.mem a)))

theorem PackedRead.addrs {m a i j} (f : PackedRead m a i j) (s : State) :
    addrs i s = [m.ea s.vg] := by
  cases f <;> cases m <;> rfl

private theorem addMemory (a b : BitVec 256) :
    BitVec.packedBinOp (simdW := .W256) Width.W32.toLaneWidth (· + ·) a b =
      join .l256 (VG.X86_64.XBinOp.paddd.eval (a.extractLsb' 0 128) (b.extractLsb' 0 128))
        (VG.X86_64.XBinOp.paddd.eval (a.extractLsb' 128 128) (b.extractLsb' 128 128)) := by
  have lanes (u : BitVec 256) : join .l256 (u.extractLsb' 0 128) (u.extractLsb' 128 128) = u :=
    BitVec.extractLsb'_append_extractLsb'
  rw [← packedAdd, ← packedAdd, ← join_packed .l256 _ (by decide), lanes, lanes]

private theorem shuffleMemory (a b : BitVec 256) :
    a.shuffleBytes b =
      join .l256 (VG.X86_64.XBinOp.pshufb.eval (a.extractLsb' 0 128) (b.extractLsb' 0 128))
        (VG.X86_64.XBinOp.pshufb.eval (a.extractLsb' 128 128) (b.extractLsb' 128 128)) := by
  have lanes (u : BitVec 256) : join .l256 (u.extractLsb' 0 128) (u.extractLsb' 128 128) = u :=
    BitVec.extractLsb'_append_extractLsb'
  rw [← shuffledBytes, ← shuffledBytes, ← join_shuffle, lanes, lanes]

private theorem addQMemory (a b : BitVec 256) :
    BitVec.packedBinOp (simdW := .W256) Width.W64.toLaneWidth (· + ·) a b =
      join .l256 (VG.X86_64.XBinOp.paddq.eval (a.extractLsb' 0 128) (b.extractLsb' 0 128))
        (VG.X86_64.XBinOp.paddq.eval (a.extractLsb' 128 128) (b.extractLsb' 128 128)) := by
  have lanes (u : BitVec 256) : join .l256 (u.extractLsb' 0 128) (u.extractLsb' 128 128) = u :=
    BitVec.extractLsb'_append_extractLsb'
  rw [← packedAddQ, ← packedAddQ, ← join_packed .l256 _ (by decide), lanes, lanes]

private theorem addWMemory (a b : BitVec 256) :
    BitVec.packedBinOp (simdW := .W256) Width.W16.toLaneWidth (· + ·) a b =
      join .l256 (VG.X86_64.XBinOp.paddw.eval (a.extractLsb' 0 128) (b.extractLsb' 0 128))
        (VG.X86_64.XBinOp.paddw.eval (a.extractLsb' 128 128) (b.extractLsb' 128 128)) := by
  have lanes (u : BitVec 256) : join .l256 (u.extractLsb' 0 128) (u.extractLsb' 128 128) = u :=
    BitVec.extractLsb'_append_extractLsb'
  rw [← packedAddW, ← packedAddW, ← join_packed .l256 _ (by decide), lanes, lanes]

private theorem xorMemory (a b : BitVec 256) :
    a ^^^ b = join .l256 (a.extractLsb' 0 128 ^^^ b.extractLsb' 0 128)
      (a.extractLsb' 128 128 ^^^ b.extractLsb' 128 128) := by
  have lanes (u : BitVec 256) : join .l256 (u.extractLsb' 0 128) (u.extractLsb' 128 128) = u :=
    BitVec.extractLsb'_append_extractLsb'
  rw [← join_xor, lanes, lanes]

private theorem orMemory (a b : BitVec 256) :
    a ||| b = join .l256 (a.extractLsb' 0 128 ||| b.extractLsb' 0 128)
      (a.extractLsb' 128 128 ||| b.extractLsb' 128 128) := by
  have lanes (u : BitVec 256) : join .l256 (u.extractLsb' 0 128) (u.extractLsb' 128 128) = u :=
    BitVec.extractLsb'_append_extractLsb'
  rw [← join_or, lanes, lanes]

private theorem andMemory (a b : BitVec 256) :
    a &&& b = join .l256 (a.extractLsb' 0 128 &&& b.extractLsb' 0 128)
      (a.extractLsb' 128 128 &&& b.extractLsb' 128 128) := by
  have lanes (u : BitVec 256) : join .l256 (u.extractLsb' 0 128) (u.extractLsb' 128 128) = u :=
    BitVec.extractLsb'_append_extractLsb'
  rw [← join_and, lanes, lanes]

private theorem andnMemory (a b : BitVec 256) :
    (~~~a &&& b) = join .l256 (~~~a.extractLsb' 0 128 &&& b.extractLsb' 0 128)
      (~~~a.extractLsb' 128 128 &&& b.extractLsb' 128 128) := by
  have lanes (u : BitVec 256) : join .l256 (u.extractLsb' 0 128) (u.extractLsb' 128 128) = u :=
    BitVec.extractLsb'_append_extractLsb'
  rw [← join_and, ← join_not, lanes, lanes]

set_option maxHeartbeats 4000000 in
/-- Only the legacy forms require alignment. In both addressing modes
the same mapped bytes supply the second operand, low lane first. -/
theorem PackedRead.transfer [Kraken.Labels] {m a i j} (f : PackedRead m a i j)
    {s t : State} {k : MachineData} {p : Std.Rco Int64} (h : Matches s.vg k)
    (e : exec i s = some t) (ea : a.interp (address_size := ⟨.W64⟩) k.regs p = m.ea s.vg) :
    Transfer p (run j k p) (m.ea s.vg) (Result k t p.upper) := by
  cases f with
  | add d | addW d | xor d | or d | and d | andn d | shuffle d =>
    simp only [exec, VG.X86_64.State.load128] at e
    split at e <;> try contradiction
    rename_i aligned
    split at e <;> cases e
    rename_i hr
    have b := h.regions _ _ hr
    simp only [run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.loadAvx,
      MachineData.setAvxLegacy, Bool.true_and, isAligned, aligned, ea, AvxWidth.bytes,
      VG.X86_64.XBinOp.eval,
      h.bytes.load b, readBits, h.readX, VG.Mem.readW, Nat.reduceDiv, BitVec.setWidth_eq]
    apply Ground.transfer (.inl rfl) b.bound
    first
    | erw [packedAdd]
    | erw [packedAddW]
    | rw [shuffledBytes]
    | skip
    exact ⟨rfl, rfl, fun _ => id, h.writeX d _, h.bytes, h.regions⟩
  | vadd l d r | vshuffle l d r =>
    cases l <;> cases m <;> simp only [vbinRead, exec, VG.X86_64.exec, Mem.ea] at e ea ⊢
    all_goals
      obtain ⟨_, mapped, rfl⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨_, loaded, rfl⟩ := Option.map_eq_some_iff.mp mapped
      simp only [VG.X86_64.State.load128, VG.X86_64.State.load256] at loaded
      split at loaded <;> cases loaded
      rename_i hr
      have b := h.regions _ _ hr
      simp only [run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.loadAvx,
        MachineData.setAvx, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ea, wide, AvxWidth.bytes,
        h.bytes.load b, readBits, v, h.readX, h.readY, BitVec.setWidth_eq]
      apply Ground.transfer (.inl rfl) b.bound
      refine ⟨rfl, rfl, fun _ => id, ?_, h.bytes, h.regions⟩
      first
      | guard_hyp b : Backed _ _ 16
        first | erw [packedAdd] | erw [shuffledBytes]
        exact h.setV .l128 d _ 0
      | guard_hyp b : Backed _ _ 32
        first | erw [addMemory] | erw [shuffleMemory]
        simp only [VG.X86_64.State.ymm, BitVec.extractLsb'_append_eq_left,
          BitVec.extractLsb'_append_eq_right]
        exact h.setV .l256 d _ _
  | vaddQ l d r =>
    cases l <;> cases m <;> simp only [vbinRead, exec, VG.X86_64.exec, Mem.ea] at e ea ⊢
    all_goals
      obtain ⟨_, mapped, rfl⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨_, loaded, rfl⟩ := Option.map_eq_some_iff.mp mapped
      simp only [VG.X86_64.State.load128, VG.X86_64.State.load256] at loaded
      split at loaded <;> cases loaded
      rename_i hr
      have b := h.regions _ _ hr
      simp only [run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.loadAvx,
        MachineData.setAvx, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ea, wide, AvxWidth.bytes,
        h.bytes.load b, readBits, v, h.readX, h.readY, BitVec.setWidth_eq]
      apply Ground.transfer (.inl rfl) b.bound
      refine ⟨rfl, rfl, fun _ => id, ?_, h.bytes, h.regions⟩
      first
      | erw [packedAddQ]
        exact h.setV .l128 d _ 0
      | erw [addQMemory]
        simp only [VG.X86_64.State.ymm, BitVec.extractLsb'_append_eq_left,
          BitVec.extractLsb'_append_eq_right]
        exact h.setV .l256 d _ _
  | vaddW l d r =>
    cases l <;> cases m <;> simp only [vbinRead, exec, VG.X86_64.exec, Mem.ea] at e ea ⊢
    all_goals
      obtain ⟨_, mapped, rfl⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨_, loaded, rfl⟩ := Option.map_eq_some_iff.mp mapped
      simp only [VG.X86_64.State.load128, VG.X86_64.State.load256] at loaded
      split at loaded <;> cases loaded
      rename_i hr
      have b := h.regions _ _ hr
      simp only [run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.loadAvx,
        MachineData.setAvx, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ea, wide, AvxWidth.bytes,
        h.bytes.load b, readBits, v, h.readX, h.readY, BitVec.setWidth_eq]
      apply Ground.transfer (.inl rfl) b.bound
      refine ⟨rfl, rfl, fun _ => id, ?_, h.bytes, h.regions⟩
      first
      | rw [packedAddW]
        exact h.setV .l128 d _ 0
      | erw [addWMemory]
        simp only [VG.X86_64.State.ymm, BitVec.extractLsb'_append_eq_left,
          BitVec.extractLsb'_append_eq_right]
        exact h.setV .l256 d _ _
  | vxor l d r | vor l d r | vand l d r | vandn l d r =>
    cases l <;> cases m <;> simp only [vbinRead, exec, VG.X86_64.exec, Mem.ea] at e ea ⊢
    all_goals
      obtain ⟨_, mapped, rfl⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨_, loaded, rfl⟩ := Option.map_eq_some_iff.mp mapped
      simp only [VG.X86_64.State.load128, VG.X86_64.State.load256] at loaded
      split at loaded <;> cases loaded
      rename_i hr
      have b := h.regions _ _ hr
      simp only [run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.loadAvx,
        MachineData.setAvx, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ea, wide, AvxWidth.bytes,
        h.bytes.load b, readBits, v, h.readX, h.readY, BitVec.setWidth_eq,
        VG.X86_64.VBinOp.sse, VG.X86_64.XBinOp.eval]
      apply Ground.transfer (.inl rfl) b.bound
      refine ⟨rfl, rfl, fun _ => id, ?_, h.bytes, h.regions⟩
      first
      | exact h.setV .l128 d _ 0
      | simp only [VG.X86_64.State.ymm]
        rw [xorMemory]
        simp only [BitVec.extractLsb'_append_eq_left,
          BitVec.extractLsb'_append_eq_right]
        exact h.setV .l256 d _ _
      | simp only [VG.X86_64.State.ymm]
        rw [orMemory]
        simp only [BitVec.extractLsb'_append_eq_left,
          BitVec.extractLsb'_append_eq_right]
        exact h.setV .l256 d _ _
      | simp only [VG.X86_64.State.ymm]
        rw [andMemory]
        simp only [BitVec.extractLsb'_append_eq_left,
          BitVec.extractLsb'_append_eq_right]
        exact h.setV .l256 d _ _
      | simp only [VG.X86_64.State.ymm]
        rw [andnMemory]
        simp only [BitVec.extractLsb'_append_eq_left,
          BitVec.extractLsb'_append_eq_right]
        exact h.setV .l256 d _ _

end Rind.X86_64.Ground

@[expose] public section
namespace Rind.X86_64.Ground

private theorem setWidth64_low (x : BitVec 64) :
    BitVec.extractLsb' 0 128 (BitVec.setWidth 256 x) = BitVec.setWidth 128 x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  simp [hi, show i < 256 by omega]

private theorem setWidth64_high (x : BitVec 64) :
    BitVec.extractLsb' 128 128 (BitVec.setWidth 256 x) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  simp [hi, show 128 + i < 256 by omega]
  rw [BitVec.getLsbD_of_ge x (128 + i) (by omega)]

inductive IsaRead (m : MemOp) (a : AddrExpr) : Rind.X86_64.Instr → _root_.Instr → Prop
  | vmovq (d : Xmm) : IsaRead m a (.vload .vmovq d m)
      (.avx .W64 .W128 (.vmovIn .W64 (x d) (.mem a)))
  | mul : IsaRead m a (.mulMem m) (.regular .W64 .W64 (.mul (.mem a)))
  | imul (d : Gpr) : IsaRead m a (.imulMem d m)
      (.regular .W64 .W64 (.imul none (.reg (g d)) (.mem a)))
  | cmpZero : IsaRead m a (.cmpByteZero m)
      (.regular .W64 .W8 (.cmp (.mem a) (.imm (immediate .W8 0))))
  | sub8 (d : Gpr) : IsaRead m a (.sub8Mem d m)
      (.regular .W64 .W8 (.sub (.reg (g d .W8)) (.mem a)))
  /-- A forced 32-bit displacement changes only the encoding. -/
  | mulxD32 (hi lo : Gpr) : IsaRead m a (.mulxD32 hi lo m)
      (.regular .W64 .W64 (.mulx (g hi) (g lo) (.mem a)))
  | vmovdquD32 (d : Xmm) : IsaRead m a (.vmovdquLoadD32 d m)
      (.avx .W64 .W256 (.vmovdqu (.avx (y d)) (.mem a)))

theorem Access.lift {i : VG.X86_64.Instr} {i' : Rind.X86_64.Instr} {j} (a : Access i j)
    (step : ∀ s, Rind.X86_64.exec i' s = (VG.X86_64.exec i s.vg).map fun g => { s with vg := g })
    (same : ∀ s, Rind.X86_64.addrs i' s = VG.X86_64.addrs i s.vg) : ExtensionAccess i' j := by
  intro s t k h e _ p
  rw [step, Option.map_eq_some_iff] at e
  obtain ⟨_, e, rfl⟩ := e
  rw [same]
  exact a h e p

/-- A byte write keeps the rest of the register. -/
theorem Related.write8 {s : Cpu} {k : MachineData} (h : Related s k) (r : Gpr) (v : BitVec 8) :
    Related (s.setReg r ((s.gpr r).extractLsb' 8 56 ++ v)) (k.setReg (g r .W8) v) := by
  have rel := h.write r ((s.gpr r).extractLsb' 8 56 ++ v)
  rw [← h.gpr] at rel ⊢
  exact rel

theorem sub8Flags (a b : BitVec 8) :
    ((a - b).unsigned != a.unsigned - b.unsigned) = decide (a < b) ∧
      ((a - b).signed != a.signed - b.signed) = VG.X86_64.subOverflow a b (a - b) := by
  revert a b
  decide +kernel

/-- RindIsa routes the loaded factor through RDX, which the product overwrites. -/
private theorem mulLoaded (s : Cpu) (b : BitVec 64) :
    let hi := BitVec.ofNat 64 ((s.gpr .rax).toNat * b.toNat / 2^64)
    VG.X86_64.execMul .rdx (s.setReg .rdx b) =
      ((s.setFlags (some (hi != 0)) (some (hi != 0)) none none).setReg .rax
        (BitVec.ofNat 64 ((s.gpr .rax).toNat * b.toNat))).setReg .rdx hi := by
  simp only [VG.X86_64.execMul, VG.X86_64.State.setReg, VG.X86_64.State.setFlags]
  congr 1
  funext r
  cases r <;> rfl

set_option exponentiation.threshold 512 in
theorem IsaRead.access {m : MemOp} {w : Width} {i j}
    (form : IsaRead m (address m w) i j) (hw : w.bytes = m.scale) : ExtensionAccess i j := by
  intro s t k h e _ p
  cases form with
  | mulxD32 hi lo =>
    exact ((Read.mulx hi lo).access hw).lift (i' := .mulxD32 hi lo m) (fun _ => rfl) (fun _ => rfl) h e p
  | vmovdquD32 d =>
    exact ((Move.loadY d).access hw).lift (i' := .vmovdquLoadD32 d m) (fun _ => rfl) (fun _ => rfl) h e p
  | cmpZero =>
    simp only [Rind.X86_64.exec, VG.X86_64.State.load8] at e
    split at e <;> cases e
    rename_i hr
    have b := h.regions _ _ hr
    have one : s.vg.mem.read (s.vg.ea m) 1 = s.vg.mem (s.vg.ea m) := by
      simp [VG.Mem.read]
      exact BitVec.zero_width_append _ _
    have fl := sub8Flags (s.vg.mem (s.vg.ea m)) 0
    refine ⟨s.vg.ea m, rfl, ?_⟩
    simp only [run, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
      MachineData.load, Width.bytes, h.ea m w hw p, BitVec.zeroExtend, BitVec.setWidth_eq,
      h.bytes.load b, readBits, immediate, ConstExpr.interp!, reduceCtorEq, ↓reduceIte,
      Int64.toBitVec_ofBitVec, BitVec.truncate]
    apply transfer (.inl rfl) b.bound
    refine ⟨rfl, rfl, fun _ => id, ?_, h.bytes, h.regions⟩
    dsimp only
    erw [one, fl.1, fl.2]
    have none : decide (s.vg.mem (s.vg.ea m) < 0) = false := by simp
    have over : VG.X86_64.subOverflow (s.vg.mem (s.vg.ea m)) 0 (s.vg.mem (s.vg.ea m) - 0) = false := by
      generalize s.vg.mem (s.vg.ea m) = v
      revert v; decide +kernel
    rw [none, over]
    have zero : s.vg.mem (s.vg.ea m) - 0 = s.vg.mem (s.vg.ea m) := by simp
    erw [zero]
    exact h.toRelated.flags _ _ _ _
  | sub8 d =>
    simp only [Rind.X86_64.exec, VG.X86_64.State.load8] at e
    split at e <;> try contradiction
    split at e <;> cases e
    rename_i hr
    have b := h.regions _ _ hr
    have one : s.vg.mem.read (s.vg.ea m) 1 = s.vg.mem (s.vg.ea m) := by
      simp [VG.Mem.read]
      exact BitVec.zero_width_append _ _
    have fl := sub8Flags ((s.vg.gpr d).setWidth 8) (s.vg.mem (s.vg.ea m))
    refine ⟨s.vg.ea m, rfl, ?_⟩
    simp only [run, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
      MachineData.load, MachineData.set, Width.bytes, h.ea m w hw p, h.read, BitVec.zeroExtend,
      BitVec.setWidth_eq, h.bytes.load b, readBits]
    apply transfer (.inl rfl) b.bound
    refine ⟨rfl, rfl, fun _ => id, ?_, h.bytes, h.regions⟩
    dsimp only
    erw [one, fl.1, fl.2]
    exact (h.toRelated.flags _ _ _ _).write8 d _
  | vmovq d =>
    simp only [Rind.X86_64.exec, VLoad.read, VG.X86_64.State.load64] at e
    split at e <;> try contradiction
    rename_i hr
    have b := h.regions _ _ hr
    refine ⟨s.vg.ea m, rfl, ?_⟩
    simp only [run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
      RegOrMem.interp, MachineData.loadAvx, MachineData.load, MachineData.setAvx, Width.bytes, Reg.interp,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, h.ea m w hw p,
      AvxWidth.bytes, BitVec.zeroExtend, BitVec.setWidth_eq, h.bytes.load b,
      readBits]
    apply transfer (.inl rfl) b.bound
    refine ⟨rfl, rfl, fun _ => id, ?_⟩
    simp only [Option.map_eq_some_iff] at e
    rcases e with ⟨a, ⟨a1, ha1, ha⟩, ht⟩
    obtain rfl := Option.some.inj ha1
    subst a
    subst t
    have rel := h.toRelated.setV .l128 d
      ((s.vg.mem.readW (s.vg.ea m) 64).setWidth 128) 0
    refine ⟨?_, h.bytes, h.regions⟩
    simp only [VG.Mem.readW]
    simp only [VG.Mem.readW] at rel
    rw [setWidth64_low, setWidth64_high]
    simpa [join, v, VG.X86_64.State.setV, BitVec.setWidth_eq, h.bytes.load b] using rel
  | mul =>
    simp only [Rind.X86_64.exec, VG.X86_64.State.load64] at e
    split at e <;> try contradiction
    rename_i hr
    have b := h.regions _ _ hr
    simp only [Option.map_some, Option.some.injEq] at e
    subst t
    have rax : k.regs.get (.low .rax .W64) = s.vg.gpr .rax := h.read64 .rax
    refine ⟨s.vg.ea m, rfl, ?_⟩
    simp only [run, Instr.interp, Operation.interp, RegOrMem.interp, MachineData.load,
      Width.bytes, h.ea m w hw p, BitVec.zeroExtend, BitVec.setWidth_eq, h.bytes.load b,
      readBits, rax]
    apply transferWith (.inl rfl) b.bound
    erw [mulOverflow]
    simp only [BitVec.unsigned, Int.shiftRight_eq_div_pow, ← Int.natCast_mul, ← Int.natCast_ediv,
      BitVec.ofInt_natCast]
    refine .flag fun sf => .flag fun zf => .flag fun af => .flag fun pf => .done ?_
    refine ⟨rfl, rfl, fun _ => id, ?_, h.bytes, h.regions⟩
    dsimp only
    rw [mulLoaded]
    exact ((productFlags h.toRelated _ sf zf af pf).write .rax _).write .rdx _
  | imul d =>
    simp only [Rind.X86_64.exec, VG.X86_64.State.load64] at e
    split at e <;> try contradiction
    rename_i hr
    have b := h.regions _ _ hr
    simp only [Option.map_some, Option.some.injEq, BitVec.ofInt_mul, BitVec.ofInt_toInt] at e
    subst t
    refine ⟨s.vg.ea m, rfl, ?_⟩
    simp only [run, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
      MachineData.load, MachineData.set, Width.bytes, h.ea m w hw p, h.read64,
      BitVec.zeroExtend, BitVec.setWidth_eq, h.bytes.load b, readBits]
    apply transferWith (.inl rfl) b.bound
    refine .flag fun sf => .flag fun zf => .flag fun af => .flag fun pf => .done ?_
    exact ⟨rfl, rfl, fun _ => id, (productFlags h.toRelated _ sf zf af pf).write d _,
      h.bytes, h.regions⟩

end Rind.X86_64.Ground
