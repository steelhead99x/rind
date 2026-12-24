module
public import Rind.X86_64.Kraken.Path
public import Rind.X86_64.Kraken.Keeps
import VerifiedGarbage.Proof.Framework.Mem

@[expose] public section
namespace Rind.X86_64.Ground

variable [Kraken.Labels] {p : Std.Rco Int64} {base : DataMem} {s t : State}

/-- A near call stores the address just past its own bytes. Instantiate
the model's unknown with exactly that public address. -/
theorem Edge.enter (off : Int64) (e : call s = some t)
    (ra : s.vg.unknowns 0 = p.upper.toBitVec)
    (down : (s.vg.gpr .rsp - 8).toNat ≤ (s.vg.gpr .rsp).toNat)
    (mapped : Regions t.vg base) :
    Edge base p (.regular .W64 .W64 (.call (.rel (.int64 off)))) s
      [.addr (s.vg.gpr .rsp - 8)] t (p.upper + off) ∧
    t.vg.mem.readW (t.vg.gpr .rsp) 64 = p.upper.toBitVec := by
  simp only [call, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
  obtain ⟨u, move, v, store, rfl⟩ := e
  simp only [moveSp, Option.bind_eq_some_iff] at move
  obtain ⟨n, _, move⟩ := move
  split at move
  · cases move
    unfold VG.X86_64.State.store64 at store
    split at store <;> cases store
    rename_i wr
    constructor
    · apply Edge.access (.call off)
      intro k ext h
      have regs := mapped.mono ext
      have b := regs.write wr
      change Backed k.dmem (s.vg.gpr .rsp - 8) 8 at b
      have sp : k.regs.get64 .rsp = s.vg.gpr .rsp := h.gpr .rsp
      simp only [run, Instr.interp, Operation.interp, RelRegOrMem.interp, ConstExpr.interp!,
        Int64.ofBitVec_toBitVec, sp, MachineData.store, Width.bytesv, Width.bytes]
      erw [h.bytes.load b]
      apply transfer (.inr rfl) b.bound
      have reg' := h.write .rsp (s.vg.gpr .rsp - 8)
      refine ⟨rfl, rfl, Extends.store _ _ _ _, { reg' with }, ?_,
        regs.mono (Extends.store _ _ _ _)⟩
      rw [← ra]
      exact h.bytes.store _ (n := 8) (by decide) _
    · exact (VG.Mem.readW_writeW_self64 _ _ _).trans ra
  · split at move
    · omega
    · contradiction

omit [Kraken.Labels] in
/-- The unknown that says which bytes of each released quadword are lost is
zero, so none is. Kraken never overwrites what it releases. A theorem about
RindIsa holds for every choice of unknowns, this one included. -/
def Kept (s t : State) : Prop :=
  ∀ n, 8 * n < (t.vg.gpr .rsp).toNat - (s.vg.gpr .rsp).toNat → s.vg.unknowns (2 * n) = 0

omit [Kraken.Labels] in
private theorem released {m d u} {a : VG.Addr} {n : Nat} (h : Bytes m d)
    (kept : ∀ q, 8 * q < n → u (2 * q) = 0) : Bytes (VG.X86_64.lose m a n u) d := by
  intro x v hx
  unfold VG.X86_64.lose
  dsimp only
  split
  · rename_i hi
    rw [ite_eq_left (by rw [kept _ (by omega)]; simp)]
    exact h x v hx
  · exact h x v hx

omit [Kraken.Labels] in
theorem moveSp_rsp {v : VG.Addr} (e : moveSp s v = some t) : t.vg.gpr .rsp = v := by
  simp only [moveSp, Option.bind_eq_some_iff] at e
  obtain ⟨_, _, e⟩ := e
  split at e
  · cases e; rfl
  · split at e <;> cases e
    rfl

omit [Kraken.Labels] in
/-- A stack move is a register write in Kraken. Everything else about it is
RindIsa's bookkeeping of which bytes the code may use. -/
theorem moved {v : VG.Addr} {k : MachineData} (e : moveSp s v = some t)
    (rel : Related (s.vg.setReg .rsp v) k) (bytes : Bytes s.vg.mem k.dmem) (kept : Kept s t)
    (mapped : Regions t.vg k.dmem) : Matches t.vg k := by
  unfold Kept at kept
  rw [moveSp_rsp e] at kept
  simp only [moveSp, Option.bind_eq_some_iff] at e
  obtain ⟨_, _, e⟩ := e
  split at e
  · cases e
    exact ⟨{ rel with }, bytes, mapped⟩
  · split at e <;> cases e
    exact ⟨{ rel with }, released bytes kept, mapped⟩

omit [Kraken.Labels] in
private theorem popped {a : VG.Addr} (up : a.toNat < (a + 8).toNat) :
    (a + 8).toNat = a.toNat + 8 := by bv_omega

/-- Kraken does not overwrite a released frame. The model permits this
case by choosing a zero replacement mask for the released quadword. -/
theorem Edge.leave {entry : State} {ra : Int64}
    (saved : entry.vg.mem.readW (entry.vg.gpr .rsp) 64 = ra.toBitVec)
    (e : ret entry s = some t) (keep : s.vg.unknowns 0 = 0)
    (up : (s.vg.gpr .rsp).toNat < (s.vg.gpr .rsp + 8).toNat)
    (mapped : Regions t.vg base) (stack : Backed base (s.vg.gpr .rsp) 8) :
    Edge base p (.regular .W64 .W64 .ret) s [.addr (s.vg.gpr .rsp), .addr ra.toBitVec] t ra := by
  unfold ret at e
  split at e <;> try contradiction
  rename_i same
  have read := same.2.trans saved
  simp only [moveSp, Option.bind_eq_some_iff] at e
  obtain ⟨n, _, move⟩ := e
  split at move
  · omega
  split at move <;> cases move
  apply Edge.returns
  intro k ext h
  have b : Backed k.dmem (s.vg.gpr .rsp) 8 :=
    ⟨stack.bound, fun i hi => ext _ (stack.mapped i hi)⟩
  have sp : k.regs.get64 .rsp = s.vg.gpr .rsp := h.gpr .rsp
  simp only [run, Instr.interp, Operation.interp, sp, MachineData.load, Width.bytes,
    h.bytes.load b, readBits]
  apply transfer (.inl rfl) b.bound
  have reg' := h.write .rsp (s.vg.gpr .rsp + 8)
  refine ⟨?_, rfl, fun _ => id, { reg' with }, ?_, mapped.mono ext⟩
  · change Int64.ofBitVec (s.vg.mem.readW (s.vg.gpr .rsp) 64) = ra
    rw [read, Int64.ofBitVec_toBitVec]
  · refine released h.bytes fun q hq => ?_
    obtain rfl : q = 0 := by
      rw [popped up] at hq
      omega
    exact keep

omit [Kraken.Labels]

/-- A step that moves the stack pointer, in a layout that maps the stack. -/
def Shifts (i : Instr) (j : _root_.Instr) : Prop :=
  ∀ [Kraken.Labels] {base p s t}, exec i s = some t → Kept s t → Regions t.vg base →
    Edge base p j s ((leaks i s).map .addr) t p.upper

theorem push (r : Gpr) : Shifts (.push r) (.regular .W64 .W64 (.push (.reg (g r)))) := by
  intro _ base p s t e kept mapped
  simp only [exec] at e
  split at e <;> try contradiction
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
  obtain ⟨u, move, v, store, rfl⟩ := e
  have to := moveSp_rsp move
  rw [to] at store
  unfold VG.X86_64.State.store64 at store
  split at store <;> cases store
  rename_i wr
  refine Edge.access (a := s.vg.gpr .rsp - 8) (.push r) fun k ext h => ?_
  have regs : Regions u.vg k.dmem := mapped.mono ext
  have b := regs.write wr
  change Backed k.dmem (s.vg.gpr .rsp - 8) 8 at b
  have m := moved move (h.write .rsp _) h.bytes kept regs
  have sp : k.regs.get64 .rsp = s.vg.gpr .rsp := h.gpr .rsp
  simp only [run, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    sp, h.read64, MachineData.store, Width.bytesv, Width.bytes]
  erw [h.bytes.load b]
  apply transfer (.inr rfl) b.bound
  exact ⟨rfl, rfl, Extends.store _ _ _ _, { m.toRelated with }, m.bytes.store _ (n := 8) (by decide) _,
    regs.mono (Extends.store _ _ _ _)⟩

theorem pop (r : Gpr) : Shifts (.pop r) (.regular .W64 .W64 (.pop (.reg (g r)))) := by
  intro _ base p s t e kept mapped
  simp only [exec] at e
  split at e <;> try contradiction
  rename_i ne
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
  obtain ⟨v, load, u, move, rfl⟩ := e
  unfold VG.X86_64.State.load64 at load
  split at load <;> cases load
  rename_i rd
  have same : (u.vg.setReg r (s.vg.mem.readW (s.vg.gpr .rsp) 64)).gpr .rsp = u.vg.gpr .rsp :=
    ite_eq_right (Ne.symm ne)
  refine Edge.access (a := s.vg.gpr .rsp) (.pop r) fun k ext h => ?_
  have regs : Regions u.vg k.dmem := mapped.mono ext
  have b := h.regions _ _ rd
  have m := moved move (h.write .rsp _) h.bytes
    (fun q hq => kept q (Nat.lt_of_lt_of_eq hq
      (congrArg (fun a : VG.Addr => a.toNat - (s.vg.gpr .rsp).toNat) same.symm))) regs
  have sp : k.regs.get64 .rsp = s.vg.gpr .rsp := h.gpr .rsp
  simp only [run, Instr.interp, Operation.interp, sp, MachineData.load, Width.bytes,
    h.bytes.load b, readBits, MachineData.set]
  apply transfer (.inl rfl) b.bound
  exact ⟨rfl, rfl, fun _ => id, m.toRelated.write r _, m.bytes, m.regions⟩

theorem leaRsp (m : MemOp) (w : Width) (hw : w.bytes = m.scale) :
    Shifts (.leaRsp m) (.regular .W64 .W64 (.lea (g .rsp) (address m w))) := by
  intro _ base p s t e kept mapped
  simp only [exec] at e
  refine Edge.moves (.lea _) fun k ext h => ?_
  simp only [run, Instr.interp, Operation.interp, h.ea m w hw p]
  exact ⟨rfl, rfl, fun _ => id, moved e (h.write .rsp _) h.bytes kept (mapped.mono ext)⟩

theorem movRsp (r : Gpr) :
    Shifts (.movRsp r) (.regular .W64 .W64 (.mov (.reg (g .rsp)) (.reg (g r)))) := by
  intro _ base p s t e kept mapped
  simp only [exec] at e
  refine Edge.moves (.mov r) fun k ext h => ?_
  simp only [run, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, h.read64]
  exact ⟨rfl, rfl, fun _ => id, moved e (h.write .rsp _) h.bytes kept (mapped.mono ext)⟩

/-- RindIsa takes the new pointer and the flags from VG's own instruction. -/
theorem aluRsp (op : VG.X86_64.AluOp) (v : BitVec 32) :
    Shifts (.aluRsp op v) (alu op .W64 .rsp (.imm v)) := by
  intro _ base p s t e kept mapped
  simp only [exec] at e
  split at e <;> try contradiction
  rename_i ok
  simp only [Option.bind_eq_some_iff] at e
  obtain ⟨g', step, move⟩ := e
  refine Edge.moves (.alu op v) fun k ext h => ?_
  obtain ⟨_, _, run⟩ := aluInput true op .rsp (.imm v) h.toRelated step
  refine weaken (run p) ?_
  rintro out ⟨pc, dm, df, rel⟩
  refine ⟨pc, df, by rw [dm]; exact fun _ => id,
    moved move ?_ (by rw [dm]; exact h.bytes) kept (by rw [dm]; exact mapped.mono ext)⟩
  rcases ok with rfl | rfl | rfl <;>
    simp only [VG.X86_64.exec, VG.X86_64.execAlu, VG.X86_64.readSrc, Option.bind_some,
      Option.some.injEq] at step <;>
    subst g' <;> exact rel

/-- Translate a move of the stack pointer. What it needs beyond an ordinary
step is `Kept` and that the new claim is mapped. -/
def translateStack : (i : Instr) → Option { j // Shifts i j }
  | .push r => if r = .rsp then none else some ⟨_, push r⟩
  | .pop r => if r = .rsp then none else some ⟨_, pop r⟩
  | .leaRsp m => (scale m.scale).map fun w => ⟨_, leaRsp m w.val w.property⟩
  | .movRsp r => some ⟨_, movRsp r⟩
  | .aluRsp op v => if op = .add ∨ op = .sub ∨ op = .and then some ⟨_, aluRsp op v⟩ else none
  | _ => none

/-- info: 'Rind.X86_64.Ground.translateStack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms translateStack

theorem translateStack_writes {i j} (tr : translateStack i = some j) : isa.writesSp i = true := by
  unfold translateStack at tr
  split at tr <;> first | rfl | cases tr

/-- Every release in a block is `Kept`. -/
def Settled : List Instr → State → Prop
  | [], _ => True
  | i :: is, s => ∀ t, exec i s = some t → (isa.writesSp i = true → Kept s t) ∧ Settled is t

theorem Settled.still {items : List Instr} (h : items.all (fun i => !isa.writesSp i) = true)
    (s : State) : Settled items s := by
  induction items generalizing s with
  | nil => trivial
  | cons i items ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact fun t _ => ⟨fun w => absurd (h.1.symm.trans w) (by decide), ih h.2 t⟩

/-- An entry state whose unknowns are all zero settles every block without calls. -/
theorem Settled.zero {items : List Instr} {s : State} (h : ∀ n, s.vg.unknowns n = 0) :
    Settled items s := by
  induction items generalizing s with
  | nil => trivial
  | cons i items ih => exact fun t e => ⟨fun _ n _ => h _, ih ((exec_keeps e).zeros h)⟩

/-- Kraken maps the readable regions and all of `reach`, the stack the code
has yet to claim included, and none of them wraps. -/
structure Mapped (base : DataMem) (s : State) : Prop where
  bytes : ∀ r ∈ s.vg.rd ++ reach s, ∀ x, r.Contains x 1 → x ∈ base
  fits : ∀ r ∈ s.vg.rd ++ reach s, r.base.toNat + r.len ≤ 2 ^ 64

theorem Mapped.keeps {base s t} (m : Mapped base s) (k : Keeps s t) : Mapped base t where
  bytes r hr x hx := by
    rcases List.mem_append.mp hr with hr | hr
    · exact m.bytes r (List.mem_append_left _ (k.rd ▸ hr)) x hx
    · obtain ⟨r', hr', c⟩ := k.reach x ⟨r, hr, hx⟩
      exact m.bytes r' (List.mem_append_right _ hr') x c
  fits r hr := by
    rcases List.mem_append.mp hr with hr | hr
    · exact m.fits r (List.mem_append_left _ (k.rd ▸ hr))
    · exact k.fits (fun r hr => m.fits r (List.mem_append_right _ hr)) r hr

theorem Mapped.backed {base s} (m : Mapped base s) {r : VG.Region} (hr : r ∈ s.vg.rd ++ s.vg.wr)
    {a n} (c : r.Contains a n) (pos : 0 < n) : Backed base a n := by
  have hr' : r ∈ s.vg.rd ++ reach s := by
    rcases List.mem_append.mp hr with hr | hr
    · exact List.mem_append_left _ hr
    · exact List.mem_append_right _ (wr_reach hr)
  have fits := m.fits r hr'
  obtain ⟨b, len⟩ := r
  simp only [VG.Region.Contains] at c fits
  refine ⟨?_, fun i hi => m.bytes _ hr' _ ?_⟩
  · change a.toNat + n ≤ 2 ^ 64
    bv_omega
  · simp only [VG.Region.Contains]
    have : (BitVec.ofNat 64 i).toNat = i := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    bv_omega

theorem Mapped.regions {base s} (m : Mapped base s) : Regions s.vg base := by
  rintro a n ⟨r, hr, c⟩
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · exact ⟨Nat.le_of_lt a.isLt, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  · exact m.backed hr c pos

/-- A return pops a quadword that is still claimed. -/
theorem Mapped.top {base entry s t} (m : Mapped base s) (e : ret entry s = some t)
    (up : (s.vg.gpr .rsp).toNat < (s.vg.gpr .rsp + 8).toNat) : Backed base (s.vg.gpr .rsp) 8 := by
  unfold ret at e
  split at e <;> try contradiction
  simp only [moveSp, Option.bind_eq_some_iff] at e
  obtain ⟨n, claim, e⟩ := e
  unfold claimed at claim
  split at claim <;> try contradiction
  rename_i r rs wr
  split at claim <;> cases claim
  rename_i top
  split at e
  · omega
  split at e <;> try contradiction
  rename_i bounds
  refine m.backed (r := r) (List.mem_append_right _ (by rw [wr]; exact .head _)) ?_ (by decide)
  simp only [VG.Region.Contains, top, BitVec.sub_self, BitVec.toNat_zero]
  rw [popped up] at bounds
  omega

end Rind.X86_64.Ground
