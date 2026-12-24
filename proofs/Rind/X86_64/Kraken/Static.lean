module
public import Rind.X86_64.Kraken.Symbol

/-!
# RindIsa's RIP-relative static loads

RindIsa reads an immutable static (`rip`) as a constant value and checks
its alignment against the ELF (`alignedStatics`). Kraken reads its memory
at the linked address and faults when the address is misaligned, so each
refinement takes both as premises, which a routine's layout discharges
(`Linkage.Holds.static`).
-/

@[expose] public section
namespace Rind.X86_64.Ground

open VG.X86_64 (VReg)

/-- Kraken's memory holds 32 bytes `v` at the 32-byte aligned address `a`,
an access that does not wrap. -/
structure Static256 (d : DataMem) (a : VG.Addr) (v : BitVec 256) : Prop where
  bound : a.toNat + 32 ≤ UInt64.size
  aligned : isAligned 32 a
  load : d.loadInt a 32 = some (Int.ofNat v.toNat)

/-- Kraken's memory holds the first 16 bytes of a static. -/
structure Static128 (d : DataMem) (a : VG.Addr) (v : BitVec 128) : Prop where
  bound : a.toNat + 16 ≤ UInt64.size
  aligned : isAligned 16 a
  load : d.loadInt a 16 = some (Int.ofNat v.toNat)

/-- A width-parametric static image for unaligned loads. -/
structure StaticImage (d : DataMem) (a : VG.Addr) (n : Nat) (v : BitVec n) : Prop where
  bound : a.toNat + n / 8 ≤ UInt64.size
  load : d.loadInt a (n / 8) = some (Int.ofNat v.toNat)

/-- `vmovdqa64 ymm, YMMWORD PTR [rip + disp]` (EVEX.256.66.0F.W1 6F).
Kraken's parser reads `vmovdqa64` as its `vmovdqa`, whose aligned load
and zeroing above bit 255 are the same for an unmasked EVEX.256 load. -/
def vmovdqa64Rip.ast (d : VReg) (disp : BitVec 32) : _root_.Instr :=
  .avx .W64 .W256 (.vmovdqa (.avx (.ymm (vreg d))) (.mem (rip disp)))

def movdqaRip.ast (d : Xmm) (disp : BitVec 32) : _root_.Instr :=
  .avx .W64 .W128 (.movdqa (.avx (x d)) (.mem (rip disp)))

def vmovdquRip.ast (l : VG.X86_64.VLen) (d : Xmm) (disp : BitVec 32) : _root_.Instr :=
  .avx .W64 (wide l) (.vmovdqu (.avx (v l d)) (.mem (rip disp)))


theorem movdqaRip [Kraken.Labels] {p : Std.Rco Int64} {disp : BitVec 32} {a : VG.Addr}
    {d : Xmm} {name ws} {s t : State} {k : MachineData} (h : Matches s.vg k)
    (e : exec (.rip (.movdqa d) name ws) s = some t) (link : Linked p disp a)
    (static : ∀ v, static128 ws = some v → Static128 k.dmem a v) :
    t.lo = s.lo ∧ t.k = s.k ∧
      Transfer p (run (movdqaRip.ast d disp) k p) a (Result k t p.upper) := by
  simp only [exec, Option.map_eq_some_iff] at e
  obtain ⟨v, hv, rfl⟩ := e
  obtain ⟨bound, aligned, load⟩ := static v hv
  refine ⟨rfl, rfl, ?_⟩
  unfold Linked at link
  simp only [run, movdqaRip.ast, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.loadAvx, MachineData.setAvxLegacy, rip, relative_eq,
    Int64.toBitVec_ofBitVec, link, AvxWidth.bytes, BitVec.zeroExtend,
    BitVec.setWidth_eq, aligned, Bool.not_true, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, load]
  apply transfer (.inl rfl) bound
  exact ⟨rfl, rfl, fun _ => id, by simpa [readBits] using h.toRelated.writeX d v,
    h.bytes, h.regions⟩

set_option exponentiation.threshold 512 in
theorem vmovdquRip [Kraken.Labels] {p : Std.Rco Int64} {disp : BitVec 32} {a : VG.Addr}
    {l : VG.X86_64.VLen} {d : Xmm} {name ws} {s t : State} {k : MachineData}
    (h : Matches s.vg k) (e : exec (.rip (.vmovdqu l d) name ws) s = some t)
    (link : Linked p disp a)
    (static128Image : ∀ v, static128 ws = some v → StaticImage k.dmem a 128 v)
    (static256Image : ∀ v, static256 ws = some v → StaticImage k.dmem a 256 v) :
    t.lo = s.lo ∧ t.k = s.k ∧
      Transfer p (run (vmovdquRip.ast l d disp) k p) a (Result k t p.upper) := by
  cases l with
  | l128 =>
    simp only [exec, Option.map_eq_some_iff] at e
    obtain ⟨v, hv, rfl⟩ := e
    obtain ⟨bound, load⟩ := static128Image v hv
    refine ⟨rfl, rfl, ?_⟩
    unfold Linked at link
    simp only [run, vmovdquRip.ast, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
      MachineData.loadAvx, MachineData.setAvx, rip, relative_eq,
      Int64.toBitVec_ofBitVec, link, AvxWidth.bytes, BitVec.zeroExtend,
      BitVec.setWidth_eq, ↓reduceIte, load]
    apply transfer (.inl rfl) bound
    exact ⟨rfl, rfl, fun _ => id, by simpa [join, readBits] using h.setV .l128 d v 0,
      h.bytes, h.regions⟩
  | l256 =>
    simp only [exec, Option.map_eq_some_iff] at e
    obtain ⟨v, hv, rfl⟩ := e
    obtain ⟨bound, load⟩ := static256Image v hv
    refine ⟨rfl, rfl, ?_⟩
    unfold Linked at link
    simp only [run, vmovdquRip.ast, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
      MachineData.loadAvx, MachineData.setAvx, rip, relative_eq,
      Int64.toBitVec_ofBitVec, link, AvxWidth.bytes, BitVec.zeroExtend,
      BitVec.setWidth_eq, ↓reduceIte, load]
    apply transfer (.inl rfl) bound
    refine ⟨rfl, rfl, fun _ => id, ?_, h.bytes, h.regions⟩
    have full : v.extractLsb' 128 128 ++ v.extractLsb' 0 128 = v :=
      BitVec.extractLsb'_append_extractLsb'
    have rel := h.setV .l256 d (v.extractLsb' 0 128) (v.extractLsb' 128 128)
    change Related _ (k.setAvxReg _
      (v.extractLsb' 128 128 ++ v.extractLsb' 0 128)) at rel
    rw [full] at rel
    simpa [readBits] using rel

theorem vmovdqa64Rip [Kraken.Labels] {p : Std.Rco Int64} {disp : BitVec 32} {a : VG.Addr}
    {d : VReg} {name ws} {s t : State} {k : MachineData} (h : Matches s.vg k)
    (e : exec (.rip (.vmovdqa64 d) name ws) s = some t) (link : Linked p disp a)
    (static : ∀ v, static256 ws = some v → Static256 k.dmem a v) :
    t.lo = s.lo ∧ t.k = s.k ∧
      Transfer p (run (vmovdqa64Rip.ast d disp) k p) a
        (Result k t p.upper) := by
  simp only [exec, Option.map_eq_some_iff] at e
  obtain ⟨v, hv, rfl⟩ := e
  obtain ⟨bound, aligned, load⟩ := static v hv
  refine ⟨rfl, rfl, ?_⟩
  unfold Linked at link
  simp only [run, vmovdqa64Rip.ast, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.loadAvx,
    MachineData.setAvx, rip, relative_eq, Int64.toBitVec_ofBitVec, link, AvxWidth.bytes,
    BitVec.zeroExtend, BitVec.setWidth_eq, aligned, Bool.not_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, load]
  apply transfer (.inl rfl) bound
  refine ⟨rfl, rfl, fun _ => id, ?_, ?_, ?_⟩
  · rw [readBits]
    exact h.setVy d v
  all_goals cases d
  all_goals first | exact h.bytes | exact h.regions

/-- info: 'Rind.X86_64.Ground.movdqaRip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms movdqaRip

/-- info: 'Rind.X86_64.Ground.vmovdquRip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vmovdquRip

/-- info: 'Rind.X86_64.Ground.vmovdqa64Rip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vmovdqa64Rip

/-- The source memory holds the static's first words where it is linked. -/
structure StaticAt (s : Cpu) (name : String) (ws : List (BitVec 64)) : Prop where
  low : ∀ v, static128 ws = some v → s.load128 (s.syms name) = some v
  full : ∀ v, static256 ws = some v → s.load256 (s.syms name) = some v

/-- The Kraken instruction and step proof for a static operand. The source
records offset zero, the machine the linked address. -/
structure StaticRead (i : Instr) (offset : BitVec 32) where
  ast : _root_.Instr
  name : String
  words : List (BitVec 64)
  align : Nat
  edge : ∀ [Kraken.Labels] {base p s t}, exec i s = some t → StaticAt s.vg name words →
    Linked p offset (s.vg.syms name) → (s.vg.syms name).toNat % align = 0 →
    Edge base p ast s ((leaks i s).map fun off => .addr (off + s.vg.syms name)) t p.upper

/-- The packed operation on a static is the one on a symbol operand once the
static is in memory. -/
theorem static_symbol {op l d r name ws} {s t : State} (image : StaticAt s.vg name ws)
    (e : exec (.rip (.vbin op l d r) name ws) s = some t) :
    exec (.vbinSym op l d r ⟨name, 0⟩) s = some t := by
  have at0 : (Mem.sym ⟨name, 0⟩).ea s.vg = s.vg.syms name := by simp [Mem.ea]
  cases l <;> simp only [exec, Option.map_eq_some_iff] at e ⊢ <;> obtain ⟨v, hv, rfl⟩ := e <;>
    rw [at0]
  · exact ⟨_, ⟨v, image.low v hv, rfl⟩, rfl⟩
  · exact ⟨_, ⟨v, image.full v hv, rfl⟩, rfl⟩

/-- Read a static through the witness for the same operation on a symbol. -/
def StaticRead.packed (offset : BitVec 32) (op : VG.X86_64.VBinOp) (l : VG.X86_64.VLen) (d r : Xmm)
    (name : String) (ws : List (BitVec 64)) : Option (StaticRead (.rip (.vbin op l d r) name ws) offset) :=
  (translateLoad offset (.vbinSym op l d r ⟨name, 0⟩)).map fun j =>
  ⟨j.val, name, ws, 1, by
    intro _ base p s t e image link _
    have at0 : (Mem.sym ⟨name, 0⟩).ea s.vg = s.vg.syms name := by simp [Mem.ea]
    obtain ⟨m, sym, step⟩ := j.property
    cases sym
    have edge := step (base := base) (static_symbol image e) (by rw [at0]; exact link)
    have seen : (leaks (.rip (.vbin op l d r) name ws) s).map (fun off => .addr (off + s.vg.syms name)) =
        (leaks (.vbinSym op l d r ⟨name, 0⟩) s).map VG.Leak.addr := by
      change [VG.Leak.addr (0 + s.vg.syms name)] = [VG.Leak.addr ((Mem.sym ⟨name, 0⟩).ea s.vg)]
      rw [at0]
      exact congrArg (fun a => [VG.Leak.addr a]) (BitVec.zero_add _)
    rw [seen]
    exact edge⟩

theorem Matches.image {s : Cpu} {k : MachineData} (h : Matches s k) {a : VG.Addr} {n : Nat}
    (hn : 8 * (n / 8) = n) (rd : VG.InRegions (s.rd ++ s.wr) a (n / 8)) :
    StaticImage k.dmem a n (s.mem.readW a n) := by
  have b := h.regions _ _ rd
  refine ⟨b.bound, (h.bytes.load b).trans ?_⟩
  have lt : (s.mem.read a (n / 8)).toNat < 2 ^ n := by
    exact Nat.lt_of_lt_of_eq (s.mem.read a (n / 8)).isLt (by rw [hn])
  simp only [VG.Mem.readW, BitVec.toNat_setWidth, Nat.mod_eq_of_lt lt]

theorem StaticAt.image {s : Cpu} {k : MachineData} {name ws} (image : StaticAt s name ws)
    (h : Matches s k) :
    (∀ v, static128 ws = some v → StaticImage k.dmem (s.syms name) 128 v) ∧
      ∀ v, static256 ws = some v → StaticImage k.dmem (s.syms name) 256 v := by
  constructor <;> intro v hv
  · have e := image.low v hv
    unfold VG.X86_64.State.load128 at e
    split at e <;> cases e
    exact h.image (by decide) ‹_›
  · have e := image.full v hv
    unfold VG.X86_64.State.load256 at e
    split at e <;> cases e
    exact h.image (by decide) ‹_›

/-- Translate a static operand with the displacement from the linked text. -/
def translateStatic (offset : BitVec 32) : (i : Instr) → Option (StaticRead i offset)
  | .rip (.vbin op l d r) name ws => StaticRead.packed offset op l d r name ws
  | .rip (.movdqa d) name ws => some ⟨movdqaRip.ast d offset, name, ws, 16, by
      intro _ base p s t e image link aligned
      rw [show (leaks (.rip (.movdqa d) name ws) s).map (fun off => VG.Leak.addr (off + s.vg.syms name)) =
        [.addr (s.vg.syms name)] from congrArg (fun a => [VG.Leak.addr a]) (BitVec.zero_add _)]
      refine Edge.access (.movdqa d _) fun k _ h => (movdqaRip h e link fun v hv => ?_).2.2
      have m := (image.image h).1 v hv
      exact ⟨m.bound, beq_iff_eq.mpr aligned, m.load⟩⟩
  | .rip (.vmovdqa64 d) name ws => some ⟨vmovdqa64Rip.ast d offset, name, ws, 32, by
      intro _ base p s t e image link aligned
      rw [show (leaks (.rip (.vmovdqa64 d) name ws) s).map (fun off => VG.Leak.addr (off + s.vg.syms name)) =
        [.addr (s.vg.syms name)] from congrArg (fun a => [VG.Leak.addr a]) (BitVec.zero_add _)]
      refine Edge.access (.vmovdqa64 d _) fun k _ h => (vmovdqa64Rip h e link fun v hv => ?_).2.2
      have m := (image.image h).2 v hv
      exact ⟨m.bound, beq_iff_eq.mpr aligned, m.load⟩⟩
  | .rip (.vmovdqu l d) name ws => some ⟨vmovdquRip.ast l d offset, name, ws, 1, by
      intro _ base p s t e image link _
      rw [show (leaks (.rip (.vmovdqu l d) name ws) s).map (fun off => VG.Leak.addr (off + s.vg.syms name)) =
        [.addr (s.vg.syms name)] from congrArg (fun a => [VG.Leak.addr a]) (BitVec.zero_add _)]
      exact Edge.access (.vmovdqu l d _) fun k _ h =>
        (vmovdquRip h e link (image.image h).1 (image.image h).2).2.2⟩
  | _ => none

/-- info: 'Rind.X86_64.Ground.translateStatic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms translateStatic

end Rind.X86_64.Ground
