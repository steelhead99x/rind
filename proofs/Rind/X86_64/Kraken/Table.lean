module
public import Rind.X86_64.Kraken.Path

@[expose] public section
namespace Rind.X86_64.Ground

/-- VG's table instructions carry the constants and report an offset. Their
ordinary memory counterparts read the same words and report an address. -/
inductive TableForm (name : String) :
    VG.X86_64.Instr → VG.X86_64.Instr → Type
  | alu {m ws} (op : VG.X86_64.AluOp) (d : Gpr) :
      TableForm name (.aluTbl op d m name ws) (.alu op d (.mem m))
  | xmm {m ws} (d : Xmm) : TableForm name (.movdquTbl d m name ws) (.movdquLoad d m)
  | ymm {m ws} (d : Xmm) : TableForm name (.vmovdquTbl d m name ws) (.vmovdquLoad .l256 d m)
  | zmm {m ws} (d : Xmm) : TableForm name (.vmovdqu32Tbl d m name ws) (.vmovdqu32Load d m)

def TableForm.words {name i plain} : TableForm name i plain → List (BitVec 64)
  | .alu (m := _) (ws := ws) _ _ => ws
  | .xmm (m := _) (ws := ws) _ => ws
  | .ymm (m := _) (ws := ws) _ => ws
  | .zmm (m := _) (ws := ws) _ => ws

/-- The selected range is readable and contains the table words in little-endian
order. Matches supplies Kraken's mapping and rules out a wrapping read. -/
def tableImage (s : Cpu) (i : Instr) : Prop :=
  let word (m : MemOp) (ws : List (BitVec 64)) (j : Nat) :=
    ws.getD ((s.ea m - s.gpr m.base).toNat / 8 + j) 0
  let lane := fun m ws j => word m ws (j + 1) ++ word m ws j
  match i with
  | .vg (.aluTbl _ _ m _ ws) => s.load64 (s.ea m) = some (word m ws 0)
  | .vg (.movdquTbl _ m _ ws) => s.load128 (s.ea m) = some (lane m ws 0)
  | .vg (.vmovdquTbl _ m _ ws) => s.load256 (s.ea m) = some (lane m ws 2 ++ lane m ws 0)
  | .vg (.vmovdqu32Tbl _ m _ ws) =>
    s.load512 (s.ea m) = some (quad (lane m ws 0) (lane m ws 2) (lane m ws 4) (lane m ws 6))
  | _ => False

def tableOffset (s : Cpu) (m : MemOp) : Nat :=
  (s.ea m - s.gpr m.base).toNat

/-! A routine binding establishes one table contract for all four table
instructions. The contract is only required at aligned offsets that fit the
corresponding access, while the successful VG step supplies those checks. -/
def TableAt (s : Cpu) (name : String) (ws : List (BitVec 64)) : Prop :=
  ∀ m, s.gpr m.base = s.syms name →
    (tableOffset s m % 8 = 0 ∧ tableOffset s m / 8 < ws.length →
      tableImage s (.vg (.aluTbl .add .rax m name ws))) ∧
    (tableOffset s m % 8 = 0 ∧ tableOffset s m / 8 + 2 ≤ ws.length →
      tableImage s (.vg (.movdquTbl .xmm0 m name ws))) ∧
    (tableOffset s m % 8 = 0 ∧ tableOffset s m / 8 + 4 ≤ ws.length →
      tableImage s (.vg (.vmovdquTbl .xmm0 m name ws))) ∧
    (tableOffset s m % 8 = 0 ∧ tableOffset s m / 8 + 8 ≤ ws.length →
      tableImage s (.vg (.vmovdqu32Tbl .xmm0 m name ws)))

theorem TableAt.alu {s : Cpu} (h : TableAt s name ws)
    (e : VG.X86_64.exec (.aluTbl op d m name ws) s = some t) :
    tableImage s (.vg (.aluTbl op d m name ws)) := by
  simp only [VG.X86_64.exec] at e
  split at e <;> try contradiction
  rename_i ok
  exact (h m ok.1).1 ⟨ok.2.1, ok.2.2⟩

theorem TableAt.xmm {s : Cpu} (h : TableAt s name ws)
    (e : VG.X86_64.exec (.movdquTbl d m name ws) s = some t) :
    tableImage s (.vg (.movdquTbl d m name ws)) := by
  simp only [VG.X86_64.exec] at e
  split at e <;> try contradiction
  rename_i ok
  exact (h m ok.1).2.1 ⟨ok.2.1, ok.2.2⟩

theorem TableAt.ymm {s : Cpu} (h : TableAt s name ws)
    (e : VG.X86_64.exec (.vmovdquTbl d m name ws) s = some t) :
    tableImage s (.vg (.vmovdquTbl d m name ws)) := by
  simp only [VG.X86_64.exec] at e
  split at e <;> try contradiction
  rename_i ok
  exact (h m ok.1).2.2.1 ⟨ok.2.1, ok.2.2⟩

theorem TableAt.zmm {s : Cpu} (h : TableAt s name ws)
    (e : VG.X86_64.exec (.vmovdqu32Tbl d m name ws) s = some t) :
    tableImage s (.vg (.vmovdqu32Tbl d m name ws)) := by
  simp only [VG.X86_64.exec] at e
  split at e <;> try contradiction
  rename_i ok
  exact (h m ok.1).2.2.2 ⟨ok.2.1, ok.2.2⟩

/-- The table and the ordinary read have the same result. A shared public
symbol address converts equal source offsets to equal machine addresses. -/
theorem TableForm.step {name i plain} (f : TableForm name i plain)
    {s t : Cpu} (e : VG.X86_64.exec i s = some t) (image : tableImage s (.vg i)) :
    VG.X86_64.exec plain s = some t ∧
    VG.X86_64.addrs plain s = (VG.X86_64.addrs i s).map (· + s.syms name) := by
  cases f <;> simp only [VG.X86_64.exec, tableImage] at e image ⊢ <;>
    split at e <;> try contradiction
  all_goals
    rename_i ok
    refine ⟨?_, by simp only [VG.X86_64.addrs, VG.X86_64.srcAddrs, List.map, ← ok.1, BitVec.sub_add_cancel]⟩
  case alu _ _ op d =>
    rw [VG.X86_64.execAlu, VG.X86_64.readSrc, image]
    cases op <;> exact e
  case xmm => rw [image]; exact e
  case ymm =>
    rw [image]
    simp only [Option.map_some, BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left]
    exact e
  case zmm =>
    rw [image]
    simp (disch := decide) only [Option.map_some, quad, BitVec.extractLsb'_append_eq_of_add_le,
      BitVec.extractLsb'_append_eq_of_le]
    simp only [Nat.reduceAdd, Nat.reduceSub, BitVec.extractLsb'_eq_self]
    exact e

theorem TableForm.stepOf {name i plain} (f : TableForm name i plain)
    {s t : Cpu} (e : VG.X86_64.exec i s = some t)
    (h : TableAt s name f.words) :
    VG.X86_64.exec plain s = some t ∧
    VG.X86_64.addrs plain s = (VG.X86_64.addrs i s).map (· + s.syms name) := by
  cases f with
  | alu op d => exact TableForm.step (.alu op d) e (TableAt.alu h e)
  | xmm d => exact TableForm.step (.xmm d) e (TableAt.xmm h e)
  | ymm d => exact TableForm.step (.ymm d) e (TableAt.ymm h e)
  | zmm d => exact TableForm.step (.zmm d) e (TableAt.zmm h e)

/-- The Kraken instruction, public symbol and step proof for a table operand. -/
structure TableRead (i : Instr) where
  ast : _root_.Instr
  name : String
  words : List (BitVec 64)
  edge : ∀ [Kraken.Labels] {base p s t}, exec i s = some t → TableAt s.vg name words →
    Edge base p ast s ((leaks i s).map fun off => .addr (off + s.vg.syms name)) t p.upper

def TableForm.translate {name i plain} (form : TableForm name i plain) :
    Option (TableRead (.vg i)) :=
  (Ground.translate (.vg plain)).map fun j =>
  ⟨j.val, name, form.words, by
      intro _ base p s t e image
      simp only [exec, Option.map_eq_some_iff] at e
      obtain ⟨g, hg, rfl⟩ := e
      obtain ⟨step, trace⟩ := form.stepOf hg image
      have e' : exec (.vg plain) s = some { s with vg := g } := by simp [exec, step]
      have quiet : leaks (.vg plain) s = VG.X86_64.addrs plain s.vg := by cases form <;> rfl
      have offsets : leaks (.vg i) s = VG.X86_64.addrs i s.vg := by cases form <;> rfl
      simpa only [quiet, offsets, trace, List.map_map, Function.comp_def] using
        (Edge.straight (base := base) (p := p) j.property e')⟩

/-- Table reads require a memory image at each step, unlike ordinary loads. -/
def translateTable : (i : Instr) → Option (TableRead i)
  | .vg (.aluTbl op d ..) => TableForm.translate (.alu op d)
  | .vg (.movdquTbl d ..) => TableForm.translate (.xmm d)
  | .vg (.vmovdquTbl d ..) => TableForm.translate (.ymm d)
  | .vg (.vmovdqu32Tbl d ..) => TableForm.translate (.zmm d)
  | _ => none

/-- info: 'Rind.X86_64.Ground.translateTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms translateTable

end Rind.X86_64.Ground
