module
public import Rind.X86_64.MlDsaPointLayout
public import Rind.X86_64.MlDsaPointLanes
@[expose] public section

open VG VG.X86_64 Rind.X86_64.MlDsa
open rind.x86_64.asm

namespace rind.x86_64.point

theorem run {code : List Ins} {s u : S} {t : List Leak} {P : S → Prop}
    (e : execBlock I code s = some (u, t)) (post : P u) : ∃ u, Runs code s u ∧ P u :=
  ⟨_, ⟨_, e⟩, post⟩

theorem stepInstr {code : List Ins} {instr : Ins} {s u : S} {P : S → Prop}
    (e : Rind.X86_64.exec instr s = some u) (rest : ∃ v, Runs code u v ∧ P v) :
    ∃ v, Runs (instr :: code) s v ∧ P v := by
  obtain ⟨v, ⟨t, h⟩, p⟩ := rest
  refine ⟨v, ⟨(Rind.X86_64.addrs instr s).map .addr ++ t, ?_⟩, p⟩
  simp only [execBlock, e, h, Option.map_some]

def addr (s : S) (r : Reg) (o : Nat) := s.vg.gpr r + BitVec.ofNat 64 o
def vec (s : S) (r : Reg) (o : Nat) := s.vg.mem.read (addr s r o) 32
def half (x : BitVec 256) (i : Nat) := x.extractLsb' (128*i) 128
def Readable (s : S) (r : Reg) (o : Nat) :=
  (addr s r o).toNat % 32 = 0 ∧ InRegions (s.vg.rd ++ s.vg.wr) (addr s r o) 32

def loaded (s : S) (d : XReg) (r : Reg) (o : Nat) : S :=
  { s with vg := s.vg.setV .l256 d (half (vec s r o) 0) (half (vec s r o) 1) }

theorem fetch {s : S} {r : Reg} {o : Nat} {d : XReg} (h : Readable s r o) :
    Rind.X86_64.exec (load d r o) s = some (loaded s d r o) := by
  unfold Readable addr at h
  simp only [load, Rind.X86_64.exec, Rind.X86_64.Mem.ea, State.ea, BitVec.ofInt_natCast,
    h.1, h.2, State.load256, ↓reduceIte, Option.map_some, Mem.readW, Nat.reduceDiv, BitVec.setWidth_eq]
  rfl

structure Preserved (s u : S) : Prop where
  gpr : ∀ r, r ∉ [.rax, .rdi, .rsi, .rdx] → u.vg.gpr r = s.vg.gpr r
  rest : other u = other s
  rd : u.vg.rd = s.vg.rd
  wr : u.vg.wr = s.vg.wr

theorem Preserved.trans {s u v : S} (a : Preserved s u) (b : Preserved u v) : Preserved s v :=
  ⟨fun r h => (b.gpr r h).trans (a.gpr r h), b.rest.trans a.rest, b.rd.trans a.rd, b.wr.trans a.wr⟩

structure Keeps (s u : S) : Prop where
  frame : Preserved s u
  mem : u.vg.mem = s.vg.mem
  regs : u.vg.gpr = s.vg.gpr
  inv : u.vg.lane .xmm0 = s.vg.lane .xmm0
  q : u.vg.lane .xmm1 = s.vg.lane .xmm1

theorem Keeps.trans {s u v : S} (a : Keeps s u) (b : Keeps u v) : Keeps s v :=
  ⟨a.frame.trans b.frame, b.mem.trans a.mem, b.regs.trans a.regs, b.inv.trans a.inv, b.q.trans a.q⟩

def even : Nat → XReg | 0 => .xmm2 | 1 => .xmm4 | _ => .xmm6
def odd : Nat → XReg | 0 => .xmm3 | 1 => .xmm5 | _ => .xmm7
def lane (s : S) (k i j : Nat) := wide (s.vg.lane (even k) i) (s.vg.lane (odd k) i) j

def source (s : S) (r : Reg) (o k i : Nat) := half (vec s r (o + 32*k)) i
def Products (s u : S) (o n : Nat) (add : Bool) : Prop :=
  ∀ k < n, ∀ i < 2, ∀ j < 4,
    let p := (dword (source s .rsi o k i) j).signExtend 64 * (dword (source s .rdx o k i) j).signExtend 64
    lane u k i j = if add then p + lane s k i j else p

def Access (s : S) (o n : Nat) := ∀ k < n,
  Readable s .rsi (o + 32*k) ∧ Readable s .rdx (o + 32*k)

/-- Track the two active lanes separately. The frame stays abstract as the
instruction list grows, so projecting one register never expands a whole state. -/
abbrev Regs := XReg → Nat → V
def update (R : Regs) (d : XReg) (f : Nat → V) : Regs :=
  fun r => if r = d then f else R r

structure Tracks (s u : S) (R : Regs) : Prop where
  frame : Preserved s u
  mem : u.vg.mem = s.vg.mem
  regs : u.vg.gpr = s.vg.gpr
  get : ∀ r i, i < 2 → u.vg.lane r i = R r i

def Sim (s : S) (R : Regs) (code : List Ins) (P : S → Prop) : Prop :=
  ∀ u, Tracks s u R → ∃ v, Runs code u v ∧ Keeps s v ∧ P v

variable {s : S} {R : Regs} {code : List Ins} {P : S → Prop} {d a b : XReg}

theorem beginSim (h : Sim s s.vg.lane code P) : ∃ v, Runs code s v ∧ Keeps s v ∧ P v :=
  h s ⟨⟨fun _ _ => rfl, rfl, rfl, rfl⟩, rfl, rfl, fun _ _ _ => rfl⟩

theorem endSim (i0 : R .xmm0 = s.vg.lane .xmm0) (i1 : R .xmm1 = s.vg.lane .xmm1)
    (h : ∀ u, Tracks s u R → P u) : Sim s R [] P := by
  intro u t
  have eq (r : XReg) (e : R r = s.vg.lane r) : u.vg.lane r = s.vg.lane r := by
    funext i
    by_cases z : i = 0
    · subst i; rw [t.get r 0 (by decide), e]
    · have hi := t.get r 1 (by decide)
      rw [e] at hi
      simpa [State.lane, z] using hi
  exact ⟨u, ⟨[], rfl⟩, ⟨t.frame, t.mem, t.regs, eq _ i0, eq _ i1⟩, h u t⟩

theorem simStep {op : Ins} {f : Nat → V}
    (e : ∀ u, Tracks s u R → Rind.X86_64.exec op u =
      some { u with vg := u.vg.setV .l256 d (f 0) (f 1) })
    (next : Sim s (update R d f) code P) : Sim s R (op :: code) P := by
  intro u t
  refine stepInstr (e u t) (next _ ⟨t.frame.trans ⟨fun _ _ => rfl, rfl, rfl, rfl⟩,
    t.mem, t.regs, ?_⟩)
  intro r i hi
  by_cases hr : r = d
  · subst r; interval_cases i <;> simp [State.lane, State.setV, update]
  · rw [update, ite_eq_right hr, ← t.get r i hi]
    simp [State.lane, State.setV, hr]

theorem simLoad {r : Reg} {o : Nat} (h : Readable s r o)
    (next : Sim s (update R d (half (vec s r o))) code P) :
    Sim s R (load d r o :: code) P := by
  refine simStep ?_ next
  intro u t
  have ok : Readable u r o := by
    unfold Readable addr at *
    rw [t.regs, t.frame.rd, t.frame.wr]
    exact h
  rw [fetch ok]
  unfold loaded vec addr
  rw [t.mem, t.regs]

def regBin (R : Regs) (op : VBinOp) (d a b : XReg) :=
  update R d fun i => op.sse.eval (R a i) (R b i)

theorem simBin {op : VBinOp}
    (next : Sim s (regBin R op d a b) code P) :
    Sim s R (bin op d a b :: code) P := by
  unfold regBin at next
  refine simStep ?_ next
  intro u t
  simp only [← t.get a 0 (by decide), ← t.get b 0 (by decide), ← t.get a 1 (by decide), ← t.get b 1 (by decide)]
  rfl

def regMul (R : Regs) (d a b : XReg) :=
  update R d fun i => prod (R a i) (R b i)

theorem simMul (next : Sim s (regMul R d a b) code P) :
    Sim s R (mul d a b :: code) P := by
  unfold regMul at next
  refine simStep ?_ next
  intro u t
  simp only [← t.get a 0 (by decide), ← t.get b 0 (by decide), ← t.get a 1 (by decide), ← t.get b 1 (by decide)]
  rfl

def regMov (R : Regs) (d a : XReg) :=
  update R d (R a)

theorem simMov (next : Sim s (regMov R d a) code P) :
    Sim s R (v (.vmovdqa .l256 d a) :: code) P := by
  unfold regMov at next
  refine simStep ?_ next
  intro u t
  simp only [← t.get a 0 (by decide), ← t.get a 1 (by decide)]
  rfl

def regShift (R : Regs) (d a : XReg) :=
  update R d fun i => high false (R a i)

theorem simShift (next : Sim s (regShift R d a) code P) :
    Sim s R (shr d a :: code) P := by
  unfold regShift at next
  refine simStep ?_ next
  intro u t
  simp only [← t.get a 0 (by decide), ← t.get a 1 (by decide)]
  rfl

def regDup (R : Regs) (d a : XReg) :=
  update R d fun i => high true (R a i)

theorem simDup (next : Sim s (regDup R d a) code P) :
    Sim s R (dupHi d a :: code) P := by
  unfold regDup at next
  refine simStep ?_ next
  intro u t
  simp only [← t.get a 0 (by decide), ← t.get a 1 (by decide)]
  rfl

def regBlend (R : Regs) (n : BitVec 8) (d a b : XReg) :=
  update R d fun i => blendDwords (R a i) (R b i) (n.extractLsb' (4*i) 4)

theorem simBlend {n : BitVec 8}
    (next : Sim s (regBlend R n d a b) code P) :
    Sim s R (v (.vpblendd .l256 d a b n) :: code) P := by
  unfold regBlend at next
  refine simStep ?_ next
  intro u t
  simp only [← t.get a 0 (by decide), ← t.get b 0 (by decide), ← t.get a 1 (by decide), ← t.get b 1 (by decide)]
  rfl

-- Match the next instruction before unfolding the execution relation.
attribute [local irreducible] Sim

local macro "pair_products" : tactic => `(tactic| (
  iterate 2 refine simShift ?_
  iterate 2 refine simDup ?_
  iterate 4 refine simMul ?_))

local macro "pair_reduce" : tactic => `(tactic| (
  iterate 8 refine simMul ?_
  iterate 4 refine simBin ?_
  refine simShift ?_
  refine simDup ?_
  iterate 2 refine simBlend ?_
  refine endSim rfl rfl ?_))

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem first_run (s : S) (h : Access s 0 2) :
    ∃ u, Runs firstRow s u ∧ Keeps s u ∧ Products s u 0 2 false := by
  apply beginSim
  refine simLoad ?_ ?_
  · exact (h 0 (by decide)).1
  refine simLoad ?_ ?_
  · exact (h 1 (by decide)).1
  refine simLoad ?_ ?_
  · exact (h 0 (by decide)).2
  refine simLoad ?_ ?_
  · exact (h 1 (by decide)).2
  pair_products
  iterate 4 refine simMov ?_
  refine endSim ?_ ?_ ?_
  · rfl
  · rfl
  · intro u t k hk i hi j hj
    dsimp only [lane]
    rw [t.get _ i hi, t.get _ i hi]
    have eq := product_word false true (source s .rsi 0 k i) (source s .rdx 0 k i) j hj
    interval_cases k <;> interval_cases i <;> exact eq

theorem next_run (s : S) (l : Nat) (h : Access s (1024*(l+1)) 2) :
    ∃ u, Runs (nextRow l) s u ∧ Keeps s u ∧ Products s u (1024*(l+1)) 2 true := by
  apply beginSim
  refine simLoad ?_ ?_
  · exact (h 0 (by decide)).1
  refine simLoad ?_ ?_
  · exact (h 1 (by decide)).1
  refine simLoad ?_ ?_
  · exact (h 0 (by decide)).2
  refine simLoad ?_ ?_
  · exact (h 1 (by decide)).2
  pair_products
  iterate 4 refine simBin ?_
  refine endSim ?_ ?_ ?_
  · rfl
  · rfl
  · intro u t k hk i hi j hj
    dsimp only [lane]
    rw [t.get _ i hi, t.get _ i hi]
    let x := source s .rsi (1024*(l+1)) k i
    let y := source s .rdx (1024*(l+1)) k i
    have eq := add_word (prod x y) (prod (high false x) (high true y))
      (s.vg.lane (even k) i) (s.vg.lane (odd k) i) j hj
    rw [product_word _ _ _ _ j hj] at eq
    unfold x y at eq
    interval_cases k <;> interval_cases i <;> exact eq

/-- The standalone product batches three vectors, then two in the tail. -/
def plainProducts (tail : Bool) : List Ins :=
  if tail then pointTail.take 12 else pointBody.take 18

theorem plain_run (s : S) (tail : Bool) (h : Access s 0 (if tail then 2 else 3)) :
    ∃ u, Runs (plainProducts tail) s u ∧ Keeps s u ∧ Products s u 0 (if tail then 2 else 3) false := by
  apply beginSim
  cases tail
  · refine simLoad ?_ ?_
    · exact (h 0 (by decide)).1
    refine simLoad ?_ ?_
    · exact (h 1 (by decide)).1
    refine simLoad ?_ ?_
    · exact (h 2 (by decide)).1
    refine simLoad ?_ ?_
    · exact (h 0 (by decide)).2
    refine simLoad ?_ ?_
    · exact (h 1 (by decide)).2
    refine simLoad ?_ ?_
    · exact (h 2 (by decide)).2
    iterate 2
      iterate 2 refine simShift ?_
      refine simDup ?_
    iterate 6 refine simMul ?_
    refine endSim ?_ ?_ ?_
    · rfl
    · rfl
    · intro u t k hk i hi j hj
      dsimp only [lane]
      rw [t.get _ i hi, t.get _ i hi]
      change k < 3 at hk
      have eq := product_word (decide (k = 2)) (decide (k = 2))
        (source s .rsi 0 k i) (source s .rdx 0 k i) j hj
      interval_cases k <;> interval_cases i <;> exact eq
  · refine simLoad ?_ ?_
    · exact (h 0 (by decide)).1
    refine simLoad ?_ ?_
    · exact (h 1 (by decide)).1
    refine simLoad ?_ ?_
    · exact (h 0 (by decide)).2
    refine simLoad ?_ ?_
    · exact (h 1 (by decide)).2
    pair_products
    refine endSim ?_ ?_ ?_
    · rfl
    · rfl
    · intro u t k hk i hi j hj
      dsimp only [lane]
      rw [t.get _ i hi, t.get _ i hi]
      change k < 2 at hk
      have eq := product_word false true (source s .rsi 0 k i) (source s .rdx 0 k i) j hj
      interval_cases k <;> interval_cases i <;> exact eq

inductive Batch | acc | main | tail

def Batch.count : Batch → Nat | .main => 3 | _ => 2

def Batch.reduction : Batch → List Ins
  | .acc => (accBody 1).drop firstRow.length |>.take 16
  | .main => (pointBody.drop 18).take 24
  | .tail => (pointTail.drop 12).take 16

def Constants (s : S) := ∀ i < 2,
  Splat (s.vg.lane .xmm0 i) 58728449 ∧ Splat (s.vg.lane .xmm1 i) 8380417

def output (s : S) (k : Nat) := s.vg.ymm (even k)

theorem half_output (s : S) (k i : Nat) (hi : i < 2) :
    half (output s k) i = s.vg.lane (even k) i := by
  have parts (x y : V) : half (x ++ y) 0 = y ∧ half (x ++ y) 1 = x := by
    unfold half
    bv_decide
  interval_cases i <;> simp [output, State.ymm, State.lane, parts]

/-- Read only the selected register through the sequence of updates. Expanding
all the intermediate multiplications before selecting it is exponential. -/
theorem getBin (op : VBinOp) (r : XReg) (i : Nat) :
    regBin R op d a b r i = if r = d then op.sse.eval (R a i) (R b i) else R r i := by
  by_cases e : r = d <;> simp [regBin, update, e]

theorem getMul (r : XReg) (i : Nat) :
    regMul R d a b r i = if r = d then prod (R a i) (R b i) else R r i := by
  by_cases e : r = d <;> simp [regMul, update, e]

theorem getShift (r : XReg) (i : Nat) :
    regShift R d a r i = if r = d then high false (R a i) else R r i := by
  by_cases e : r = d <;> simp [regShift, update, e]

theorem getDup (r : XReg) (i : Nat) :
    regDup R d a r i = if r = d then high true (R a i) else R r i := by
  by_cases e : r = d <;> simp [regDup, update, e]

theorem getBlend (n : BitVec 8) (r : XReg) (i : Nat) :
    regBlend R n d a b r i =
      if r = d then blendDwords (R a i) (R b i) (n.extractLsb' (4*i) 4) else R r i := by
  by_cases e : r = d <;> simp [regBlend, update, e]

def Batch.rev : Batch → Bool | .tail => true | _ => false

theorem reduce_run (s : S) (b : Batch) (h : Constants s) :
    ∃ u, Runs b.reduction s u ∧ Keeps s u ∧ ∀ k < b.count, ∀ i < 2, ∀ j < 4,
      dword (half (output u k) i) j = rind.spec.s2n.mldsa.accReduce (lane s k i j) := by
  apply beginSim
  have finish (k i j : Nat) (hi : i < 2) (hj : j < 4) :=
    reduced (decide (k+1 = b.count)) b.rev _ _ (s.vg.lane (even k) i)
      (s.vg.lane (odd k) i) (h i hi).1 (h i hi).2 j hj
  cases b
  case' acc => pair_reduce
  case' main =>
    iterate 12 refine simMul ?_
    iterate 6 refine simBin ?_
    iterate 2 refine simShift ?_
    refine simDup ?_
    iterate 3 refine simBlend ?_
    refine endSim rfl rfl ?_
  case' tail => pair_reduce
  all_goals
    intro u t k hk i hi j hj
    rw [half_output _ _ _ hi, t.get _ i hi]
    simp only [Batch.count] at hk
    have eq := finish k i j hi hj
    interval_cases k <;> interval_cases i <;>
      simp (config := { decide := true }) only [even, getBlend, getShift, getDup, getBin,
        getMul, ↓reduceIte] <;> exact eq

end rind.x86_64.point
