module
public import Rind.Aarch64.VgLinked
public import Rind.VgAudit
public import Rind.Aarch64.SailRun
public import Cosim.ProgsAArch64

@[expose] public section
namespace ArmPilot.Routine.Linked
open VG VG.AArch64

def Independent (k : Contract isa) :=
  ∀ (s : State) (u : Inputs), k.pre s → k.pre { s with unknowns := u } ∧
    k.pub s { s with unknowns := u } ∧ ∀ b, k.post { s with unknowns := u } b → k.post s b

private theorem signature (A : Abi isa) (args : A.args = abi.args)
    (wf : ∀ ws n (s : State) u, A.wf ws n s → A.wf ws n { s with unknowns := u })
    (area : A.argArea = abi.argArea) (mem : A.mem = abi.mem)
    (rd : ∀ (s : State) u, A.rd { s with unknowns := u } = A.rd s)
    (wr : A.wr = abi.wr) (reserved : A.reserved = abi.reserved)
    (pub : ∀ (s : State) u, A.pub s { s with unknowns := u })
    (sig : Sig) (pre : Curry (sig.words A.ptrBits) (Mem → Prop)) (post : sig.Post A.ptrBits)
    (writeArgs : Bool) (stack : Nat) (leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))) :
    Independent (sig.contract A pre post writeArgs stack leak) := by
  intro s u h
  simp only [Sig.contract, args, area, mem, rd, wr, reserved] at h ⊢
  generalize (List.map _ (sig.words A.ptrBits)) = ws at h ⊢
  cases e : abi.args ws with
  | none => simp [e] at h
  | some vals =>
    simp only [e, args_inputs ws e s u] at h ⊢
    refine ⟨⟨wf _ _ s u h.1, h.2⟩, ⟨?_, fun _ _ => trivial, fun _ _ _ _ => rfl⟩, fun _ h => h⟩
    cases leak
    · exact pub s u
    · exact ⟨pub s u, rfl⟩

/-- Registered constants and public function addresses strengthen the calling
convention without exposing the stream to a signature contract. -/
theorem artifactInputs (a : Artifact AArch64.target) (plain : a.tables = []) :
    Independent a.contract := by
  obtain ⟨pre, post, leak, eq⟩ := a.ofSig
  rw [eq]
  clear eq
  revert pre post leak
  generalize a.consts = cs
  generalize a.fns = fns
  rw [plain]
  cases cs <;> cases fns <;> intro pre post leak
  all_goals
    apply signature
    all_goals try rfl
    all_goals try exact fun _ _ _ _ h => h
    all_goals try exact fun _ _ => rfl
    intro s u
  · exact ⟨rfl, rfl⟩
  · exact ⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩
  · exact ⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩
  · exact ⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩

/-- Source is the same symbol-indexed registration that vg-print checks.
The ABI restoration and the postcondition refer to the original caller. -/
def Correct (im : Image) (tables : Tables) (c : Prog isa) (k : Contract isa) (p : Addr) : Prop :=
  ∃ D, UniqueTrace D ∧ ∀ {s a}, k.pre s → Related s a → Valid im tables s c.aarch64Depth → a.pc = p →
    ∃ t pcs data z b, SailExec im a pcs z ∧ Related b z ∧ z.pc = a.x 30 ∧
      abiPreserved s b ∧ k.post s b ∧ D t pcs data ∧ Logs a z data ∧
      (∃ us v, Exec isa c { s with unknowns := us } v b) ∧ ∃ f, Exec isa c s t f

def Constant (im : Image) (tables : Tables) (c : Prog isa) (k : Contract isa) (p : Addr) : Prop :=
  ∀ {s u a b}, k.pre s → k.pre u → k.pub s u → Related s a → Related u b →
    Valid im tables s c.aarch64Depth → Valid im tables u c.aarch64Depth → a.pc = p → b.pc = p →
    ∃ pcs data x y, SailExec im a pcs x ∧ SailExec im b pcs y ∧
      x.trace = a.trace ++ data ∧ y.trace = b.trace ++ data ∧ x.pc = a.x 30 ∧ y.pc = b.x 30

/-- The direct image has no linker veneer, so its Sail executions are the
machine's own word-by-word runs. -/
def CorrectDirect (im : Image) (tables : Tables) (c : Prog isa) (k : Contract isa) (p : Addr) : Prop :=
  ∃ D, UniqueTrace D ∧ ∀ {s a}, k.pre s → Related s a → Valid im tables s c.aarch64Depth → a.pc = p →
    ∃ t pcs data z b, im.Runs a pcs z ∧ Related b z ∧ z.pc = a.x 30 ∧
      abiPreserved s b ∧ k.post s b ∧ D t pcs data ∧ Logs a z data ∧
      (∃ us v, Exec isa c { s with unknowns := us } v b) ∧ ∃ f, Exec isa c s t f

def ConstantDirect (im : Image) (tables : Tables) (c : Prog isa) (k : Contract isa) (p : Addr) : Prop :=
  ∀ {s u a b}, k.pre s → k.pre u → k.pub s u → Related s a → Related u b →
    Valid im tables s c.aarch64Depth → Valid im tables u c.aarch64Depth → a.pc = p → b.pc = p →
    ∃ pcs data x y, im.Runs a pcs x ∧ im.Runs b pcs y ∧
    x.trace = a.trace ++ data ∧ y.trace = b.trace ++ data ∧ x.pc = a.x 30 ∧ y.pc = b.x 30

theorem Valid.direct {im : Image} {tables : Tables} {s : State} {n : Nat}
    (h : Valid im tables s n) : Valid im.direct tables s n := by
  refine ⟨?_, h.aligned, h.bound, h.immutable⟩
  simpa [Image.direct] using h.symbols

theorem Correct.direct {im : Image} {tables : Tables} {c : Prog isa} {k : Contract isa} {p : Addr}
    (h : Correct im.direct tables c k p) : CorrectDirect im tables c k p := by
  obtain ⟨D, hd, go⟩ := h
  refine ⟨D, hd, ?_⟩
  intro s a pre rel valid pc
  obtain ⟨t, pcs, data, z, b, path, rb, pz, abi, post, obs, log, run⟩ :=
    go pre rel valid.direct pc
  exact ⟨t, pcs, data, z, b, path.run, rb, pz, abi, post, obs, log, run⟩

theorem Constant.direct {im : Image} {tables : Tables} {c : Prog isa} {k : Contract isa} {p : Addr}
    (h : Constant im.direct tables c k p) : ConstantDirect im tables c k p := by
  intro s u a b pre other pub rel rel' vs vu pc pc'
  obtain ⟨pcs, data, x, y, path, path', trace, trace', lr, lr'⟩ :=
    h pre other pub rel rel' vs.direct vu.direct pc pc'
  exact ⟨pcs, data, _, _, path.run, path'.run, trace, trace', lr, lr'⟩

def RegisteredDirect {name : String}
    (src : rind.vg.Source AArch64.target Cosim.Progs.aarch64Routines name) :=
  ∀ {im : Image} {tables p r}, Lifts im.direct tables src.code p r →
    im.fetch r = some (.ofNat 32 retWord) →
    CorrectDirect im tables src.code src.contract p ∧ ConstantDirect im tables src.code src.contract p

/-- A registration accepts a lift of the exact printed program from its
entry to a fetched RET, independent of how the lift was proved. -/
def Registered {name : String} (src : rind.vg.Source AArch64.target Cosim.Progs.aarch64Routines name) :=
  ∀ {im : Image} {tables p r}, Lifts im tables src.code p r →
    im.fetch r = some (.ofNat 32 retWord) →
    Correct im tables src.code src.contract p ∧ Constant im tables src.code src.contract p

theorem source {name : String} (src : rind.vg.Source AArch64.target Cosim.Progs.aarch64Routines name)
    (inputs : Independent src.contract) : Registered src := by
  intro im tables p r lift stop
  obtain ⟨D, hd, go⟩ := lift
  have correct : Correct im tables src.code src.contract p := by
    refine ⟨Chain D (Fixed [r]), hd.chain (uniqueFixed _), ?_⟩
    intro s a pre rel valid pc
    obtain ⟨t, f, run, _⟩ := src.functional s pre
    have total : Total src.code s t.length := by
      intro u
      obtain ⟨h, pub, _⟩ := inputs s u pre
      obtain ⟨v, b, e, _⟩ := src.functional _ h
      exact ⟨v, b, e, by rw [src.ct _ _ _ _ _ _ pre h pub run e]⟩
    obtain ⟨v, b, xs, pcs, z, chosen, path, rb, pz, data, obs, log⟩ :=
      go s a t.length rel valid pc total
    obtain ⟨h, pub, post⟩ := inputs s (supply xs b.unknowns) pre
    obtain ⟨_, out, e, saved, ok⟩ := src.functional _ h
    have eq : out = b := (e.det (chosen b.unknowns)).2
    subst out
    have lr : b.gpr .x30 = s.gpr .x30 := saved.1 .x30 (by decide)
    obtain ⟨y, stepOk, ef⟩ := returns s b b z rb (by simp [ret, lr])
    refine ⟨t, _, data, y, b, .seq path (.word (pz ▸ stop) stepOk), ef.toRelated,
      ef.pc.trans (rel.gpr .x30).symm, saved, post b ok, ?_, by simpa using log.trans ef.logs,
      ⟨_, _, chosen b.unknowns⟩, f, run⟩
    rw [src.ct _ _ _ _ _ _ pre h pub run (chosen b.unknowns), pz]
    simpa using (Chain.join (E := Fixed [r]) obs (u := []) (k := [r]) (y := []) ⟨rfl,rfl,rfl⟩)
  refine ⟨correct, ?_⟩
  obtain ⟨_, unique, lift⟩ := correct
  intro s u a b pre other pub rel rel' v v' pc pc'
  obtain ⟨t, _, _, _, _, path, _, lr, _, _, obs, log, _, _, run⟩ := lift pre rel v pc
  obtain ⟨w, _, _, _, _, path', _, lr', _, _, obs', log', _, _, run'⟩ := lift other rel' v' pc'
  have eq := src.ct _ _ _ _ _ _ pre other pub run run'
  subst w
  obtain ⟨rfl, rfl, _⟩ := unique obs obs' (a := []) (b := []) rfl
  exact ⟨_, _, _, _, path, path', log.trace, log'.trace, lr, lr'⟩

theorem Registered.direct {name : String}
    (src : rind.vg.Source AArch64.target Cosim.Progs.aarch64Routines name)
    (registered : Registered src) : RegisteredDirect src := by
  intro im tables p r lift stop
  obtain ⟨correct, constant⟩ := registered (im := im.direct) (tables := tables) lift stop
  exact ⟨correct.direct, constant.direct⟩

theorem artifact {name : String} (a : Artifact AArch64.target) (plain : a.tables = [])
    (printed : Cosim.Progs.aarch64Routines.lookup name = some a.code) :
    Registered (rind.vg.ofVerified a.verified.verified printed) :=
  source _ (artifactInputs a plain)

end ArmPilot.Routine.Linked

-- Only the supplied lift needs instruction refinement certificates.
/-- info: 'ArmPilot.Routine.Linked.source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArmPilot.Routine.Linked.source

/-- info: 'ArmPilot.Routine.Linked.Registered.direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArmPilot.Routine.Linked.Registered.direct
