module
public import Rind.X86_64.Kraken.Grounded
public import Rind.X86_64.Kraken.Oblivious

/-!
# A routine from its entry through its return

`Grounded` ends where a routine's own text does. Here Kraken goes on through
the return after it, to the caller's next instruction. `Text.runs` has the text
end there, for a routine as for each function it calls, and `Site.Returns` has
the program hold the `ret`. The caller's side is `Called`: the return address is
on top of the stack, where the routine may not write.
-/

@[expose] public section
namespace Rind.X86_64.Ground
open VG (Region)

/-- The call that entered `s` left `ra` on the stack, out of the routine's reach. -/
structure Called (s : State) (k : MachineData) (ra : Int64) : Prop where
  saved : s.vg.mem.readW (s.vg.gpr .rsp) 64 = ra.toBitVec
  mapped : Backed k.dmem (s.vg.gpr .rsp) 8
  apart : ∀ r ∈ reach s, Region.Disjoint ⟨s.vg.gpr .rsp, 8⟩ r

/-- The state once a return has popped its address. -/
def popped (t : State) : State := { t with vg := t.vg.setReg .rsp (t.vg.gpr .rsp + 8) }

/-- A routine's contract with its return, of the machine rather than of the source's model. -/
structure Returns (N : Needs) (code : VG.Prog isa) (Pre : State → Prop) (Post : State → State → Prop) : Prop
    extends Grounded N code Pre Post where
  balanced : ∀ {s t}, Post s t → t.vg.gpr .rsp = s.vg.gpr .rsp
  called : ∃ (S : Site N (library code) (text code)) (s : State) (k : MachineData) (ra : Int64),
    S.Returns ∧ Enters S code s k ∧ Called s k ra ∧ Pre s
  returns : ∀ (S : Site N (library code) (text code)), S.Returns → ∀ {s k ra}, Enters S code s k → Called s k ra →
    Pre s → Eventually (step1 S.program.toExecutable) (fun out => ∃ t, Post s t ∧ Result k (popped t) ra out)
      ⟨k, S.start⟩

/-- The observer cannot tell apart two calls from one place that agree on the public inputs. -/
def ObliviousCall (N : Needs) (code : VG.Prog isa) (Pre : State → Prop) (Pub : State → State → Prop) : Prop :=
  ∀ (S : Site N (library code) (text code)), S.Returns → ∀ {s₁ s₂ k₁ k₂ ra},
    Enters S code s₁ k₁ → Enters S code s₂ k₂ → Called s₁ k₁ ra → Called s₂ k₂ ra → Pre s₁ → Pre s₂ → Pub s₁ s₂ →
    ∃ trace t₁ t₂, Observes S.program S.start ra k₁ t₁ trace ∧ Observes S.program S.start ra k₂ t₂ trace

theorem Edge.back [Kraken.Labels] {p : Std.Rco Int64} {base : DataMem} {s : State} {ra : Int64}
    (saved : s.vg.mem.readW (s.vg.gpr .rsp) 64 = ra.toBitVec) (stack : Backed base (s.vg.gpr .rsp) 8) :
    Edge base p (.regular .W64 .W64 .ret) s [.addr (s.vg.gpr .rsp), .addr ra.toBitVec] (popped s) ra := by
  apply Edge.returns
  intro k ext h
  have b : Backed k.dmem (s.vg.gpr .rsp) 8 := ⟨stack.bound, fun i hi => ext _ (stack.mapped i hi)⟩
  have sp : k.regs.get64 .rsp = s.vg.gpr .rsp := h.gpr .rsp
  simp only [run, Instr.interp, Operation.interp, sp, MachineData.load, Width.bytes, h.bytes.load b, readBits]
  apply transfer (.inl rfl) b.bound
  have reg' := h.write .rsp (s.vg.gpr .rsp + 8)
  refine ⟨?_, rfl, fun _ => id, { reg' with }, h.bytes, h.regions⟩
  change Int64.ofBitVec (s.vg.mem.readW (s.vg.gpr .rsp) 64) = ra
  rw [saved, Int64.ofBitVec_toBitVec]

variable {N : Needs} {code : VG.Prog isa} {Pre : State → Prop} {Post Pub : State → State → Prop}

/-- From where the text ends, the return of a call from `s` goes back to `ra`. -/
theorem Called.back {s t : State} {k : MachineData} {ra : Int64} (c : Called s k ra)
    {S : Site N (library code) (text code)} (back : S.Returns) (sp : t.vg.gpr .rsp = s.vg.gpr .rsp) (keeps : Keeps s t) :
    Path k.dmem S.program S.stop t [.addr (s.vg.gpr .rsp), .addr ra.toBitVec] ra (popped t) := by
  refine .one back.ret ?_
  letI := S.program.toExecutable.labels
  rw [← sp]
  refine Edge.back ?_ (sp ▸ c.mapped)
  rw [sp]
  exact (keeps.mem.readW (r := ⟨s.vg.gpr .rsp, 8⟩) (by simp [Region.Contains]) c.apart (by decide)).trans c.saved

/-- A routine's proof reaches its caller, if it gives the stack pointer back
and some caller's slot lies above everything it may write. -/
theorem Grounded.back (g : Grounded N code Pre Post) (links : (text code).links N (library code) = true)
    (plain : N.statics = []) {start : State} (starts : Starts Pre start) (clear : code.calls ≠ [] → Clear start)
    (top : (start.vg.gpr .rsp).toNat + 8 ≤ 2 ^ 64)
    (apart : ∀ r ∈ reach start, Region.Disjoint ⟨start.vg.gpr .rsp, 8⟩ r)
    (balanced : ∀ {s t}, Post s t → t.vg.gpr .rsp = s.vg.gpr .rsp) : Returns N code Pre Post := by
  refine ⟨g, balanced, ?_, fun S back s k ra h c pre => ?_⟩
  · let slot : Region := ⟨start.vg.gpr .rsp, 8⟩
    let caller : State := { start with vg := { start.vg with rd := slot :: start.vg.rd } }
    obtain ⟨k, same, mapped⟩ := machine_exists caller fun r hr => by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact top
      · exact starts.fits r hr
    have inner : Matches start.vg k :=
      { same.toRelated with
        bytes := same.bytes
        regions := fun a n ⟨r, hr, c⟩ => same.regions a n ⟨r, .tail _ hr, c⟩ }
    obtain ⟨S, back, enters⟩ := enters_exists links plain inner
      ⟨fun r hr => mapped.bytes r (.tail _ hr), fun r hr => mapped.fits r (.tail _ hr)⟩ clear
    refine ⟨S, start, k, .ofBitVec (start.vg.mem.readW (start.vg.gpr .rsp) 64), back, enters, ⟨?_, ?_, apart⟩,
      starts.pre⟩
    · rw [Int64.toBitVec_ofBitVec]
    · exact same.regions _ _ ⟨slot, .head _, by simp [Region.Contains, slot]⟩
  · obtain ⟨d⟩ := Text.places g.runs S
    obtain ⟨U, _, _, t, run, post⟩ := d.follows h.clear fun U => g.source _ (g.blind.pre U pre)
    have post := g.blind.post U post
    have sp : t.vg.gpr .rsp = s.vg.gpr .rsp := balanced (t := fed t s.vg.unknowns) post
    have c : Called (fed s U) k ra := ⟨c.saved, c.mapped, c.apart⟩
    exact eventually_weaken _ _ _ _ (fun _ ⟨pc, df, ext, same⟩ => ⟨_, post, pc, df, ext, same.fed _⟩)
      ((Path.seq (d.path (h.link.fed U) run) (c.back back sp (Exec.keeps (d.source run)))).functional
        (fun _ => id) (h.same.fed U))

theorem obliviousCall (r : Returns N code Pre Post) (noCL : code.all quiet = true)
    (ct : VG.ConstantTime isa Pre Pub code) (public_ : ∀ {s t} U V, Pub s t → Pub (fed s U) (fed t V))
    (top : ∀ {s t}, Pub s t → s.vg.gpr .rsp = t.vg.gpr .rsp) : ObliviousCall N code Pre Pub := by
  intro S back s₁ s₂ k₁ k₂ ra h₁ h₂ c₁ c₂ p₁ p₂ eq
  obtain ⟨d⟩ := Text.places r.runs S
  have follow {s k} (h : Enters S code s k) (c : Called s k ra) (pre : Pre s) :
      ∃ U l m t, d.run (fed s U) l m t ∧ Pre (fed s U) ∧
        Path k.dmem S.program S.stop t [.addr (s.vg.gpr .rsp), .addr ra.toBitVec] ra (popped t) := by
    obtain ⟨U, l, m, t, run, post⟩ := d.follows h.clear fun U => r.source _ (r.blind.pre U pre)
    have sp : t.vg.gpr .rsp = s.vg.gpr .rsp := r.balanced (t := fed t s.vg.unknowns) (r.blind.post U post)
    have c : Called (fed s U) k ra := ⟨c.saved, c.mapped, c.apart⟩
    exact ⟨U, l, m, t, run, r.blind.pre U pre, c.back back sp (Exec.keeps (d.source run))⟩
  obtain ⟨U, _, _, _, x, q₁, back₁⟩ := follow h₁ c₁ p₁
  obtain ⟨V, _, _, _, y, q₂, back₂⟩ := follow h₂ c₂ p₂
  rw [← top eq] at back₂
  obtain rfl := ConstantTime.observed noCL ct _ _ _ _ _ _ q₁ q₂ (public_ U V eq) (d.source x) (d.source y)
  obtain ⟨-, rfl⟩ := d.agree (r₁ := []) (r₂ := []) x y rfl
  exact ⟨_, _, _, (Path.seq (d.path (h₁.link.fed U) x) back₁).observed (fun _ => id) (h₁.same.fed U) [],
    (Path.seq (d.path (h₂.link.fed V) y) back₂).observed (fun _ => id) (h₂.same.fed V) []⟩

/-- info: 'Rind.X86_64.Ground.Grounded.back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Grounded.back

/-- info: 'Rind.X86_64.Ground.obliviousCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms obliviousCall

end Rind.X86_64.Ground
