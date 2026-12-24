module
public import Rind.Aarch64.VgLinked

@[expose] public section
namespace ArmPilot.Routine.Linked
open VG VG.AArch64

variable {im : Image} {tables : Tables} {c d : Prog isa} {p q r : Addr}

/-- Both call encodings use the same link, callee prefix and checked RET.
The register guard for BLR is evaluated in the original state. -/
private def Invoke (im : Image) (tables : Tables) (name : String) (c : Prog isa)
    (p : Addr) (guard : State → Prop) :=
  ∃ D, UniqueTrace D ∧ ∀ s a n, Related s a → Valid im tables s c.aarch64Depth →
    a.pc = p → Total (.call name c) s n → guard s →
    ∃ t b xs pcs z, Consumes (.call name c) s t b xs ∧ SailExec im a pcs z ∧
      Related b z ∧ z.pc = p + 4 ∧ ∃ data, D t pcs data ∧ Logs a z data

private theorem invoke (name : String) (guard : State → Prop)
    (start : ∀ s a, Related s a → a.pc = p → guard s →
      ∃ via x y f, SailExec im a [p] (veneer (linked a via) q x y f))
    (body : Lifts im tables c q r) (stop : im.fetch r = some (.ofNat 32 retWord)) :
    Invoke im tables name c p guard := by
  obtain ⟨D, hd, body⟩ := body
  refine ⟨Chain (Fixed [p]) (Chain D (Fixed [r])),
    UniqueTrace.chain (uniqueFixed _) (hd.chain (uniqueFixed _)), ?_⟩
  intro s a n rel valid pc total ok
  obtain ⟨via, x, y, f, firstStep⟩ := start s a rel pc ok
  let m := veneer (linked a via) q x y f
  obtain ⟨xs, _, g, rm, first⟩ := callPrefix rel via q x y f
  have lr : g.gpr .x30 = p + 4 := by rw [← rm.gpr]; exact congrArg (· + 4) pc
  have inner (u) : ∃ t b out, Exec isa c { g with unknowns := u } t b ∧
      ret { g with unknowns := u } b = some out ∧ t.length ≤ n := by
    obtain ⟨_, _, e, h⟩ := total (supply xs u)
    cases e with
    | call first' run ret' =>
      obtain rfl := Option.some.inj (first'.symm.trans (first u))
      exact ⟨_, _, _, run, ret', by simpa using h⟩
  have runs : Total c g n := by
    intro u
    obtain ⟨_, _, _, run, _, hn⟩ := inner u
    exact ⟨_, _, run, hn⟩
  have vg : Valid im tables g c.aarch64Depth := by
    have eq : { s with unknowns := supply xs g.unknowns }.callEntry = g :=
      Option.some.inj (first g.unknowns)
    rw [← eq]
    exact ⟨valid.symbols, valid.aligned, valid.bound, fun m h name ws ht => valid.immutable m h name ws ht⟩
  obtain ⟨t, b, ys, pcs, z, run, path, rb, pz, data, obs, trace⟩ :=
    body g m n rm.toRelated vg rfl runs
  obtain ⟨_, _, _, e, ok, _⟩ := inner (supply ys b.unknowns)
  rw [(e.det (run b.unknowns)).2] at ok
  have saved : b.gpr .x30 = g.gpr .x30 := (Option.ite_none_right_eq_some.mp ok).1
  obtain ⟨endState, last, rf⟩ := returns g b b z rb (by simp [ret, saved])
  refine ⟨_, _, _, _, _, Consumes.call name first run saved,
    .seq firstStep (.seq path (.word (pz ▸ stop) last)), rf.toRelated, rf.pc.trans lr, data, ?_,
    by simpa using (rm.logs.trans trace).trans rf.logs⟩
  · rw [pz]
    simpa using (Chain.join (D := Fixed [p]) (E := Chain D (Fixed [r]))
      (t := []) (l := [p]) (x := []) ⟨rfl,rfl,rfl⟩
      (.join obs (u := []) (k := [r]) (y := []) ⟨rfl,rfl,rfl⟩))

theorem Lifts.call (name : String) (off : Int) (reach : -2^25 ≤ off ∧ off < 2^25)
    (fetch : im.fetch p = (callWord off).map (BitVec.ofNat 32))
    (dest : (im.veneerAt (p + BitVec.ofInt 64 (4 * off))).getD (p + BitVec.ofInt 64 (4 * off)) = q)
    (body : Lifts im tables c q r) (stop : im.fetch r = some (.ofNat 32 retWord)) :
    Lifts im tables (.call name c) p (p + 4) := by
  have start (s a) (_ : Related s a) (pc : a.pc = p) (_ : True) :
      ∃ via x y f, SailExec im a [p] (veneer (linked a via) q x y f) := by
    let via := p + BitVec.ofInt 64 (4 * off)
    obtain ⟨w, enc, bl⟩ := (direct off reach).2
    rw [enc, Option.map_some, BitVec.ofNat_toNat] at fetch
    have jump : step execute w a = some (linked a via) := by rw [bl, pc]
    obtain ⟨x, y, f, shape⟩ := arrival im a via
    change (im.veneerAt via).getD via = q at dest
    rw [dest] at shape
    exact ⟨via, x, y, f, by rw [← shape, ← pc]; exact .bl (pc ▸ fetch) enc jump⟩
  obtain ⟨D, hd, go⟩ := invoke name (fun _ => True) start body stop
  exact ⟨D, hd, fun s a n rel v pc total => go s a n rel v pc total trivial⟩

/-- The BLR target is a VG observation, not a data access. Match the
first label with this address, even if the linker has aliased symbols. -/
inductive Dispatch (dest : Addr) (D E : Decoder) : Decoder
  | hit {t l x} : D t l x → Dispatch dest D E (.addr dest :: t) l x
  | miss {a t l x} : a ≠ dest → E (.addr a :: t) l x → Dispatch dest D E (.addr a :: t) l x

private theorem uniqueDispatch {D E dest} (hd : UniqueTrace D) (he : UniqueTrace E) :
    UniqueTrace (Dispatch dest D E) := by
  intro t u l k x y a b f g h
  cases f <;> cases g
  · exact hd (by assumption) (by assumption) (List.cons.inj h).2
  · simp at h; grind
  · simp at h; grind
  · exact he (by assumption) (by assumption) h

private theorem targetTrace {s t b} (e : Exec isa c s t b) (reg : Reg)
    (shape : ∃ name body next, c = .icall (.blr reg) name body next) :
    ∃ rest, t = .addr (s.gpr reg) :: rest := by
  induction e with
  | icall dest _ _ _ _ =>
    obtain ⟨_, _, _, eq⟩ := shape
    cases eq
    simp only [icall, Option.some.injEq] at dest
    exact ⟨_, by rw [dest]; rfl⟩
  | icallNext _ _ _ ih =>
    obtain ⟨_, _, _, eq⟩ := shape
    cases eq
    exact ih ⟨_, _, _, rfl⟩
  | _ => obtain ⟨_, _, _, eq⟩ := shape; cases eq

theorem Lifts.icall (reg : Reg) (name : String) (fetch : At im p (.blr reg))
    (body : Lifts im tables c (im.symbols name) r) (stop : im.fetch r = some (.ofNat 32 retWord))
    (next : d = .block [] ∨ Lifts im tables d p (p + 4)) :
    Lifts im tables (.icall (.blr reg) name c d) p (p + 4) := by
  have start (s a) (rel : Related s a) (pc : a.pc = p) (matchReg : s.gpr reg = im.symbols name) :
      ∃ via x y f, SailExec im a [p] (veneer (linked a via) (im.symbols name) x y f) := by
    obtain ⟨w, enc, go⟩ := indirect reg
    have stepOk := go s a (im.symbols name) rel (congrArg some matchReg)
    refine ⟨im.symbols name, a.x 16, a.x 17, a.nzcv, ?_⟩
    have eq : veneer (linked a (im.symbols name)) (im.symbols name) (a.x 16) (a.x 17) a.nzcv =
        linked a (im.symbols name) := by
      simp [linked, veneer, Machine.writeX]
      funext i
      by_cases h : i = 17 <;> by_cases k : i = 16 <;> simp [h, k]
    rw [eq, ← pc]
    exact .word (pc ▸ fetch.fetch enc) stepOk
  obtain ⟨D, hd, go⟩ := invoke name (fun s => s.gpr reg = im.symbols name) start body stop
  have tailCase : ∃ E, UniqueTrace E ∧ ∀ (nm : String) (b rest : Prog isa),
      d = .icall (.blr reg) nm b rest →
      ∀ s a n, Related s a → Valid im tables s d.aarch64Depth → a.pc = p → Total d s n →
        ∃ t u xs pcs z, Consumes d s t u xs ∧ SailExec im a pcs z ∧ Related u z ∧ z.pc = p + 4 ∧
          ∃ data, E t pcs data ∧ Logs a z data := by
    rcases next with rfl | ⟨E, he, step⟩
    · exact ⟨Fixed [], uniqueFixed _, fun _ _ _ h => by cases h⟩
    · exact ⟨E, he, fun _ _ _ _ => step⟩
  obtain ⟨E, he, skip⟩ := tailCase
  refine ⟨Dispatch (im.symbols name) D E, uniqueDispatch hd he, ?_⟩
  intro s a n rel valid pc total
  simp only [Code.aarch64Depth] at valid
  by_cases matchReg : s.gpr reg = s.syms name
  · have sub : Total (.call name c) s n := by
      intro u
      obtain ⟨_, _, e, h⟩ := total u
      cases e with
      | icall _ first run last =>
        exact ⟨_, _, .call first run last, by simp at h ⊢; omega⟩
      | icallNext dest ne _ => exact False.elim (ne ((Option.some.inj dest).symm.trans matchReg))
    obtain ⟨t, b, xs, pcs, z, run, path, rb, pz, data, obs, log⟩ :=
      go s a n rel (valid.limit (Nat.le_max_left ..)) pc sub (by dsimp; rw [matchReg, valid.symbols])
    refine ⟨.addr (im.symbols name) :: t, b, xs, pcs, z, ?_, path, rb, pz, data, .hit obs, log⟩
    intro u
    rw [← valid.symbols]
    cases run u with
    | call first e last => exact .icall (congrArg some matchReg) first e last
  · obtain ⟨nm, b, rest, rfl⟩ : ∃ nm b rest, d = .icall (.blr reg) nm b rest := by
      obtain ⟨_, _, e, _⟩ := total s.unknowns
      cases e with
      | icall h _ _ _ => exact False.elim (matchReg (Option.some.inj h))
      | icallNext => exact ⟨_, _, _, rfl⟩
    have sub : Total (.icall (.blr reg) nm b rest) s n := by
      intro u
      obtain ⟨_, _, e, h⟩ := total u
      cases e with
      | icall dest _ _ _ => exact False.elim (matchReg (Option.some.inj dest))
      | icallNext _ _ e => exact ⟨_, _, e, h⟩
    obtain ⟨t, f, xs, pcs, z, run, path, rb, pz, data, obs, log⟩ :=
      skip nm b rest rfl s a n rel (valid.limit (Nat.le_max_right ..)) pc sub
    obtain ⟨tail, rfl⟩ := targetTrace (run f.unknowns) reg ⟨_, _, _, rfl⟩
    rw [valid.symbols] at matchReg
    exact ⟨_, f, xs, pcs, z, fun u => .icallNext (a := s.gpr reg) rfl
      (by rw [← valid.symbols] at matchReg; exact matchReg) (run u), path, rb, pz, data,
      .miss matchReg obs, log⟩

end ArmPilot.Routine.Linked
