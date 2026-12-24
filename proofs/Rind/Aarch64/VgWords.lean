module
public import Rind.Aarch64.VgLinked

@[expose] public section
namespace ArmPilot.Routine.Linked
open VG VG.AArch64

theorem stable (i : Instr) (s : State) (u : Inputs) :
    exec i { s with unknowns := u } = (exec i s).map (fun b => { b with unknowns := u }) := by
  cases i
  case vop op =>
    have same : op.eval { s with unknowns := u } = op.eval s := by cases op <;> rfl
    simp only [exec, same, Option.map_map]; rfl
  case ccmp sz n imm nzcv cc =>
    have same : cc.holds { s with unknowns := u } = cc.holds s := by cases cc <;> rfl
    simp only [exec, same]; split <;> try rfl
    split <;> rfl
  case cselc sz d n m cc | csneg sz d n m cc => cases cc <;> rfl
  all_goals simp only [exec, addr, State.load, State.store] <;>
    (repeat' split) <;> first | rfl | simp only [Option.bind_some] <;> (repeat' split) <;> rfl

variable {im : Image} {tables : Tables} {p q r : Addr} {i : Instr} {is : List Instr}

/-- Decode the original address count, then relocate table offsets. -/
def Word (im : Image) (tables : Tables) (i : Instr) (p q : Addr) : Prop :=
  ∃ D, UniqueTrace D ∧ ∀ s a b, Related s a → Valid im tables s 0 → a.pc = p → exec i s = some b →
    ∃ pcs z, SailExec im a pcs z ∧ Related b z ∧ z.pc = q ∧
      ∃ data, D ((addrs i s).map Leak.addr) pcs data ∧ Logs a z data

private theorem single (fetch : At im p i) (relocate : Addr → Addr)
    (refineWord : ∃ w : BitVec 32, i.encode = some [w.toNat] ∧
      ∀ s a b, Related s a → Valid im tables s 0 → exec i s = some b →
        ∃ z, step execute w a = some z ∧ After b a z ((addrs i s).map relocate)) :
    Word im tables i p (p + 4) := by
  obtain ⟨w, enc, go⟩ := refineWord
  obtain ⟨n, size⟩ := count i
  refine ⟨fun t l data => ∃ x, WordTrace p (.vg i) n t l x ∧ data = x.map relocate, ?_, ?_⟩
  · rintro _ _ _ _ _ _ _ _ ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ h
    obtain ⟨rfl, rfl, rest⟩ := uniqueWord _ _ _ x y h
    exact ⟨rfl, rfl, rest⟩
  intro s a b rel v pc ok
  obtain ⟨z, stepOk, ef⟩ := go s a b rel v ok
  exact ⟨_, z, .word (pc ▸ fetch.fetch enc) stepOk, ef.toRelated, by rw [ef.pc, pc],
    _, ⟨_, ⟨_, size s, rfl, by rw [pc], rfl⟩, rfl⟩, ef.logs⟩

theorem Word.ordinary (fetch : At im p i) (hc : covered i) (hl : Legal i) :
    Word im tables i p (p + 4) := by
  obtain ⟨w, enc, go⟩ := (pilot i hc hl).1
  refine single fetch id ⟨w, enc, ?_⟩
  intro s a b rel v ok
  have ready : Ready (.vg i) a := by
    cases i <;> first | trivial | rw [Ready, rel.sp, v.aligned]
  simpa using go s a b rel ready ok

theorem Word.table {name ws} (fetch : At im p i) (present : tables name ws)
    (ref : TableRefines i name ws) : Word im tables i p (p + 4) := by
  obtain ⟨w, enc, go⟩ := ref
  refine single fetch (im.symbols name + ·) ⟨w, enc, ?_⟩
  intro s a b rel v ok
  rw [← v.symbols]
  exact go s a b rel (v.immutable s.mem (.refl _ _) name ws present) ok

theorem Word.symbol {w w' : BitVec 32} (d : Reg) (name : String)
    (words : AddressWords d p (im.symbols name) w w')
    (hi : im.fetch p = some w) (lo : im.fetch (p + 4) = some w') :
    Word im tables (.adrSym d name) p (p + 8) := by
  refine ⟨Fixed [p, p+4], uniqueFixed _, ?_⟩
  intro s a b rel v pc ok
  obtain ⟨m, z, first, mid, second, ef⟩ :=
    ArmPilot.symbol d name s b a rel ok (by rw [pc, v.symbols]; exact words)
  have next : m.pc = p + 4 := by rw [mid, pc]
  exact ⟨_, z, .seq (.word (pc ▸ hi) first) (.word (next ▸ lo) second), ef.toRelated,
    by rw [ef.pc, pc], [], ⟨rfl, by rw [pc, next]; rfl, rfl⟩, ef.logs⟩

/-- Any run of NOPs implements the silent step, as for `Placed.align`. -/
theorem Word.align {k n pcs} (_legal : Legal (.align k)) (h : Padding im p n q pcs) :
    Word im tables (.align k) p q := by
  refine ⟨Fixed pcs, uniqueFixed _, ?_⟩
  intro s a b rel _ pc ok
  obtain rfl := Option.some.inj ok
  exact ⟨pcs, _, h.run a pc, ⟨rel.gpr, rel.sp, rel.nzcv, rel.dit, rel.low, rel.mem⟩,
    rfl, [], ⟨rfl, rfl, rfl⟩, by simp, rfl, rfl⟩

inductive Block (im : Image) (tables : Tables) : List Instr → Addr → Addr → Prop
  | nil (p : Addr) : Block im tables [] p p
  | cons {p q r : Addr} {i : Instr} {is : List Instr} : Word im tables i p q → Block im tables is q r → Block im tables (i :: is) p r

theorem Block.lifts (h : Block im tables is p r) : Lifts im tables (.block is) p r := by
  induction h with
  | nil =>
    refine ⟨Fixed [], uniqueFixed _, ?_⟩
    intro s a _ rel _ pc _
    refine ⟨[], s, [], [], a, ?_, .nil _, rel, pc, [], ⟨rfl,rfl,rfl⟩, by simp, rfl, rfl⟩
    intro u
    rw [show supply [] u = u by funext i; simp [supply]]
    exact .block rfl
  | @cons p q r i is word _ ih =>
    obtain ⟨D, hd, go⟩ := word
    obtain ⟨E, he, rest⟩ := ih
    refine ⟨Chain D E, hd.chain he, ?_⟩
    intro s a n rel v pc total
    obtain ⟨t, b, e, bound⟩ := total s.unknowns
    cases e with
    | block ok =>
      change execBlock isa (i :: is) s = some (b,t) at ok
      rw [execBlock] at ok
      cases first : exec i s with
      | none => simp [first] at ok
      | some m =>
        simp only [first, Option.map_eq_some_iff, Prod.mk.injEq] at ok
        obtain ⟨⟨_, u⟩, tail, rfl, rfl⟩ := ok
        obtain ⟨l, y, path, rm, py, x, dx, tx⟩ := go s a m rel v pc first
        have one : Consumes (.block [i]) s ((addrs i s).map Leak.addr) m [] := by
          intro z
          rw [show supply [] z = z by funext j; simp [supply]]
          have add : addrs i { s with unknowns := z } = addrs i s := by cases i <;> rfl
          apply Exec.block
          simp only [execBlock, stable, first, add, Option.map_some, List.append_nil]
        have sub : Total (.block is) m n := by
          intro z
          obtain ⟨_, _, e, h⟩ := total z
          cases e with
          | block ok =>
            rw [execBlock] at ok
            simp only [stable, first, Option.map_some, Option.map_eq_some_iff, Prod.mk.injEq] at ok
            obtain ⟨⟨_, _⟩, run, rfl, rfl⟩ := ok
            exact ⟨_, _, .block run, by simp only [List.length_append] at h; omega⟩
        obtain ⟨t, f, xs, k, z, run, path', rf, pz, data, obs, log⟩ :=
          rest m y n rm (v.after one (Nat.le_refl _)) py sub
        refine ⟨(addrs i s).map Leak.addr ++ t, f, xs, _, z, ?_, .seq path path', rf, pz,
          _, .join dx obs, tx.trans log⟩
        intro u
        cases run u with
        | block tail =>
          have add : addrs i { s with unknowns := supply xs u } = addrs i s := by cases i <;> rfl
          apply Exec.block
          simp only [execBlock, stable, first, add, Option.map_some, tail]

end ArmPilot.Routine.Linked
