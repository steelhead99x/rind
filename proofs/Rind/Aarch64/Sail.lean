module
public import Rind.Aarch64.SailLayout
public import Rind.Aarch64.SailTrace
public import ArmPilot.Inputs
public import ArmPilot.Pilot
public import VerifiedGarbage.Proof.Framework.Semantics

@[expose] public section
namespace ArmPilot.Routine
open VG Rind.AArch64

/-- An ordinary BL bypasses the veneer and keeps both scratch registers and flags. -/
def arrive (im : Image) (a : Machine) : Machine :=
  match im.veneerAt a.pc with
  | none => a
  | some dest => veneer a dest (im.ip0 a) (im.ip1 a) (im.nzcv a)

/-- Each instruction is fetched at the current PC. A linked call may visit a
veneer before the first instruction of its callee. -/
inductive SailExec (im : Image) : Machine → List Addr → Machine → Prop
  | nil (a) : SailExec im a [] a
  | word {a w b} : im.fetch a.pc = some w → step execute w a = some b →
      SailExec im a [a.pc] b
  | bl {a w b off} : im.fetch a.pc = some w → callWord off = some w.toNat →
      step execute w a = some b → SailExec im a [a.pc] (arrive im b)
  | seq {a b c xs ys} : SailExec im a xs b → SailExec im b ys c → SailExec im a (xs ++ ys) c

inductive Padding (im : Image) : Addr → Nat → Addr → List Addr → Prop
  | nil (p : Addr) : Padding im p 0 p []
  | cons {p : Addr} {n : Nat} {q : Addr} {pcs : List Addr} : im.fetch p = some 0xd503201f → Padding im (p + 4) n q pcs →
      Padding im p (n + 1) q (p :: pcs)

theorem Padding.run {n pcs} (h : Padding im p n q pcs) (a : Machine) (pc : a.pc = p) :
    SailExec im a pcs { a with pc := q } := by
  induction h generalizing a with
  | nil => subst_vars; exact .nil _
  | cons fetch _ ih =>
    have path := SailExec.word (pc ▸ fetch : im.fetch a.pc = some _) (nop a).2
    rw [pc] at path
    exact .seq path (ih _ rfl)

def feed (s : State) (u : Inputs) : State := { s with vg.unknowns := u }

/-- Each continuation may choose its own remaining inputs. A common bound
on the model traces suffices even when their lengths differ. -/
def Total (code : Prog isa) (s : State) (n : Nat) : Prop :=
  ∀ u, ∃ t b, Exec isa code (feed s u) t b ∧ t.length ≤ n

def PrefixRun (code : Prog isa) (s : State) (t : List Leak) (b : State) (xs : List Addr) : Prop :=
  ∀ tail, Exec isa code (feed s (supply xs tail)) t (feed b tail)

/-- A compositional lifting property with no matching-stream premise. -/
def Lifts (im : Image) (code : Prog isa) (start stop : Addr) : Prop :=
  ∃ D, UniqueTrace D ∧ ∀ s a n, RindRelated s a → s.vg.syms = im.symbols → a.pc = start → Total code s n →
    ∃ t b xs pcs z, PrefixRun code s t b xs ∧ SailExec im a pcs z ∧ RindRelated b z ∧ b.vg.syms = im.symbols ∧ z.pc = stop ∧
      ∃ data, D t pcs data ∧ z.trace = a.trace ++ data

variable {im : Image} {p q r : Addr} {c d : Prog isa}

theorem Lifts.seq (left : Lifts im c p q) (right : Lifts im d q r) :
    Lifts im (.seq c d) p r := by
  obtain ⟨D, hd, left⟩ := left
  obtain ⟨E, he, right⟩ := right
  refine ⟨Chain D E, hd.chain he, ?_⟩
  intro s a n rel sym pc total
  have first : Total c s n := by
    intro u
    obtain ⟨_, _, e, h⟩ := total u
    cases e with
    | seq x y => exact ⟨_, _, x, by rw [List.length_append] at h; omega⟩
  obtain ⟨t, b, xs, l, m, run, steps, rb, sb, pm, x, dx, tx⟩ := left s a n rel sym pc first
  have second : Total d b n := by
    intro u
    obtain ⟨_, _, e, h⟩ := total (supply xs u)
    cases e with
    | seq x y =>
      rw [List.length_append] at h
      rw [(x.det (run u)).2] at y
      exact ⟨_, _, y, by omega⟩
  obtain ⟨v, f, ys, k, z, run', steps', rf, sf, pz, y, dy, ty⟩ := right b m n rb sb pm second
  refine ⟨t ++ v, f, xs ++ ys, _, z, ?_, .seq steps steps', rf, sf, pz, _, .join dx dy, by rw [ty, tx, List.append_assoc]⟩
  intro tail
  rw [supply_append]
  exact .seq (run _) (run' _)

/-- One fetched test selects the two successors of the model branch.
Either successor can be the fall-through address. -/
def Routes (im : Image) (cond : Cond) (pc yes no : Addr) : Prop :=
  ∀ s a taken, Related s.vg a → isa.eval cond s = some taken → a.pc = pc →
    SailExec im a [a.pc] { a with pc := if taken then yes else no }

theorem Routes.direct {cond : Cond} {w : BitVec 32} {off : Int}
    (fetch : im.fetch p = some w) (test : BranchAt cond off w)
    (dest : p + BitVec.ofInt 64 (4 * off) = q) : Routes im cond p q (p + 4) := by
  intro s a taken rel ok pc
  refine .word (pc ▸ fetch) ?_
  rw [test s a taken rel ok]
  cases taken <;> simp [target, pc, dest]

/-- Each true model observation returns to the body, each false one exits. -/
theorem Lifts.loop {cond : Cond} (body : Lifts im c p q) (test : Routes im cond q p r) :
    Lifts im (.loop c cond) p r := by
  obtain ⟨D, hd, body⟩ := body
  refine ⟨Repeat q D, hd.repeat q, ?_⟩
  intro s a n rel sym pc total
  induction n using Nat.strongRecOn generalizing s a with
  | ind n ih =>
    have first : Total c s n := by
      intro u
      obtain ⟨_, _, e, h⟩ := total u
      cases e with
      | loopNext x _ _ | loopExit x _ => exact ⟨_, _, x, by simp at h; omega⟩
    obtain ⟨t, b, xs, l, m, run, steps, rb, sb, pm, x, dx, tx⟩ := body s a n rel sym pc first
    have phase (u : Inputs) : ∃ flag, isa.eval cond (feed b u) = some flag ∧
        (flag = true → ∃ v f, Exec isa (.loop c cond) (feed b u) v f ∧ v.length < n) := by
      obtain ⟨_, _, e, h⟩ := total (supply xs u)
      cases e with
      | loopExit x test =>
        rw [(x.det (run u)).2] at test
        exact ⟨false, test, by simp⟩
      | loopNext x test y =>
        rw [(x.det (run u)).2] at test y
        exact ⟨true, test, fun _ => ⟨_, _, y, by simp at h; omega⟩⟩
    have stable (u : Inputs) : isa.eval cond (feed b u) = isa.eval cond b := by
      cases cond with
      | vg c => cases c <;> rfl
      | flags cc => cases cc <;> rfl
    obtain ⟨flag, eval, _⟩ := phase b.vg.unknowns
    rw [stable] at eval
    have path := SailExec.seq steps (test b m flag rb.toRelated eval pm)
    cases flag with
    | false =>
      refine ⟨t ++ [.branch false], b, xs, _, _, ?_, path, ?_, sb, rfl, x, by rw [pm]; exact .done dx, tx⟩
      · intro tail
        exact .loopExit (run tail) ((stable tail).trans eval)
      · exact ⟨⟨rb.gpr, rb.sp, rb.nzcv, rb.dit, rb.low, rb.mem⟩, rb.fp⟩
    | true =>
      have rest : Total (.loop c cond) b (n - 1) ∧ 0 < n := by
        have more (u : Inputs) : ∃ v f, Exec isa (.loop c cond) (feed b u) v f ∧ v.length < n := by
          obtain ⟨x, hx, next⟩ := phase u
          exact next (Option.some.inj (hx.symm.trans ((stable u).trans eval)))
        obtain ⟨_, _, _, hn⟩ := more b.vg.unknowns
        refine ⟨fun u => ?_, by omega⟩
        obtain ⟨v, f, y, h⟩ := more u
        exact ⟨v, f, y, by omega⟩
      obtain ⟨v, f, ys, k, z, next, path', rf, sf, pz, y, dy, ty⟩ :=
        ih (n - 1) (by have := rest.2; omega) b { m with pc := p }
          ⟨⟨rb.gpr, rb.sp, rb.nzcv, rb.dit, rb.low, rb.mem⟩, rb.fp⟩ sb rfl rest.1
      refine ⟨t ++ .branch true :: v, f, xs ++ ys, _, _, ?_, .seq path path', rf, sf, pz,
        x ++ y, by rw [pm]; exact .more dx dy, by rw [ty]; simp [tx]⟩
      intro tail
      rw [supply_append]
      exact .loopNext (run _) ((stable _).trans eval) (next _)

theorem arrival (im : Image) (a : Machine) (via : Addr) :
    ∃ x y f, arrive im (linked a via) =
      veneer (linked a via) ((im.veneerAt via).getD via) x y f := by
  cases e : im.veneerAt via with
  | some dest =>
    refine ⟨im.ip0 (linked a via), im.ip1 (linked a via), im.nzcv (linked a via), ?_⟩
    simp [arrive, linked, e]
  | none =>
    refine ⟨a.x 16, a.x 17, a.nzcv, ?_⟩
    simp [arrive, linked, e, veneer, Machine.writeX]
    funext i
    by_cases h : i = 17 <;> by_cases k : i = 16 <;> simp [h, k]

/-- The call site fixes the link and the veneer runs on the linked machine.
The callee receives the entire remaining stream and must return to PC + 4. -/
theorem Lifts.call (name : String) (off : Int) (reach : -2^25 ≤ off ∧ off < 2^25)
    (fetch : im.fetch p = (callWord off).map (BitVec.ofNat 32))
    (dest : (im.veneerAt (p + BitVec.ofInt 64 (4 * off))).getD (p + BitVec.ofInt 64 (4 * off)) = q)
    (body : Lifts im c q r) (ret : im.fetch r = some (.ofNat 32 AArch64.retWord)) :
    Lifts im (.call name c) p (p + 4) := by
  obtain ⟨D, hd, body⟩ := body
  refine ⟨Chain (Fixed [p]) (Chain D (Fixed [r])), UniqueTrace.chain (uniqueFixed _) (hd.chain (uniqueFixed _)), ?_⟩
  intro s a n rel sym pc total
  let via := p + BitVec.ofInt 64 (4 * off)
  obtain ⟨w, enc, bl⟩ := (direct off reach).2
  rw [enc, Option.map_some, BitVec.ofNat_toNat] at fetch
  have jump : step execute w a = some (linked a via) := by rw [bl, pc]
  let m := arrive im (linked a via)
  have start : SailExec im a [a.pc] m := .bl (pc ▸ fetch) enc jump
  obtain ⟨x, y, f, shape⟩ := arrival im a via
  change (im.veneerAt via).getD via = q at dest
  rw [dest] at shape
  obtain ⟨xs, _, g, related, first⟩ := callPrefix rel.toRelated via q x y f
  let entry : State := ⟨g, s.x29⟩
  have rm : RindRelated entry m := by
    rw [show m = _ from shape]
    exact ⟨related.toRelated, related.x29.trans rel.fp⟩
  have pm : m.pc = q := by rw [show m = _ from shape]; rfl
  have lr : entry.vg.gpr .x30 = p + 4 := by
    rw [← rm.gpr, show m = _ from shape]
    change a.pc + 4 = _
    rw [pc]
  have beginCall (u) : isa.call (feed s (supply xs u)) = some (feed entry u) :=
    congrArg (Option.map (fun v => (⟨v, s.x29⟩ : State))) (first u)
  have inner (u) : ∃ t b d, Exec isa c (feed entry u) t b ∧
      isa.ret (feed entry u) b = some d ∧ t.length ≤ n := by
    obtain ⟨_, _, e, h⟩ := total (supply xs u)
    cases e with
    | call first' run ret' =>
      obtain rfl := Option.some.inj (first'.symm.trans (beginCall u))
      exact ⟨_, _, _, run, ret', by simpa using h⟩
  have runs : Total c entry n := by
    intro u
    obtain ⟨_, _, _, run, _, hn⟩ := inner u
    exact ⟨_, _, run, hn⟩
  have se : entry.vg.syms = im.symbols := by
    have e := first s.vg.unknowns
    exact (congrArg (fun v : AArch64.State => v.syms) (Option.some.inj e)).symm.trans sym
  obtain ⟨t, b, ys, pcs, z, run, path, rb, sb, pz, data, obs, trace⟩ := body entry m n rm se pm runs
  have checked (tail) : isa.ret (feed entry (supply ys tail)) (feed b tail) = some (feed b tail) := by
    obtain ⟨_, _, _, e, ok, _⟩ := inner (supply ys tail)
    rw [(e.det (run tail)).2] at ok
    by_cases h : b.vg.gpr .x30 = entry.vg.gpr .x30
    · simp [isa, AArch64.ret, feed, h]
    · simp [isa, AArch64.ret, feed, h] at ok
  have base : isa.ret entry b = some b := checked b.vg.unknowns
  obtain ⟨endState, last, rf, effects⟩ := rind_returns entry b b z rb base
  refine ⟨t, b, xs ++ ys, _, endState, ?_, .seq start (.seq path (.word (pz ▸ ret) last)),
    rf, sb, effects.pc.trans lr, data, ?_, ?_⟩
  · intro tail
    rw [supply_append]
    simpa using Exec.call (M := isa) (name := name) (beginCall (supply ys tail)) (run tail) (checked tail)
  · rw [pc, pz]
    simpa using (Chain.join (D := Fixed [p]) (E := Chain D (Fixed [r]))
      (t := []) (l := [p]) (x := []) ⟨rfl,rfl,rfl⟩
      (.join obs (u := []) (k := [r]) (y := []) ⟨rfl,rfl,rfl⟩))
  · have same : m.trace = a.trace := by rw [show m = _ from shape]; rfl
    simpa [trace, same] using effects.trace


/-- Only instruction-local facts enter a block certificate. Ordinary words
must preserve the symbol map and commute with replacing the unused inputs. -/
def Stable (i : Instr) : Prop :=
  ∀ s b, exec i s = some b → b.vg.syms = s.vg.syms ∧
    ∀ u, exec i (feed s u) = some (feed b u) ∧ addrs i (feed s u) = addrs i s

/-- Discharged once for the source block, independently of where it is linked. -/
def Supported (is : List Instr) : Prop :=
  ∀ i ∈ is, i.encode ≠ none → RindRefines execute i ∧ (∀ a, Ready i a) ∧
    Stable i ∧ (∃ n, ∀ s, (addrs i s).length = n)

/-- Only word fetches and relocation constraints remain at link time. -/
inductive Placed (im : Image) : List Instr → Addr → Addr → Prop
  | nil (p : Addr) : Placed im [] p p
  | word {p r : Addr} {i : Instr} {is : List Instr} {w : BitVec 32} :
      i.encode = some [w.toNat] → im.fetch p = some w →
      Placed im is (p + 4) r → Placed im (i :: is) p r
  | address {p r : Addr} {d : AArch64.Reg} {name : String} {off : Nat} {is : List Instr} {w w' : BitVec 32} :
      AddressWords d p (im.symbols name + BitVec.ofNat 64 off) w w' →
      im.fetch p = some w → im.fetch (p + 4) = some w' →
      Placed im is (p + 8) r → Placed im (.adrOffset d name off :: is) p r
  | symbol {p r : Addr} {d : AArch64.Reg} {name : String} {is : List Instr} {w w' : BitVec 32} :
      AddressWords d p (im.symbols name) w w' →
      im.fetch p = some w → im.fetch (p + 4) = some w' →
      Placed im is (p + 8) r → Placed im (.vg (.adrSym d name) :: is) p r
  -- Any run of NOPs implements the silent step. Where it ends affects
  -- only speed, and the loaded words fix its length.
  | align {p q r : Addr} {k n : Nat} {pcs : List Addr} {is : List Instr} :
      Legal (.align k) → Padding im p n q pcs →
      Placed im is q r → Placed im (.vg (.align k) :: is) p r

theorem Placed.run {is} (h : Placed im is p r) (scope : Supported is) :
    ∃ D, UniqueTrace D ∧ ∀ {s b : State} {t : List Leak} {a : Machine},
    RindRelated s a → s.vg.syms = im.symbols → a.pc = p → execBlock isa is s = some (b, t) →
    ∃ pcs z, SailExec im a pcs z ∧ RindRelated b z ∧ b.vg.syms = im.symbols ∧ z.pc = r ∧
      (∃ data, D t pcs data ∧ z.trace = a.trace ++ data) ∧
      ∀ u, execBlock isa is (feed s u) = some (feed b u, t) := by
  induction h with
  | nil =>
    refine ⟨Fixed [], uniqueFixed _, ?_⟩
    intro s b t a rel sym pc ok
    simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨[], a, .nil a, rel, sym, pc, ⟨[], ⟨rfl,rfl,rfl⟩, by simp⟩, fun _ => rfl⟩
  | @word p r i is w enc fetch _ ih =>
    obtain ⟨ref, ready, stable, count⟩ := scope i (by simp) (by rw [enc]; simp)
    obtain ⟨n, count⟩ := count
    obtain ⟨D, hd, ih⟩ := ih (fun i hi => scope i (List.mem_cons_of_mem _ hi))
    refine ⟨Chain (WordTrace p i n) D, UniqueTrace.chain (uniqueWord _ _ _) hd, ?_⟩
    intro s b t a rel sym pc ok
    rw [execBlock] at ok
    cases e : exec i s with
    | none => simp [e] at ok
    | some m =>
      simp only [e, Option.map_eq_some_iff, Prod.mk.injEq] at ok
      obtain ⟨⟨_, v⟩, rest, rfl, rfl⟩ := ok
      obtain ⟨y, code, go⟩ := ref
      have eq : y = w := BitVec.eq_of_toNat_eq (List.cons.inj (Option.some.inj (code.symm.trans enc))).1
      subst y
      obtain ⟨z, stepOk, rm, ef⟩ := go s a m rel (ready a) e
      obtain ⟨sy, change⟩ := stable s m e
      obtain ⟨pcs, f, path, rf, sf, pf, ⟨data, obs, trace⟩, rerun⟩ :=
        ih rm (sy.trans sym) (ef.pc.trans (congrArg (· + 4) pc)) rest
      refine ⟨_, f, .seq (.word (pc ▸ fetch) stepOk) path, rf, sf, pf, ?_, fun u => ?_⟩
      · exact ⟨_, .join ⟨_, count s, rfl, by rw [pc], rfl⟩ obs, by rw [trace, ef.trace, List.append_assoc]⟩
      simp only [execBlock, (change u).1, (change u).2, rerun u, Option.map_some]
  | @address p r d name off is _ _ words hi lo _ ih =>
    obtain ⟨D, hd, ih⟩ := ih (fun i hi => scope i (List.mem_cons_of_mem _ hi))
    refine ⟨Chain (Fixed [p, p+4]) D, UniqueTrace.chain (uniqueFixed _) hd, ?_⟩
    intro s b t a rel sym pc ok
    let m : State := { s with vg := s.vg.write .x d (s.vg.syms name + BitVec.ofNat 64 off) }
    have e : exec (.adrOffset d name off) s = some m := rfl
    rw [execBlock] at ok
    simp only [e, Option.map_eq_some_iff, Prod.mk.injEq] at ok
    obtain ⟨⟨_, v⟩, rest, rfl, rfl⟩ := ok
    obtain ⟨j, z, first, mid, second, rm, ef⟩ :=
      adrOffset d name off s m a rel e (by rw [sym, pc]; exact words)
    obtain ⟨pcs, f, path, rf, sf, pf, ⟨data, obs, trace⟩, rerun⟩ :=
      ih rm sym (ef.pc.trans (congrArg (· + 8) pc)) rest
    refine ⟨_, f, .seq (.word (pc ▸ hi) first) (.seq (.word ?_ second) path), rf, sf, pf, ?_, fun u => ?_⟩
    · rw [mid, pc]; exact lo
    · refine ⟨data, ?_, by rw [trace, ef.trace]; simp [addrs]⟩
      rw [mid, pc]
      exact .join (t := []) (l := [p,p+4]) (x := []) ⟨rfl,rfl,rfl⟩ obs
    · have e' : exec (.adrOffset d name off) (feed s u) = some (feed m u) := rfl
      simp only [execBlock, e', rerun u, Option.map_some]
      rfl

  | @symbol p r d name is _ _ words hi lo _ ih =>
    obtain ⟨D, hd, ih⟩ := ih (fun i hi => scope i (List.mem_cons_of_mem _ hi))
    refine ⟨Chain (Fixed [p, p+4]) D, UniqueTrace.chain (uniqueFixed _) hd, ?_⟩
    intro s b t a rel sym pc ok
    let m : State := { s with vg := s.vg.write .x d (s.vg.syms name) }
    have e : exec (.vg (.adrSym d name)) s = some m := rfl
    rw [execBlock] at ok
    simp only [e, Option.map_eq_some_iff, Prod.mk.injEq] at ok
    obtain ⟨⟨_, v⟩, rest, rfl, rfl⟩ := ok
    obtain ⟨j, z, first, mid, second, rm, ef⟩ :=
      rindSymbol d name s m a rel e (by rw [sym, pc]; exact words)
    obtain ⟨pcs, f, path, rf, sf, pf, ⟨data, obs, trace⟩, rerun⟩ :=
      ih rm sym (ef.pc.trans (congrArg (· + 8) pc)) rest
    refine ⟨_, f, .seq (.word (pc ▸ hi) first) (.seq (.word ?_ second) path), rf, sf, pf, ?_, fun u => ?_⟩
    · rw [mid, pc]; exact lo
    · refine ⟨data, ?_, by rw [trace, ef.trace]; simp [addrs, AArch64.addrs]⟩
      rw [mid, pc]
      exact .join (t := []) (l := [p,p+4]) (x := []) ⟨rfl,rfl,rfl⟩ obs
    · have e' : exec (.vg (.adrSym d name)) (feed s u) = some (feed m u) := rfl
      simp only [execBlock, e', rerun u, Option.map_some]
      rfl

  | @align p q r k n pcs is _ pad _ ih =>
    obtain ⟨D, hd, ih⟩ := ih (fun i hi => scope i (List.mem_cons_of_mem _ hi))
    refine ⟨Chain (Fixed pcs) D, UniqueTrace.chain (uniqueFixed _) hd, ?_⟩
    intro s b t a rel sym pc ok
    have e : exec (.vg (.align k)) s = some s := rfl
    rw [execBlock] at ok
    simp only [e, Option.map_eq_some_iff, Prod.mk.injEq] at ok
    obtain ⟨⟨_, v⟩, rest, rfl, rfl⟩ := ok
    have rm : RindRelated s { a with pc := q } :=
      ⟨⟨rel.gpr, rel.sp, rel.nzcv, rel.dit, rel.low, rel.mem⟩, rel.fp⟩
    obtain ⟨l, z, path, rb, sb, pz, ⟨data, obs, log⟩, rerun⟩ := ih rm sym rfl rest
    refine ⟨_, z, .seq (pad.run a pc) path, rb, sb, pz,
      ⟨data, .join (t := []) (l := pcs) (x := []) ⟨rfl,rfl,rfl⟩ obs, log⟩, fun u => ?_⟩
    have e' : exec (.vg (.align k)) (feed s u) = some (feed s u) := rfl
    simp only [execBlock, e', rerun u, Option.map_some]
    rfl

theorem Placed.lifts {is} (h : Placed im is p r) (scope : Supported is) : Lifts im (.block is) p r := by
  obtain ⟨D, hd, go⟩ := h.run scope
  refine ⟨D, hd, ?_⟩
  intro s a n rel sym pc total
  obtain ⟨t, b, e, _⟩ := total s.vg.unknowns
  cases e with
  | block ok =>
    obtain ⟨pcs, z, path, rb, sb, pz, obs, rerun⟩ := go rel sym pc ok
    refine ⟨t, b, [], pcs, z, ?_, path, rb, sb, pz, obs⟩
    intro tail
    rw [show supply [] tail = tail by funext i; simp [supply]]
    exact .block (rerun tail)

theorem Lifts.branch {cond : Cond} {u : Addr} (test : Routes im cond p q u)
    (yes : Lifts im c q r) (no : Lifts im d u r) : Lifts im (.ite cond c d) p r := by
  obtain ⟨D, hd, yes⟩ := yes
  obtain ⟨E, he, no⟩ := no
  refine ⟨Choice p D E, hd.choice p he, ?_⟩
  intro s a n rel sym pc total
  have stable (u : Inputs) : isa.eval cond (feed s u) = isa.eval cond s := by
    cases cond with
    | vg c => cases c <;> rfl
    | flags cc => cases cc <;> rfl
  have flag : ∃ x, isa.eval cond s = some x := by
    obtain ⟨_, _, run, _⟩ := total s.vg.unknowns
    cases run with
    | iteT e _ | iteF e _ => exact ⟨_, e⟩
  obtain ⟨x, hx⟩ := flag
  have stepOk := test s a x rel.toRelated hx pc
  have ra : RindRelated s { a with pc := if x then q else u } := ⟨⟨rel.gpr, rel.sp, rel.nzcv, rel.dit, rel.low, rel.mem⟩, rel.fp⟩
  cases x
  · have sub : Total d s n := by
      intro u
      obtain ⟨_, _, run, h⟩ := total u
      cases run with
      | iteT e _ => rw [stable, hx] at e; contradiction
      | iteF _ run => exact ⟨_, _, run, by simp at h; omega⟩
    obtain ⟨t, b, xs, pcs, z, e, path, rb, sb, pz, data, obs, trace⟩ := no _ _ n ra sym rfl sub
    exact ⟨.branch false :: t, b, xs, _, z, fun u => .iteF ((stable _).trans hx) (e u),
      .seq stepOk path, rb, sb, pz, data, by rw [pc]; exact .no obs, trace⟩
  · have sub : Total c s n := by
      intro u
      obtain ⟨_, _, run, h⟩ := total u
      cases run with
      | iteF e _ => rw [stable, hx] at e; contradiction
      | iteT _ run => exact ⟨_, _, run, by simp at h; omega⟩
    obtain ⟨t, b, xs, pcs, z, e, path, rb, sb, pz, data, obs, trace⟩ := yes _ _ n ra sym rfl sub
    exact ⟨.branch true :: t, b, xs, _, z, fun u => .iteT ((stable _).trans hx) (e u),
      .seq stepOk path, rb, sb, pz, data, by rw [pc]; exact .yes obs, trace⟩

theorem Lifts.jump {w : BitVec 32} {off : Int}
    (fetch : im.fetch p = some w) (edge : JumpAt off w)
    (body : Lifts im c (p + BitVec.ofInt 64 (4 * off)) r) : Lifts im c p r := by
  obtain ⟨D, hd, body⟩ := body
  refine ⟨Chain (Fixed [p]) D, UniqueTrace.chain (uniqueFixed _) hd, ?_⟩
  intro s a n rel sym pc total
  have ra : RindRelated s (target a off true) := ⟨⟨rel.gpr, rel.sp, rel.nzcv, rel.dit, rel.low, rel.mem⟩, rel.fp⟩
  obtain ⟨t, b, xs, pcs, z, e, path, rb, sb, pz, data, obs, trace⟩ := body _ _ n ra sym (by simp [target, pc]) total
  exact ⟨t, b, xs, _, z, e, .seq (.word (pc ▸ fetch) (edge a)) path, rb, sb, pz,
    data, by rw [pc]; exact .join (t := []) (l := [p]) (x := []) ⟨rfl,rfl,rfl⟩ obs, trace⟩

/-- The trace determines the observations through RET, including which
return site is reached by a routine with multiple exits. -/
def ThroughRet (im : Image) (c : Prog isa) (p : Addr) : Prop :=
    ∃ D, UniqueTrace D ∧ ∀ {s a} (trace : List Leak) (post : State → Prop),
      RindRelated s a → s.vg.syms = im.symbols → a.pc = p →
      (∀ u, ∃ b, Exec isa c (feed s u) trace b ∧ b.vg.gpr .x30 = s.vg.gpr .x30 ∧ post b) →
      ∃ pcs data z b, SailExec im a pcs z ∧ RindRelated b z ∧ z.pc = a.x 30 ∧ post b ∧
        D trace pcs data ∧ z.trace = a.trace ++ data

/-- ABI preservation discharges the outer return. The model proof is used
at the internally constructed stream, after the last call has been linked. -/
theorem Lifts.routine (body : Lifts im c p r)
    (ret : im.fetch r = some (.ofNat 32 AArch64.retWord)) :
    ThroughRet im c p := by
  obtain ⟨D, hd, body⟩ := body
  refine ⟨Chain D (Fixed [r]), hd.chain (uniqueFixed _), ?_⟩
  intro s a trace post rel sym pc contract
  have total : Total c s trace.length := by
    intro u
    obtain ⟨b, e, _⟩ := contract u
    exact ⟨_, b, e, Nat.le_refl _⟩
  obtain ⟨t, b, xs, pcs, z, e, path, rb, _, pz, data, obs, log⟩ := body s a _ rel sym pc total
  obtain ⟨f, run, link, ok⟩ := contract (supply xs b.vg.unknowns)
  have eq : f = b := (run.det (e b.vg.unknowns)).2
  subst f
  have valid : isa.ret s b = some b := by simp [isa, AArch64.ret, link]
  obtain ⟨m, stepOk, rm, ef⟩ := rind_returns s b b z rb valid
  refine ⟨_, data, m, b, .seq path (.word (pz ▸ ret) stepOk), rm,
    ef.pc.trans (rel.gpr .x30).symm, ok, ?_, by simpa [log] using ef.trace⟩
  rw [(run.det (e b.vg.unknowns)).1, pz]
  simpa using (Chain.join (E := Fixed [r]) obs (u := []) (k := [r]) (y := []) ⟨rfl,rfl,rfl⟩)

/-- A tail branch can select two different return sites. The trace fixes
the selected arm for every input stream. -/
theorem ThroughRet.branch {cond : Cond} (test : Routes im cond p q r)
    (yes : ThroughRet im c q) (no : ThroughRet im d r) :
    ThroughRet im (.ite cond c d) p := by
  obtain ⟨D, hd, yes⟩ := yes
  obtain ⟨E, he, no⟩ := no
  refine ⟨Choice p D E, hd.choice p he, ?_⟩
  intro s a trace post rel sym pc contract
  obtain ⟨_, e, _⟩ := contract s.vg.unknowns
  have next (q) : RindRelated s { a with pc := q } :=
    ⟨⟨rel.gpr, rel.sp, rel.nzcv, rel.dit, rel.low, rel.mem⟩, rel.fp⟩
  cases e with
  | @iteT _ _ _ _ _ t eval _ =>
    obtain ⟨_, _, _, _, path, rb, lr, ok, obs, log⟩ :=
      yes t post (next q) sym rfl fun u => by
        obtain ⟨v, run, h⟩ := contract u
        cases run with | iteT _ sub => exact ⟨v, sub, h⟩
    exact ⟨_, _, _, _, .seq (test s a true rel.toRelated eval pc) path, rb, lr, ok,
      by rw [pc]; exact .yes obs, log⟩
  | @iteF _ _ _ _ _ t eval _ =>
    obtain ⟨_, _, _, _, path, rb, lr, ok, obs, log⟩ :=
      no t post (next r) sym rfl fun u => by
        obtain ⟨v, run, h⟩ := contract u
        cases run with | iteF _ sub => exact ⟨v, sub, h⟩
    exact ⟨_, _, _, _, .seq (test s a false rel.toRelated eval pc) path, rb, lr, ok,
      by rw [pc]; exact .no obs, log⟩

/-- The direction comparison before a tail branch consumes no inputs and
leaves the outer link intact. -/
theorem ThroughRet.cmp {reg : AArch64.Reg} (cmp : Placed im [.cmpImmW reg 0] p q)
    (scope : Supported [.cmpImmW reg 0]) (tail : ThroughRet im c q) :
    ThroughRet im (.seq (.block [.cmpImmW reg 0]) c) p := by
  obtain ⟨D, hd, first⟩ := cmp.run scope
  obtain ⟨E, he, go⟩ := tail
  refine ⟨Chain D E, hd.chain he, ?_⟩
  intro s a t post rel sym pc contract
  let m := { s with vg := s.vg.flagsAdd (s.vg.read .w reg) (~~~0#32) true }
  obtain ⟨_, z, path, rm, sm, pz, ⟨_, obs, log⟩, rerun⟩ :=
    first (b := m) (t := []) rel sym pc rfl
  obtain ⟨_, _, _, _, path', rb, lr, ok, obs', log'⟩ :=
    go t post rm sm pz fun u => by
      obtain ⟨v, run, h⟩ := contract u
      cases run with | seq l r =>
      cases l with | block e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans (rerun u)))
      exact ⟨v, r, h⟩
  exact ⟨_, _, _, _, .seq path path', rb, lr.trans ((rm.gpr .x30).trans (rel.gpr .x30).symm),
    ok, .join obs obs', by rw [log', log, List.append_assoc]⟩

end ArmPilot.Routine
