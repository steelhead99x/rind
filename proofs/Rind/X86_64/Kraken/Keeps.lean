module
public import Rind.X86_64.Kraken.Observed
public import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Inline
import VerifiedGarbage.Proof.Framework.X86_64.Frame
import VerifiedGarbage.Proof.Framework.X86_64.Masked
import VerifiedGarbage.Proof.Framework.X86_64.Syms

/-!
# What every step keeps

No step changes a symbol's address or a readable region, or writes outside
`reach`: the writable regions and the stack the code may still claim. So
memory apart from `reach` at entry holds its contents for a whole run.
-/

@[expose] public section
namespace Rind.X86_64.Ground
open VG (Region Frame)

/-- The writable regions, and below the claimed stack at their head the
bytes down to `lo` that it may grow over. -/
def reach (s : State) : List Region :=
  match s.vg.wr with
  | [] => []
  | r :: rs => ⟨s.lo, r.base.toNat - s.lo.toNat⟩ :: r :: rs

/-- The stack has room for a return address below any `rsp` it allows, so no
push wraps around the address space. -/
def Clear (s : State) : Prop := 8 ≤ s.lo.toNat ∧ ∀ r ∈ s.vg.wr.head?, s.lo.toNat ≤ r.base.toNat

structure Keeps (s t : State) : Prop where
  syms : t.vg.syms = s.vg.syms
  rd : t.vg.rd = s.vg.rd
  reach : ∀ x, (∃ r ∈ reach t, r.Contains x 1) → ∃ r ∈ reach s, r.Contains x 1
  mem : Frame (Ground.reach s) s.vg.mem t.vg.mem
  /-- No region comes to wrap around the address space. -/
  fits : (∀ r ∈ Ground.reach s, r.base.toNat + r.len ≤ 2 ^ 64) →
    ∀ r ∈ Ground.reach t, r.base.toNat + r.len ≤ 2 ^ 64
  /-- Steps draw unknowns but make none. -/
  zeros : (∀ n, s.vg.unknowns n = 0) → ∀ n, t.vg.unknowns n = 0
  clear : Clear s → Clear t

theorem Keeps.refl (s : State) : Keeps s s := ⟨rfl, rfl, fun _ => id, .refl _ _, id, id, id⟩

theorem Keeps.trans {s t u : State} (a : Keeps s t) (b : Keeps t u) : Keeps s u where
  syms := b.syms.trans a.syms
  rd := b.rd.trans a.rd
  reach x h := a.reach x (b.reach x h)
  mem x hx := (b.mem x fun r hr c =>
    let ⟨r', hr', c'⟩ := a.reach x ⟨r, hr, c⟩
    hx r' hr' c').trans (a.mem x hx)
  fits h := b.fits (a.fits h)
  zeros h := b.zeros (a.zeros h)
  clear h := b.clear (a.clear h)

theorem wr_reach {s : State} {r : Region} (h : r ∈ s.vg.wr) : r ∈ reach s := by
  unfold reach
  split
  · rename_i nil; rw [nil] at h; cases h
  · rename_i cons; rw [cons] at h; exact .tail _ h

/-- A step of VG's part of the state that writes only its writable regions. -/
structure Wrote (g g' : Cpu) : Prop where
  syms : g'.syms = g.syms
  rd : g'.rd = g.rd
  wr : g'.wr = g.wr
  unknowns : g'.unknowns = g.unknowns
  mem : Frame g.wr g.mem g'.mem

theorem Wrote.keeps {s t : State} (h : Wrote s.vg t.vg) (lo : t.lo = s.lo) : Keeps s t := by
  have eq : Ground.reach t = Ground.reach s := by unfold Ground.reach; rw [h.wr, lo]
  exact ⟨h.syms, h.rd, fun x => by rw [eq]; exact id, h.mem.mono fun _ => wr_reach,
    by rw [eq]; exact id, by rw [h.unknowns]; exact id, by unfold Clear; rw [h.wr, lo]; exact id⟩

/-- Nothing but registers and flags changes. -/
theorem Wrote.still {g g' : Cpu}
    (h : (g'.syms, g'.rd, g'.wr, g'.unknowns, g'.mem) = (g.syms, g.rd, g.wr, g.unknowns, g.mem)) :
    Wrote g g' := by
  simp only [Prod.mk.injEq] at h
  obtain ⟨syms, rd, wr, unknowns, mem⟩ := h
  exact ⟨syms, rd, wr, unknowns, by rw [mem]; exact .refl _ _⟩

theorem Wrote.setVy (g : Cpu) (d : VG.X86_64.VReg) (v : BitVec 256) : Wrote g (g.setVy d v) := by
  cases d <;> exact .still rfl

theorem Wrote.exec {i} {g g' : Cpu} (e : VG.X86_64.exec i g = some g') : Wrote g g' :=
  have ctx := VG.X86_64.exec_ctx e
  ⟨ctx.1, ctx.2.2.1, ctx.2.2.2, ctx.2.1, VG.X86_64.exec_frame e⟩

private theorem Wrote.store {g : Cpu} {a : VG.Addr} {w : Nat} (v : BitVec w)
    (h : VG.InRegions g.wr a (w / 8)) : Wrote g { g with mem := g.mem.writeW a v } := by
  obtain ⟨r, hr, c⟩ := h
  exact ⟨rfl, rfl, rfl, rfl, (Frame.refl _ _).writeW hr v c⟩

private theorem Wrote.store8 {g g' : Cpu} {a v} (e : g.store8 a v = some g') : Wrote g g' := by
  unfold VG.X86_64.State.store8 at e; split at e <;> cases e; exact .store v ‹_›
private theorem Wrote.store16 {g g' : Cpu} {a v} (e : g.store16 a v = some g') : Wrote g g' := by
  unfold VG.X86_64.State.store16 at e; split at e <;> cases e; exact .store v ‹_›
private theorem Wrote.store32 {g g' : Cpu} {a v} (e : g.store32 a v = some g') : Wrote g g' := by
  unfold VG.X86_64.State.store32 at e; split at e <;> cases e; exact .store v ‹_›
private theorem Wrote.store64 {g g' : Cpu} {a v} (e : g.store64 a v = some g') : Wrote g g' := by
  unfold VG.X86_64.State.store64 at e; split at e <;> cases e; exact .store v ‹_›
private theorem Wrote.store128 {g g' : Cpu} {a v} (e : g.store128 a v = some g') : Wrote g g' := by
  unfold VG.X86_64.State.store128 at e; split at e <;> cases e; exact .store v ‹_›
private theorem Wrote.store256 {g g' : Cpu} {a v} (e : g.store256 a v = some g') : Wrote g g' := by
  unfold VG.X86_64.State.store256 at e; split at e <;> cases e; exact .store v ‹_›
private theorem Wrote.setVz (g : Cpu) (d : VG.X86_64.VReg) (a b c e : BitVec 128) : Wrote g (g.setVz d a b c e) := by
  cases d <;> exact .still rfl
private theorem Wrote.masked {g g' : Cpu} {a k v} (e : g.storeMasked512B a k v = some g') : Wrote g g' := by
  have mem := VG.X86_64.State.storeMasked512B_frame e
  obtain ⟨_, rfl⟩ := VG.X86_64.State.storeMasked512B_eq e
  exact ⟨rfl, rfl, rfl, rfl, mem⟩

/-- Moving the stack pointer trades bytes between the claimed stack and the
rest of `reach`. The bytes it releases lose their values. -/
theorem moveSp_keeps {s t : State} {v : VG.Addr} (e : moveSp s v = some t) : Keeps s t := by
  simp only [moveSp, Option.bind_eq_some_iff] at e
  obtain ⟨n, claim, e⟩ := e
  unfold claimed at claim
  split at claim <;> try contradiction
  rename_i r rs wr
  split at claim <;> cases claim
  rename_i top
  obtain ⟨base, len⟩ := r
  dsimp only at top
  subst top
  have here : reach s = ⟨s.lo, (s.vg.gpr .rsp).toNat - s.lo.toNat⟩ :: ⟨s.vg.gpr .rsp, len⟩ :: rs := by
    simp only [reach, wr]
  split at e
  · rename_i bounds
    cases e
    refine ⟨rfl, rfl, ?_, .refl _ _, ?_, id, fun h => ⟨h.1, fun r hr => ?_⟩⟩
    simp only [reach, wr, List.tail_cons, List.mem_cons, exists_eq_or_imp, Region.Contains]
    rintro x (h | h | h)
    · left; omega
    · by_cases c : (x - s.vg.gpr .rsp).toNat + 1 ≤ len
      · exact .inr (.inl c)
      · left; bv_omega
    · exact .inr (.inr h)
    · simp only [reach, wr, List.tail_cons, List.mem_cons, forall_eq_or_imp]
      exact fun ⟨_, b, c⟩ => ⟨by omega, by omega, c⟩
    · cases hr; exact bounds.1
  · split at e <;> cases e
    rename_i bounds
    refine ⟨rfl, rfl, ?_, ?_, ?_, fun h n => h _, fun h => ⟨h.1, fun r hr => ?_⟩⟩
    · simp only [reach, wr, List.tail_cons, List.mem_cons, exists_eq_or_imp, Region.Contains]
      rintro x (h | h | h)
      · by_cases c : (x - s.lo).toNat + 1 ≤ (s.vg.gpr .rsp).toNat - s.lo.toNat
        · exact .inl c
        · right; left; bv_omega
      · right; left; bv_omega
      · exact .inr (.inr h)
    · intro x hx
      dsimp only at bounds
      refine VG.X86_64.lose_frame _ _ _ _ x fun r hr c => ?_
      obtain rfl := List.mem_singleton.mp hr
      refine hx ⟨s.vg.gpr .rsp, len⟩ (by rw [here]; exact .tail _ (.head _)) ?_
      simp only [Region.Contains] at c ⊢
      omega
    · simp only [reach, wr, List.tail_cons, List.mem_cons, forall_eq_or_imp]
      exact fun ⟨_, b, c⟩ => ⟨by omega, by omega, c⟩
    · have low := h.2 _ (by rw [wr]; rfl)
      cases hr
      exact Nat.le_trans low (Nat.le_of_lt bounds.1)

theorem exec_keeps {i : Instr} {s t : State} (e : exec i s = some t) : Keeps s t := by
  unfold exec at e
  split at e
  -- `split` would unfold `moveSp`, so the forms that move `rsp` go first.
  all_goals first
    | exact moveSp_keeps e
    | (split at e
       · cases e
       · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
         obtain ⟨u, move, g, store, rfl⟩ := e
         exact (moveSp_keeps move).trans (Wrote.keeps (Wrote.store64 store) rfl))
    | (split at e
       · cases e
       · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
         obtain ⟨_, _, u, move, rfl⟩ := e
         exact (moveSp_keeps move).trans (Wrote.keeps (.still rfl) rfl))
    | (split at e
       · simp only [Option.bind_eq_some_iff] at e
         obtain ⟨_, _, move⟩ := e
         refine Keeps.trans ?_ (moveSp_keeps move)
         exact Wrote.keeps (.still rfl) rfl
       · cases e)
    | skip
  all_goals
    try dsimp only at e
    repeat' first
      | split at e
      | simp only [Option.map_eq_some_iff, Option.some.injEq, reduceCtorEq] at e
  all_goals
    first
    | subst e
    | (obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := e)
    | (obtain ⟨_, step, rfl⟩ := e)
  all_goals first
    | refine Wrote.keeps ?_ rfl
    | (split
       · exact Wrote.keeps (.still rfl) rfl
       · exact .refl _)
  all_goals first
    | exact .exec step
    | exact .store64 step
    | exact .store128 step
    | exact .store256 step
    | exact .store32 step
    | exact .store16 step
    | exact .store8 step
    | exact .masked step
    | exact .still rfl
    | exact .setVy _ _ _
    | exact .setVz _ _ _ _ _ _
    | (have w := Wrote.store64 step; exact ⟨w.syms, w.rd, w.wr, w.unknowns, w.mem⟩)
    | (rename_i op; cases op <;> exact .setVz _ _ _ _ _ _)
    | (split <;> exact .still rfl)
    | (rename_i op _ _ _; cases op <;> exact .still rfl)

/-- A call may write its return address below the claimed stack. -/
theorem call_keeps {s t : State} (e : call s = some t) : Keeps s t := by
  simp only [call, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
  obtain ⟨u, move, g, store, rfl⟩ := e
  have k := (moveSp_keeps move).trans (Wrote.keeps (t := { u with vg := g }) (Wrote.store64 store) rfl)
  exact ⟨k.syms, k.rd, k.reach, k.mem, k.fits, fun h n => k.zeros h (n + 1), k.clear⟩

theorem ret_keeps {entry s t : State} (e : ret entry s = some t) : Keeps s t := by
  unfold ret at e
  split at e <;> try contradiction
  exact moveSp_keeps e

theorem Exec.keeps {f} {code : VG.Prog (tracing f)} {s t : State} {l}
    (e : VG.Exec (tracing f) code s l t) : Keeps s t := by
  induction e with
  | @block items s t l e =>
    induction items generalizing s l with
    | nil => cases e; exact .refl _
    | cons i items ih =>
      rw [VG.execBlock] at e
      split at e <;> try contradiction
      rename_i step
      obtain ⟨⟨_, _⟩, rest, eq⟩ := Option.map_eq_some_iff.mp e
      cases eq
      exact (exec_keeps step).trans (ih rest)
  | seq _ _ a b => exact a.trans b
  | iteT _ _ ih | iteF _ _ ih | loopExit _ _ ih => exact ih
  | loopNext _ _ _ a b => exact a.trans b
  | call enter _ leave ih => exact ((call_keeps enter).trans ih).trans (ret_keeps leave)
  | frame push | icall push | icallNext push => cases push

/-- info: 'Rind.X86_64.Ground.Exec.keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Exec.keeps

end Rind.X86_64.Ground
