module
public import Rind.Aarch64.Asm
@[expose] public section

/-! # Blocks and counted loops, without their traces

What the functional proofs of rind's own AArch64 kernels share: `Runs` says
that a block runs from one state to another, `Keeps` that only the registers
listed change, and `count_down` runs the `subs`/`b.ne` loops they count
blocks with. `Rind.Aarch64.Taint` proves what their traces depend on. -/

open VG VG.AArch64

namespace rind.aarch64.asm

def Runs (is : List Ins) (s t : S) := ∃ tr, execBlock I is s = some (t, tr)

theorem Runs.append {a b : List Ins} {s t u : S} (ha : Runs a s t) (hb : Runs b t u) :
    Runs (a ++ b) s u := by
  obtain ⟨_, h⟩ := ha
  obtain ⟨_, h'⟩ := hb
  exact ⟨_, execBlock_append_of h h'⟩

theorem runOf {is : List Ins} {s : S} {P : S → Prop} {u : S} {tr : List Leak}
    (h : execBlock I is s = some (u, tr)) (hu : P u) : ∃ t, Runs is s t ∧ P t :=
  ⟨u, ⟨tr, h⟩, hu⟩

/-- A block made of `m` pieces, each keeping `Q` one step further. -/
theorem runs_range (f : Nat → List Ins) (Q : Nat → S → Prop) {s : S} (h0 : Q 0 s) :
    ∀ m, (∀ j u, j < m → Q j u → ∃ u', Runs (f j) u u' ∧ Q (j + 1) u') →
      ∃ u, Runs ((List.range m).flatMap f) s u ∧ Q m u
  | 0, _ => ⟨s, ⟨[], rfl⟩, h0⟩
  | m + 1, step => by
    obtain ⟨u, r, q⟩ := runs_range f Q h0 m (fun j u hj => step j u (by omega))
    obtain ⟨u', r', q'⟩ := step m u (by omega) q
    refine ⟨u', ?_, q'⟩
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact r.append r'

/-- `u` is `t` but for the vector registers `vs`, the general registers `gs`
and the flags. -/
def Keeps (t u : S) (vs : List VReg) (gs : List Reg) : Prop :=
  Frame t u vs gs ∧ u.vg.mem = t.vg.mem

theorem Keeps.trans {s t u : S} {vs gs} (h : Keeps s t vs gs) (h' : Keeps t u vs gs) :
    Keeps s u vs gs :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem Keeps.mono {t u : S} {vs gs vs' gs'} (h : Keeps t u vs gs) (hv : ∀ r ∈ vs, r ∈ vs')
    (hg : ∀ r ∈ gs, r ∈ gs') : Keeps t u vs' gs' :=
  ⟨h.1.mono hv hg, h.2⟩

theorem Keeps.frame {t u : S} {vs gs} (h : Keeps t u vs gs) : Frame t u vs gs := h.1

theorem load_congr {s t : S} (hrd : t.vg.rd = s.vg.rd) (hwr : t.vg.wr = s.vg.wr) {a : Addr}
    {n : Nat} (h : t.vg.mem.read a n = s.vg.mem.read a n) : t.vg.load a n = s.vg.load a n := by
  simp only [VG.AArch64.State.load, hrd, hwr, h]

theorem inRead {g : VG.AArch64.State} {a : Addr} {n : Nat} (h : InRegions g.wr a n) :
    InRegions (g.rd ++ g.wr) a n :=
  let ⟨r, hr, hc⟩ := h; ⟨r, List.mem_append_right _ hr, hc⟩

theorem loop_run {body : Prog I} {cnd : Rind.AArch64.Cond} (Inv : Nat → S → Prop)
    (count : Nat) (step : ∀ c t, Inv c t → c < count → ∃ t' tr, Exec I body t tr t' ∧
      I.eval cnd t' = some (decide (c + 1 < count)) ∧ Inv (c + 1) t') :
    ∀ m c t, Inv c t → c + m + 1 = count → ∃ t' tr, Exec I (.loop body cnd) t tr t' ∧ Inv count t'
  | 0, c, t, h, e => by
    obtain ⟨t', tr, x, ev, h'⟩ := step c t h (by omega)
    exact ⟨t', _, Exec.loopExit x (by rw [ev]; simp; omega), by rwa [show count = c + 1 by omega]⟩
  | m + 1, c, t, h, e => by
    obtain ⟨t', tr, x, ev, h'⟩ := step c t h (by omega)
    obtain ⟨t'', tr', x', h''⟩ := loop_run Inv count step m (c + 1) t' h' (by omega)
    exact ⟨t'', _, Exec.loopNext x (by rw [ev]; simp; omega) x', h''⟩

/-- `add x2, x2, #n` and `subs r, r, #1`, which end each iteration. -/
theorem advance (t : S) (r : Reg) (hr : r ≠ .x2) (n : Nat) (hn : n < 4096) :
    ∃ u, Runs [.vg (.addImm .x .x2 .x2 n), .subsImm r r 1] t u ∧
      u.vg.gpr .x2 = t.vg.gpr .x2 + BitVec.ofNat 64 n ∧
      u.vg.gpr r = t.vg.gpr r - 1 ∧
      I.eval (.flags .ne) u = some (!decide (u.vg.gpr r = 0)) ∧ Keeps t u [] [.x2, r] := by
  have sub (a : Addr) : adcV a (~~~1#64) true = a - 1 := by
    change a + 18446744073709551614#64 + 1#64 = _
    bv_omega
  apply runOf
  · rw [execBlock_acc]
    a64_run [hn, hr]
    rfl
  · refine ⟨by simp [Ne.symm hr], by simp only [gpr_addWithCarry, ↓reduceIte, sub], ?_,
      ⟨⟨?_, fun _ _ => rfl, rfl, rfl, rfl⟩, rfl⟩⟩
    · simp only [gpr_addWithCarry, ↓reduceIte]; rfl
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx; simp [hx]

/-- A loop that counts `r` down from `m` to zero, each iteration taking `Q` one
step further. -/
theorem count_down (r : Reg) (body : List Ins) (Q : Nat → S → Prop) {m : Nat} {t : S} (hm : 0 < m)
    (init : Q 0 t) (x : (t.vg.gpr r).toNat = m)
    (step : ∀ j v, Q j v → j < m → ∃ w, Runs body v w ∧ Q (j+1) w ∧
      w.vg.gpr r = v.vg.gpr r - 1 ∧ I.eval (.flags .ne) w = some (!decide (w.vg.gpr r = 0))) :
    ∃ u tr, Exec I (.loop (.block body) (.flags .ne)) t tr u ∧ Q m u := by
  obtain ⟨u, _, e, q, _⟩ := loop_run (body := .block body) (cnd := .flags .ne)
    (fun j v => Q j v ∧ (v.vg.gpr r).toNat = m - j) m (by
      intro j v ⟨q, cnt⟩ hj
      obtain ⟨w, ⟨_, run⟩, q', sub, flag⟩ := step j v q hj
      refine ⟨w, _, Exec.block run, ?_, q', by rw [sub]; bv_omega⟩
      rw [flag, sub]; congr 1
      by_cases h : j + 1 < m <;> simp [h] <;> bv_omega)
    (m-1) 0 t ⟨init, by simpa using x⟩ (by omega)
  exact ⟨u, _, e, q⟩

/-- CBZ on the count `m` in `r`. -/
theorem eval_cbz {t : S} {r : Reg} {m : Nat} (x : (t.vg.gpr r).toNat = m) :
    I.eval (.vg (.zero .x r)) t = some (decide (m = 0)) := by
  change some (t.vg.gpr r == 0) = _
  by_cases hm : m = 0 <;> simp [hm] <;> bv_omega

/-- B.EQ is taken exactly when B.NE is not. -/
theorem eval_eq {t : S} {b : Bool} (h : I.eval (.flags .ne) t = some (!b)) :
    I.eval (.flags .eq) t = some b := by
  change some (CondCode.ne.holds t.vg) = _ at h
  change some (CondCode.eq.holds t.vg) = _
  simp only [CondCode.holds, Option.some.injEq] at h ⊢
  cases b <;> simp_all

end rind.aarch64.asm
