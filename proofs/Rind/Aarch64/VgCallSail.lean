module
public import Rind.Aarch64.VgCall
public import Rind.Aarch64.VgContracts
public import Rind.Aarch64.VgListing
@[expose] public section

/-!
# Running VG's contracts on Arm's Sail model

`onSail` carries a registered contract from VG's instruction model to the
machine, and `vgRuns` restates its result for `VgRuns.spec`. `Source.functional`
and `Source.ct` are VG's proofs, `listed` places the emitted words, and the
ArmPilot lift executes them.
-/

open VG VG.AArch64
namespace ArmPilot.Routine

/-- A table's words, read back from any memory that keeps its bytes. -/
theorem static_read {ws : List (BitVec 64)} {m m' : Mem} {p : Addr} (h : (vgStatic ws).At m p)
    (same : ∀ x, (⟨p, 8 * ws.length⟩ : Region).Contains x 1 → m' x = m x) :
    ∀ j < ws.length, m'.read (p + BitVec.ofNat 64 (8 * j)) 8 = ws.getD j 0 := by
  intro j hj
  have bytes := h.1
  rw [show (ws.flatMap BitVec.toLEBytes).length = 8 * ws.length from rind.abi.le_length (k := 8) ws,
    ← rind.abi.memoryBytes_congr same] at bytes
  rw [rind.abi.read_le (k := 8) (by decide) bytes j hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rfl

theorem Tabled.immutable {ts : List (String × List (BitVec 64))} {stack n : Nat} {a : State}
    (h : Tabled ts stack a) (le : n ≤ stack) (lt : stack < 2 ^ 64) {m : Mem}
    (frame : Frame (a.wr ++ [below a.sp n]) a.mem m) {f : String} {ws : List (BitVec 64)} (mem : (f, ws) ∈ ts) :
    Static { a with mem := m } f ws := by
  obtain ⟨held, _, apart⟩ := h _ mem
  refine static_read held fun x hx => AArch64.Frame.below_mono frame le lt x fun r hr hr' => ?_
  refine apart r ?_ x hx hr'
  rcases List.mem_append.mp hr with hr | hr
  · exact List.mem_cons_of_mem _ hr
  · exact List.mem_singleton.mp hr ▸ List.mem_cons_self

theorem kept {a b : State} {x y : Machine} (ra : Related a x) (rb : Related b y) (saved : abiPreserved a b)
    (dit : b.dit = a.dit) (x18 : y.x 18 = x.x 18) (x29 : y.x 29 = x.x 29) {rs : List Region}
    (frame : Frame rs a.mem b.mem) : Preserves (fun p => InRegions rs p 1) x y where
  mem p hp := by
    rw [ra.mem, rb.mem]
    exact frame p fun r hr h => absurd (show InRegions rs p 1 from ⟨r, hr, h⟩) (of_decide_eq_false hp)
  sp := by rw [ra.sp, rb.sp, saved.2.1]
  dit := by rw [ra.dit, rb.dit, dit]
  gpr i lo hi := by
    have keep (r : Reg) (hr : r ∈ preserved) : y.x r.index = x.x r.index := by
      rw [ra.gpr, rb.gpr, saved.1 r hr]
    rcases show i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨
      i = 29 ∨ i = 30 by omega with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact x18
    · exact keep .x19 (by decide)
    · exact keep .x20 (by decide)
    · exact keep .x21 (by decide)
    · exact keep .x22 (by decide)
    · exact keep .x23 (by decide)
    · exact keep .x24 (by decide)
    · exact keep .x25 (by decide)
    · exact keep .x26 (by decide)
    · exact keep .x27 (by decide)
    · exact keep .x28 (by decide)
    · exact x29
    · exact keep .x30 (by decide)
  vector i lo hi := by
    have keep (r : VReg) (hr : r ∈ preservedV) : (y.z r.index).setWidth 64 = (x.z r.index).setWidth 64 := by
      have := saved.2.2 r hr
      rw [← ra.low, ← rb.low] at this
      have low (v : BitVec 2048) : v.setWidth 64 = (v.setWidth 128).extractLsb' 0 64 := by
        ext i hi
        simp [show i < 128 by omega]
      rw [low, low, this]
    rcases show i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 by omega
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact keep .v8 (by decide)
    · exact keep .v9 (by decide)
    · exact keep .v10 (by decide)
    · exact keep .v11 (by decide)
    · exact keep .v12 (by decide)
    · exact keep .v13 (by decide)
    · exact keep .v14 (by decide)
    · exact keep .v15 (by decide)

/-- Loaded words meet a registered contract on Arm's machine. From every state it admits
they run to the caller, with its postcondition, and states that agree on its public
inputs fetch the same instructions and access the same addresses. -/
def OnSail {name' : String} (src : rind.vg.Source AArch64.target Cosim.Progs.aarch64Routines name') : Prop :=
  ∀ {im : Image} {p : Addr}, LoadedVg im src.code p →
    let tables : Linked.Tables := fun f ws => (f, ws) ∈ vgTables src.code
    Linked.CorrectDirect im tables src.code src.contract p ∧ Linked.ConstantDirect im tables src.code src.contract p

theorem onSail {name' : String} (src : rind.vg.Source AArch64.target Cosim.Progs.aarch64Routines name')
    (inputs : Linked.Independent src.contract) (ok : placeable src.code) : OnSail src := by
  intro im p loaded
  simp only [placeable, Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨r, body, stop⟩ := Linked.Emission.listed (tables := fun f ws => (f, ws) ∈ vgTables src.code) ok.1
    loaded.toLinkedCode (fun t ht => List.mem_append_left _ ht) fun x hx => ⟨loaded.callee x hx, ok.2 x hx,
      fun t ht => List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, hx, ht⟩)⟩
  exact Linked.Registered.direct src (Linked.source src inputs) body.liftsDirect stop

theorem vgReady.placeable {name' : String} {src : rind.vg.Source AArch64.target Cosim.Progs.aarch64Routines name'}
    {code : Prog isa} {stack : Nat} (ready : vgReady code stack)
    (printed : Cosim.Progs.aarch64Routines.lookup name' = some code) : placeable src.code := by
  obtain rfl : src.code = code := Option.some.inj (src.printed.symm.trans printed)
  simp only [vgReady, Bool.and_eq_true] at ready
  exact ready.1.1

theorem vgRuns {name' : String} (src : rind.vg.Source AArch64.target Cosim.Progs.aarch64Routines name')
    (inputs : Linked.Independent src.contract) {code : Prog isa}
    (printed : Cosim.Progs.aarch64Routines.lookup name' = some code) {stack : Nat} (small : stack < 2 ^ 64)
    (ready : vgReady code stack) : VgRuns code stack src.contract.pre src.contract.post := by
  obtain rfl : src.code = code := Option.some.inj (src.printed.symm.trans printed)
  intro s a loaded related syms aligned tabled pre
  simp only [vgReady, Bool.and_eq_true, decide_eq_true_eq] at ready
  obtain ⟨⟨ok, deep⟩, dit⟩ := ready
  obtain ⟨_, _, go⟩ := (onSail src inputs ok loaded).1
  have valid : Linked.Valid s.image _ a src.code.aarch64Depth :=
    ⟨syms, aligned, by omega, fun m f _ _ mem => tabled.immutable deep small f mem⟩
  obtain ⟨_, pcs, _, z, b, runs, rb, link, saved, post, _, log, ⟨_, _, run⟩, _⟩ := go pre related valid rfl
  have dit : b.dit = _ := AArch64.Exec.dit dit run
  have frame := AArch64.Frame.below_mono (AArch64.Exec.frameSp run valid.bound) deep small
  refine ⟨⟨s.image, z⟩, b, ⟨loaded, ⟨pcs, runs⟩, link⟩, rb, post,
    kept related rb saved dit log.x18 log.x29 fun x hx => frame x fun r hr => hx r ?_⟩
  rcases List.mem_append.mp hr with hr | hr
  · exact List.mem_cons_of_mem _ hr
  · exact List.mem_singleton.mp hr ▸ List.mem_cons_self

end ArmPilot.Routine
