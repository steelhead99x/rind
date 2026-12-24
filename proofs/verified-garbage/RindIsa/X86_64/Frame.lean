module
public import RindIsa.X86_64

/-!
# Framing x86_64 executions

A patch supplies replacement bytes at any set of addresses. Execution commutes
with applying it, provided the readable and writable regions and the space
into which the stack can grow exclude those addresses. The two runs use the
same unknowns, including for bytes released by a shrinking stack.
-/

namespace Rind.X86_64

open VG (Addr Byte Region InRegions Exec Prog Leak)
open VG.X86_64

/-- A partial replacement of memory, leaving all other state alone. -/
public abbrev Patch := Addr → Option Byte

namespace Patch

variable (p : Patch)

/-- Apply the replacement bytes to memory. -/
@[expose] public def applyMem (m : VG.Mem) : VG.Mem := fun b => (p b).getD (m b)

private def put (g : VG.X86_64.State) := { g with mem := applyMem p g.mem }

/-- Apply the replacement bytes to a RindIsa state. -/
@[expose] public def apply (s : State) := { s with vg := { s.vg with mem := applyMem p s.vg.mem } }

/-- The unclaimed stack is bounded by the claim, even when an instruction
changes RSP without moving the claim. -/
@[expose] public def StackRoom (s : State) (b : Addr) : Prop :=
  match s.vg.wr with
  | [] => False
  | r :: _ => s.lo.toNat ≤ b.toNat ∧ b.toNat < r.base.toNat

/-- No replacements in the current regions or the stack reserve. -/
@[expose] public def Outside (s : State) : Prop :=
  ∀ b, InRegions (s.vg.rd ++ s.vg.wr) b 1 ∨ StackRoom s b → p b = none

private def Clear (rs : List Region) := ∀ b, InRegions rs b 1 → p b = none

variable {p} {g : VG.X86_64.State} {rs : List Region}

private theorem Clear.wr (h : Clear p (g.rd ++ g.wr)) : Clear p g.wr := by
  rintro b ⟨r, hr, hb⟩
  exact h b ⟨r, List.mem_append_right _ hr, hb⟩

private theorem Clear.byte (h : Clear p rs) {a b : Addr} {n : Nat}
    (ha : InRegions rs a n) (hb : (b - a).toNat < n) : p b = none := by
  obtain ⟨r, hr, hc⟩ := ha
  apply h b
  refine ⟨r, hr, ?_⟩
  have e : b - r.base = b - a + (a - r.base) := by
    rw [BitVec.sub_eq_iff_eq_add, BitVec.add_assoc, BitVec.sub_add_cancel, BitVec.sub_add_cancel]
  unfold Region.Contains at *
  rw [e, BitVec.toNat_add]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mod_le _ _) _) (by omega)

/-- Byte agreement over a region suffices even when the read wraps around. -/
public theorem read_region (m m' : VG.Mem) (b : Addr) (n : Nat)
    (h : ∀ x, Region.Contains ⟨b, n⟩ x 1 → m x = m' x) :
    m.read b n = m'.read b n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [VG.Mem.read, VG.Mem.read, h b (by simp [Region.Contains]), ih (b + 1)]
    intro x hx
    apply h
    simp only [Region.Contains] at hx ⊢
    rw [show x - b = x - (b + 1) + 1 by
      rw [BitVec.sub_eq_iff_eq_add, BitVec.add_assoc, BitVec.add_comm (1 : Addr),
        BitVec.sub_add_cancel], BitVec.toNat_add]
    have := Nat.mod_le ((x - (b + 1)).toNat + (1 : Addr).toNat) (2 ^ 64)
    have one : (1 : Addr).toNat = 1 := rfl
    omega

private theorem Clear.read (h : Clear p rs) (m : VG.Mem) (a : Addr) (w : Nat)
    (ha : InRegions rs a (w / 8)) : (applyMem p m).readW a w = m.readW a w := by
  unfold VG.Mem.readW
  rw [read_region (applyMem p m) m]
  intro x hx
  simp only [Region.Contains] at hx
  rw [applyMem, h.byte ha hx]
  rfl

private theorem Clear.write (h : Clear p rs) (m : VG.Mem) (a : Addr) {w : Nat}
    (v : BitVec w) (ha : InRegions rs a (w / 8)) :
    (applyMem p m).writeW a v = applyMem p (m.writeW a v) := by
  funext b
  simp only [VG.Mem.writeW, VG.Mem.write, applyMem]
  split
  · rename_i hb
    rw [h.byte ha hb]
    rfl
  · rfl

private theorem Clear.fold (h : Clear p rs) (m : VG.Mem) (a : Nat → Addr) {w : Nat}
    (v : Nat → BitVec w) (js : List Nat)
    (ha : ∀ j ∈ js, InRegions rs (a j) (w / 8)) :
    js.foldl (fun mem j => mem.writeW (a j) (v j)) (applyMem p m) =
      applyMem p (js.foldl (fun mem j => mem.writeW (a j) (v j)) m) := by
  induction js generalizing m with
  | nil => rfl
  | cons j js ih =>
    rw [List.foldl_cons, List.foldl_cons, h.write _ _ _ (ha j (by simp))]
    exact ih _ fun i hi => ha i (List.mem_cons_of_mem _ hi)

private theorem loadQ (h : Clear p (g.rd ++ g.wr)) (a k : Addr) :
    (put p g).loadMasked512 a k = g.loadMasked512 a k := by
  simp only [VG.X86_64.State.loadMasked512, put]
  split
  · rename_i ok
    erw [ite_eq_left ok]
    have eq (j : Nat) (hj : j < 8) :
        (if k.getLsbD j then (applyMem p g.mem).readW (VG.X86_64.State.qAddr a j) 64 else 0) =
        (if k.getLsbD j then g.mem.readW (VG.X86_64.State.qAddr a j) 64 else 0) := by
      split
      · rename_i hk
        exact h.read _ _ _ (ok j (by simp [VG.X86_64.State.qOn, hj, hk]))
      · rfl
    simp only [eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 3 (by decide),
      eq 4 (by decide), eq 5 (by decide), eq 6 (by decide), eq 7 (by decide)]
  · exact ite_eq_right ‹_›

private theorem loadB (h : Clear p (g.rd ++ g.wr)) (a k : Addr) :
    (put p g).loadMasked512B a k = g.loadMasked512B a k := by
  simp only [VG.X86_64.State.loadMasked512B, put]
  split
  · rename_i ok
    erw [ite_eq_left ok]
    congr 2
    funext b
    split
    · rename_i hk
      have lt : (b - a).toNat < 64 := BitVec.lt_of_getLsbD hk
      have hb := ok (b - a).toNat (List.mem_filter.mpr ⟨List.mem_range.mpr lt, hk⟩)
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at hb
      rw [applyMem, h _ hb]
      rfl
    · rfl
  · exact ite_eq_right ‹_›

private theorem loads (h : Clear p (g.rd ++ g.wr)) (a : Addr) :
    (put p g).load8 a = g.load8 a ∧
    (put p g).load16 a = g.load16 a ∧
    (put p g).load32 a = g.load32 a ∧
    (put p g).load64 a = g.load64 a ∧
    (put p g).load128 a = g.load128 a ∧
    (put p g).load256 a = g.load256 a ∧
    (put p g).load512 a = g.load512 a := by
  simp only [put, VG.X86_64.State.load8, VG.X86_64.State.load16, VG.X86_64.State.load32,
    VG.X86_64.State.load64, VG.X86_64.State.load128, VG.X86_64.State.load256,
    VG.X86_64.State.load512]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    split
    · rename_i ha
      first | erw [ite_eq_left ha] | skip
      first | exact congrArg some (h.read _ _ _ ha) | rw [applyMem, h a ha]; rfl
    · first | rfl | exact ite_eq_right ‹_›

private theorem src (h : Clear p (g.rd ++ g.wr)) (r : Src) :
    readSrc (put p g) r = readSrc g r ∧ readSrc32 (put p g) r = readSrc32 g r := by
  cases r <;> first | exact ⟨rfl, rfl⟩ | simp only [readSrc, readSrc32, loads h]; exact ⟨rfl, rfl⟩

private theorem flags (p : Patch) (g : VG.X86_64.State) (c : VG.X86_64.Cond) :
    VG.X86_64.eval c (put p g) = VG.X86_64.eval c g := by cases c <;> rfl

-- A successful step preserves its context and returns the patched result.
private def Step {α : Type} (f : α → α) (post : α → Prop) (x y : Option α) :=
  ∀ ⦃t⦄, x = some t → post t ∧ y = some (f t)

private theorem Step.map {α β : Type} {f : α → α} {post : α → Prop}
    {x : Option β} {a b : β → α}
    (h : ∀ v, post (a v) ∧ b v = f (a v)) : Step f post (x.map a) (x.map b) := by
  intro t ht
  obtain ⟨v, hx, rfl⟩ := Option.map_eq_some_iff.mp ht
  exact ⟨(h v).1, by rw [hx, Option.map_some, (h v).2]⟩

private theorem Step.bind {α β : Type} {f : α → α} {post : α → Prop}
    {x : Option β} {a b : β → Option α}
    (h : ∀ v, Step f post (a v) (b v)) : Step f post (x.bind a) (x.bind b) := by
  intro t ht
  obtain ⟨v, hx, hv⟩ := Option.bind_eq_some_iff.mp ht
  rw [hx, Option.bind_some]
  exact h v hv

private def Regions (g t : VG.X86_64.State) := t.rd = g.rd ∧ t.wr = g.wr

-- Each fixed-width store has this form, with the width known statically.
private theorem store (h : Clear p (g.rd ++ g.wr)) (a : Addr) {w : Nat} (v : BitVec w) :
    Step (put p) (Regions g)
      (if InRegions g.wr a (w / 8) then some { g with mem := g.mem.writeW a v } else none)
      (if InRegions g.wr a (w / 8) then
        some { put p g with mem := (applyMem p g.mem).writeW a v } else none) := by
  intro t ht
  split at ht <;> cases ht
  rename_i ha
  rw [ite_eq_left ha, h.wr.write _ _ v ha]
  exact ⟨⟨rfl, rfl⟩, rfl⟩

private theorem maskedStores (h : Clear p (g.rd ++ g.wr)) (a k : Addr) (v : BitVec 512) :
    Step (put p) (Regions g) (g.storeMasked512 a k v) ((put p g).storeMasked512 a k v) ∧
    Step (put p) (Regions g) (g.storeMasked512B a k v) ((put p g).storeMasked512B a k v) := by
  simp only [put, VG.X86_64.State.storeMasked512, VG.X86_64.State.storeMasked512B]
  constructor <;> intro t ht <;> split at ht <;> cases ht
  · rename_i ha
    erw [ite_eq_left ha, h.wr.fold _ _ (fun j => v.extractLsb' (64 * j) 64) _ ha]
    exact ⟨⟨rfl, rfl⟩, rfl⟩
  · rename_i ha
    erw [ite_eq_left ha, h.wr.fold _ (fun j => a + BitVec.ofNat 64 j) (fun j => v.extractLsb' (8 * j) 8) _ ha]
    exact ⟨⟨rfl, rfl⟩, rfl⟩

private theorem Step.pure {α : Type} {f : α → α} {post : α → Prop} {x y : α}
    (h : post x) (e : y = f x) : Step f post (some x) (some y) := by
  rintro _ ⟨⟩
  exact ⟨h, congrArg some e⟩

private theorem Step.guard {α : Type} {f : α → α} {post : α → Prop} {x y : Option α}
    {c : Prop} [Decidable c] (step : Step f post x y) :
    Step f post (if c then x else none) (if c then y else none) := by
  split
  · exact step
  · intro _ e; cases e

private theorem vy (p : Patch) (g : VG.X86_64.State) (r : VReg) :
    (put p g).vy r = g.vy r := by cases r <;> rfl

private theorem vz (p : Patch) (g : VG.X86_64.State) (r : VReg) :
    (put p g).vz r = g.vz r := by cases r <;> rfl

private theorem destY (p : Patch) (g : VG.X86_64.State) (r : VReg) (v : BitVec 256) :
    Regions g (g.setVy r v) ∧ (put p g).setVy r v = put p (g.setVy r v) := by
  cases r <;> exact ⟨⟨rfl, rfl⟩, rfl⟩

private theorem destZ (p : Patch) (g : VG.X86_64.State) (r : VReg) (a b c d : BitVec 128) :
    Regions g (g.setVz r a b c d) ∧ (put p g).setVz r a b c d = put p (g.setVz r a b c d) := by
  cases r <;> exact ⟨⟨rfl, rfl⟩, rfl⟩

set_option maxHeartbeats 4000000 in
private theorem vgStep (h : Clear p (g.rd ++ g.wr)) (i : VG.X86_64.Instr) :
    Step (put p) (Regions g) (VG.X86_64.exec i g) (VG.X86_64.exec i (put p g)) := by
  cases i
  case xop op => cases op <;> exact Step.pure ⟨rfl, rfl⟩ rfl
  case zop op => cases op <;> exact Step.pure ⟨rfl, rfl⟩ rfl
  case vop op =>
    cases op <;> first | exact Step.pure ⟨rfl, rfl⟩ rfl
                       | simp only [VG.X86_64.exec, VOp.exec]; split <;> exact Step.pure ⟨rfl, rfl⟩ rfl
  case eop op =>
    cases op <;> simp only [VG.X86_64.exec, EOp.exec, vy] <;>
      exact Step.pure (destY p g _ _).1 (destY p g _ _).2
  case e5op op =>
    cases op <;> simp only [VG.X86_64.exec, E5Op.exec, vy, vz] <;>
      exact Step.pure (destZ p g _ _ _ _ _).1 (destZ p g _ _ _ _ _).2
  case' vmovdquLoad len _ _ | vmovdquStore len _ _ | vbinLoad _ len _ _ _ => cases len
  case' alu op _ _ | alu32 op _ _ | aluTbl op _ _ _ _ | shift op _ _ | shift32 op _ _ => cases op
  case' mulx _ _ r | adcx _ r | adox _ r | cmov _ _ r => cases r
  case store8 => exact store (w := 8) h _ _
  case store16 => exact store (w := 16) h _ _
  case store32 | stmxcsr => exact store (w := 32) h _ _
  case store => exact store (w := 64) h _ _
  case movdquStore | vmovdquStore.l128 => exact store (w := 128) h _ _
  case vmovdquStore.l256 | e5ExtractStore | evStore =>
    simp only [VG.X86_64.exec, vy, vz]
    exact store (w := 256) h _ _
  case vmovdqu32Store => exact store (w := 512) h _ _
  case e5Store =>
    simp only [VG.X86_64.exec, vz]
    exact store (w := 512) h _ _
  case kStore => exact (maskedStores h _ _ _).1
  case kStore8 => exact (maskedStores h _ _ _).2
  all_goals
    simp only [VG.X86_64.exec, execAlu, execAlu32, execAluW, execShift, execShift32,
      execRorx, execRorx32, execBtr, execShld, execMulx, execAdcx, execAdox, execCmov,
      src h, loads h, loadQ h, loadB h, flags, vy, vz]
    first
    | exact Step.pure ⟨rfl, rfl⟩ rfl
    | exact Step.pure (destY p g _ _).1 (destY p g _ _).2
    | intro _ e; cases e; done
    | repeat' first | (apply Step.bind; intro v) | apply Step.guard
      first
      | exact Step.pure ⟨rfl, rfl⟩ rfl
      | apply Step.map
        intro v
        first
        | exact ⟨⟨rfl, rfl⟩, rfl⟩
        | exact destY ..
        | exact destZ ..
        | split <;> exact ⟨⟨rfl, rfl⟩, rfl⟩

-- The upper endpoint is a natural number. A writable region may wrap.
private def shape : List Region → Option (Nat × List Region)
  | [] => none
  | r :: rs => some (r.base.toNat + r.len, rs)

private structure Preserves (p : Patch) (s t : State) : Prop where
  outside : Outside p t
  lo : t.lo = s.lo
  stack : shape t.vg.wr = shape s.vg.wr

variable {s t u : State} {lo : Addr}

private theorem Preserves.trans (h : Preserves p s t) (k : Preserves p t u) :
    Preserves p s u := ⟨k.outside, k.lo.trans h.lo, k.stack.trans h.stack⟩

private theorem still (h : Outside p s) (hl : t.lo = s.lo) (hr : Regions s.vg t.vg) :
    Preserves p s t := by
  refine ⟨?_, hl, congrArg shape hr.2⟩
  simpa only [Outside, StackRoom, hl, hr.1, hr.2] using h

private theorem Outside.clear (h : Outside p s) : Clear p (s.vg.rd ++ s.vg.wr) :=
  fun b hb => h b (.inl hb)

private theorem covers {a v b : Addr} {n m : Nat}
    (top : v.toNat + m = a.toNat + n) (floor : lo.toNat ≤ v.toNat ∨ a.toNat ≤ v.toNat)
    (hb : Region.Contains ⟨v, m⟩ b 1 ∨ (lo.toNat ≤ b.toNat ∧ b.toNat < v.toNat)) :
    Region.Contains ⟨a, n⟩ b 1 ∨ (lo.toNat ≤ b.toNat ∧ b.toNat < a.toNat) := by
  have sub (x : Addr) : (b - x).toNat =
      if x.toNat ≤ b.toNat then b.toNat - x.toNat else 2^64 - (x.toNat - b.toNat) := by
    split
    · exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr ‹_›)
    · exact BitVec.toNat_sub_of_lt (BitVec.lt_def.mpr (by omega))
  simp only [Region.Contains, sub] at hb ⊢
  split at hb <;> split <;> omega

private theorem resize (h : Outside p s) {a v : Addr} {n m : Nat} {rs : List Region}
    (old : s.vg.wr = ⟨a, n⟩ :: rs) (new : t.vg.wr = ⟨v, m⟩ :: rs)
    (rd : t.vg.rd = s.vg.rd) (hl : t.lo = s.lo)
    (top : v.toNat + m = a.toNat + n) (floor : s.lo.toNat ≤ v.toNat ∨ a.toNat ≤ v.toNat) :
    Preserves p s t := by
  refine ⟨?_, hl, by rw [new, old, shape, shape, top]⟩
  simp only [Outside, StackRoom, new, old, rd, hl, InRegions, List.mem_append,
    List.mem_cons] at h ⊢
  intro b hb
  apply h
  have stack := covers (b := b) top floor
  rcases hb with ⟨r, hr | rfl | hr, hc⟩ | room
  · exact .inl ⟨r, .inl hr, hc⟩
  · exact (stack (.inl hc)).imp_left fun hc => ⟨_, .inr (.inl rfl), hc⟩
  · exact .inl ⟨r, .inr (.inr hr), hc⟩
  · exact (stack (.inr room)).imp_left fun hc => ⟨_, .inr (.inl rfl), hc⟩

private theorem release (h : Outside p s) {a : Addr} {n d : Nat} {rs : List Region}
    (old : s.vg.wr = ⟨a, n⟩ :: rs) (hd : d ≤ n) :
    lose (applyMem p s.vg.mem) a d s.vg.unknowns = applyMem p (lose s.vg.mem a d s.vg.unknowns) := by
  funext b
  simp only [lose, applyMem]
  split
  · rename_i hb
    have inside : InRegions s.vg.wr b 1 := by
      rw [old]
      exact ⟨_, List.mem_cons_self .., show (b - a).toNat + 1 ≤ n by omega⟩
    rw [h.clear.wr _ inside]
    rfl
  · rfl

-- Lowering the limit only enables more moves. Combining it with patching
-- lets both results use one induction over programs.
private def runAt (p : Patch) (lo : Addr) (s : State) :=
  { s with vg := put p s.vg, lo := lo }

private theorem move (h : Outside p s) (hl : lo.toNat ≤ s.lo.toNat) (v : Addr) :
    Step (runAt p lo) (Preserves p s) (moveSp s v) (moveSp (runAt p lo s) v) := by
  intro t ht
  cases old : s.vg.wr with
  | nil => simp [moveSp, claimed, old] at ht
  | cons r rs =>
    obtain ⟨a, n⟩ := r
    by_cases ha : a = s.vg.gpr .rsp
    · subst a
      simp only [moveSp, claimed, runAt, put, old, ↓reduceIte, Option.bind_some,
        List.tail_cons] at ht ⊢
      split at ht
      · rename_i hg
        cases ht
        refine ⟨resize h old rfl rfl rfl (by omega) (.inl hg.1), ?_⟩
        erw [ite_eq_left (And.intro (Nat.le_trans hl hg.1) hg.2)]
        rfl
      · split at ht <;> cases ht
        rename_i hs
        refine ⟨resize h old rfl rfl rfl (by omega) (.inr (Nat.le_of_lt hs.1)), ?_⟩
        have ng : ¬ (lo.toNat ≤ v.toNat ∧ v.toNat ≤ (s.vg.gpr .rsp).toNat) := by omega
        erw [ite_eq_right ng, ite_eq_left hs, release h old hs.2]
        rfl
    · simp [moveSp, claimed, old, ha] at ht

private theorem liftVG (h : Outside p s) {x y : Option VG.X86_64.State}
    (step : Step (put p) (Regions s.vg) x y) :
    Step (runAt p lo) (Preserves p s) (x.map fun g => { s with vg := g })
      (y.map fun g => { runAt p lo s with vg := g }) := by
  intro t ht
  obtain ⟨g, hx, rfl⟩ := Option.map_eq_some_iff.mp ht
  obtain ⟨hr, hy⟩ := step hx
  exact ⟨still h rfl hr, by rw [hy]; rfl⟩

private theorem cond (p : Patch) (g : VG.X86_64.State) (c : Cond) :
    eval c (put p g) = eval c g := by
  cases c <;> first | rfl | exact flags ..

private theorem addr (p : Patch) (g : VG.X86_64.State) (m : Mem) :
    m.ea (put p g) = m.ea g := by cases m <;> rfl

private theorem vread (h : Clear p (g.rd ++ g.wr)) (a : Addr) (op : VLoad) :
    op.read (put p g) a = op.read g a := by
  cases op <;> simp only [VLoad.read, loads h] <;> rfl

private theorem view (p : Patch) (lo : Addr) (s : State) : (runAt p lo s).vg = put p s.vg := rfl

private theorem push (h : Outside p s) (hl : lo.toNat ≤ s.lo.toNat) (r : Reg) :
    Step (runAt p lo) (Preserves p s) (exec (.push r) s) (exec (.push r) (runAt p lo s)) := by
  simp only [exec]
  by_cases hr : r = .rsp
  · simp only [hr, ↓reduceIte]
    intro t e; cases e
  rw [ite_eq_right hr, ite_eq_right hr]
  intro t ht
  obtain ⟨u, hu, ht⟩ := Option.bind_eq_some_iff.mp ht
  obtain ⟨inv, hu'⟩ := move h hl _ hu
  obtain ⟨post, ht'⟩ := liftVG (lo := lo) inv.outside
    (store inv.outside.clear (u.vg.gpr .rsp) (s.vg.gpr r)) ht
  refine ⟨inv.trans post, ?_⟩
  erw [hu', Option.bind_some]
  exact ht'

private theorem pop (h : Outside p s) (hl : lo.toNat ≤ s.lo.toNat) (r : Reg) :
    Step (runAt p lo) (Preserves p s) (exec (.pop r) s) (exec (.pop r) (runAt p lo s)) := by
  simp only [exec, view, loads h.clear]
  by_cases hr : r = .rsp
  · simp only [hr, ↓reduceIte]
    intro t e; cases e
  rw [ite_eq_right hr, ite_eq_right hr]
  apply Step.bind
  intro v t ht
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp ht
  obtain ⟨inv, hu'⟩ := move h hl _ hu
  refine ⟨inv.trans (still inv.outside rfl ⟨rfl, rfl⟩), ?_⟩
  erw [hu']
  rfl

private theorem alu (h : Outside p s) (hl : lo.toNat ≤ s.lo.toNat) (op : AluOp) (v : BitVec 32) :
    Step (runAt p lo) (Preserves p s) (exec (.aluRsp op v) s) (exec (.aluRsp op v) (runAt p lo s)) := by
  simp only [exec, view]
  apply Step.guard
  intro t ht
  obtain ⟨g, hg, ht⟩ := Option.bind_eq_some_iff.mp ht
  rw [(vgStep h.clear _ hg).2, Option.bind_some]
  let u := { s with vg := s.vg.setFlags g.cf g.of g.zf g.sf }
  have inv : Preserves p s u := still h rfl ⟨rfl, rfl⟩
  obtain ⟨post, e⟩ := move inv.outside hl _ ht
  exact ⟨inv.trans post, e⟩

private theorem complement (h : Outside p s) (m : MemOp) :
    Step (runAt p lo) (Preserves p s) (exec (.notMem m) s) (exec (.notMem m) (runAt p lo s)) := by
  simp only [exec, view]
  apply liftVG h
  by_cases ha : InRegions s.vg.wr (s.vg.ea m) 8
  · have e := h.clear.wr.read s.vg.mem (s.vg.ea m) 64 ha
    change (put p s.vg).mem.readW ((put p s.vg).ea m) 64 = _ at e
    rw [e]
    exact store (w := 64) h.clear _ _
  · intro t ht
    simp [VG.X86_64.State.store64, ha] at ht

set_option maxHeartbeats 2500000 in
private theorem instruction (h : Outside p s) (hl : lo.toNat ≤ s.lo.toNat) (i : Instr) :
    Step (runAt p lo) (Preserves p s) (exec i s) (exec i (runAt p lo s)) := by
  cases i
  case movRsp | leaRsp => exact move h hl _
  case push => exact push h hl _
  case pop => exact pop h hl _
  case aluRsp => exact alu h hl _ _
  case notMem => exact complement h _
  case storeImm => exact liftVG h (store (w := 64) h.clear _ _)
  case orMem m r =>
    simp only [exec, view]
    by_cases ha : InRegions s.vg.wr (s.vg.ea m) 8
    · have e := h.clear.wr.read s.vg.mem (s.vg.ea m) 64 ha
      change (put p s.vg).mem.readW ((put p s.vg).ea m) 64 = _ at e
      rw [e]
      intro t ht
      obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp ht
      obtain ⟨hr, hy⟩ := store (w := 64) h.clear (s.vg.ea m)
        (s.vg.mem.readW (s.vg.ea m) 64 ||| s.vg.gpr r) hg
      exact ⟨still h rfl hr, by rw [show (put p s.vg).store64 ((put p s.vg).ea m)
        (s.vg.mem.readW (s.vg.ea m) 64 ||| (put p s.vg).gpr r) = some (put p g) from hy]; rfl⟩
    · intro t ht
      simp [VG.X86_64.State.store64, ha] at ht
  case vmovdquLoadD32 | vg | ps | vpxordX | vpxordY | vshufi64x2 | vmovdqu8Store | pad | vmovqR | mulxD32 =>
    simp only [exec, view]
    exact liftVG h (vgStep h.clear _)
  case sub8Mem =>
    simp only [exec, view, loads h.clear]
    split
    · intro _ e; cases e
    · exact Step.map fun _ => ⟨still h rfl ⟨rfl, rfl⟩, rfl⟩
  case movzx8Reg | lea | lea32 | leaSym =>
    simp only [exec, view, addr]
    split
    · intro _ e; cases e
    · exact Step.pure (still h rfl ⟨rfl, rfl⟩) rfl
  case' vmovdqaStore len _ _ | vmovdqaLoad len _ _ | vbinSym _ len _ _ _ => cases len
  case' rip op _ _ =>
    cases op
    case' vbin _ len _ _ | vmovdqu len _ => cases len
  case' zv op => cases op
  case vstoreQ => exact liftVG h (store (w := 64) h.clear _ _)
  case vmovdStore => exact liftVG h (store (w := 32) h.clear _ _)
  case vpextrw => exact liftVG h (store (w := 16) h.clear _ _)
  case pextrb => exact Step.guard (liftVG h (store (w := 8) h.clear _ _))
  case movdqaStore | vmovdqaStore.l128 => exact Step.guard (liftVG h (store (w := 128) h.clear _ _))
  case vmovdqaStore.l256 => exact Step.guard (liftVG h (store (w := 256) h.clear _ _))
  case vmovdqu8StoreK =>
    simp only [exec, view, zval, vz]
    exact liftVG h (maskedStores h.clear _ _ _).2
  all_goals
    simp only [exec, view, addr, cond, loads h.clear, loadB h.clear, vread h.clear,
      ZVOp.exec, zval, setZv, vz, Option.map_map]
    try apply Step.guard
    first
    | exact Step.pure (still h rfl ⟨rfl, rfl⟩) rfl
    | exact Step.pure (still h rfl (destZ p s.vg _ _ _ _ _).1)
        (congrArg (fun g => { runAt p lo s with vg := g }) (destZ p s.vg _ _ _ _ _).2)
    | exact Step.pure (still h rfl (destY p s.vg _ _).1)
        (congrArg (fun g => { runAt p lo s with vg := g }) (destY p s.vg _ _).2)
    | apply Step.map
      intro v
      first
      | exact ⟨still h rfl ⟨rfl, rfl⟩, rfl⟩
      | exact ⟨still h rfl (destZ p s.vg _ _ _ _ _).1,
          congrArg (fun g => { runAt p lo s with vg := g }) (destZ p s.vg _ _ _ _ _).2⟩
      | exact ⟨still h rfl (destY p s.vg _ _).1,
          congrArg (fun g => { runAt p lo s with vg := g }) (destY p s.vg _ _).2⟩
      | split <;> exact ⟨still h rfl ⟨rfl, rfl⟩, rfl⟩

private theorem addresses (p : Patch) (lo : Addr) (s : State) (i : Instr) :
    addrs i (runAt p lo s) = addrs i s := by
  cases i <;> try rfl
  case vg i | ps i | pad _ i =>
    cases i <;> first | rfl | (rename_i r; cases r <;> rfl)
  all_goals simp only [addrs, view, addr]

private theorem block (is : List Instr) {l : List Leak}
    (run : VG.execBlock isa is s = some (t, l)) (h : Outside p s) (hl : lo.toNat ≤ s.lo.toNat) :
    Preserves p s t ∧ VG.execBlock isa is (runAt p lo s) = some (runAt p lo t, l) := by
  induction is generalizing s l with
  | nil =>
    cases run
    exact ⟨⟨h, rfl, rfl⟩, rfl⟩
  | cons i is ih =>
    rw [VG.execBlock] at run ⊢
    cases e : isa.exec i s with
    | none => rw [e] at run; cases run
    | some u =>
      rw [e] at run
      obtain ⟨inv, step⟩ := instruction h hl i e
      obtain ⟨⟨v, l'⟩, tail, eq⟩ := Option.map_eq_some_iff.mp run
      cases eq
      obtain ⟨post, tail'⟩ := ih tail inv.outside (inv.lo.symm ▸ hl)
      refine ⟨inv.trans post, ?_⟩
      change isa.exec i (runAt p lo s) = some (runAt p lo u) at step
      rw [step]
      simp only [tail', Option.map_some]
      exact congrArg (fun a => some (runAt p lo v, a.map Leak.addr ++ l')) (addresses p lo s i)

private def Anchored (g : VG.X86_64.State) :=
  ∃ n rs, g.wr = ⟨g.gpr .rsp, n⟩ :: rs

private theorem anchors {v : Addr} (e : moveSp s v = some t) :
    Anchored s.vg ∧ Anchored t.vg := by
  obtain ⟨n, hc, ht⟩ := Option.bind_eq_some_iff.mp e
  constructor
  · unfold claimed at hc
    split at hc
    · rename_i r rs hr
      split at hc <;> cases hc
      rename_i he
      exact ⟨_, rs, by rw [hr, ← he]⟩
    · cases hc
  · split at ht
    · cases ht; exact ⟨_, _, rfl⟩
    · split at ht <;> cases ht
      exact ⟨_, _, rfl⟩

private theorem enter (h : Outside p s) (hl : lo.toNat ≤ s.lo.toNat) (e : call s = some t) :
    Preserves p s t ∧ call (runAt p lo s) = some (runAt p lo t) ∧
    Anchored t.vg ∧ InRegions t.vg.wr (t.vg.gpr .rsp) 8 := by
  unfold call at e ⊢
  obtain ⟨u, hu, ht⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨inv, hu'⟩ := move h hl _ hu
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp ht
  obtain ⟨hr, hg'⟩ := store inv.outside.clear (u.vg.gpr .rsp) (s.vg.unknowns 0) hg
  refine ⟨inv.trans (still inv.outside rfl hr), ?_, ?_⟩
  · change (runAt p lo u).vg.store64 ((runAt p lo u).vg.gpr .rsp)
      ((runAt p lo s).vg.unknowns 0) = some (put p g) at hg'
    erw [hu', Option.bind_some, hg']
    rfl
  · unfold VG.X86_64.State.store64 at hg
    split at hg <;> cases hg
    exact ⟨(anchors hu).2, ‹InRegions u.vg.wr _ 8›⟩

-- RET does not check read permission. Both claims start at the saved RSP
-- and the body preserved the tail and upper endpoint, so CALL's store
-- justifies both reads, even if adding eight to RSP wraps.
private theorem leave (h : Outside p s) (inv : Preserves p s t) (hl : lo.toNat ≤ t.lo.toNat)
    (start : Anchored s.vg) (slot : InRegions s.vg.wr (s.vg.gpr .rsp) 8)
    (e : ret s t = some u) :
    Preserves p t u ∧ ret (runAt p lo s) (runAt p lo t) = some (runAt p lo u) := by
  unfold ret at e ⊢
  split at e
  case isFalse => cases e
  rename_i eq
  have wr : t.vg.wr = s.vg.wr := by
    obtain ⟨m, rs, h₁⟩ := start
    obtain ⟨n, qs, h₂⟩ := (anchors e).1
    have hs := inv.stack
    rw [h₁, h₂, shape, shape, eq.1] at hs
    obtain ⟨en, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    have len : n = m := Nat.add_left_cancel en
    rw [h₁, h₂, eq.1, len]
  have slot' : InRegions t.vg.wr (t.vg.gpr .rsp) 8 := by rw [wr, eq.1]; exact slot
  have test : (applyMem p t.vg.mem).readW (t.vg.gpr .rsp) 64 =
      (applyMem p s.vg.mem).readW (s.vg.gpr .rsp) 64 := by
    rw [h.clear.wr.read _ _ 64 slot, inv.outside.clear.wr.read _ _ 64 slot', eq.2]
  erw [ite_eq_left (And.intro eq.1 test)]
  exact move inv.outside hl _ e

private theorem evalAt (p : Patch) (lo : Addr) (c : Cond) (s : State) :
    isa.eval c (runAt p lo s) = isa.eval c s := cond p s.vg c

private theorem simulate {c : Prog isa} {l : List Leak} (run : Exec isa c s l t)
    (h : Outside p s) (hl : lo.toNat ≤ s.lo.toNat) :
    Preserves p s t ∧ Exec isa c (runAt p lo s) l (runAt p lo t) := by
  induction run with
  | block e =>
    obtain ⟨inv, e'⟩ := block _ e h hl
    exact ⟨inv, .block e'⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨inv, a⟩ := ih₁ h hl
    obtain ⟨post, b⟩ := ih₂ inv.outside (inv.lo.symm ▸ hl)
    exact ⟨inv.trans post, .seq a b⟩
  | iteT e _ ih =>
    obtain ⟨inv, a⟩ := ih h hl
    exact ⟨inv, .iteT ((evalAt ..).trans e) a⟩
  | iteF e _ ih =>
    obtain ⟨inv, a⟩ := ih h hl
    exact ⟨inv, .iteF ((evalAt ..).trans e) a⟩
  | loopExit _ e ih =>
    obtain ⟨inv, a⟩ := ih h hl
    exact ⟨inv, .loopExit a ((evalAt ..).trans e)⟩
  | loopNext _ e _ ih₁ ih₂ =>
    obtain ⟨inv, a⟩ := ih₁ h hl
    obtain ⟨post, b⟩ := ih₂ inv.outside (inv.lo.symm ▸ hl)
    exact ⟨inv.trans post, .loopNext a ((evalAt ..).trans e) b⟩
  | @call name c initial startState mid final trace ec _ er ih =>
    obtain ⟨inv, ec', start, slot⟩ := enter h hl ec
    obtain ⟨body, a⟩ := ih inv.outside (inv.lo.symm ▸ hl)
    obtain ⟨post, er'⟩ := leave inv.outside body ((inv.trans body).lo.symm ▸ hl) start slot er
    exact ⟨(inv.trans body).trans post,
      @Exec.call isa name c (runAt p lo initial) (runAt p lo startState) (runAt p lo mid)
        (runAt p lo final) trace ec' a er'⟩
  | frame e _ _ _ | icall e _ _ _ _ | icallNext e _ _ _ => cases e

/-- Executing with replacement bytes outside the accessible regions gives
the same trace and final state with precisely those replacements. -/
public theorem frame {c : Prog isa} {l : List Leak} (run : Exec isa c s l t)
    (h : Outside p s) : Exec isa c (apply p s) l (apply p t) := by
  obtain ⟨inv, e⟩ := simulate run h (Nat.le_refl _)
  change Exec isa c (apply p s) l { apply p t with lo := s.lo } at e
  rw [← inv.lo] at e
  exact e

/-- A run needs no more stack space than its original limit allowed. -/
public theorem lower {c : Prog isa} {l : List Leak} (run : Exec isa c s l t)
    (hl : lo.toNat ≤ s.lo.toNat) :
    Exec isa c { s with lo := lo } l { t with lo := lo } :=
  (simulate run (p := fun _ => none) (fun _ _ => rfl) hl).2

end Patch
end Rind.X86_64
