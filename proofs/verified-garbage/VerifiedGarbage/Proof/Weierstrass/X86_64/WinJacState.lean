module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Ladder
public import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombDigit
public import VerifiedGarbage.Proof.Weierstrass.Jac
import VerifiedGarbage.Impl.Weierstrass.Layout.Point
import VerifiedGarbage.Proof.Weierstrass.X86_64.TComb
import VerifiedGarbage.Proof.Framework.X86_64.Exec
public import VerifiedGarbage.Proof.Framework.PlainSimp
public import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJac
public import VerifiedGarbage.Proof.Mont.Words
public import VerifiedGarbage.Proof.Framework.TacticTemplate
public meta import VerifiedGarbage.Proof.Framework.TacticTemplate
import VerifiedGarbage.Proof.Framework.Omega

/-! ### `Weierstrass.X86_64.WinJacLay`, which this module and modules that import it used -/

section

/-!
# The Jacobian window method: where it keeps its numbers

The slots of the Jacobian window method (`Impl/Weierstrass/X86_64/WinJac.lean`): the
ones it reads only (`jwRo`: the curve's `a` and `3b`, which the renamed
formulas name but do not read, zero and `P`), the others it writes
(`jwOther`: `R`, `D`, `-y` and the temporaries), and a grid of `85` slots
from `tbl` (`jg`): the table's 16 entries of five coordinates, entry `m`'s
coordinate `c` slot `5 (m - 1) + c`, then the selected entry `T`, slots
`80 … 84`. `JacWinLay` is what the proof needs of them, as `WinLay` for the
window method of `Window.lean`, for numbers of four or six words.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64

open VG VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64 VG.Proof.Mont VG.Proof.Weierstrass

/-- Slot `i` of the grid from the table. -/
def jg (K : JacWinCfg) (i : Nat) : Nat := K.tbl + 8 * K.M.n * i

/-- The grid: the table, then `T`. -/
def jwGrid (K : JacWinCfg) : List Nat := (List.range 85).map (jg K)

/-- The slots written but the grid's. -/
def jwOther (K : JacWinCfg) : List Nat :=
  [K.R.x, K.R.y, K.R.z, K.D.x, K.D.y, K.D.z, K.neg, K.S.t0, K.S.t1, K.S.t2, K.S.t3, K.S.t4, K.S.t5]

/-- The slots read only. -/
def jwRo (K : JacWinCfg) : List Nat := [K.S.a, K.S.b3, K.zero, K.P.x, K.P.y, K.P.z]

def jwSlots (K : JacWinCfg) : List Nat := jwRo K ++ jwOther K ++ jwGrid K

def jwWs (K : JacWinCfg) : List Nat := jwOther K ++ jwGrid K

/-- What the method writes: its slots and the modulus's temporary area. -/
def jwW (K : JacWinCfg) : List (Nat × Nat) := (jwWs K).map (·, 8 * K.M.n) ++ [(K.M.tmp, 8 * K.M.n)]

/-- What the loop writes: the other slots, `T`'s and the temporary area. -/
def jwLoopW (K : JacWinCfg) : List (Nat × Nat) :=
  (jwOther K ++ (List.range 5).map (fun c => jg K (80 + c))).map (·, 8 * K.M.n) ++ [(K.M.tmp, 8 * K.M.n)]

/-- The method's slots are in the working space and apart, those read only
not written, the others written distinct, the grid apart from them all, `T`
past the table, at least two digits, the counter's bits below `4096`, and the
table of bits (`5 J` bytes) apart from what is written. -/
structure JacWinLay (K : JacWinCfg) (size : Nat) : Prop where
  n46 : K.M.n = 4 ∨ K.M.n = 6
  lay : Lay K.M size (· ∈ jwSlots K)
  ro : ∀ x ∈ jwRo K, x ∉ jwOther K
  nodup : (jwOther K).Nodup
  tbl : ∀ x ∈ jwRo K ++ jwOther K, x + 8 * K.M.n ≤ K.tbl ∨ K.tbl + 85 * (8 * K.M.n) ≤ x
  T : K.T = K.tbl + 16 * K.st
  J : 2 ≤ K.J ∧ K.J < 4096
  tbl31 : K.tbl < 2 ^ 31
  bits : K.bits + 5 * K.J ≤ size
  bits_w : ∀ w ∈ jwW K, K.bits + 5 * K.J ≤ w.1 ∨ w.1 + w.2 ≤ K.bits

/-- `x ∈ l` for the method's lists. -/
tactic_template "jw_mem" : tactic => `(tactic| (simp only [List.mem_cons, List.mem_append,
                   List.mem_singleton, true_or, or_true, jwSlots, jwWs, jwRo, jwOther, rcbW, rcbR,
                   List.cons_append, List.nil_append]))

variable {K : JacWinCfg} {size : Nat}

theorem jg_mem_grid {i : Nat} (hi : i < 85) : jg K i ∈ jwGrid K :=
  List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

theorem jg_mem {i : Nat} (hi : i < 85) : jg K i ∈ jwSlots K :=
  List.mem_append_right _ (jg_mem_grid hi)

theorem jg_ws {i : Nat} (hi : i < 85) : jg K i ∈ jwWs K :=
  List.mem_append_right _ (jg_mem_grid hi)

theorem other_mem {x : Nat} (h : x ∈ jwOther K) : x ∈ jwSlots K :=
  List.mem_append_left _ (List.mem_append_right _ h)

theorem other_ws {x : Nat} (h : x ∈ jwOther K) : x ∈ jwWs K := List.mem_append_left _ h

theorem ro_mem {x : Nat} (h : x ∈ jwRo K) : x ∈ jwSlots K :=
  List.mem_append_left _ (List.mem_append_left _ h)

theorem ws_mem {x : Nat} (h : x ∈ jwWs K) : x ∈ jwSlots K := by
  rcases List.mem_append.mp h with h | h
  · exact other_mem h
  · exact List.mem_append_right _ h

/-- Grid slots `i ≠ j` are apart. -/
theorem jg_apart (K : JacWinCfg) {i j : Nat} (h : i ≠ j) :
    jg K i + 8 * K.M.n ≤ jg K j ∨ jg K j + 8 * K.M.n ≤ jg K i := by
  unfold jg
  rcases Nat.lt_or_gt_of_ne h with h | h
  · left; have := Nat.mul_le_mul_left (8 * K.M.n) (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this; omega_using [this]
  · right; have := Nat.mul_le_mul_left (8 * K.M.n) (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this; omega_using [this]

/-- A slot but the grid's is apart from grid slot `i`. -/
theorem JacWinLay.jg_apart (hL : JacWinLay K size) {x : Nat} (hx : x ∈ jwRo K ++ jwOther K) {i : Nat}
    (hi : i < 85) : x + 8 * K.M.n ≤ jg K i ∨ jg K i + 8 * K.M.n ≤ x := by
  have h85 : 8 * K.M.n * i + 8 * K.M.n ≤ 85 * (8 * K.M.n) := by
    rw [show 85 * (8 * K.M.n) = 8 * K.M.n * 85 from Nat.mul_comm _ _, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hi
  unfold jg
  rcases hL.tbl x hx with h | h
  · left; omega_using [h]
  · right; omega_using [h85, h]

theorem JacWinLay.n0 (hL : JacWinLay K size) : 0 < K.M.n := by rcases hL.n46 with h | h <;> omega_using [h]

theorem JacWinLay.n6 (hL : JacWinLay K size) : K.M.n ≤ 6 := by rcases hL.n46 with h | h <;> omega_using [h]

theorem JacWinLay.jg_ne (hL : JacWinLay K size) {x : Nat} (hx : x ∈ jwRo K ++ jwOther K) {i : Nat}
    (hi : i < 85) : x ≠ jg K i := by
  have := hL.n0
  rcases hL.jg_apart hx hi with h | h <;> omega_using [this, h]

/-- Two distinct slots are apart. -/
theorem JacWinLay.ap (hL : JacWinLay K size) {x y : Nat} (hx : x ∈ jwSlots K) (hy : y ∈ jwSlots K)
    (h : x ≠ y) : x + 8 * K.M.n ≤ y ∨ y + 8 * K.M.n ≤ x :=
  hL.lay.apart x y hx hy h

/-- The other slots at distinct positions are distinct. -/
theorem JacWinLay.oth_ne (hL : JacWinLay K size) {i j : Nat} (hi : i < 13) (hj : j < 13) (h : i ≠ j) :
    (jwOther K)[i]'hi ≠ (jwOther K)[j]'hj := fun e => h (hL.nodup.getElem_inj.mp e)

/-- The other slots at distinct positions are apart. -/
theorem JacWinLay.ap_oth (hL : JacWinLay K size) {i j : Nat} (hi : i < 13) (hj : j < 13) (h : i ≠ j) :
    (jwOther K)[i]'hi + 8 * K.M.n ≤ (jwOther K)[j]'hj ∨ (jwOther K)[j]'hj + 8 * K.M.n ≤ (jwOther K)[i]'hi :=
  hL.ap (other_mem (List.getElem_mem hi)) (other_mem (List.getElem_mem hj)) (hL.oth_ne hi hj h)

theorem JacWinLay.le (hL : JacWinLay K size) {x : Nat} (hx : x ∈ jwSlots K) : x + 8 * K.M.n ≤ size :=
  hL.lay.le x hx

/-- `T` and its powers are grid slots `80 … 84`. -/
theorem JacWinLay.Tx (hL : JacWinLay K size) : K.E.x = jg K 80 := by
  show K.T = _; rw [hL.T]; unfold jg JacWinCfg.st; omega_using []

theorem JacWinLay.Ty (hL : JacWinLay K size) : K.E.y = jg K 81 := by
  show K.T + 8 * K.M.n = _; rw [hL.T]; unfold jg JacWinCfg.st; omega_using []

theorem JacWinLay.Tz (hL : JacWinLay K size) : K.E.z = jg K 82 := by
  show K.T + 16 * K.M.n = _; rw [hL.T]; unfold jg JacWinCfg.st; omega_using []

theorem JacWinLay.Tz2 (hL : JacWinLay K size) : K.z2 = jg K 83 := by
  show K.T + 24 * K.M.n = _; rw [hL.T]; unfold jg JacWinCfg.st; omega_using []

theorem JacWinLay.Tz3 (hL : JacWinLay K size) : K.z2 + 8 * K.M.n = jg K 84 := by
  show K.T + 24 * K.M.n + 8 * K.M.n = _; rw [hL.T]; unfold jg JacWinCfg.st; omega_using []

theorem JacWinLay.T80 (hL : JacWinLay K size) : K.T = jg K 80 := hL.Tx

/-- Entry `m`'s address. -/
theorem entry_addr (K : JacWinCfg) (m c : Nat) :
    K.tbl + K.st * (m - 1) + 8 * K.M.n * c = jg K (5 * (m - 1) + c) := by
  unfold jg JacWinCfg.st
  rw [Nat.mul_add, show 40 * K.M.n * (m - 1) = 8 * K.M.n * (5 * (m - 1)) by
    rw [Nat.mul_assoc, Nat.mul_assoc, show 40 = 8 * 5 from rfl, Nat.mul_assoc, Nat.mul_left_comm 5]]
  omega_using []

/-- The grid's region is in the working space. -/
theorem JacWinLay.grid_le (hL : JacWinLay K size) : K.tbl + 85 * (8 * K.M.n) ≤ size := by
  have := hL.le (jg_mem (K := K) (i := 84) (by decide))
  unfold jg at this; omega_using [this]

/-- A slot read only is apart from what is written. -/
theorem JacWinLay.ro_w (hL : JacWinLay K size) {x : Nat} (hx : x ∈ jwRo K) :
    ∀ w ∈ jwW K, x + 8 * K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ x := by
  intro w hw
  simp only [jwW, List.mem_append, List.mem_map, List.mem_singleton] at hw
  rcases hw with ⟨y, hy, rfl⟩ | rfl
  · rcases List.mem_append.mp hy with hy | hy
    · exact hL.ap (ro_mem hx) (other_mem hy) fun e => hL.ro x hx (e ▸ hy)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
      exact hL.jg_apart (List.mem_append_left _ hx) (List.mem_range.mp hi)
  · exact hL.lay.tmp x (ro_mem hx)

/-- What the loop writes is written. -/
theorem jwLoopW_sub (K : JacWinCfg) : ∀ w ∈ jwLoopW K, w ∈ jwW K := by
  intro w hw
  simp only [jwLoopW, jwW, List.mem_append, List.mem_map, List.mem_singleton] at hw ⊢
  rcases hw with ⟨y, hy, rfl⟩ | rfl
  · refine Or.inl ⟨y, ?_, rfl⟩
    rcases hy with hy | ⟨c, hc, rfl⟩
    · exact other_ws hy
    · exact jg_ws (by have := List.mem_range.mp hc; omega_using [this])
  · exact Or.inr rfl

/-- What is written misses the modulus. -/
theorem JacWinLay.w_mo (hL : JacWinLay K size) {m : Nat} {mem : Mem} {base : Addr}
    (hM : ModOkW K.M size m mem base) : ∀ w ∈ jwW K, K.M.mo + 8 * K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ K.M.mo := by
  intro w hw
  simp only [jwW, List.mem_append, List.mem_map, List.mem_singleton] at hw
  rcases hw with ⟨y, hy, rfl⟩ | rfl
  · have := hL.lay.mo y (ws_mem hy); dsimp only; omega_using [this]
  · have := hM.sep; dsimp only; omega_using [this]

end VG.Proof.Weierstrass.X86_64

end

end

/-!
# The Jacobian window method on x86-64: what holds between its steps

A point with its cached powers in five slots (`JPt`: Jacobian coordinates
`X`, `Y`, `Z ≠ 0`, then `Z²` and `Z³`), as `T` and each entry of the table
hold them (`JTblOk`); what the method reads at the start (`JacWinPt`,
`JacWinFixed`); what
the method needs of the doubling it is given (`DblOk`); and the frame of the
whole method (`JFrame`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans Keeps.mono)
open Spec.Weierstrass

/-- The five slots `o 0 … o 4` hold a Jacobian triple of `Q ≠ O` and its `Z²`, `Z³`. -/
structure JPt (C : Curve) (n : Nat) (base : Addr) (s : State) (o : Nat → Nat) (Q : Point C) : Prop where
  lt : ∀ c < 5, wordsVal s.mem base (o c) n < C.p
  jac : InvJ C (tmv C n base s (o 0)) (tmv C n base s (o 1)) (tmv C n base s (o 2)) Q
  z : tmv C n base s (o 2) ≠ 0
  z2 : tmv C n base s (o 3) = tmv C n base s (o 2) * tmv C n base s (o 2)
  z3 : tmv C n base s (o 4) = tmv C n base s (o 3) * tmv C n base s (o 2)

theorem JPt.congr {C : Curve} {n : Nat} {base : Addr} {s s' : State} {o o' : Nat → Nat} {Q : Point C}
    (h : JPt C n base s o Q) (he : ∀ c < 5, wordsVal s'.mem base (o' c) n = wordsVal s.mem base (o c) n) :
    JPt C n base s' o' Q := by
  have e : ∀ c < 5, tmv C n base s' (o' c) = tmv C n base s (o c) := fun c hc => by
    show toM _ _ _ = toM _ _ _; rw [he c hc]
  refine ⟨fun c hc => by rw [he c hc]; exact h.lt c hc, ?_, ?_, ?_, ?_⟩
  · rw [e 0 (by decide), e 1 (by decide), e 2 (by decide)]; exact h.jac
  · rw [e 2 (by decide)]; exact h.z
  · rw [e 3 (by decide), e 2 (by decide)]; exact h.z2
  · rw [e 4 (by decide), e 3 (by decide), e 2 (by decide)]; exact h.z3

/-- The slots of entry `m` of the table. -/
abbrev entS (K : JacWinCfg) (m : Nat) : Nat → Nat := fun c => jg K (5 * (m - 1) + c)

/-- `T`'s slots. -/
abbrev TS (K : JacWinCfg) : Nat → Nat := fun c => jg K (80 + c)

/-- Entries `1 … M` of the table hold `[m]P`. -/
def JTblOk (K : JacWinCfg) (C : Curve) (base : Addr) (P : Point C) (M : Nat) (s : State) : Prop :=
  ∀ m, 1 ≤ m → m ≤ M → JPt C K.M.n base s (entS K m) (mul m P)

variable {K : JacWinCfg} {size : Nat}

/-- A grid slot apart from what is written survives. -/
theorem jgWord_unch (hL : JacWinLay K size) {base : Addr} {W : List (Nat × Nat)} {m m' : Mem}
    (hU : Unch base W m m') (hn : base.toNat + size ≤ 2 ^ 64) {i : Nat} (hi : i < 85)
    (hW : ∀ w ∈ W, jg K i + 8 * K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ jg K i) :
    wordsVal m' base (jg K i) K.M.n = wordsVal m base (jg K i) K.M.n :=
  hU.wordsVal hW (by have := hL.le (jg_mem (K := K) hi); omega_arith)

theorem JTblOk.unch (hL : JacWinLay K size) {C : Curve} {base : Addr} {P : Point C} {M : Nat}
    {s s' : State} (hT : JTblOk K C base P M s) {W : List (Nat × Nat)} (hU : Unch base W s.mem s'.mem)
    (hn : base.toNat + size ≤ 2 ^ 64) (hM : M ≤ 16)
    (hW : ∀ w ∈ W, ∀ i < 5 * M, jg K i + 8 * K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ jg K i) :
    JTblOk K C base P M s' := fun m h1 hm =>
  (hT m h1 hm).congr fun c hc => jgWord_unch hL hU hn (by omega_arith) fun w hw => hW w hw _ (by omega_arith)

theorem JPt.unchT (hL : JacWinLay K size) {C : Curve} {base : Addr} {Q : Point C} {s s' : State}
    (hT : JPt C K.M.n base s (TS K) Q) {W : List (Nat × Nat)} (hU : Unch base W s.mem s'.mem)
    (hn : base.toNat + size ≤ 2 ^ 64)
    (hW : ∀ w ∈ W, ∀ c < 5, jg K (80 + c) + 8 * K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ jg K (80 + c)) :
    JPt C K.M.n base s' (TS K) Q :=
  hT.congr fun c hc => jgWord_unch hL hU hn (by omega_arith) fun w hw => hW w hw c hc

/-- The loop writes nothing of the table. -/
theorem loopW_apart (hL : JacWinLay K size) {i : Nat} (hi : i < 80) :
    ∀ w ∈ jwLoopW K, jg K i + 8 * K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ jg K i := by
  intro w hw
  simp only [jwLoopW, List.mem_append, List.mem_map, List.mem_singleton] at hw
  rcases hw with ⟨y, hy, rfl⟩ | rfl
  · rcases hy with hy | ⟨c, hc, rfl⟩
    · exact (hL.jg_apart (List.mem_append_right _ hy) (by omega_arith)).symm
    · exact jg_apart K (by have := List.mem_range.mp hc; omega_arith)
  · exact hL.lay.tmp _ (jg_mem (by omega_arith))

/-- What the method reads and never writes, but the table of bits: zero and
`P` (affine: `Z` is Montgomery's one). -/
structure JacWinPt (K : JacWinCfg) (C : Curve) (base : Addr) (s₀ : State) (P : Point C) : Prop where
  zero : wordsVal s₀.mem base K.zero K.M.n = 0
  ro_lt : ∀ x ∈ [K.P.x, K.P.y, K.P.z], wordsVal s₀.mem base x K.M.n < C.p
  pt : Rep C (tmv C K.M.n base s₀ K.P.x) (tmv C K.M.n base s₀ K.P.y) (tmv C K.M.n base s₀ K.P.z) P
  pz : tmv C K.M.n base s₀ K.P.z = 1

/-- What the method reads and never writes, at the start: zero, `P`, and the
table of the bits of `k + offset J`. -/
structure JacWinFixed (K : JacWinCfg) (C : Curve) (base : Addr) (s₀ : State) (P : Point C) (k : Nat) :
    Prop extends JacWinPt K C base s₀ P where
  bits : ∀ t < 5 * K.J, s₀.mem (off base (K.bits + t)) =
    if (k + JacWinCfg.offset K.J).testBit t then 1 else 0

/-- What the method needs of the doubling `dbl p`: from a Jacobian triple of
`Q` in `p`, a triple of `2 Q`, writing only the temporaries and `p`. -/
def DblOk (M : Mod) (S : RcbSlots) (C : Curve) (dbl : Pt → Prog isa) : Prop :=
  ∀ {base : Addr} {size : Nat} {Sl : Nat → Prop}, Lay M size Sl → ∀ {p : Pt}, (rcbW S p).Nodup →
    (∀ x ∈ rcbW S p, Sl x) → ∀ {E : Nat → Fe C} {s : State},
    Inv M base size C.p Sl [p.x, p.y, p.z] E s → ∀ {Q : Point C}, onCurve C Q = true →
    InvJ C (E p.x) (E p.y) (E p.z) Q →
    WP isa (dbl p).inline s fun t => ProgKeep M base (rcbW S p) s t ∧ ∃ E' : Nat → Fe C,
      Inv M base size C.p Sl [p.x, p.y, p.z] E' t ∧ InvJ C (E' p.x) (E' p.y) (E' p.z) (add Q Q)

/-- The method's frame from `s₀`. -/
structure JFrame (K : JacWinCfg) (C : Curve) (base : Addr) (size : Nat) (s₀ s : State) : Prop where
  scr : Scr s base size
  keep : KeepRegs (powClob K.M.n) s₀ s
  unch : Unch base (jwW K) s₀.mem s.mem
  mod : ModOkW K.M size C.p s.mem base

theorem JFrame.next (hL : JacWinLay K size) {C : Curve} {base : Addr} {s₀ s s' : State}
    (h : JFrame K C base size s₀ s) (hs : Scr s' base size) (hk : KeepRegs (powClob K.M.n) s s')
    {W : List (Nat × Nat)} (hU : Unch base W s.mem s'.mem) (hW : ∀ w ∈ W, w ∈ jwW K) :
    JFrame K C base size s₀ s' :=
  ⟨hs, h.keep.trans hk, (h.unch.trans (hU.mono hW)).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw <;> exact hw,
    h.mod.unch (hU.mono hW) (hL.w_mo h.mod) h.scr.nowrap⟩

theorem mem_jwW_ws {x : Nat} (h : x ∈ jwWs K) : (x, 8 * K.M.n) ∈ jwW K :=
  List.mem_append_left _ (List.mem_map.mpr ⟨x, h, rfl⟩)

theorem mem_jwW_tmp : (K.M.tmp, 8 * K.M.n) ∈ jwW K := List.mem_append_right _ (List.mem_singleton_self _)

theorem JFrame.refl {C : Curve} {base : Addr} {s : State} (hs : Scr s base size)
    (hM : ModOkW K.M size C.p s.mem base) : JFrame K C base size s s :=
  ⟨hs, ⟨fun _ _ => rfl, rfl, rfl⟩, Unch.refl _ _ _, hM⟩

/-- A change of entry `b`'s five slots, as one of each. -/
theorem outside_grid5 {base : Addr} {m m' : Mem} {b : Nat}
    (h : Outside base (jg K b) (40 * K.M.n) m m') :
    Unch base ((List.range 5).map fun c => (jg K (b + c), 8 * K.M.n)) m m' := by
  intro x hx
  have e := fun c (hc : c < 5) => hx (jg K (b + c), 8 * K.M.n) (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩)
  have e0 := e 0 (by decide); have e1 := e 1 (by decide); have e2 := e 2 (by decide)
  have e3 := e 3 (by decide); have e4 := e 4 (by decide)
  unfold jg at e0 e1 e2 e3 e4
  refine h x ?_
  unfold jg
  dsimp only at e0 e1 e2 e3 e4
  simp only [Nat.mul_add, Nat.add_zero] at e0 e1 e2 e3 e4
  omega_arith

theorem grid5_jwW {b : Nat} (hb : b + 5 ≤ 85) :
    ∀ w ∈ (List.range 5).map (fun c => (jg K (b + c), 8 * K.M.n)), w ∈ jwW K := by
  intro w hw
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
  exact mem_jwW_ws (jg_ws (by have := List.mem_range.mp hc; omega_arith))

theorem JFrame.ro (hL : JacWinLay K size) {C : Curve} {base : Addr} {s₀ s : State}
    (h : JFrame K C base size s₀ s) {x : Nat} (hx : x ∈ jwRo K) :
    wordsVal s.mem base x K.M.n = wordsVal s₀.mem base x K.M.n :=
  h.unch.wordsVal (hL.ro_w hx) (by have := hL.le (ro_mem hx); have := h.scr.nowrap; omega_arith)

theorem JFrame.ro_tmv (hL : JacWinLay K size) {C : Curve} {base : Addr} {s₀ s : State}
    (h : JFrame K C base size s₀ s) {x : Nat} (hx : x ∈ jwRo K) :
    tmv C K.M.n base s x = tmv C K.M.n base s₀ x := by
  show toM _ _ _ = toM _ _ _; rw [h.ro hL hx]

/-- `x ∈ jwSlots`, `jwWs` for the named slots (by `jw_mem`, or a slot of `T`). -/
theorem JacWinLay.T_mem (hL : JacWinLay K size) :
    K.E.x ∈ jwSlots K ∧ K.E.y ∈ jwSlots K ∧ K.E.z ∈ jwSlots K ∧ K.z2 ∈ jwSlots K ∧
      K.z2 + 8 * K.M.n ∈ jwSlots K := by
  rw [hL.Tz3, hL.Tx, hL.Ty, hL.Tz, hL.Tz2]
  exact ⟨jg_mem (by decide), jg_mem (by decide), jg_mem (by decide), jg_mem (by decide), jg_mem (by decide)⟩

theorem JacWinLay.T_ws (hL : JacWinLay K size) :
    K.E.x ∈ jwWs K ∧ K.E.y ∈ jwWs K ∧ K.E.z ∈ jwWs K ∧ K.z2 ∈ jwWs K ∧ K.z2 + 8 * K.M.n ∈ jwWs K := by
  rw [hL.Tz3, hL.Tx, hL.Ty, hL.Tz, hL.Tz2]
  exact ⟨jg_ws (by decide), jg_ws (by decide), jg_ws (by decide), jg_ws (by decide), jg_ws (by decide)⟩

/-- `T`'s slots, written by the loop. -/
theorem T_loopW (K : JacWinCfg) {c : Nat} (hc : c < 5) :
    (jg K (80 + c), 8 * K.M.n) ∈ jwLoopW K :=
  List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_append_right _
    (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩), rfl⟩)

theorem other_loopW {x : Nat} (h : x ∈ jwOther K) : (x, 8 * K.M.n) ∈ jwLoopW K :=
  List.mem_append_left _ (List.mem_map.mpr ⟨x, List.mem_append_left _ h, rfl⟩)

theorem tmp_loopW : (K.M.tmp, 8 * K.M.n) ∈ jwLoopW K := List.mem_append_right _ (List.mem_singleton_self _)

/-- What a field program writing slots the loop may write changes. -/
theorem ProgKeep.loopW {base : Addr} {W : List Nat} {s t : State} (h : ProgKeep K.M base W s t)
    (hW : ∀ x ∈ W, (x, 8 * K.M.n) ∈ jwLoopW K) : Unch base (jwLoopW K) s.mem t.mem :=
  (ProgKeep.unch h).mono fun w hw => by
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw; exact hW x hx
    · rw [List.mem_singleton.mp hw]; exact tmp_loopW

theorem _root_.VG.Proof.Mont.X86_64.OpKeep.loopW {base : Addr} {o : Nat} {s t : State} (h : OpKeep K.M base o s t)
    (ho : (o, 8 * K.M.n) ∈ jwLoopW K) : Unch base (jwLoopW K) s.mem t.mem :=
  h.unch.mono fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ho
    · exact tmp_loopW

/-- `T`'s named slots and the temporaries, written by the loop. -/
theorem JacWinLay.T_lw (hL : JacWinLay K size) :
    (K.E.x, 8 * K.M.n) ∈ jwLoopW K ∧ (K.E.y, 8 * K.M.n) ∈ jwLoopW K ∧ (K.E.z, 8 * K.M.n) ∈ jwLoopW K ∧
      (K.z2, 8 * K.M.n) ∈ jwLoopW K ∧ (K.z2 + 8 * K.M.n, 8 * K.M.n) ∈ jwLoopW K := by
  rw [hL.Tz3, hL.Tx, hL.Ty, hL.Tz, hL.Tz2]
  exact ⟨T_loopW K (c := 0) (by decide), T_loopW K (c := 1) (by decide), T_loopW K (c := 2) (by decide),
    T_loopW K (c := 3) (by decide), T_loopW K (c := 4) (by decide)⟩

theorem rcbW_loopW {p : Pt} (hp : ∀ x ∈ [p.x, p.y, p.z], (x, 8 * K.M.n) ∈ jwLoopW K) :
    ∀ x ∈ rcbW K.S p, (x, 8 * K.M.n) ∈ jwLoopW K := by
  intro x hx
  simp only [rcbW, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | h | h | h
  · exact other_loopW (by jw_mem)
  · exact other_loopW (by jw_mem)
  · exact other_loopW (by jw_mem)
  · exact other_loopW (by jw_mem)
  · exact other_loopW (by jw_mem)
  · exact other_loopW (by jw_mem)
  all_goals exact hp _ (by simp [h])

/-- `T`'s slots as the named ones. -/
theorem JacWinLay.TS_eq (hL : JacWinLay K size) :
    TS K 0 = K.E.x ∧ TS K 1 = K.E.y ∧ TS K 2 = K.E.z ∧ TS K 3 = K.z2 ∧ TS K 4 = K.z2 + 8 * K.M.n :=
  ⟨hL.Tx.symm, hL.Ty.symm, hL.Tz.symm, hL.Tz2.symm, hL.Tz3.symm⟩

/-- `ZF` for `rbx = i`. -/
theorem cmpRbxJ_ok (s : State) {j i : Nat} (hi : i < 2 ^ 31) (hj : j < 2 ^ 63)
    (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa (.block [.alu .cmp .rbx (.imm (BitVec.ofNat 32 i))]) s fun t =>
      t.zf = some (decide (j = i)) ∧ Keeps [] s t := by
  have hse : BitVec.signExtend 64 (BitVec.ofNat 32 i) = BitVec.ofNat 64 i := by
    rw [BitVec.signExtend_eq_setWidth_of_msb_false (BitVec.msb_eq_false_iff_two_mul_lt.mpr (by
        rw [BitVec.toNat_ofNat]; omega_arith)),
      BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega_arith)]
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, Option.bind_some,
    Option.some.injEq, exists_eq_left', hb, hse]
  refine ⟨?_, fun r _ => rfl, rfl, rfl, rfl⟩
  show some (_ == 0) = _
  congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega_arith),
    Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega_arith)]
  change _ = 0 ↔ _
  omega_arith

/-- `rbx = j + c`. -/
theorem addRbx_ok (s : State) {j c : Nat} (hc : c < 2 ^ 31) (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa (.block [.alu .add .rbx (.imm (BitVec.ofNat 32 c))]) s fun s' =>
      s'.gpr .rbx = BitVec.ofNat 64 (j + c) ∧ Keeps [.rbx] s s' := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, Option.bind_some,
    RegUpd.gpr_setReg, ite_true, Option.some.injEq, exists_eq_left', hb, imm32_sext hc]
  refine ⟨by rw [← BitVec.ofNat_add], fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ite_false]

/-- Registers the method may change. -/
theorem sub_powClob {n : Nat} {rs : List Reg} (h : ∀ r ∈ rs, r ∈ [Reg.rax, .rbx, .rcx, .rdx, .r8]) :
    ∀ r ∈ rs, r ∈ powClob n := by
  intro r hr
  have := h r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl
  · simp [powClob, clob]
  · exact List.mem_cons_self ..
  · simp [powClob, clob]
  · simp [powClob, clob]
  · exact clob_powClob _ (r8_mem_clob _)

end VG.Proof.Weierstrass.X86_64
