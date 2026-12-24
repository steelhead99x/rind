module

public import VerifiedGarbage.Proof.Framework.AArch64.ResidueScrub
public import VerifiedGarbage.Proof.Framework.KernelList
public import VerifiedGarbage.TCB.Registration
import VerifiedGarbage.Proof.Framework.AArch64.Inline
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd

/-!
# Which bytes of the window the two runs agree on (AArch64)

`rtaintG W` is `rtaintF W` (`ResidueFrame.lean`) that also keeps, as a bit
mask over the window (`P`), which of its bytes hold the same in both runs,
and which registers hold the address of a byte of it (`ptrs`), from the
stack pointer (`add xd, sp, #imm`) and offsets of them. A store through the
stack pointer or one of them, of a register public in the analysis, makes
the bytes it writes agree; of a secret one, not. A store elsewhere of a
public register writes the same bytes at the same address in both runs,
and keeps every byte that agreed; of a secret one, the analysis forgets the
whole mask. A frame's release keeps them: the unknowns replace a byte in
both runs alike. So at the end, the bytes of the window that may differ
are those whose bit is clear, and only their 16-byte granules need zeroing
(`scrubSel`).
-/

@[expose] public section

namespace VG.AArch64.RTaintG

open VG.AArch64 VG.AArch64.Residue VG.AArch64.RTaintF

/-! ## Bit masks -/

/-- The `w` low bits. -/
def ones (w : Nat) : Nat := 2 ^ w - 1

/-- `b` with its `w` bits from bit `d` set. -/
def bset (b d w : Nat) : Nat := b ||| (ones w <<< d)

/-- `b` with its `w` bits from bit `d` cleared. -/
def bclr (b d w : Nat) : Nat := b ^^^ (b &&& (ones w <<< d))

theorem testBit_ones (w k : Nat) : (ones w).testBit k = decide (k < w) := Nat.testBit_two_pow_sub_one w k

theorem testBit_bset (b d w k : Nat) :
    (bset b d w).testBit k = (b.testBit k || (decide (d ≤ k) && decide (k < d + w))) := by
  simp only [bset, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_ones]
  congr 1
  by_cases h : d ≤ k
  · simp only [ge_iff_le, h, decide_true, Bool.true_and, decide_eq_decide]; omega
  · simp only [ge_iff_le, h, decide_false, Bool.false_and]

theorem testBit_bclr (b d w k : Nat) :
    (bclr b d w).testBit k = (b.testBit k && !(decide (d ≤ k) && decide (k < d + w))) := by
  simp only [bclr, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft, testBit_ones]
  have : (decide (k ≥ d) && decide (k - d < w)) = (decide (d ≤ k) && decide (k < d + w)) := by
    by_cases h : d ≤ k
    · simp only [ge_iff_le, h, decide_true, Bool.true_and, decide_eq_decide]; omega
    · simp only [ge_iff_le, h, decide_false, Bool.false_and]
  rw [this]
  cases b.testBit k <;> cases (decide (d ≤ k) && decide (k < d + w)) <;> rfl

/-! ## Stores into the window -/

theorem off_sub {w : Addr} {o o' : Nat} (h₁ : o ≤ o') (h₂ : o' < 2 ^ 64) :
    (w + BitVec.ofNat 64 o' - (w + BitVec.ofNat 64 o)).toNat = o' - o := by
  rw [show w + BitVec.ofNat 64 o' - (w + BitVec.ofNat 64 o) = BitVec.ofNat 64 o' - BitVec.ofNat 64 o by
    rw [← BitVec.sub_sub, BitVec.add_sub_comm, BitVec.sub_self, BitVec.zero_add]]
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt h₂, Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega)]
  omega

theorem off_sub_lt {w : Addr} {o o' : Nat} (h₁ : o' < o) (h₂ : o < 2 ^ 64) :
    2 ^ 64 - o ≤ (w + BitVec.ofNat 64 o' - (w + BitVec.ofNat 64 o)).toNat := by
  rw [show w + BitVec.ofNat 64 o' - (w + BitVec.ofNat 64 o) = BitVec.ofNat 64 o' - BitVec.ofNat 64 o by
    rw [← BitVec.sub_sub, BitVec.add_sub_comm, BitVec.sub_self, BitVec.zero_add]]
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt h₂, Nat.mod_eq_of_lt (show o' < 2 ^ 64 by omega)]
  omega

/-- A write of `n` bytes at `w + o`, within the window's `W` bytes, read at `w + o'`. -/
theorem write_at {w : Addr} {o o' n W : Nat} (hW : W < 2 ^ 64) (ho : o + n ≤ W) (ho' : o' < W)
    (m : Mem) (v : BitVec (8 * n)) :
    (m.write (w + BitVec.ofNat 64 o) n v) (w + BitVec.ofNat 64 o') =
      if o ≤ o' ∧ o' < o + n then v.extractLsb' (8 * (o' - o)) 8 else m (w + BitVec.ofNat 64 o') := by
  simp only [Mem.write]
  by_cases h₁ : o ≤ o'
  · rw [off_sub h₁ (by omega)]
    by_cases h₂ : o' < o + n
    · simp only [show o' - o < n by omega, ↓reduceIte, h₁, h₂, and_self]
    · simp only [show ¬ o' - o < n by omega, ↓reduceIte, h₂, and_false]
  · have := off_sub_lt (w := w) (show o' < o by omega) (show o < 2 ^ 64 by omega)
    simp only [show ¬ (w + BitVec.ofNat 64 o' - (w + BitVec.ofNat 64 o)).toNat < n by omega,
      ↓reduceIte, h₁, false_and]

/-! ## What the analysis keeps of the window -/

/-- The window's base, `W` bytes below the stack pointer on entry, `d` bytes above `sp`. -/
def wbase (sp : Addr) (d W : Nat) : Addr := sp + BitVec.ofNat 64 d - BitVec.ofNat 64 W

/-- The bytes `P` says agree, agree. -/
def PAgree (W : Nat) (w : Addr) (P : Nat) (m₁ m₂ : Mem) : Prop :=
  ∀ o < W, P.testBit o = true → m₁ (w + BitVec.ofNat 64 o) = m₂ (w + BitVec.ofNat 64 o)

/-- The registers `ptrs` lists hold the addresses it says, in both runs. -/
def PtrsOk (w : Addr) (ptrs : List (Reg × Nat)) (s₁ s₂ : State) : Prop :=
  ∀ e ∈ ptrs, s₁.gpr e.1 = w + BitVec.ofNat 64 e.2 ∧ s₂.gpr e.1 = w + BitVec.ofNat 64 e.2

theorem wbase_add {sp : Addr} {d W imm : Nat} (hd : d ≤ W) (hW : W < 2 ^ 64) :
    wbase sp d W + BitVec.ofNat 64 (W - d + imm) = sp + BitVec.ofNat 64 imm := by
  unfold wbase
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := sp.isLt
  rw [Nat.mod_eq_of_lt (show W < 2 ^ 64 by omega)]
  omega

theorem kept_ok {i : Instr} {w : Addr} {ptrs : List (Reg × Nat)} {s₁ s₂ s₁' s₂' : State}
    (hp : PtrsOk w ptrs s₁ s₂) (e₁ : exec i s₁ = some s₁') (e₂ : exec i s₂ = some s₂') :
    PtrsOk w (ptrs.filter (fun e => !clobbers i e.1)) s₁' s₂' := by
  intro e he
  obtain ⟨he, hc⟩ := List.mem_filter.mp he
  have hc' : clobbers i e.1 = false := by simpa using hc
  rw [exec_gpr hc' e₁, exec_gpr hc' e₂]
  exact hp e he

theorem exec_addSp_eq {d : Reg} {imm : Nat} {s s' : State} (h : exec (.addSp d imm) s = some s') :
    s' = s.write .x d (s.sp + BitVec.ofNat 64 imm) := by
  simp only [exec] at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

theorem exec_addImm_eq {d n : Reg} {k : Nat} {s s' : State} (h : exec (.addImm .x d n k) s = some s') :
    s' = s.write .x d (s.read .x n + BitVec.ofNat _ k) := by
  simp only [exec] at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

theorem exec_subImm_eq {d n : Reg} {k : Nat} {s s' : State} (h : exec (.subImm .x d n k) s = some s') :
    s' = s.write .x d (s.read .x n - BitVec.ofNat _ k) := by
  simp only [exec] at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

section
open VG.KList (all filter find?)

/-- `k n`, with `n` evaluated: what `k` is given is a numeral (see `RegSet.force`). -/
def forceN {α : Type} (n : Nat) (k : Nat → α) : α :=
  Nat.casesOn (motive := fun _ => α) (Nat.succ n) (k n) (fun m => k m)

theorem forceN_eq {α : Type} (n : Nat) (k : Nat → α) : forceN n k = k n := rfl

/-- `k b`, with `b` evaluated. -/
def forceB {α : Type} (b : Bool) (k : Bool → α) : α :=
  Bool.casesOn (motive := fun _ => α) b (k false) (k true)

theorem forceB_eq {α : Type} (b : Bool) (k : Bool → α) : forceB b k = k b := by cases b <;> rfl

def forceLC {α : Type} (l : List (Reg × Nat)) (k : List (Reg × Nat) → α) : α := k l

/-- `k l`, with the list `l` evaluated to its cells and numerals. -/
@[implemented_by forceLC] def forceL {α : Type} (l : List (Reg × Nat)) (k : List (Reg × Nat) → α) : α :=
  List.rec (motive := fun _ => (List (Reg × Nat) → α) → α) (fun k => k [])
    (fun e _ ih k => Prod.casesOn (motive := fun _ => α) e fun r n => forceN n fun n => ih fun l => k ((r, n) :: l)) l k

theorem forceL_eq {α : Type} : ∀ (l : List (Reg × Nat)) (k : List (Reg × Nat) → α), forceL l k = k l
  | [], _ => rfl
  | (_, _) :: l, _ => forceL_eq l _

/-- `a == b`, by the registers' indices. -/
def regEq (a b : Reg) : Bool := Nat.beq a.ctorIdx b.ctorIdx

theorem regEq_eq (a b : Reg) : regEq a b = (a == b) := by
  rw [regEq, KList.beq_eq, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨fun h => RegIdx.idx_inj h, fun h => h ▸ rfl⟩

/-- The registers of a list's entries. The kernel computes it once for a list,
and for a list with one more entry from that of the list without it. -/
def regsC (l : List (Reg × Nat)) : RegSet Reg := l.foldr (fun e s => s.insert e.1) .empty

@[implemented_by regsC] def regsOf (l : List (Reg × Nat)) : RegSet Reg :=
  List.rec (motive := fun _ => RegSet Reg) .empty (fun e _ ih => ih.insert e.1) l

theorem mem_regsOf {l : List (Reg × Nat)} {r : Reg} : (regsOf l).mem r = l.any fun e => r == e.1 := by
  induction l with
  | nil => exact Bool.eq_false_iff.mpr (RegSet.not_mem_empty r)
  | cons e l ih =>
    rw [List.any_cons, ← ih, Bool.eq_iff_iff, Bool.or_eq_true, beq_iff_eq]
    exact RegSet.mem_insert

theorem filter_of_regsOf {l : List (Reg × Nat)} {d : Reg} (h : (regsOf l).mem d = false) :
    (l.filter fun e => !(d == e.1)) = l := by
  rw [mem_regsOf, List.any_eq_false] at h
  exact List.filter_eq_self.mpr fun e he => by rw [Bool.not_eq_true', Bool.eq_false_iff]; exact h e he

/-- The entry of `r`. -/
def getK (l : List (Reg × Nat)) (r : Reg) : Option Nat :=
  bif (regsOf l).mem r then (find? (fun e => regEq e.1 r) l).map (·.2) else none

theorem getK_eq (l : List (Reg × Nat)) (r : Reg) : getK l r = (l.find? (·.1 == r)).map (·.2) := by
  simp only [getK, KList.find?_eq, regEq_eq]
  cases h : (regsOf l).mem r
  · rw [mem_regsOf, List.any_eq_false] at h
    rw [Bool.cond_false, List.find?_eq_none.mpr fun e he => by
      have := h e he; rw [Bool.beq_comm]; exact this]
    rfl
  · rfl

/-- `k` of the entries of `l` but those of `d`, evaluated: `l` as it is, if it has none. -/
def keepL {α : Type} (l : List (Reg × Nat)) (d : Reg) (k : List (Reg × Nat) → α) : α :=
  bif (regsOf l).mem d then forceL (filter (fun e => !regEq d e.1) l) k else k l

theorem keepL_eq {α : Type} (l : List (Reg × Nat)) (d : Reg) (k : List (Reg × Nat) → α) :
    keepL l d k = k (l.filter fun e => !(d == e.1)) := by
  simp only [keepL, KList.filter_eq, forceL_eq, regEq_eq]
  cases h : (regsOf l).mem d
  · rw [Bool.cond_false, filter_of_regsOf h]
  · rfl

/-- The depth in the window, the mask and the pointers, unless forgotten. -/
abbrev Win := Option (Nat × Nat × List (Reg × Nat))

/-- `k` of `o` without the pointers of `d`. -/
def keepO {α : Type} (o : Win) (d : Reg) (k : Win → α) : α :=
  match o with
  | none => k none
  | some (d₀, P, p) =>
    bif (regsOf p).mem d then forceL (filter (fun e => !regEq d e.1) p) fun p => k (some (d₀, P, p)) else k o

/-- `o` with the pointers of `d` dropped. -/
def dropO (o : Win) (d : Reg) : Win :=
  o.map fun (d₀, P, p) => (d₀, P, p.filter fun e => !(d == e.1))

theorem keepO_eq {α : Type} (o : Win) (d : Reg) (k : Win → α) : keepO o d k = k (dropO o d) := by
  obtain _ | ⟨d₀, P, p⟩ := o
  · rfl
  simp only [keepO, KList.filter_eq, forceL_eq, regEq_eq, dropO, Option.map_some]
  cases h : (regsOf p).mem d
  · rw [Bool.cond_false, filter_of_regsOf h]
  · rfl

/-- `k` of `o` with the pointer `(dd, off)` in place of those of `dd`: `off`
is given the window's depth and pointers. -/
def ptrO {α : Type} (o : Win) (dd : Reg) (off : Nat → List (Reg × Nat) → Option Nat) (k : Win → α) : α :=
  match o with
  | none => k none
  | some (d₀, P, p) =>
    match off d₀ p with
    | none => keepO o dd k
    | some a => forceN a fun a => keepL p dd fun p => k (some (d₀, P, (dd, a) :: p))

/-- `k` of the mask after a store of `n` bytes at offset `a`: `P` as it is if
the store does not change it. -/
def maskK {α : Type} (W a n P : Nat) (pub : Bool) (k : Nat → α) : α :=
  bif Nat.ble (Nat.add a n) W then
    bif pub then
      bif Nat.beq (Nat.land (Nat.shiftRight P a) (ones n)) (ones n) then k P else k (bset P a n)
    else
      bif Nat.beq (Nat.land (Nat.shiftRight P a) (ones n)) 0 then k P else k (bclr P a n)
  else bif pub then k P else k 0

/-- `k` of `o` after a store through `b`. -/
def stK {α : Type} (W : Nat) (o : Win) (b : Reg) (off n : Nat) (pub : Bool) (k : Win → α) : α :=
  match o with
  | none => k none
  | some (d₀, P, p) =>
    match getK p b with
    | some a => forceN (Nat.add a off) fun a => maskK W a n P pub fun P => k (some (d₀, P, p))
    | none => bif pub then k o else k (some (d₀, 0, p))

/-- `k` of `o` after a store through the stack pointer. -/
def stSpK {α : Type} (W : Nat) (o : Win) (off n : Nat) (pub : Bool) (k : Win → α) : α :=
  match o with
  | none => k none
  | some (d₀, P, p) =>
    forceN (Nat.add (Nat.sub W d₀) off) fun a => maskK W a n P pub fun P => k (some (d₀, P, p))

/-- Whether what an instruction writes is public. -/
abbrev PubF := RegSet Reg → RegSet VReg → Bool

def p0 (b : Bool) : PubF := fun _ _ => b
def p1 (n : Reg) : PubF := fun g _ => g.mem n
def p2 (n m : Reg) : PubF := fun g _ => g.mem n && g.mem m
def p3 (n m a : Reg) : PubF := fun g _ => g.mem n && g.mem m && g.mem a
def pv (n : VReg) : PubF := fun _ v => v.mem n
def pv2 (n m : VReg) : PubF := fun _ v => v.mem n && v.mem m

/-- `bitsOf`. -/
def bitsK (n : Nat) : Nat := bif Nat.ble 2 n then bif Nat.ble 256 n then 16 else 8 else 1

/-- `wget`. -/
def wgetK (w : List (Reg × Nat)) (r : Reg) : Nat := (getK w r).getD 64

/-- The smaller. -/
def minK (a b : Nat) : Nat := bif Nat.ble a b then a else b

/-- The bits of the result that may be secret after a write of size `sz`. -/
def hkS : Size → Nat
  | .w => 32
  | .x => 64

theorem ones_pos_land {P a n : Nat} (h : Nat.land (Nat.shiftRight P a) (ones n) = ones n) : bset P a n = P := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_bset]
  cases hk : decide (a ≤ k) && decide (k < a + n)
  · rw [Bool.or_false]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    have hb := congrArg (fun x => x.testBit (k - a)) h
    simp only [show Nat.land (Nat.shiftRight P a) (ones n) = (P >>> a) &&& ones n from rfl, Nat.testBit_and,
      Nat.testBit_shiftRight, testBit_ones, show k - a < n by omega, decide_true, Bool.and_true,
      show a + (k - a) = k by omega] at hb
    rw [hb, Bool.or_true]

theorem zero_land {P a n : Nat} (h : Nat.land (Nat.shiftRight P a) (ones n) = 0) : bclr P a n = P := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_bclr]
  cases hk : decide (a ≤ k) && decide (k < a + n)
  · rw [Bool.not_false, Bool.and_true]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    have hb := congrArg (fun x => x.testBit (k - a)) h
    simp only [show Nat.land (Nat.shiftRight P a) (ones n) = (P >>> a) &&& ones n from rfl, Nat.testBit_and,
      Nat.testBit_shiftRight, testBit_ones, show k - a < n by omega, decide_true, Bool.and_true,
      show a + (k - a) = k by omega, Nat.zero_testBit] at hb
    rw [hb, Bool.false_and]

theorem maskK_eq {α : Type} (W a n P : Nat) (pub : Bool) (k : Nat → α) :
    maskK W a n P pub k = k (if a + n ≤ W then (if pub then bset P a n else bclr P a n) else (if pub then P else 0)) := by
  simp only [maskK, KList.ble_eq, show Nat.add a n = a + n from rfl]
  by_cases hW : a + n ≤ W <;> cases pub <;>
    simp only [hW, decide_true, decide_false, Bool.cond_true, Bool.cond_false, ↓reduceIte, Bool.false_eq_true]
  · cases hb : Nat.beq (Nat.land (Nat.shiftRight P a) (ones n)) 0
    · rfl
    · rw [zero_land (Nat.eq_of_beq_eq_true hb)]; rfl
  · cases hb : Nat.beq (Nat.land (Nat.shiftRight P a) (ones n)) (ones n)
    · rfl
    · rw [ones_pos_land (Nat.eq_of_beq_eq_true hb)]; rfl

theorem ptrO_eq {α : Type} (o : Win) (dd : Reg) (off : Nat → List (Reg × Nat) → Option Nat) (k : Win → α) :
    ptrO o dd off k = k (o.map fun (d₀, P, p) => (d₀, P, match off d₀ p with
      | none => p.filter fun e => !(dd == e.1)
      | some a => (dd, a) :: p.filter fun e => !(dd == e.1))) := by
  obtain _ | ⟨d₀, P, p⟩ := o
  · rfl
  simp only [ptrO, Option.map_some, forceN_eq, keepL_eq, keepO_eq, dropO]
  cases off d₀ p <;> rfl


theorem bif_set (g : RegSet Reg) (d : Reg) (p : Bool) : (bif p then g.insert d else g.erase d) = Taint.set g d p := by
  cases p <;> rfl

theorem bif_setV (v : RegSet VReg) (d : VReg) (p : Bool) :
    (bif p then v.insert d else v.erase d) = VectorTaint.setV v d p := by cases p <;> rfl

/-- The result's bits after a write of `d`. -/
def hAfter (g : RegSet Reg) (c : Bool) (hk h : Nat) : Nat :=
  if Taint.pub g .x0 then 0 else if c then hk else h

theorem forceN_h {α : Type} (g : RegSet Reg) (c : Bool) (hk h : Nat) (k : Nat → α) :
    forceN (bif g.mem .x0 then 0 else bif c then hk else h) k = k (hAfter g c hk h) := by
  rw [forceN_eq, hAfter, Taint.pub]
  cases g.mem .x0 <;> cases c <;> rfl

theorem forceN_h' {α : Type} (g : RegSet Reg) (h : Nat) (k : Nat → α) :
    forceN (bif g.mem .x0 then 0 else h) k = k (hAfter g false 0 h) := forceN_h g false 0 h k

theorem minK_eq (a b : Nat) : minK a b = min a b := by
  simp only [minK, KList.ble_eq, Nat.min_def]
  cases h : decide (a ≤ b)
  · rw [ite_eq_right (of_decide_eq_false h)]; rfl
  · rw [ite_eq_left (of_decide_eq_true h)]; rfl

section
variable {W : Nat} {g g₁ g' : RegSet Reg} {v v' : RegSet VReg} {f f' : Bool} {h h' : Nat} {lo hi lo' hi' : RegSet VReg}
  {w w' : List (Reg × Nat)} {o : Win} {i : Instr}

theorem hh_of {d : Reg} {hk : Nat} (hc : clobbers i .x0 = (d == .x0))
    (hx : d = .x0 → ∀ g' h, RTaint.hstep g' h i = hAfter g' true hk h) (g' : RegSet Reg) (h : Nat) :
    RTaint.hstep g' h i = hAfter g' (d == .x0) hk h := by
  cases hd : d == .x0
  · simp only [RTaint.hstep, hAfter, hc, hd, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  · exact hx (beq_iff_eq.mp hd) g' h

/-- A load or a store through `n` is of a public base, once `n` is public. -/
theorem vstep_ins {n : Reg} {x : RegSet Reg}
    (h : RTaint.vstep (g.insert n, v) i =
      (if Taint.pub (g.insert n) n = true then some x else none).map fun g => (g, v')) :
    RTaint.vstep (g.insert n, v) i = some (x, v') := by
  rw [h, show Taint.pub (g.insert n) n = true from RegSet.mem_insert.mpr (.inl rfl)]; rfl

theorem filter_none {l : List (Reg × Nat)} (hc : ∀ r, clobbers i r = false) :
    (l.filter fun e => !clobbers i e.1) = l := by
  exact List.filter_eq_self.mpr fun e _ => by rw [hc, Bool.not_false]

end

end

theorem wbase_sub {sp : Addr} {b d W : Nat} :
    wbase (sp - BitVec.ofNat 64 b) (d + b) W = wbase sp d W := by
  unfold wbase; rw [sp_sub_add]

theorem wbase_sub16 {sp : Addr} {d W : Nat} : wbase (sp - 16) (d + 16) W = wbase sp d W := by
  unfold wbase; rw [sp_sub16_add]

theorem wbase_add' {sp : Addr} {b d W : Nat} (h : b ≤ d) :
    wbase (sp + BitVec.ofNat 64 b) (d - b) W = wbase sp d W := by
  unfold wbase; rw [sp_add_sub h]

theorem lose_agree {m₁ m₂ : Mem} {a x : Addr} {n : Nat} {u : Nat → BitVec 64} (h : m₁ x = m₂ x) :
    lose m₁ a n u x = lose m₂ a n u x := by
  simp only [lose]; split <;> [split <;> [exact h; rfl]; exact h]

end RTaintG
end VG.AArch64

namespace VG.AArch64.RTaintG
open VG.AArch64 VG.AArch64.Residue VG.AArch64.RTaintF

theorem wbase_push {sp : Addr} {d W : Nat} (hd : d + 16 ≤ W) (hW : W < 2 ^ 64) :
    sp - 16 = wbase sp d W + BitVec.ofNat 64 (W - d - 16) := by
  unfold wbase
  rw [show (16 : Addr) = BitVec.ofNat 64 16 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := sp.isLt
  rw [Nat.mod_eq_of_lt (show W < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show d < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show W - d - 16 < 2 ^ 64 by omega)]
  omega

/-- Every bit of `a` is set in `b`. -/
def bsub (a b : Nat) : Bool := a &&& b == a

theorem bsub_bit {a b k : Nat} (h : bsub a b = true) (hk : a.testBit k = true) : b.testBit k = true := by
  have e : (a &&& b) = a := by simpa [bsub] using h
  rw [← e, Nat.testBit_and, Bool.and_eq_true] at hk
  exact hk.2

end RTaintG

namespace RTaintG

open VG.AArch64 VG.AArch64.Residue VG.AArch64.RTaintF VG.AArch64.Scrub VG.Impl.Scrub.AArch64

/-! ## Clearing only the granules that may differ -/

/-- Every 16-byte granule of the `W` bytes but those of `ks` is in `P`. -/
def granOk (W P : Nat) (ks : List Nat) : Bool :=
  (List.range (W / 16)).all fun k => ks.contains k || Nat.beq (Nat.land (Nat.shiftRight P (16 * k)) 65535) 65535

theorem wbase0 (sp : Addr) (W : Nat) : wbase sp 0 W = sp - BitVec.ofNat 64 W := by
  simp [wbase]

theorem off_self (b : Addr) {o : Nat} (ho : o < 2 ^ 64) : (b + BitVec.ofNat 64 o - b).toNat = o := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho]

theorem gran_bit {W P : Nat} {ks : List Nat} {b : Addr} (hW : W < 2 ^ 64) (hW16 : W % 16 = 0)
    (h : granOk W P ks = true) {o : Nat} (ho : o < W) (hn : inG b ks (b + BitVec.ofNat 64 o) = false) :
    P.testBit o = true := by
  simp only [inG, off_self b (show o < 2 ^ 64 by omega), List.any_eq_false, decide_eq_true_eq] at hn
  simp only [granOk, List.all_eq_true, List.mem_range, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h (o / 16) (by omega) with hk | hk
  · exact absurd ⟨by omega, by omega⟩ (hn _ hk)
  · have hk : (P >>> (16 * (o / 16))) &&& ones 16 = ones 16 := Nat.eq_of_beq_eq_true hk
    have := congrArg (fun x => x.testBit (o % 16)) hk
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, testBit_ones,
      show o % 16 < 16 by omega, decide_true, Bool.and_true, show 16 * (o / 16) + o % 16 = o by omega] at this
    exact this

theorem zeroG_out {W : Nat} {ks : List Nat} (hks : ∀ k ∈ ks, 16 * k + 16 ≤ W) {b x : Addr} (m : Mem)
    (h : ¬ (x - b).toNat < W) : zeroG b ks m x = m x := by
  simp only [zeroG]
  split
  · next hin =>
    simp only [inG, List.any_eq_true, decide_eq_true_eq] at hin
    obtain ⟨k, hk, -, h₂⟩ := hin
    have := hks k hk
    omega
  · rfl

/-- The zeroing of the granules `ks` keeps code verified (`RTaintF.ScrubOk`). -/
theorem Verified.scrubSel {c : Prog isa} {k : Contract isa} {W : Nat} {ks : List Nat}
    (h : Verified target c k) (hW : 0 < W ∧ W < 4096 ∧ W % 16 = 0)
    (hks : ks.all (fun k => decide (16 * k + 16 ≤ W)) = true) (hk : ScrubOk k W) :
    Verified target (scrubSel W ks c) k := by
  have hks' : ∀ k ∈ ks, 16 * k + 16 ≤ W := by simpa using hks
  cases ks with
  | nil => exact h
  | cons k₀ ks =>
  obtain ⟨hcor, hct, hsat⟩ := h
  have hrun : ∀ s, k.pre s → ∃ t s₃ u,
      Exec isa c s t s₃ ∧ abiPreserved s s₃ ∧ k.post s s₃ ∧
      Exec isa (scrubTailG W (k₀ :: ks)) s₃ (tailTraceG s₃.sp W (k₀ :: ks)) u ∧
        TailRunG W (k₀ :: ks) s₃ u := by
    intro s hs
    obtain ⟨t, s₃, he, ha, hq⟩ := hcor s hs
    obtain ⟨u, ex, tr⟩ := tailG_run hW hks' s₃ (by rw [ha.2.1]; exact hk.sp s hs)
    exact ⟨t, s₃, u, he, ha, hq, ex, tr⟩
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · obtain ⟨t, s₃, u, he, ha, hq, ex, tr⟩ := hrun s hs
    refine ⟨_, u, Exec.seq he ex, ⟨fun q hq' => ?_, by rw [tr.sp]; exact ha.2.1, fun w hw => ?_⟩, ?_⟩
    · have h9 : q ≠ .x9 := by rintro rfl; simp [preserved] at hq'
      rw [tr.gpr]; simp only [h9, ↓reduceIte]; exact ha.1 q hq'
    · have h31 : w ≠ .v31 := by rintro rfl; simp [preservedV] at hw
      rw [tr.v]; simp only [h31, ↓reduceIte]; exact ha.2.2 w hw
    · refine hk.post s s₃ u hs hq (fun a ha' => ?_) (by rw [tr.gpr]; simp)
      rw [tr.mem, ha.2.1, lose_out ha', zeroG_out hks' _ ha']
  · change Exec isa (.seq c (scrubTailG W (k₀ :: ks))) _ _ _ at e₁ e₂
    cases e₁ with
    | seq a₁ b₁ =>
    cases e₂ with
    | seq a₂ b₂ =>
    obtain ⟨_, _, _, f₁, p₁, -, x₁, -⟩ := hrun s₁ h₁
    obtain ⟨_, _, _, f₂, p₂, -, x₂, -⟩ := hrun s₂ h₂
    obtain ⟨rfl, rfl⟩ := Exec.det a₁ f₁
    obtain ⟨rfl, rfl⟩ := Exec.det a₂ f₂
    rw [(Exec.det b₁ x₁).1, (Exec.det b₂ x₂).1, p₁.2.1, p₂.2.1,
      hct _ _ _ _ _ _ h₁ h₂ hp a₁ a₂, hk.pub s₁ s₂ hp]

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {wa : Bool} {stack : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

/-- A contract whose arguments are all in registers has room for `W ≤ stack` bytes. -/
theorem sp_of_pre (hk : (sig.words abi.ptrBits).length ≤ 8) {W : Nat} (hW : 0 < W) (hWs : W ≤ stack) :
    ∀ s, (sig.contract abi pre post wa stack leak).pre s → W ≤ s.sp.toNat := fun s hs => by
  rw [pre_regs hk] at hs
  have := hW
  rcases hs.1 with h0 | h0 <;> omega

end

end VG.AArch64.RTaintG
