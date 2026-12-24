module
public import Rind.Aarch64.GhashPmullLayout
public import Rind.Aarch64.GhashPmullSteps
public import Rind.Aarch64.GhashNeon
public import Rind.Aarch64.Taint
public import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

open VG VG.AArch64 rind.aarch64.asm rind.vale rind.simd rind.s2n
open Rind.AArch64.GhashPmull hiding swap
open rind.aarch64.ghashNeon (readBE Input)
open rind.aarch64.gcm8x192 hiding swap_zero

/-!
# rind's PMULL GHASH

`gcm_init_pmull` writes s2n-bignum's `htable8` of the twisted key, the table
its AES-GCM kernels' theorems take, and `gcm_ghash_pmull` computes SP
800-38D's GHASH over whole blocks with it. Their traces depend only on their
pointers and the block count.
-/

namespace rind.aarch64.ghashPmull

/-! ## Constant time -/

theorem init_constant_time :
    ConstantTime Rind.AArch64.isa (fun _ => True) (rind.aarch64.taint.Agree [] ⟨3, false⟩) init := by
  apply rind.aarch64.taint.constantTime_of_check (a' := ⟨0x203, false⟩)
  decide +kernel

/-- The pointers and the block count (x0 to x3) and the stack pointer are
public. All memory contents and vector registers may differ. -/
theorem constant_time :
    ConstantTime Rind.AArch64.isa (fun _ => True) (rind.aarch64.taint.Agree [] ⟨0xf, false⟩) prog := by
  apply rind.aarch64.taint.constantTime_of_check (a' := ⟨0x23f, false⟩)
  decide +kernel

/-! ## The powers -/

/-- H^(i+1) times H^(j+1). -/
theorem hPower_mul (H : BitVec 128) (i j : Nat) :
    mulModel (hPower (ghashTwist H) i) (hPower (ghashTwist H) j) = hPower (ghashTwist H) (i + j + 1) := by
  apply toPoly_inj
  have small := small_gPower (toPoly H) (small_toPoly H)
  rw [mul_shiftKey1 _ _ (small _) (small _) _ _ (toPoly_hPower H i) (toPoly_hPower H j), toPoly_hPower,
    gPower_add _ _ (by omega) _ (by omega)]
  congr 2; omega

/-- Registers and the values they hold. -/
def Holds (s : S) (l : List (VReg × BitVec 128)) : Prop := ∀ p ∈ l, s.vg.v p.1 = p.2

theorem Holds.step {s u : S} {l : List (VReg × BitVec 128)} {r : VReg} {x : BitVec 128} {vs gs}
    (h : Holds s l) (k : Keeps s u vs gs) (v : u.vg.v r = x) (d : ∀ p ∈ l, p.1 ∉ vs) :
    Holds u ((r, x) :: l) := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact v
  · rw [k.frame.v _ (d p hp), h p hp]

theorem Holds.get {s : S} {l : List (VReg × BitVec 128)} (h : Holds s l) (r : VReg) (x : BitVec 128)
    (m : (r, x) ∈ l) : s.vg.v r = x := h _ m

/-- Every register `powers` writes. -/
def powerRegs : List VReg :=
  [.v0, .v1, .v2, .v3, .v5, .v6, .v7, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v24, .v25, .v26, .v27, .v28]

theorem powers_ok (s : S) (H : BitVec 128) (p : s.vg.v .v31 = poly)
    (h : s.vg.v .v16 = hPower (ghashTwist H) 0) :
    ∃ u, Runs powers s u ∧ Keeps s u powerRegs [] ∧
      Holds u ([(.v0, 0), (.v1, 1), (.v2, 2), (.v3, 3), (.v24, 4), (.v25, 5), (.v26, 6), (.v27, 7)].map
        fun q => (q.1, rind.vale.swap (hPower (ghashTwist H) q.2) ^^^ hPower (ghashTwist H) q.2)) ∧
      Holds u ([(.v16, 0), (.v17, 1), (.v18, 2), (.v19, 3), (.v20, 4), (.v21, 5), (.v22, 6), (.v23, 7)].map
        fun q => (q.1, hPower (ghashTwist H) q.2)) := by
  generalize hP : hPower (ghashTwist H) = P at *
  have pm (i j) : mulModel (P i) (P j) = P (i + j + 1) := by rw [← hP]; exact hPower_mul H i j
  have h0 : Holds s [(.v31, poly), (.v16, P 0)] := by
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> assumption
  -- One product or middle term joins the registers known.
  have mid {s : S} {l} (h : Holds s l) (m x : VReg) (i : Nat) (e : (x, P i) ∈ l) (ne : x ≠ m)
      (d : ∀ p ∈ l, p.1 ∉ [m]) (sub : m ∈ powerRegs) :
      ∃ u, Runs (middle m x) s u ∧ Holds u ((m, rind.vale.swap (P i) ^^^ P i) :: l) ∧ Keeps s u powerRegs [] := by
    obtain ⟨u, r, v, k⟩ := middle_ok s m x ne
    exact ⟨u, r, h.step k (by rw [v, h.get x _ e]) d, k.mono (by simpa using sub) (by simp)⟩
  have scr {out : VReg} (sub : out ∈ powerRegs) : ∀ r ∈ out :: scratch, r ∈ powerRegs := by
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact sub
    · exact (by decide : ∀ r ∈ scratch, r ∈ powerRegs) r hr
  have sq {s : S} {l} (h : Holds s l) (out a : VReg) (i : Nat) (hp : (.v31, poly) ∈ l) (e : (a, P i) ∈ l)
      (ne : a ≠ .v5) (d : ∀ p ∈ l, p.1 ∉ out :: scratch) (sub : out ∈ powerRegs) :
      ∃ u, Runs (square out a) s u ∧ Holds u ((out, P (i + i + 1)) :: l) ∧ Keeps s u powerRegs [] := by
    obtain ⟨u, r, v, k⟩ := square_ok s (out := out) (h.get _ _ hp) ne
    exact ⟨u, r, h.step k (by rw [v, h.get a _ e, pm]) d, k.mono (scr sub) (by simp)⟩
  have mu {s : S} {l} (h : Holds s l) (out a am b bm : VReg) (i j : Nat) (hp : (.v31, poly) ∈ l)
      (ea : (a, P i) ∈ l) (eam : (am, rind.vale.swap (P i) ^^^ P i) ∈ l) (eb : (b, P j) ∈ l)
      (ebm : (bm, rind.vale.swap (P j) ^^^ P j) ∈ l) (d : ∀ p ∈ l, p.1 ∉ out :: scratch)
      (sub : out ∈ powerRegs) :
      ∃ u, Runs (multiply out a am b bm .v5 .v7) s u ∧ Holds u ((out, P (i + j + 1)) :: l) ∧
        Keeps s u powerRegs [] := by
    have ne {r x} (e : (r, x) ∈ l) : r ≠ .v5 ∧ r ≠ .v6 ∧ r ≠ .v7 := by
      have := d _ e
      simp only [scratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at this
      tauto
    obtain ⟨u, r, v, k⟩ := multiply_ok s false (out := out) (x := P i) (y := P j) (h.get _ _ hp) (ne ea) (ne eb)
      ⟨(ne eam).1, (ne eam).2.2⟩ ⟨(ne ebm).1, (ne ebm).2.2⟩ (h.get _ _ ea) (h.get _ _ eb)
      (by rw [h.get _ _ eam, lo_sum]) (by rw [h.get _ _ ebm, lo_sum])
    exact ⟨u, r, h.step k (by rw [v, pm]) d, k.mono (scr sub) (by simp)⟩
  obtain ⟨u₁, r₁, h₁, k₁⟩ := mid h0 .v0 .v16 0 (by simp) (by decide) (by simp) (by decide)
  obtain ⟨u₂, r₂, h₂, k₂⟩ := sq h₁ .v17 .v16 0 (by simp) (by simp) (by decide) (by simp [scratch]) (by decide)
  obtain ⟨u₃, r₃, h₃, k₃⟩ := mid h₂ .v1 .v17 1 (by simp) (by decide) (by simp) (by decide)
  obtain ⟨u₄, r₄, h₄, k₄⟩ := sq h₃ .v19 .v17 1 (by simp) (by simp) (by decide) (by simp [scratch]) (by decide)
  obtain ⟨u₅, r₅, h₅, k₅⟩ := mid h₄ .v3 .v19 3 (by simp) (by decide) (by simp) (by decide)
  obtain ⟨u₆, r₆, h₆, k₆⟩ := mu h₅ .v18 .v17 .v1 .v16 .v0 1 0 (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp [scratch]) (by decide)
  obtain ⟨u₇, r₇, h₇, k₇⟩ := mid h₆ .v2 .v18 2 (by simp) (by decide) (by simp) (by decide)
  obtain ⟨u₈, r₈, h₈, k₈⟩ := mu h₇ .v20 .v19 .v3 .v16 .v0 3 0 (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp [scratch]) (by decide)
  obtain ⟨u₉, r₉, h₉, k₉⟩ := mid h₈ .v24 .v20 4 (by simp) (by decide) (by simp) (by decide)
  obtain ⟨u₁₀, r₁₀, h₁₀, k₁₀⟩ := mu h₉ .v21 .v19 .v3 .v17 .v1 3 1 (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp [scratch]) (by decide)
  obtain ⟨u₁₁, r₁₁, h₁₁, k₁₁⟩ := mid h₁₀ .v25 .v21 5 (by simp) (by decide) (by simp) (by decide)
  obtain ⟨u₁₂, r₁₂, h₁₂, k₁₂⟩ := mu h₁₁ .v22 .v19 .v3 .v18 .v2 3 2 (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp [scratch]) (by decide)
  obtain ⟨u₁₃, r₁₃, h₁₃, k₁₃⟩ := mid h₁₂ .v26 .v22 6 (by simp) (by decide) (by simp) (by decide)
  obtain ⟨u₁₄, r₁₄, h₁₄, k₁₄⟩ := sq h₁₃ .v23 .v19 3 (by simp) (by simp) (by decide) (by simp [scratch]) (by decide)
  obtain ⟨u₁₅, r₁₅, h₁₅, k₁₅⟩ := mid h₁₄ .v27 .v23 7 (by simp) (by decide) (by simp) (by decide)
  refine ⟨u₁₅, ?_, k₁.trans <| k₂.trans <| k₃.trans <| k₄.trans <| k₅.trans <| k₆.trans <| k₇.trans <|
    k₈.trans <| k₉.trans <| k₁₀.trans <| k₁₁.trans <| k₁₂.trans <| k₁₃.trans <| k₁₄.trans k₁₅, ?_, ?_⟩
  · exact ((((((((((((((r₁.append r₂).append r₃).append r₄).append r₅).append r₆).append r₇).append r₈).append
      r₉).append r₁₀).append r₁₁).append r₁₂).append r₁₃).append r₁₄).append r₁₅)
  · intro q hq; apply h₁₅; simp at hq ⊢; tauto
  · intro q hq; apply h₁₅; simp at hq ⊢; tauto

/-! ## Storing the table -/

/-- The blocks `l` stored one after another from `a`. -/
def stores (m : Mem) (a : Addr) : List (BitVec 128) → Mem
  | [] => m
  | x :: xs => stores (m.write a 16 x) (a + 16) xs

theorem stores_other (l : List (BitVec 128)) (m : Mem) (a x : Addr) (h : 16 * l.length ≤ (x - a).toNat) :
    stores m a l x = m x := by
  induction l generalizing m a with
  | nil => rfl
  | cons y l ih =>
    rw [List.length_cons] at h
    rw [stores, ih _ _ (by bv_omega), write_other _ _ _ _ _ (by omega)]

theorem stores_read (l : List (BitVec 128)) (m : Mem) (a : Addr) (hl : 16 * l.length ≤ 2 ^ 64) (i : Nat)
    (hi : i < l.length) : (stores m a l).read (a + BitVec.ofNat 64 (16 * i)) 16 = l[i] := by
  induction l generalizing m a i with
  | nil => simp at hi
  | cons y l ih =>
    rw [List.length_cons] at hl hi
    cases i with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero, stores]
      rw [Mem.read_congr (m' := m.write a 16 y) (fun j hj => stores_other _ _ _ _ (by bv_omega))]
      exact Mem.readW_writeW_self m a 16 y (by decide)
    | succ i =>
      rw [stores, List.getElem_cons_succ, ← ih (m.write a 16 y) (a + 16) (by omega) i (by omega)]
      congr 1
      rw [show (16 : Addr) = BitVec.ofNat 64 16 from rfl, add_ofNat]; congr 2; omega

/-! ## `gcm_init_pmull` -/

/-- Doubling with the reduction POLYVAL's key takes, on both 64-bit lanes at
once: each lane's top bit moves to the other, and the high one's also adds
0xc2 to the top byte. -/
private theorem twist_eq (x : BitVec 128) :
    (VArr.d2.map2 (fun _ _ b => b <<< 1) x x ^^^
        (VArr.d2.map2 (fun _ _ b => b.sshiftRight 63) x x &&& 0xc2000000000000000000000000000000#128)) ^^^
      swap (VArr.d2.map2 (fun _ _ b => b >>> 63) x x) = ghashTwist x := by
  rw [ghashTwist_eq]
  simp only [VArr.map2, ofVDwords, vdword, skBV, swap, lo, hi]
  by_cases hb : x.getLsbD 127 <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_append, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_extractLsb', BitVec.msb_eq_getLsbD_last] <;>
    interval_cases i <;> simp (config := { decide := true }) [hb, -BitVec.getLsbD_eq_getElem]

theorem twist_ok (s : S) (h : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x1) 16) :
    ∃ u, Runs (polynomial ++ twist) s u ∧ u.vg.v .v31 = poly ∧
      u.vg.v .v16 = ghashTwist (readBE s.vg.mem (s.vg.gpr .x1)) ∧
      Keeps s u [.v0, .v1, .v2, .v3, .v16, .v31] [.x9] := by
  apply runOf
  · rw [execBlock_acc]
    a64_run [polynomial, twist, Rind.AArch64.GhashPmull.swap, eor, vop, VG.AArch64.addr, BitVec.add_zero,
      VArr.esize, VShiftOp.ok, VShiftOp.eval, Nat.reduceLeDiff, Bool.and_self, decide_true,
      eq_self_iff_true, ite_true]
    rfl
  · unfold Keeps
    a64_out
    rw [← twist_eq, readBE]
    simp only [ext_swap, rev64b_eq, swap_swap]
    rfl

/-- The table's store order, once every power and middle term is ready. -/
theorem storeTable_ok (s : S) (P : Nat → BitVec 128) (h : InRegions s.vg.wr (s.vg.gpr .x0) 192)
    (mid : Holds s ([(.v0, 0), (.v1, 1), (.v2, 2), (.v3, 3), (.v24, 4), (.v25, 5), (.v26, 6), (.v27, 7)].map
        fun q => (q.1, swap (P q.2) ^^^ P q.2)))
    (pow : Holds s ([(.v16, 0), (.v17, 1), (.v18, 2), (.v19, 3), (.v20, 4), (.v21, 5), (.v22, 6), (.v23, 7)].map
        fun q => (q.1, P q.2))) :
    ∃ u, Runs storeTable s u ∧
      u.vg.mem = stores s.vg.mem (s.vg.gpr .x0)
        [swap (P 0), karatsubaMid (P 1) ++ karatsubaMid (P 0), swap (P 1),
         swap (P 2), karatsubaMid (P 3) ++ karatsubaMid (P 2), swap (P 3),
         swap (P 4), karatsubaMid (P 5) ++ karatsubaMid (P 4), swap (P 5),
         swap (P 6), karatsubaMid (P 7) ++ karatsubaMid (P 6), swap (P 7)] ∧
      Frame s u [.v0, .v2, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v24, .v26] [] := by
  simp only [Holds, List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true] at mid pow
  have w0 := InRegions.sub h 0 16 (by omega)
  simp only [BitVec.add_zero] at w0
  have w (i : Nat) (hi : i < 12) := InRegions.sub h (16 * i) 16 (by omega)
  have w1 : InRegions s.vg.wr (s.vg.gpr .x0 + 16#64) 16 := w 1 (by omega)
  have w2 : InRegions s.vg.wr (s.vg.gpr .x0 + 32#64) 16 := w 2 (by omega)
  have w3 : InRegions s.vg.wr (s.vg.gpr .x0 + 48#64) 16 := w 3 (by omega)
  have w4 : InRegions s.vg.wr (s.vg.gpr .x0 + 64#64) 16 := w 4 (by omega)
  have w5 : InRegions s.vg.wr (s.vg.gpr .x0 + 80#64) 16 := w 5 (by omega)
  have w6 : InRegions s.vg.wr (s.vg.gpr .x0 + 96#64) 16 := w 6 (by omega)
  have w7 : InRegions s.vg.wr (s.vg.gpr .x0 + 112#64) 16 := w 7 (by omega)
  have w8 : InRegions s.vg.wr (s.vg.gpr .x0 + 128#64) 16 := w 8 (by omega)
  have w9 : InRegions s.vg.wr (s.vg.gpr .x0 + 144#64) 16 := w 9 (by omega)
  have w10 : InRegions s.vg.wr (s.vg.gpr .x0 + 160#64) 16 := w 10 (by omega)
  have w11 : InRegions s.vg.wr (s.vg.gpr .x0 + 176#64) 16 := w 11 (by omega)
  apply runOf
  · rw [execBlock_acc]
    a64_run [storeTable, Rind.AArch64.GhashPmull.swap, vop, Rind.AArch64.stQ, zip1_eq, mid, pow,
      show (0 : Fin 64).val = 0 from rfl, show (2 : Fin 64).val = 2 from rfl, show (4 : Fin 64).val = 4 from rfl,
      show (6 : Fin 64).val = 6 from rfl, show (8 : Fin 64).val = 8 from rfl,
      show (10 : Fin 64).val = 10 from rfl, BitVec.add_zero, BitVec.ofNat_eq_ofNat, BitVec.add_assoc,
      BitVec.reduceAdd]
    rfl
  · refine ⟨?_, ?_⟩
    · simp only [stores, mem_setMem, ext_swap, lo_sum, karatsubaMid_eq, BitVec.add_assoc, BitVec.reduceAdd]
      rfl
    · a64_out

/-- Vector registers either routine writes: none that AAPCS64 preserves. -/
def vectors : List VReg :=
  [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v24, .v25,
   .v26, .v27, .v28, .v29, .v30, .v31]

/-- Memory changes only by the twelve entries of s2n-bignum's `htable8`. -/
def InitPost (s s' : S) : Prop :=
  s'.vg.mem = stores s.vg.mem (s.vg.gpr .x0) (htable8 (ghashTwist (readBE s.vg.mem (s.vg.gpr .x1)))) ∧
  Frame s s' vectors [.x9]

/-- The wrapper can supply the required regions for any key. -/
theorem init_pre_witness (m : Mem) : ∃ s, InitPre s ∧ s.vg.mem = m := by
  let g : VG.AArch64.State := {
    gpr := fun r => if r = .x1 then 192 else 0
    sp := 4096
    mem := m
    rd := [⟨192, 16⟩]
    wr := [⟨0, 192⟩] }
  refine ⟨⟨g, 0⟩, ?_, rfl⟩
  change InRegions [⟨192, 16⟩, ⟨0, 192⟩] 192 16 ∧ InRegions [⟨0, 192⟩] 0 192
  decide

theorem init_correct (s : S) (h : InitPre s) : ∃ t s', Exec I init s t s' ∧ InitPost s s' := by
  obtain ⟨u₁, r₁, p₁, k₁, f₁⟩ := twist_ok s h.1
  obtain ⟨u₂, r₂, f₂, mid, pow⟩ := powers_ok u₁ (readBE s.vg.mem (s.vg.gpr .x1)) p₁ (by rw [k₁]; rfl)
  have f := (f₁.mono (vs' := vectors) (gs' := [.x9]) (by decide) (by decide)).trans
    (f₂.mono (by decide) (by simp))
  obtain ⟨u₃, r₃, m₃, f₃⟩ := storeTable_ok u₂ _
    (by rw [f.frame.wr, f.frame.gpr _ (by decide)]; exact h.2) mid pow
  obtain ⟨_, e⟩ := (r₁.append r₂).append r₃
  exact ⟨_, u₃, .block (by simpa only [List.append_assoc] using e),
    by rw [m₃, f.2, f.frame.gpr _ (by decide)]; rfl, f.frame.trans (f₃.mono (by decide) (by simp))⟩

/-! ## `gcm_ghash_pmull` -/

theorem nistGhash_append (H acc : BitVec 128) (xs ys : List (BitVec 128)) :
    nistGhash H acc (xs ++ ys) = nistGhash H (nistGhash H acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append, nistGhash, ih, nistGhash]

theorem Input.get {rs : List Region} {m : Mem} {a : Addr} {xs : List (BitVec 128)} (h : Input rs m a xs)
    (i : Nat) (hi : i < xs.length) :
    InRegions rs (a + BitVec.ofNat 64 (16 * i)) 16 ∧ readBE m (a + BitVec.ofNat 64 (16 * i)) = xs[i] := by
  induction xs generalizing a i with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨r, e, t⟩ := h
    cases i with
    | zero => simpa using ⟨r, e⟩
    | succ i =>
      have := ih t i (by simpa using hi)
      rw [show (16 : Addr) = BitVec.ofNat 64 16 from rfl, add_ofNat, show 16 + 16 * i = 16 * (i + 1) by omega]
        at this
      simpa using this

/-- Block `i` of the input at x2. -/
def Block (s : S) (i : Nat) (x : BitVec 128) : Prop :=
  InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x2 + BitVec.ofNat 64 (16 * i)) 16 ∧
    readBE s.vg.mem (s.vg.gpr .x2 + BitVec.ofNat 64 (16 * i)) = x

theorem Block.keep {s u : S} {i x vs gs} (h : Block s i x) (k : Keeps s u vs gs) (g : .x2 ∉ gs) : Block u i x := by
  unfold Block
  rwa [k.frame.rd, k.frame.wr, k.frame.gpr _ g, k.2]

/-- The registers one iteration of either loop writes besides the hash in v4. -/
def workRegs : List VReg := [.v0, .v1, .v2, .v3, .v5, .v6, .v7, .v28, .v29, .v30]

theorem Holds.keep {s u : S} {l vs gs} (h : Holds s l) (k : Keeps s u vs gs) (d : ∀ p ∈ l, p.1 ∉ vs) :
    Holds u l := fun p hp => by rw [k.frame.v _ (d p hp), h p hp]

/-- The table in registers, and the reduction constant. -/
def tableRegs (H : BitVec 128) : List (VReg × BitVec 128) :=
  let P := hPower (ghashTwist H)
  [(.v31, poly), (.v16, swap (P 0)), (.v17, karatsubaMid (P 1) ++ karatsubaMid (P 0)), (.v18, swap (P 1)),
   (.v19, swap (P 2)), (.v20, karatsubaMid (P 3) ++ karatsubaMid (P 2)), (.v21, swap (P 3)),
   (.v22, swap (P 4)), (.v23, karatsubaMid (P 5) ++ karatsubaMid (P 4)), (.v24, swap (P 5)),
   (.v25, swap (P 6)), (.v26, karatsubaMid (P 7) ++ karatsubaMid (P 6)), (.v27, swap (P 7))]

/-- What the loop of single blocks needs of it. -/
def oneRegs (H : BitVec 128) : List (VReg × BitVec 128) :=
  let P := hPower (ghashTwist H)
  [(.v31, poly), (.v16, swap (P 0)), (.v17, karatsubaMid (P 1) ++ karatsubaMid (P 0))]

def sums (s : S) := (s.vg.v .v5, s.vg.v .v6, s.vg.v .v7)

theorem eight_ok (s : S) (H acc : BitVec 128) (x : Nat → BitVec 128) (t : Holds s (tableRegs H))
    (va : s.vg.v .v4 = swap acc) (b : ∀ i < 8, Block s i (x i)) :
    ∃ u, Runs eight s u ∧ u.vg.v .v4 = swap (nistGhash H acc ((List.range 8).map x)) ∧
      u.vg.gpr .x2 = s.vg.gpr .x2 + 128 ∧ u.vg.gpr .x4 = s.vg.gpr .x4 - 1 ∧
      I.eval (.flags .ne) u = some (!decide (u.vg.gpr .x4 = 0)) ∧ Keeps s u (.v4 :: workRegs) [.x2, .x4] := by
  have d : ∀ p ∈ tableRegs H, p.1 ∉ workRegs := by simp [tableRegs, workRegs]
  -- Two loaded blocks and their powers join the sums.
  have add {v : S} {A} {y z : BitVec 128} (k : Keeps s v workRegs []) (e : sums v = A)
      (v0 : v.vg.v .v0 = swap y) (v1 : v.vg.v .v1 = swap z) (a m c : VReg) (p q : BitVec 128)
      (ea : (a, swap p) ∈ tableRegs H) (em : (m, karatsubaMid p ++ karatsubaMid q) ∈ tableRegs H)
      (ec : (c, swap q) ∈ tableRegs H) :
      ∃ w, Runs (accumulatePair a m c) v w ∧ Keeps s w workRegs [] ∧ sums w = accum A [(y, p), (z, q)] := by
    have t' := t.keep k d
    have out {r y} (h : (r, y) ∈ tableRegs H) : r ∉ VReg.v2 :: .v3 :: .v29 :: .v30 :: scratch := fun h' =>
      d _ h ((by decide : ∀ r ∈ VReg.v2 :: .v3 :: .v29 :: .v30 :: scratch, r ∈ workRegs) r h')
    obtain ⟨w, r, e', k'⟩ := accumulatePair_ok v (out ea) (out em) (out ec) v0 v1
      (t'.get _ _ ea) (t'.get _ _ ec) (t'.get _ _ em)
    exact ⟨w, r, k.trans (k'.mono (by decide) (by simp)), by rw [← e]; exact e'⟩
  have load {u : S} {A} (k : Keeps s u workRegs []) (e : sums u = A) (i : Nat) (hi : i + 1 < 8) :
      ∃ v, Runs (loadPair (16 * i : Nat)) u v ∧ Keeps s v workRegs [] ∧ sums v = A ∧
        v.vg.v .v0 = swap (x i) ∧ v.vg.v .v1 = swap (x (i+1)) := by
    have b₀ := (b i (by omega)).keep k (by simp)
    have b₁ := (b (i+1) (by omega)).keep k (by simp)
    obtain ⟨v, r, v0, v1, k'⟩ := loadPair_ok u (16 * i) (by omega) b₀.1 b₁.1
    refine ⟨v, r, k.trans (k'.mono (by decide) (by simp)), ?_, v0.trans (congrArg swap b₀.2),
      v1.trans (congrArg swap b₁.2)⟩
    rw [← e]; unfold sums
    rw [k'.frame.v .v5 (by decide), k'.frame.v .v6 (by decide), k'.frame.v .v7 (by decide)]
  obtain ⟨u₀, r₀, z₀, k₀⟩ : ∃ u, Runs [vop (.movi0 .v5), vop (.movi0 .v6), vop (.movi0 .v7)] s u ∧
      sums u = (0, 0, 0) ∧ Keeps s u workRegs [] := by
    apply runOf
    · rw [execBlock_acc]; a64_run [vop]; rfl
    · unfold Keeps sums workRegs; a64_out
  obtain ⟨u₁, r₁, k₁, z₁, a₁, b₁⟩ := load k₀ z₀ 0 (by omega)
  obtain ⟨u₂, r₂, a₂, b₂, z₂, k₂⟩ : ∃ u, Runs [eor .v0 .v0 .v4] u₁ u ∧ u.vg.v .v0 = swap (x 0 ^^^ acc) ∧
      u.vg.v .v1 = swap (x 1) ∧ sums u = (0, 0, 0) ∧ Keeps u₁ u workRegs [] := by
    have v4 : u₁.vg.v .v4 = swap acc := by rw [k₁.frame.v _ (by decide), va]
    rw [← z₁, ← b₁, swap_xor, ← a₁, ← v4]
    apply runOf
    · rw [execBlock_acc]; a64_run [eor, vop]; rfl
    · unfold Keeps sums workRegs; a64_out
  let P := hPower (ghashTwist H)
  obtain ⟨u₃, r₃, k₃, z₃⟩ := add (k₁.trans k₂) z₂ a₂ b₂ .v27 .v26 .v25 (P 7) (P 6) (by simp [tableRegs, P])
    (by simp [tableRegs, P]) (by simp [tableRegs, P])
  obtain ⟨u₄, r₄, k₄, z₄, a₄, b₄⟩ := load k₃ z₃ 2 (by omega)
  obtain ⟨u₅, r₅, k₅, z₅⟩ := add k₄ z₄ a₄ b₄ .v24 .v23 .v22 (P 5) (P 4) (by simp [tableRegs, P])
    (by simp [tableRegs, P]) (by simp [tableRegs, P])
  obtain ⟨u₆, r₆, k₆, z₆, a₆, b₆⟩ := load k₅ z₅ 4 (by omega)
  obtain ⟨u₇, r₇, k₇, z₇⟩ := add k₆ z₆ a₆ b₆ .v21 .v20 .v19 (P 3) (P 2) (by simp [tableRegs, P])
    (by simp [tableRegs, P]) (by simp [tableRegs, P])
  obtain ⟨u₈, r₈, k₈, z₈, a₈, b₈⟩ := load k₇ z₇ 6 (by omega)
  obtain ⟨u₉, r₉, k₉, z₉⟩ := add k₈ z₈ a₈ b₈ .v18 .v17 .v16 (P 1) (P 0) (by simp [tableRegs, P])
    (by simp [tableRegs, P]) (by simp [tableRegs, P])
  obtain ⟨u₁₀, r₁₀, v₁₀, k₁₀⟩ := reduce_ok u₉ .v4 (by rw [k₉.frame.v _ (by decide)]; exact t.get .v31 poly (by simp [tableRegs]))
  obtain ⟨u₁₁, r₁₁, v₁₁, k₁₁⟩ : ∃ u, Runs [Rind.AArch64.GhashPmull.swap .v4 .v4] u₁₀ u ∧
      u.vg.v .v4 = swap (u₁₀.vg.v .v4) ∧ Keeps u₁₀ u [.v4] [] := by
    apply runOf
    · rw [execBlock_acc]; a64_run [Rind.AArch64.GhashPmull.swap, vop]; rfl
    · unfold Keeps; a64_out; rw [ext_swap]
  have k : Keeps s u₁₁ (.v4 :: workRegs) [] := (k₉.mono (by decide) (by simp)).trans
    ((k₁₀.mono (by decide) (by simp)).trans (k₁₁.mono (by decide) (by simp)))
  obtain ⟨u, r, ptr, cnt, flag, k'⟩ := advance u₁₁ .x4 (by decide) 128 (by decide)
  refine ⟨u, ?_, ?_, ?_, ?_, flag, (k.mono (by decide) (by simp)).trans (k'.mono (by simp) (by simp))⟩
  · exact ((((((((((((r₀.append r₁).append r₂).append r₃).append r₄).append r₅).append r₆).append r₇).append
      r₈).append r₉).append r₁₀).append r₁₁).append r)
  · rw [k'.frame.v _ (by simp), v₁₁, v₁₀]
    congr 1
    rw [show (List.range 8).map x = x 0 :: [x 1, x 2, x 3, x 4, x 5, x 6, x 7] from rfl, nistGhash_reduceAll]
    simp only [← accum_append, List.cons_append, List.nil_append] at z₉
    exact congrArg (fun a => reduceModel a.1 a.2.1 a.2.2) z₉
  · rw [ptr, k.frame.gpr _ (by simp)]; rfl
  · rw [cnt, k.frame.gpr _ (by simp)]

theorem one_ok (s : S) (H acc x : BitVec 128) (t : Holds s (oneRegs H)) (va : s.vg.v .v4 = swap acc)
    (b : Block s 0 x) :
    ∃ u, Runs one s u ∧ u.vg.v .v4 = swap (nistGhash H acc [x]) ∧
      u.vg.gpr .x2 = s.vg.gpr .x2 + 16 ∧ u.vg.gpr .x5 = s.vg.gpr .x5 - 1 ∧
      I.eval (.flags .ne) u = some (!decide (u.vg.gpr .x5 = 0)) ∧ Keeps s u (.v4 :: workRegs) [.x2, .x5] := by
  have d : ∀ p ∈ oneRegs H, p.1 ∉ workRegs := by simp [oneRegs, workRegs]
  have b' := b
  simp only [Block, Nat.mul_zero, BitVec.add_zero] at b'
  obtain ⟨r, e⟩ := b'
  obtain ⟨u₁, r₁, v₁, k₁⟩ : ∃ u, Runs [.vg (.ldrq .v0 .x2 0), vop (.rev .rev64b .v0 .v0), eor .v0 .v0 .v4] s u ∧
      u.vg.v .v0 = swap (x ^^^ acc) ∧ Keeps s u workRegs [] := by
    have e' : swap x = VRevOp.rev64b.eval (s.vg.mem.read (s.vg.gpr .x2) 16) := by rw [rev64b_eq, ← e, readBE]
    rw [swap_xor, e', ← va]
    apply runOf
    · rw [execBlock_acc]; a64_run [eor, vop, VG.AArch64.addr, BitVec.add_zero]; rfl
    · unfold Keeps workRegs; a64_out
  obtain ⟨u₂, r₂, v₂, k₂⟩ := middle_ok u₁ .v1 .v0 (by decide)
  have k₂' : Keeps s u₂ workRegs [] := k₁.trans (k₂.mono (by decide) (by simp))
  have t₂ := t.keep k₂' d
  obtain ⟨u₃, r₃, v₃, k₃⟩ := multiply_ok u₂ true (out := .v4) (a := .v0) (am := .v1) (b := .v16) (bm := .v17)
    (x := x ^^^ acc) (y := hPower (ghashTwist H) 0) (t₂.get .v31 poly (by simp [oneRegs])) (by decide) (by decide) (by decide)
    (by decide) (by rw [k₂.frame.v _ (by decide), v₁]; rfl) (t₂.get .v16 (swap (hPower (ghashTwist H) 0)) (by simp [oneRegs]))
    (by rw [v₂, v₁, swap_swap, lo_xor, lo_swap])
    (by rw [t₂.get .v17 _ (by simp [oneRegs]; rfl), lo_append, karatsubaMid_eq])
  obtain ⟨u₄, r₄, v₄, k₄⟩ : ∃ u, Runs [Rind.AArch64.GhashPmull.swap .v4 .v4] u₃ u ∧
      u.vg.v .v4 = swap (u₃.vg.v .v4) ∧ Keeps u₃ u [.v4] [] := by
    apply runOf
    · rw [execBlock_acc]; a64_run [Rind.AArch64.GhashPmull.swap, vop]; rfl
    · unfold Keeps; a64_out; rw [ext_swap]
  have k : Keeps s u₄ (.v4 :: workRegs) [] := (k₂'.mono (by decide) (by simp)).trans
    ((k₃.mono (by decide) (by simp)).trans (k₄.mono (by decide) (by simp)))
  obtain ⟨u, r', ptr, cnt, flag, k'⟩ := advance u₄ .x5 (by decide) 16 (by decide)
  refine ⟨u, (((r₁.append r₂).append r₃).append r₄).append r', ?_, ?_, ?_, flag,
    (k.mono (by decide) (by simp)).trans (k'.mono (by simp) (by simp))⟩
  · rw [k'.frame.v _ (by simp), v₄, v₃, nistGhash_reduceAll, mulModel_eq_reduce]
    simp only [pows, reduceAll, accum, List.length_nil, BitVec.xor_zero, show (0 : BitVec 128) = 0#128 from rfl]
  · rw [ptr, k.frame.gpr _ (by simp)]; rfl
  · rw [cnt, k.frame.gpr _ (by simp)]

/-- A writable hash, a readable `htable8` table of the key's powers, and
`xs.length` readable blocks, of which there may be none. -/
structure Pre (s : S) (H : BitVec 128) (xs : List (BitVec 128)) : Prop where
  wr : InRegions s.vg.wr (s.vg.gpr .x0) 16
  table : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x1) 192
  powers : ∀ i (h : i < 12), s.vg.mem.read (s.vg.gpr .x1 + BitVec.ofNat 64 (16 * i)) 16 =
    (htable8 (ghashTwist H))[i]
  input : Input (s.vg.rd ++ s.vg.wr) s.vg.mem (s.vg.gpr .x2) xs
  count : (s.vg.gpr .x3).toNat = xs.length

/-- What `gcm_init_pmull` leaves is the table `gcm_ghash_pmull` needs. -/
theorem InitPost.powers {s s' : S} (h : InitPost s s') (i : Nat) (hi : i < 12) :
    s'.vg.mem.read (s.vg.gpr .x0 + BitVec.ofNat 64 (16 * i)) 16 =
      (htable8 (ghashTwist (readBE s.vg.mem (s.vg.gpr .x1))))[i] := by
  rw [h.1]
  exact stores_read (htable8 _) _ _ (by change 16 * 12 ≤ 2 ^ 64; decide) i hi

/-- Zero memory: the zero key, and nine blocks, so that both loops run. -/
theorem pre_witness : ∃ s, Pre s 0 (List.replicate 9 0) := by
  let g : VG.AArch64.State := {
    gpr := fun r => match r with
      | .x1 => 16
      | .x2 => 208
      | .x3 => 9
      | _ => 0
    sp := 4096
    mem := fun _ => 0
    rd := [⟨16, 192⟩, ⟨208, 144⟩]
    wr := [⟨0, 16⟩] }
  refine ⟨⟨g, 0⟩, by decide, by decide, by decide +kernel, ?_, by decide⟩
  simp only [List.replicate, Input]
  decide +kernel

/-- The folded hash is the only change to memory. -/
def Post (s s' : S) (H : BitVec 128) (xs : List (BitVec 128)) : Prop :=
  s'.vg.mem = s.vg.mem.write (s.vg.gpr .x0) 16
    (reverseBytesQuad32 (nistGhash H (readBE s.vg.mem (s.vg.gpr .x0)) xs)) ∧
  Frame s s' vectors [.x2, .x4, .x5, .x9]

private theorem setup_ok (s : S) (h : InRegions s.vg.wr (s.vg.gpr .x0) 16) :
    ∃ u, Runs setup s u ∧ u.vg.v .v31 = poly ∧ u.vg.v .v4 = swap (readBE s.vg.mem (s.vg.gpr .x0)) ∧
      (u.vg.gpr .x4).toNat = (s.vg.gpr .x3).toNat / 8 ∧ (u.vg.gpr .x5).toNat = (s.vg.gpr .x3).toNat % 8 ∧
      Keeps s u [.v4, .v31] [.x4, .x5, .x9] := by
  have r := inRead h
  obtain ⟨u, run, p, v, x4, x5, k⟩ : ∃ u, Runs setup s u ∧ u.vg.v .v31 = poly ∧
      u.vg.v .v4 = VRevOp.rev64b.eval (s.vg.mem.read (s.vg.gpr .x0) 16) ∧
      u.vg.gpr .x4 = s.vg.gpr .x3 >>> 3 ∧ u.vg.gpr .x5 = s.vg.gpr .x3 &&& Rind.AArch64.bitMask 3 0 ∧
      Keeps s u [.v4, .v31] [.x4, .x5, .x9] := by
    apply runOf
    · rw [execBlock_acc]
      a64_run [setup, polynomial, vop, VG.AArch64.addr, BitVec.add_zero, VArr.esize, ne_eq]
      rfl
    · unfold Keeps; a64_out
  refine ⟨u, run, p, by rw [v, rev64b_eq, readBE], ?_, ?_, k⟩
  · rw [x4, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  · rw [x5, BitVec.toNat_and, show (Rind.AArch64.bitMask 3 0).toNat = 2^3 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]

/-- The state after `j` blocks. -/
private structure Ready (s : S) (H : BitVec 128) (xs : List (BitVec 128)) (j : Nat) (u : S) : Prop where
  hash : u.vg.v .v4 = swap (nistGhash H (readBE s.vg.mem (s.vg.gpr .x0)) (xs.take j))
  ptr : u.vg.gpr .x2 = s.vg.gpr .x2 + BitVec.ofNat 64 (16 * j)
  poly : u.vg.v .v31 = poly
  keeps : Keeps s u vectors [.x2, .x4, .x5, .x9]

private theorem Ready.block {s u : S} {H xs j} (r : Ready s H xs j u) (p : Pre s H xs) (i : Nat)
    (hi : j + i < xs.length) : Block u i xs[j + i]! := by
  have := Input.get p.input (j + i) hi
  unfold Block
  rw [r.keeps.frame.rd, r.keeps.frame.wr, r.keeps.2, r.ptr, add_ofNat, ← Nat.mul_add, getElem!_pos xs _ hi]
  exact this

private theorem take_range (xs : List (BitVec 128)) (j n : Nat) (h : j + n ≤ xs.length) :
    xs.take (j + n) = xs.take j ++ (List.range n).map (fun i => xs[j + i]!) := by
  rw [List.take_add]
  congr 1
  apply List.ext_getElem
  · simp; omega
  · intro i h₁ h₂
    simp only [List.length_map, List.length_range] at h₂
    rw [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range, getElem!_pos xs _ (by omega)]

/-- The registers of the table's twelve entries. -/
def entries : List VReg := [.v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v24, .v25, .v26, .v27]

/-- `tableRegs` from v16 on, as memory holds it. -/
private theorem loadTable_ok (u : S) (P : Nat → BitVec 128) (L : List (BitVec 128))
    (hL : L = [swap (P 0), karatsubaMid (P 1) ++ karatsubaMid (P 0), swap (P 1),
      swap (P 2), karatsubaMid (P 3) ++ karatsubaMid (P 2), swap (P 3),
      swap (P 4), karatsubaMid (P 5) ++ karatsubaMid (P 4), swap (P 5),
      swap (P 6), karatsubaMid (P 7) ++ karatsubaMid (P 6), swap (P 7)])
    (ld : ∀ i (h : i < L.length), InRegions (u.vg.rd ++ u.vg.wr) (u.vg.gpr .x1 + BitVec.ofNat 64 (16 * i)) 16 ∧
      u.vg.mem.read (u.vg.gpr .x1 + BitVec.ofNat 64 (16 * i)) 16 = L[i]) :
    (∃ w, Runs loadTable u w ∧ Keeps u w entries [] ∧ w.vg.gpr = u.vg.gpr ∧ Holds w (entries.zip L)) ∧
    ∃ w, Runs [.ldpQ .v16 .v17 .x1 0] u w ∧ Keeps u w entries [] ∧ w.vg.gpr = u.vg.gpr ∧
      Holds w ((entries.zip L).take 2) := by
  subst hL
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at ld
  obtain ⟨r0, m0⟩ := ld 0 (by omega)
  simp only [Nat.mul_zero, BitVec.add_zero] at r0 m0
  obtain ⟨r1, m1⟩ : InRegions (u.vg.rd ++ u.vg.wr) (u.vg.gpr .x1 + 16#64) 16 ∧
      u.vg.mem.read (u.vg.gpr .x1 + 16#64) 16 = _ := ld 1 (by omega)
  obtain ⟨r2, m2⟩ : InRegions (u.vg.rd ++ u.vg.wr) (u.vg.gpr .x1 + 32#64) 16 ∧
      u.vg.mem.read (u.vg.gpr .x1 + 32#64) 16 = _ := ld 2 (by omega)
  obtain ⟨r3, m3⟩ : InRegions (u.vg.rd ++ u.vg.wr) (u.vg.gpr .x1 + 48#64) 16 ∧
      u.vg.mem.read (u.vg.gpr .x1 + 48#64) 16 = _ := ld 3 (by omega)
  obtain ⟨r4, m4⟩ : InRegions (u.vg.rd ++ u.vg.wr) (u.vg.gpr .x1 + 64#64) 16 ∧
      u.vg.mem.read (u.vg.gpr .x1 + 64#64) 16 = _ := ld 4 (by omega)
  obtain ⟨r5, m5⟩ : InRegions (u.vg.rd ++ u.vg.wr) (u.vg.gpr .x1 + 80#64) 16 ∧
      u.vg.mem.read (u.vg.gpr .x1 + 80#64) 16 = _ := ld 5 (by omega)
  obtain ⟨r6, m6⟩ : InRegions (u.vg.rd ++ u.vg.wr) (u.vg.gpr .x1 + 96#64) 16 ∧
      u.vg.mem.read (u.vg.gpr .x1 + 96#64) 16 = _ := ld 6 (by omega)
  obtain ⟨r7, m7⟩ : InRegions (u.vg.rd ++ u.vg.wr) (u.vg.gpr .x1 + 112#64) 16 ∧
      u.vg.mem.read (u.vg.gpr .x1 + 112#64) 16 = _ := ld 7 (by omega)
  obtain ⟨r8, m8⟩ : InRegions (u.vg.rd ++ u.vg.wr) (u.vg.gpr .x1 + 128#64) 16 ∧
      u.vg.mem.read (u.vg.gpr .x1 + 128#64) 16 = _ := ld 8 (by omega)
  obtain ⟨r9, m9⟩ : InRegions (u.vg.rd ++ u.vg.wr) (u.vg.gpr .x1 + 144#64) 16 ∧
      u.vg.mem.read (u.vg.gpr .x1 + 144#64) 16 = _ := ld 9 (by omega)
  obtain ⟨r10, m10⟩ : InRegions (u.vg.rd ++ u.vg.wr) (u.vg.gpr .x1 + 160#64) 16 ∧
      u.vg.mem.read (u.vg.gpr .x1 + 160#64) 16 = _ := ld 10 (by omega)
  obtain ⟨r11, m11⟩ : InRegions (u.vg.rd ++ u.vg.wr) (u.vg.gpr .x1 + 176#64) 16 ∧
      u.vg.mem.read (u.vg.gpr .x1 + 176#64) 16 = _ := ld 11 (by omega)
  constructor <;> apply runOf
  · rw [execBlock_acc]
    a64_run [loadTable, Rind.AArch64.ldQ, BitVec.add_zero, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11,
      List.getElem_cons_zero, List.getElem_cons_succ]
    rfl
  · refine ⟨by unfold Keeps entries; a64_out, by simp only [gpr_setV], ?_⟩
    simp only [Holds, entries, List.zip_cons_cons, List.zip_nil_right, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, v_setV, reduceCtorEq, ↓reduceIte, and_self]
  · rw [execBlock_acc]
    a64_run [Rind.AArch64.ldQ, BitVec.add_zero, m0, m1, List.getElem_cons_zero, List.getElem_cons_succ]
    rfl
  · refine ⟨by unfold Keeps entries; a64_out, by simp only [gpr_setV], ?_⟩
    simp only [Holds, entries, List.zip_cons_cons, List.take_succ_cons, List.take_zero, List.forall_mem_cons,
      List.not_mem_nil, false_implies, implies_true, v_setV, reduceCtorEq, ↓reduceIte, and_self]

private theorem table_ok {s u : S} {H xs j} (r : Ready s H xs j u) (p : Pre s H xs) :
    (∃ w, Runs loadTable u w ∧ Ready s H xs j w ∧ Holds w (tableRegs H) ∧ w.vg.gpr = u.vg.gpr) ∧
    ∃ w, Runs [.ldpQ .v16 .v17 .x1 0] u w ∧ Ready s H xs j w ∧ Holds w (oneRegs H) ∧ w.vg.gpr = u.vg.gpr := by
  have keep {w} (k : Keeps u w entries []) : Ready s H xs j w :=
    ⟨by rw [k.frame.v _ (by decide), r.hash], by rw [k.frame.gpr _ (by simp), r.ptr],
      by rw [k.frame.v _ (by decide), r.poly], r.keeps.trans (k.mono (by decide) (by simp))⟩
  obtain ⟨⟨w, e, k, g, h⟩, w', e', k', g', h'⟩ :=
    loadTable_ok u (hPower (ghashTwist H)) (htable8 (ghashTwist H)) rfl fun i hi => by
      rw [r.keeps.frame.rd, r.keeps.frame.wr, r.keeps.2, r.keeps.frame.gpr _ (by decide)]
      exact ⟨InRegions.sub p.table _ _ (by change i < 12 at hi; omega), p.powers i hi⟩
  exact ⟨⟨w, e, keep k, List.forall_mem_cons.2 ⟨(keep k).poly, h⟩, g⟩,
    w', e', keep k', List.forall_mem_cons.2 ⟨(keep k').poly, h'⟩, g'⟩

/-- CBZ over a table load and its loop: `m` iterations, or none. -/
private theorem counted (r : Reg) (load body : List Ins) (Q T : Nat → S → Prop) {m : Nat} {t : S}
    (init : Q 0 t) (x : (t.vg.gpr r).toNat = m)
    (first : ∃ w, Runs load t w ∧ T 0 w ∧ w.vg.gpr r = t.vg.gpr r)
    (step : ∀ j v, T j v → j < m → ∃ w, Runs body v w ∧ T (j+1) w ∧
      w.vg.gpr r = v.vg.gpr r - 1 ∧ I.eval (.flags .ne) w = some (!decide (w.vg.gpr r = 0)))
    (done : ∀ v, T m v → Q m v) :
    ∃ u tr, Exec I (.ite (.vg (.zero .x r)) (.block [])
      (.seq (.block load) (.loop (.block body) (.flags .ne)))) t tr u ∧ Q m u := by
  by_cases hm : m = 0
  · rw [hm]
    exact ⟨t, _, Exec.iteT (by rw [eval_cbz x, decide_eq_true hm]) (Exec.block rfl), init⟩
  obtain ⟨w, ⟨_, e⟩, i, g⟩ := first
  obtain ⟨u, _, e', q⟩ := count_down r body T (by omega) i (by rw [g, x]) step
  exact ⟨u, _, Exec.iteF (by rw [eval_cbz x, decide_eq_false hm]) (.seq (.block e) e'), done u q⟩

/-- Every call terminates and computes SP 800-38D GHASH, in place. -/
theorem gcm_ghash_pmull_correct (s : S) (H : BitVec 128) (xs : List (BitVec 128)) (p : Pre s H xs) :
    ∃ t s', Exec I prog s t s' ∧ Post s s' H xs := by
  obtain ⟨u₀, ⟨_, r₀⟩, pl, v₀, x4, x5, k₀⟩ := setup_ok s p.wr
  rw [p.count] at x4 x5
  have i₀ : Ready s H xs 0 u₀ := ⟨v₀, by rw [k₀.frame.gpr _ (by decide)]; simp, pl, k₀.mono (by decide) (by decide)⟩
  have dw : ∀ p ∈ tableRegs H, p.1 ∉ .v4 :: workRegs := by simp [tableRegs, workRegs]
  have dw' : ∀ p ∈ oneRegs H, p.1 ∉ .v4 :: workRegs := by simp [oneRegs, workRegs]
  obtain ⟨u₁, _, r₁, i₁, x5'⟩ := counted .x4 loadTable eight
    (fun j v => Ready s H xs (8 * j) v ∧ v.vg.gpr .x5 = u₀.vg.gpr .x5)
    (fun j v => (Ready s H xs (8 * j) v ∧ v.vg.gpr .x5 = u₀.vg.gpr .x5) ∧ Holds v (tableRegs H))
    ⟨i₀, rfl⟩ x4
    (by
      obtain ⟨w, r, i, h, g⟩ := (table_ok i₀ p).1
      exact ⟨w, r, ⟨⟨i, by rw [g]⟩, h⟩, by rw [g]⟩)
    (by
      intro j v ⟨⟨i, e⟩, h⟩ hj
      obtain ⟨w, r, hv, ptr, cnt, flag, k⟩ := eight_ok v H _ (fun i => xs[8 * j + i]!) h i.hash
        (fun l hl => i.block p l (by omega))
      refine ⟨w, r, ⟨⟨⟨?_, ?_, ?_, i.keeps.trans (k.mono (by decide) (by simp))⟩, ?_⟩, h.keep k dw⟩, cnt, flag⟩
      · rw [hv, ← nistGhash_append, ← take_range xs _ _ (by omega), Nat.mul_add]
      · rw [ptr, i.ptr, Nat.mul_add 8, Nat.mul_add 16, ← add_ofNat]; rfl
      · rw [k.frame.v _ (by decide), i.poly]
      · rw [k.frame.gpr _ (by simp), e])
    (fun _ h => h.1)
  obtain ⟨u₂, _, r₂, i₂⟩ := counted .x5 [.ldpQ .v16 .v17 .x1 0] one
    (fun j v => Ready s H xs (8 * (xs.length / 8) + j) v)
    (fun j v => Ready s H xs (8 * (xs.length / 8) + j) v ∧ Holds v (oneRegs H))
    i₁ (by rw [x5', x5])
    (by
      obtain ⟨w, r, i, h, g⟩ := (table_ok i₁ p).2
      exact ⟨w, r, ⟨i, h⟩, by rw [g]⟩)
    (by
      intro j v ⟨i, h⟩ hj
      obtain ⟨w, r, hv, ptr, cnt, flag, k⟩ := one_ok v H _ _ h i.hash (i.block p 0 (by omega))
      refine ⟨w, r, ⟨⟨?_, ?_, ?_, i.keeps.trans (k.mono (by decide) (by simp))⟩, h.keep k dw'⟩, cnt, flag⟩
      · rw [hv, ← nistGhash_append, ← Nat.add_assoc, take_range xs _ 1 (by omega)]; rfl
      · rw [ptr, i.ptr, ← Nat.add_assoc, Nat.mul_add 16 _ 1, ← add_ofNat]; rfl
      · rw [k.frame.v _ (by decide), i.poly])
    (fun _ h => h.1)
  have hash := i₂.hash
  rw [Nat.div_add_mod, List.take_length] at hash
  have w : InRegions u₂.vg.wr (u₂.vg.gpr .x0) 16 := by
    rw [i₂.keeps.frame.wr, i₂.keeps.frame.gpr _ (by decide)]; exact p.wr
  obtain ⟨u₃, ⟨_, r₃⟩, m, f⟩ : ∃ u, Runs store u₂ u ∧ u.vg.mem = u₂.vg.mem.write (u₂.vg.gpr .x0) 16
      (VRevOp.rev64b.eval (u₂.vg.v .v4)) ∧ Frame u₂ u vectors [.x2, .x4, .x5, .x9] := by
    apply runOf
    · rw [execBlock_acc]; a64_run [store, vop, VG.AArch64.addr, BitVec.add_zero]; rfl
    · unfold vectors; a64_out
  refine ⟨_, u₃, .seq (.block r₀) (.seq r₁ (.seq r₂ (.block r₃))), ?_, i₂.keeps.frame.trans f⟩
  rw [m, i₂.keeps.2, i₂.keeps.frame.gpr _ (by decide), hash, rev64b_swap]

end rind.aarch64.ghashPmull

/-- info: 'rind.aarch64.ghashPmull.init_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.ghashPmull.init_correct

/-- info: 'rind.aarch64.ghashPmull.gcm_ghash_pmull_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.ghashPmull.gcm_ghash_pmull_correct
