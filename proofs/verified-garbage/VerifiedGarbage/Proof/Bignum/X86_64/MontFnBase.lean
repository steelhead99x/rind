module

public import VerifiedGarbage.Impl.Bignum.X86_64.MontFn
public import VerifiedGarbage.Proof.Bignum.X86_64.Mont
public import VerifiedGarbage.Proof.Framework.X86_64.CallInline
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Impl.Bignum.X86_64.MontFn
meta import VerifiedGarbage.Proof.Bignum.X86_64.Mont
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInline
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Omega
public import VerifiedGarbage.Proof.Bignum.X86_64.MontMul
import VerifiedGarbage.Proof.Bignum.X86_64.AdxSquareRaw
import VerifiedGarbage.Proof.Bignum.X86_64.AdxRow
import VerifiedGarbage.Proof.Framework.X86_64.VecKeep
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Bignum.X86_64.AdxFused
import VerifiedGarbage.Proof.Bignum.X86_64.Csub
import VerifiedGarbage.Proof.Bignum.LazyMath
import VerifiedGarbage.Proof.Bignum.Math
public import VerifiedGarbage.Proof.Bignum.X86_64.AdxSquareWideRow
import VerifiedGarbage.Proof.Bignum.X86_64.MulAdd
import VerifiedGarbage.Proof.Bignum.X86_64.Loop
public import VerifiedGarbage.Proof.Bignum.X86_64.AdxSquareRedcRow
import VerifiedGarbage.Proof.Bignum.X86_64.Row
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Bignum.X86_64.MontMul
meta import VerifiedGarbage.Proof.Bignum.X86_64.AdxSquareRaw
meta import VerifiedGarbage.Proof.Bignum.X86_64.AdxRow
meta import VerifiedGarbage.Proof.Framework.X86_64.VecKeep
meta import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.Proof.Bignum.X86_64.AdxFused
meta import VerifiedGarbage.Proof.Bignum.X86_64.Csub
meta import VerifiedGarbage.Proof.Bignum.LazyMath
meta import VerifiedGarbage.Proof.Bignum.Math
meta import VerifiedGarbage.Proof.Bignum.X86_64.AdxSquareWideRow
meta import VerifiedGarbage.Proof.Bignum.X86_64.MulAdd
meta import VerifiedGarbage.Proof.Bignum.X86_64.Loop
meta import VerifiedGarbage.Proof.Bignum.X86_64.AdxSquareRedcRow
meta import VerifiedGarbage.Proof.Bignum.X86_64.Row

/-! ### `Bignum.X86_64.BaseSquareMont`, which only this module used -/

section

/-! ### `Bignum.X86_64.BaseSquareRow`, which only this module used -/

section

/-!
# The baseline square's multiply-add row (x86-64)

`BaseSquare.row`: `[r8] += rdx · [r9]` over `rbp` words with `mul`, `add` and
`adc`, its carry word in `rcx` (`row_rowOk`, `AdxSquare.RowOk`).
-/

@[expose] public section

namespace VG.Proof.Bignum.X86_64.BaseSquare

open VG VG.X86_64 VG.Impl.Bignum.X86_64
open VG.Proof.Bignum.X86_64
open VG.Proof.MlKem.X86_64 (Keep WP.keep)

/-- `add r14, 1; cmp r14, rbp`. -/
theorem countBp_ok (s : State) {j N : Nat} (hj : s.gpr .r14 = BitVec.ofNat 64 j)
    (hN : s.gpr .rbp = BitVec.ofNat 64 N) (hjN : j + 1 < 2 ^ 64) (hN' : N < 2 ^ 64) :
    WP isa (.block [.alu .add .r14 (.imm 1), .alu .cmp .r14 (.reg .rbp)]) s fun s' =>
      s'.zf = some (decide (j + 1 = N)) ∧ s'.gpr .r14 = BitVec.ofNat 64 (j + 1) ∧
      s'.mem = s.mem ∧ Keep [.r14] s s' := by
  refine WP.mono (WP.keep [.r14] (Q := fun s' => s'.zf = some (decide (j + 1 = N)) ∧
    s'.gpr .r14 = BitVec.ofNat 64 (j + 1) ∧ s'.mem = s.mem) ?_ rfl) fun s' ⟨h, k⟩ => ⟨h.1, h.2.1, h.2.2, k⟩
  xrun [hj, hN, ofNat_add_one, ofNat_sub_beq hjN hN']

/-- After `j` steps of `row`'s loop from `s₀` (the multiplier in `r13`, the
carry in `rcx`). -/
structure RowInv (s₀ : State) (B : Addr) (Z e eb : Nat) (j : Nat) (t : State) : Prop where
  scr : Scr t B Z
  keep : Keep [.rax, .rdx, .rcx, .r14] s₀ t
  r14 : t.gpr .r14 = BitVec.ofNat 64 j
  out : Outside B e (8 * j) s₀.mem t.mem
  val : wv t.mem B e j + 2 ^ (64 * j) * (t.gpr .rcx).toNat =
    wv s₀.mem B e j + (s₀.gpr .r13).toNat * wv s₀.mem B eb j + (s₀.gpr .rcx).toNat

end VG.Proof.Bignum.X86_64.BaseSquare

end

end

/-! ### `Bignum.X86_64.BaseSquareDiag`, which only this module used -/

section

/-!
# The baseline square's diagonal step (x86-64)

`core`: two words of the cross products doubled, the square of
`rdx` and the carry word `r15` added, by `mul`, `add` and `adc`
(`core_coreOk`, `AdxSquare.CoreOk`).
-/

@[expose] public section

namespace VG.Proof.Bignum.X86_64.BaseSquare

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Proof.MlKem.X86_64 (Keep WP.keep)

theorem add_toNat64 (x y : BitVec 64) :
    (x + y).toNat + 2 ^ 64 * (decide (2 ^ 64 ≤ x.toNat + y.toNat)).toNat = x.toNat + y.toNat := by
  have := x.isLt; have := y.isLt
  rw [BitVec.toNat_add]
  by_cases h : 2 ^ 64 ≤ x.toNat + y.toNat <;> simp only [h, decide_true, decide_false,
    Bool.toNat_true, Bool.toNat_false] <;> omega_arith

/-- `add`, `adc`, `adc 0`: `x0 + 2⁶⁴ x1 + 2¹²⁸ x2` plus `y0 + 2⁶⁴ y1`, if it fits. -/
theorem chain3 (x0 x1 x2 y0 y1 : BitVec 64)
    (h : x0.toNat + y0.toNat + 2 ^ 64 * (x1.toNat + y1.toNat) + 2 ^ 128 * x2.toNat < 2 ^ 192) :
    (x0 + y0).toNat + 2 ^ 64 * (x1 + y1 + (BitVec.ofBool (decide (2 ^ 64 ≤ x0.toNat + y0.toNat))).setWidth 64).toNat +
      2 ^ 128 * (x2 + 0 + (BitVec.ofBool (decide (2 ^ 64 ≤ x1.toNat + y1.toNat +
        (decide (2 ^ 64 ≤ x0.toNat + y0.toNat)).toNat))).setWidth 64).toNat =
      x0.toNat + y0.toNat + 2 ^ 64 * (x1.toNat + y1.toNat) + 2 ^ 128 * x2.toNat := by
  obtain e0 := add_toNat64 x0 y0
  obtain e1 := adc_toNat x1 y1 (decide (2 ^ 64 ≤ x0.toNat + y0.toNat))
  obtain e2 := adc_toNat x2 0 (decide (2 ^ 64 ≤ x1.toNat + y1.toNat + (decide (2 ^ 64 ≤ x0.toNat + y0.toNat)).toNat))
  have z : (0 : BitVec 64).toNat = 0 := rfl
  rw [z] at e2
  have : decide (2 ^ 64 ≤ x2.toNat + 0 + (decide (2 ^ 64 ≤ x1.toNat + y1.toNat +
      (decide (2 ^ 64 ≤ x0.toNat + y0.toNat)).toNat)).toNat) = false := by
    simp only [decide_eq_false_iff_not, Nat.not_le]
    have := (x0 + y0).isLt
    have := (x1 + y1 + (BitVec.ofBool (decide (2 ^ 64 ≤ x0.toNat + y0.toNat))).setWidth 64).isLt
    omega_arith
  rw [this, Bool.toNat_false] at e2
  omega_arith

theorem core0_ok (s : State) :
    WP isa (.block [.mov .rax (.reg .rdx), .mov .rsi (.reg .rdx), .mul .rsi, .alu32 .xor .rbx (.reg .rbx)]) s fun t =>
      (t.gpr .rax).toNat + 2 ^ 64 * (t.gpr .rdx).toNat = (s.gpr .rdx).toNat * (s.gpr .rdx).toNat ∧
      t.gpr .rsi = s.gpr .rdx ∧ t.gpr .rbx = 0 ∧ t.mem = s.mem ∧ Keep [.rax, .rsi, .rdx, .rbx] s t := by
  refine WP.mono (WP.keep [.rax, .rsi, .rdx, .rbx] (Q := fun t =>
    (t.gpr .rax).toNat + 2 ^ 64 * (t.gpr .rdx).toNat = (s.gpr .rdx).toNat * (s.gpr .rdx).toNat ∧
      t.gpr .rsi = s.gpr .rdx ∧ t.gpr .rbx = 0 ∧ t.mem = s.mem) ?_ rfl)
    fun t ⟨h, k⟩ => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, k⟩
  xrun
  exact mul_toNat _ _

theorem core1_ok (s : State)
    (h : 2 * ((s.gpr .r11).toNat + 2 ^ 64 * (s.gpr .r12).toNat) + 2 ^ 128 * (s.gpr .rbx).toNat < 2 ^ 192) :
    WP isa (.block [.alu .add .r11 (.reg .r11), .alu .adc .r12 (.reg .r12), .alu .adc .rbx (.imm 0)]) s fun t =>
      (t.gpr .r11).toNat + 2 ^ 64 * (t.gpr .r12).toNat + 2 ^ 128 * (t.gpr .rbx).toNat =
        2 * ((s.gpr .r11).toNat + 2 ^ 64 * (s.gpr .r12).toNat) + 2 ^ 128 * (s.gpr .rbx).toNat ∧
      t.mem = s.mem ∧ Keep [.r11, .r12, .rbx] s t := by
  refine WP.mono (WP.keep [.r11, .r12, .rbx] (Q := fun t =>
    (t.gpr .r11).toNat + 2 ^ 64 * (t.gpr .r12).toNat + 2 ^ 128 * (t.gpr .rbx).toNat =
        2 * ((s.gpr .r11).toNat + 2 ^ 64 * (s.gpr .r12).toNat) + 2 ^ 128 * (s.gpr .rbx).toNat ∧
      t.mem = s.mem) ?_ rfl) fun t ⟨h, k⟩ => ⟨h.1, h.2, k⟩
  xrun [sx0]
  rw [chain3 _ _ _ _ _ (by omega_arith)]
  omega_arith

theorem core2_ok (s : State)
    (h : (s.gpr .r11).toNat + (s.gpr .rax).toNat + 2 ^ 64 * ((s.gpr .r12).toNat + (s.gpr .rdx).toNat) +
      2 ^ 128 * (s.gpr .rbx).toNat < 2 ^ 192) :
    WP isa (.block [.alu .add .r11 (.reg .rax), .alu .adc .r12 (.reg .rdx), .alu .adc .rbx (.imm 0)]) s fun t =>
      (t.gpr .r11).toNat + 2 ^ 64 * (t.gpr .r12).toNat + 2 ^ 128 * (t.gpr .rbx).toNat =
        (s.gpr .r11).toNat + (s.gpr .rax).toNat + 2 ^ 64 * ((s.gpr .r12).toNat + (s.gpr .rdx).toNat) +
          2 ^ 128 * (s.gpr .rbx).toNat ∧
      t.mem = s.mem ∧ Keep [.r11, .r12, .rbx] s t := by
  refine WP.mono (WP.keep [.r11, .r12, .rbx] (Q := fun t =>
    (t.gpr .r11).toNat + 2 ^ 64 * (t.gpr .r12).toNat + 2 ^ 128 * (t.gpr .rbx).toNat =
        (s.gpr .r11).toNat + (s.gpr .rax).toNat + 2 ^ 64 * ((s.gpr .r12).toNat + (s.gpr .rdx).toNat) +
          2 ^ 128 * (s.gpr .rbx).toNat ∧
      t.mem = s.mem) ?_ rfl) fun t ⟨h, k⟩ => ⟨h.1, h.2, k⟩
  xrun [sx0]
  exact chain3 _ _ _ _ _ h

theorem core3_ok (s : State)
    (h : (s.gpr .r11).toNat + (s.gpr .r15).toNat + 2 ^ 64 * (s.gpr .r12).toNat +
      2 ^ 128 * (s.gpr .rbx).toNat < 2 ^ 192) :
    WP isa (.block [.alu .add .r11 (.reg .r15), .alu .adc .r12 (.imm 0), .alu .adc .rbx (.imm 0)]) s fun t =>
      (t.gpr .r11).toNat + 2 ^ 64 * (t.gpr .r12).toNat + 2 ^ 128 * (t.gpr .rbx).toNat =
        (s.gpr .r11).toNat + (s.gpr .r15).toNat + 2 ^ 64 * (s.gpr .r12).toNat + 2 ^ 128 * (s.gpr .rbx).toNat ∧
      t.mem = s.mem ∧ Keep [.r11, .r12, .rbx] s t := by
  refine WP.mono (WP.keep [.r11, .r12, .rbx] (Q := fun t =>
    (t.gpr .r11).toNat + 2 ^ 64 * (t.gpr .r12).toNat + 2 ^ 128 * (t.gpr .rbx).toNat =
        (s.gpr .r11).toNat + (s.gpr .r15).toNat + 2 ^ 64 * (s.gpr .r12).toNat + 2 ^ 128 * (s.gpr .rbx).toNat ∧
      t.mem = s.mem) ?_ rfl) fun t ⟨h, k⟩ => ⟨h.1, h.2, k⟩
  xrun [sx0]
  have := chain3 (s.gpr .r11) (s.gpr .r12) (s.gpr .rbx) (s.gpr .r15) 0 (by
    rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega_arith)
  simp only [show (0 : BitVec 64).toNat = 0 from rfl, Nat.add_zero] at this ⊢
  exact this

end VG.Proof.Bignum.X86_64.BaseSquare

end

end

/-! ### `Bignum.X86_64.BaseSquareRedc`, which only this module used -/

section

/-!
# The baseline square's Montgomery reduction (x86-64)

`BaseSquare.redc`: the `2 w` words of a square at `A` reduced row by row
into the `w + 2` words at `A + 8 w`, `R T = X + q m` (`redc_ok`), as
`AdxSquare.redc` does, with `-m⁻¹`, `w`, the modulus' base and the end of the
rows in `xmm15`, `xmm0`, `xmm2` and `xmm3`.
-/

@[expose] public section

namespace VG.Proof.Bignum.X86_64.BaseSquare

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Proof.MlKem.X86_64 (Keep WP.keep)

/-- The low quadword that `movq r64, xmm` reads after `movq xmm, r64`. -/
theorem movq_lo (v : BitVec 64) : ((0 : BitVec 64) ++ v).extractLsb' 0 64 = v := by
  ext i h; simp only [BitVec.getElem_extractLsb']; rw [BitVec.getLsbD_append]; simp [h]

theorem imul_redcU (a b : BitVec 64) : BitVec.ofInt 64 (a.toInt * b.toInt) = AdxSquare.redcU a b := by
  simp only [BitVec.ofInt_mul, BitVec.ofInt_toInt, AdxSquare.redcU]
  apply BitVec.eq_of_toNat_eq
  simp

/-- The rows' end: the flags of `r8 = eT`, `eT` from `xmm3`. -/
theorem endTest_ok {s : State} {B : Addr} {e eT : Nat} (h8 : s.gpr .r8 = off B e)
    (hx : s.xmm .xmm3 = (0 : BitVec 64) ++ off B eT) (he : e < 2 ^ 64) (heT : eT < 2 ^ 64) :
    WP isa (.block [.movqR .rax .xmm3, .alu .cmp .r8 (.reg .rax)]) s fun t =>
      t.zf = some (decide (e = eT)) ∧ t.mem = s.mem ∧ t.gpr .r8 = off B e ∧ Keep [.rax, .r8] s t := by
  refine WP.mono (WP.keep [.rax, .r8] (Q := fun t => t.zf = some (decide (e = eT)) ∧ t.mem = s.mem ∧
    t.gpr .r8 = off B e) ?_ rfl) fun t ⟨h, k⟩ => ⟨h.1, h.2.1, h.2.2, k⟩
  xrun [h8, hx, movq_lo, off_sub_beq B he heT]

/-- After reduction rows `0, …, i - 1` from `s₀`, of the square's `2 w`
words at `A`, with the modulus at `eN`. -/
structure RedcInv (s₀ : State) (B : Addr) (Z A eN w : Nat) (i : Nat) (t : State) : Prop where
  scr : Scr t B Z
  keep : Keep [.rdx, .rax, .rsi, .r11, .r12, .r13, .r15, .rcx, .r14, .rbx, .r10, .r8] s₀ t
  xmm : t.xmm = s₀.xmm
  r8 : t.gpr .r8 = off B (A + 8 * i)
  carry : (t.gpr .r10).toNat ≤ 1
  out : Outside B A (16 * w) s₀.mem t.mem
  val : ∃ q < 2 ^ (64 * i),
    2 ^ (64 * i) * (wv t.mem B (A + 8 * i) (2 * w - i) + 2 ^ (64 * w) * (t.gpr .r10).toNat) =
      wv s₀.mem B A (2 * w) + q * wv s₀.mem B eN w

end VG.Proof.Bignum.X86_64.BaseSquare

end

end


/-!
# The baseline Montgomery square (x86-64)

`BaseSquare.square`: `[o] ≡ [a]² R⁻¹ (mod m)` from `basesR`'s registers,
below `R`, and below `m` if `[a] < m` (`square_ok`), as `mmTailLazy_ok` says
of `montMul`'s rounds; and `BaseSquare.mulTail`, which takes the square for
`a = b` and the rounds otherwise (`tail_ok`). The square writes the vector
registers `stashed` only.
-/

@[expose] public section

namespace VG.Proof.Bignum.X86_64.BaseSquare

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Proof.MlKem.X86_64 (Keep WP.keep)

/-- The vector registers `stash` writes. -/
def stashed : List XReg := [.xmm14, .xmm15, .xmm0, .xmm1, .xmm2, .xmm3]

theorem xmm_setXmm (s : State) (r r' : XReg) (v : BitVec 128) :
    (s.setXmm r v).xmm r' = if r' = r then v else s.xmm r' := rfl

/-- `cmp r11, r9`: ZF for the bases of `a` and `b`, so for `a = b`. -/
theorem cmpBases_ok {s : State} {B : Addr} {Z w a b : Nat} (hs : Scr s B Z) (hZ : slot w 8 ≤ Z)
    (ha : a < 8) (hb : b < 8) (h11 : s.gpr .r11 = off B (slot w a)) (h9 : s.gpr .r9 = off B (slot w b)) :
    WP isa (.block [.alu .cmp .r11 (.reg .r9)]) s fun t =>
      t.zf = some (decide (a = b)) ∧ t.gpr .r11 = off B (slot w a) ∧ t.mem = s.mem ∧ Keep [.r11] s t := by
  have hn := hs.nowrap
  obtain hsa := slot_le (w := w) ha
  obtain hsb := slot_le (w := w) hb
  obtain hab : decide (slot w a = slot w b) = decide (a = b) := by
    by_cases h : a = b
    · subst h; simp
    · have := slot_sep (w := w) h
      simp only [h, decide_false, decide_eq_false_iff_not]
      omega_arith
  refine WP.mono (WP.keep [.r11] (Q := fun t => t.zf = some (decide (a = b)) ∧ t.gpr .r11 = off B (slot w a) ∧
    t.mem = s.mem) ?_ rfl) fun t ⟨h, k⟩ => ⟨h.1, h.2.1, h.2.2, k⟩
  xrun [h11, h9, off_sub_beq B (show slot w a < 2 ^ 64 by omega_arith) (show slot w b < 2 ^ 64 by omega_arith), hab]

end VG.Proof.Bignum.X86_64.BaseSquare

end

end

@[expose] public section

namespace VG.Proof.Bignum.X86_64

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public VG.Impl.Bignum.X86_64.MontFn
open VG.Proof.MlKem.X86_64

theorem setXmm_gpr (s : State) (r : XReg) (v : BitVec 128) : (s.setXmm r v).gpr = s.gpr := rfl
theorem setXmm_mem (s : State) (r : XReg) (v : BitVec 128) : (s.setXmm r v).mem = s.mem := rfl
theorem setXmm_rd (s : State) (r : XReg) (v : BitVec 128) : (s.setXmm r v).rd = s.rd := rfl
theorem setXmm_wr (s : State) (r : XReg) (v : BitVec 128) : (s.setXmm r v).wr = s.wr := rfl
theorem setXmm_xmm (s : State) (r r' : XReg) (v : BitVec 128) :
    (s.setXmm r v).xmm r' = if r' = r then v else s.xmm r' := rfl
theorem setReg_xmm (s : State) (d : Reg) (v : BitVec 64) : (s.setReg d v).xmm = s.xmm := rfl

theorem qword_movq (v : BitVec 64) : qword ((0 : BitVec 64) ++ v) 0 = v := by
  ext i hi; simp only [qword, BitVec.getElem_extractLsb']; rw [BitVec.getLsbD_append]; simp [hi]

theorem ofNat32_64 {o : Nat} (h : o < 2 ^ 32) : (BitVec.ofNat 32 o).setWidth 64 = BitVec.ofNat 64 o := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]; omega_arith

theorem arr_off (B : Addr) {j : Nat} (hj : j < 2 ^ 32) :
    off (B + (BitVec.ofNat 32 j).setWidth 64 * 8#64) (8 * sArr 0) = off B (8 * sArr j) := by
  rw [ofNat32_64 hj]
  simp only [off, sArr, BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reducePow]
  omega_arith

/-- The callee-saved registers of `s` in the low quadwords of `xmm8`–`xmm13`
of `t`, as `saves` leaves them. -/
def Saved (s t : State) : Prop :=
  t.xmm .xmm8 = (0 : BitVec 64) ++ s.gpr .rbx ∧ t.xmm .xmm9 = (0 : BitVec 64) ++ s.gpr .rbp ∧
    t.xmm .xmm10 = (0 : BitVec 64) ++ s.gpr .r12 ∧ t.xmm .xmm11 = (0 : BitVec 64) ++ s.gpr .r13 ∧
    t.xmm .xmm12 = (0 : BitVec 64) ++ s.gpr .r14 ∧ t.xmm .xmm13 = (0 : BitVec 64) ++ s.gpr .r15

theorem Saved.of_xmm {s t t' : State} (h : Saved s t) (hx : t'.xmm = t.xmm) : Saved s t' := by
  unfold Saved at *; rw [hx]; exact h

theorem Saved.of_stashed {s t t' : State} (h : Saved s t) (hx : ∀ x, x ∉ BaseSquare.stashed → t'.xmm x = t.xmm x) :
    Saved s t' := by
  unfold Saved at *
  rw [hx .xmm8 (by decide), hx .xmm9 (by decide), hx .xmm10 (by decide), hx .xmm11 (by decide),
    hx .xmm12 (by decide), hx .xmm13 (by decide)]
  exact h

theorem Saved.of_keep {s s' t : State} {rs : List Reg} (h : Saved s' t) (hk : Keep rs s s')
    (hr : ∀ r ∈ [Reg.rbx, .rbp, .r12, .r13, .r14, .r15], r ∉ rs) : Saved s t := by
  unfold Saved at *
  rw [hk.gpr (hr .rbx (by simp)), hk.gpr (hr .rbp (by simp)), hk.gpr (hr .r12 (by simp)),
    hk.gpr (hr .r13 (by simp)), hk.gpr (hr .r14 (by simp)), hk.gpr (hr .r15 (by simp))] at h
  exact h

/-- `enter` and `basesR`: the bases of the arrays whose indices are in `edx`,
`ecx` and `r8d`, as `bases` gives them, and the callee-saved registers in
`xmm8`–`xmm13`. -/
theorem fnHead_ok {s : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} (hs : Scr s B Z)
    (hdi : s.gpr .rdi = B) (hH : Hdr s.mem B w minv) (hZ : slot w 8 ≤ Z) {o a b : Nat}
    (ho : o < 8) (ha : a < 8) (hb : b < 8) (hdx : (s.gpr .rdx).setWidth 32 = BitVec.ofNat 32 o)
    (hcx : (s.gpr .rcx).setWidth 32 = BitVec.ofNat 32 a) (h8 : (s.gpr .r8).setWidth 32 = BitVec.ofNat 32 b) :
    WP isa (.block (enter ++ basesR)) s fun t =>
      t.gpr .rbx = off B (slot w o) ∧ t.gpr .r11 = off B (slot w a) ∧ t.gpr .r9 = off B (slot w b) ∧
      t.gpr .r10 = off B (slot w aN) ∧ t.gpr .r8 = off B (slot w aAcc) ∧
      t.gpr .r12 = BitVec.ofNat 64 w ∧ t.gpr .r15 = minv ∧ t.gpr .rsi = off B (slot w aTmp) ∧ t.mem = s.mem ∧
      Keep [.rdx, .rcx, .r8, .rbx, .r11, .r9, .r10, .r12, .r15, .rsi] s t ∧
      Saved s t := by
  have hl : ∀ i < 32, InRegions (s.rd ++ s.wr) (off B (8 * i)) 8 := fun i hi =>
    hs.ld (by have := hdr_lt_slot w 8 hi; omega_arith)
  refine WP.mono (WP.keep [.rdx, .rcx, .r8, .rbx, .r11, .r9, .r10, .r12, .r15, .rsi] (c := .block (enter ++ basesR))
    (Q := fun t => t.gpr .rbx = off B (slot w o) ∧ t.gpr .r11 = off B (slot w a) ∧
      t.gpr .r9 = off B (slot w b) ∧ t.gpr .r10 = off B (slot w aN) ∧ t.gpr .r8 = off B (slot w aAcc) ∧
      t.gpr .r12 = BitVec.ofNat 64 w ∧ t.gpr .r15 = minv ∧ t.gpr .rsi = off B (slot w aTmp) ∧ t.mem = s.mem ∧
      Saved s t) ?_ rfl)
    fun t ⟨h, k⟩ => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, k, h.2.2.2.2.2.2.2.2.2⟩
  unfold enter zext saves basesR Saved
  simp only [List.cons_append, List.nil_append]
  xrun [XOp.exec, setXmm_gpr, setXmm_mem, setXmm_rd, setXmm_wr, setXmm_xmm, setReg_xmm, XBinOp.eval, qword_movq,
    State.ea, arrAt, hdr, hdi, hdx, hcx, h8, hdrOff, arr_off B (show o < 2 ^ 32 by omega_arith),
    arr_off B (show a < 2 ^ 32 by omega_arith), arr_off B (show b < 2 ^ 32 by omega_arith),
    hl (sArr o) (by unfold sArr; omega_arith), hl (sArr a) (by unfold sArr; omega_arith), hl (sArr b) (by unfold sArr; omega_arith),
    hl (sArr aN) (by decide), hl (sArr aAcc) (by decide), hl (sArr aTmp) (by decide), hl sW (by decide),
    hl sMinv (by decide), hH.harr o ho, hH.harr a ha, hH.harr b hb, hH.harr aN (by decide),
    hH.harr aAcc (by decide), hH.harr aTmp (by decide), hH.hw, hH.hminv]

/-! ## Restoring the callee-saved registers -/

theorem fnExtract_lo (hi lo : BitVec 64) : (hi ++ lo).extractLsb' 0 64 = lo := by
  ext i h; simp only [BitVec.getElem_extractLsb']; rw [BitVec.getLsbD_append]; simp [h]

/-- A write of `w` bits changes only those bytes. -/
theorem writeW_outsideN (m : Mem) (base : Addr) {d w : Nat} (v : BitVec w) (h : d + w / 8 ≤ 2 ^ 64)
    (hw : 0 < w / 8) :
    Outside base d (w / 8) m (m.writeW (off base d) v) := by
  intro x hx
  apply Mem.write_apply
  simp only [ofs] at hx
  have : (x - off base d).toNat = (2 ^ 64 - d + (x - base).toNat) % 2 ^ 64 :=
    Offset.toNat_sub_add x base (by omega_arith)
  rw [this]
  have := (x - base).isLt
  rcases hx with hx | hx
  · rw [Nat.mod_eq_of_lt (by omega_arith)]; omega_arith
  · rw [show 2 ^ 64 - d + (x - base).toNat = (x - base).toNat - d + 2 ^ 64 by omega_arith,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega_arith)]
    omega_arith

/-- `unsaves`: the callee-saved registers of `s` back, from `t`'s `xmm8`–`xmm13`
as `saves` left them. -/
theorem unsaves_ok {s t : State} (h : Saved s t) :
    WP isa (.block unsaves) t fun t' =>
      (∀ r ∈ [Reg.rbx, .rbp, .r12, .r13, .r14, .r15], t'.gpr r = s.gpr r) ∧ t'.mem = t.mem ∧
        t'.xmm = t.xmm ∧ Keep [.rbx, .rbp, .r12, .r13, .r14, .r15] t t' := by
  obtain ⟨x8, x9, x10, x11, x12, x13⟩ := h
  refine WP.mono (WP.keep [.rbx, .rbp, .r12, .r13, .r14, .r15] (c := .block unsaves)
    (Q := fun t' => (∀ r ∈ [Reg.rbx, .rbp, .r12, .r13, .r14, .r15], t'.gpr r = s.gpr r) ∧ t'.mem = t.mem ∧
      t'.xmm = t.xmm) ?_ rfl) fun t' ⟨h, k⟩ => ⟨h.1, h.2.1, h.2.2, k⟩
  unfold unsaves
  xrun [setReg_xmm, x8, x9, x10, x11, x12, x13, fnExtract_lo]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro r (rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

/-- The indices, as `args` leaves them. -/
theorem fnArgs_ok (s : State) (o a b : Nat) :
    WP isa (.block (args o a b)) s fun t =>
      (t.gpr .rdx).setWidth 32 = BitVec.ofNat 32 o ∧ (t.gpr .rcx).setWidth 32 = BitVec.ofNat 32 a ∧
      (t.gpr .r8).setWidth 32 = BitVec.ofNat 32 b ∧ t.mem = s.mem ∧ Keep [.rdx, .rcx, .r8] s t := by
  refine WP.mono (WP.keep [.rdx, .rcx, .r8] (c := .block (args o a b))
    (Q := fun t => (t.gpr .rdx).setWidth 32 = BitVec.ofNat 32 o ∧ (t.gpr .rcx).setWidth 32 = BitVec.ofNat 32 a ∧
      (t.gpr .r8).setWidth 32 = BitVec.ofNat 32 b ∧ t.mem = s.mem) ?_ rfl)
    fun t ⟨h, k⟩ => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, k⟩
  unfold args
  xrun

end VG.Proof.Bignum.X86_64
