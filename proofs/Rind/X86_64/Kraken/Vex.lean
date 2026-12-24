module
public import Rind.X86_64.Kraken.Packed
public import Rind.X86_64.Kraken.Simd
public import Rind.X86_64.Kraken.Wide

@[expose] public section
namespace Rind.X86_64.Ground

set_option exponentiation.threshold 512 in
theorem vzeroupper : Refines (.vop .vzeroupper) (.avx .W64 .W128 .vzeroupper) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.VOp.exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, AvxOperation.interp, Kraken.Effects.All]
  refine ⟨trivial, trivial, trivial, { h with zmm := ?_, upper := ?_ }⟩
  · intro r
    have clear : k.zmms.zeroUpper.get512 (vec r) = (k.zmms.get (x r)).setWidth 512 := by
      cases r <;> rfl
    dsimp only
    rw [clear, h.readX, BitVec.setWidth_eq_append (by decide)]
    exact (congrArg (· ++ s.xmm r) (BitVec.zero_append_zero (v := 256) (w := 128))).symm.trans
      BitVec.append_assoc
  · intro r
    have same : k.zmms.zeroUpper.get512 (high r) = k.zmms.get512 (high r) := by
      cases r <;> rfl
    exact same.trans (h.upper r)

/-- Kraken's operand width for a VEX length. -/
abbrev wide : VG.X86_64.VLen → AvxWidth
  | .l128 => .W128
  | .l256 => .W256

/-- Kraken's register of a VEX length. -/
abbrev v : (l : VG.X86_64.VLen) → Xmm → AvxReg (wide l)
  | .l128, r => x r
  | .l256, r => y r

/-- A VEX value from its 128-bit lanes. VEX.128 has no upper lane. -/
def join : (l : VG.X86_64.VLen) → BitVec 128 → BitVec 128 → BitVec (wide l).bits
  | .l128, lo, _ => lo
  | .l256, lo, hi => hi ++ lo

variable {s : Cpu} {k : MachineData}

theorem Related.readV (h : Related s k) (l : VG.X86_64.VLen) (r : Xmm) :
    k.zmms.get (v l r) = join l (s.lane r 0) (s.lane r 1) := by
  cases l
  · exact h.readX r
  · exact h.readY r

theorem Related.setV (h : Related s k) (l : VG.X86_64.VLen) (r : Xmm) (lo hi : BitVec 128) :
    Related (s.setV l r lo hi) (k.setAvxReg (v l r) (join l lo hi)) := by
  cases l <;> exact h.writeV r lo hi _

/-- Apply a 128-bit operation to each lane of `join`, as VG does. -/
theorem join_packed (l : VG.X86_64.VLen) {lw : LaneWidth}
    (op : BitVec lw.bits → BitVec lw.bits → BitVec lw.bits)
    (h₁ : lw.bits < (wide l).bits) (h₂ : lw.bits < AvxWidth.W128.bits) (a0 a1 b0 b1 : BitVec 128) :
    BitVec.packedBinOp lw op (join l a0 a1) (join l b0 b1) h₁ =
      join l (BitVec.packedBinOp lw op a0 b0 h₂) (BitVec.packedBinOp lw op a1 b1 h₂) := by
  cases l
  · rfl
  · have := packed_append (sw := .W256) (sw' := .W128) rfl op h₁ h₂ a1 a0 b1 b0
    simp only [BitVec.cast_eq] at this
    exact this

theorem join_shuffle (l : VG.X86_64.VLen) (a0 a1 m0 m1 : BitVec 128) :
    (join l a0 a1).shuffleBytes (join l m0 m1) = join l (a0.shuffleBytes m0) (a1.shuffleBytes m1) := by
  cases l
  · rfl
  · exact shuffle_append a1 m1 a0 m0 rfl

theorem join_ternary (l : VG.X86_64.VLen) (a0 a1 b0 b1 c0 c1 : BitVec 128) (imm : BitVec 8) :
    BitVec.ternaryLogic (join l a0 a1) (join l b0 b1) (join l c0 c1) imm =
      join l (BitVec.ternaryLogic a0 b0 c0 imm) (BitVec.ternaryLogic a1 b1 c1 imm) := by
  cases l
  · rfl
  · exact ternary_append a1 b1 c1 a0 b0 c0 imm

theorem join_xor (l : VG.X86_64.VLen) (a0 a1 b0 b1 : BitVec 128) :
    join l a0 a1 ^^^ join l b0 b1 = join l (a0 ^^^ b0) (a1 ^^^ b1) := by
  cases l
  · rfl
  · exact BitVec.xor_append

theorem join_or (l : VG.X86_64.VLen) (a0 a1 b0 b1 : BitVec 128) :
    join l a0 a1 ||| join l b0 b1 = join l (a0 ||| b0) (a1 ||| b1) := by
  cases l
  · rfl
  · exact BitVec.or_append

theorem join_and (l : VG.X86_64.VLen) (a0 a1 b0 b1 : BitVec 128) :
    join l a0 a1 &&& join l b0 b1 = join l (a0 &&& b0) (a1 &&& b1) := by
  cases l
  · rfl
  · exact BitVec.and_append

theorem join_not (l : VG.X86_64.VLen) (a0 a1 : BitVec 128) :
    ~~~join l a0 a1 = join l (~~~a0) (~~~a1) := by
  cases l
  · rfl
  · exact BitVec.not_append

theorem join_unpack (l : VG.X86_64.VLen) (lw : Width) (high : Bool) (a0 a1 b0 b1 : BitVec 128) :
    BitVec.unpack lw.bits high (join l a0 a1) (join l b0 b1) =
      join l (BitVec.unpack lw.bits high a0 b0) (BitVec.unpack lw.bits high a1 b1) := by
  cases l
  · rfl
  · exact unpack_append lw high a1 b1 a0 b0 rfl

/-- The VEX register operations with Kraken semantics, sources in VG's order. -/
inductive VexBin (l : VG.X86_64.VLen) (d a b : Xmm) : VG.X86_64.VBinOp → AvxOperation (wide l) → Prop
  | addD : VexBin l d a b .vpaddd (.vpadd .W32 (.avx (v l d)) (.avx (v l a)) (.avx (v l b)))
  | addQ : VexBin l d a b .vpaddq (.vpadd .W64 (.avx (v l d)) (.avx (v l a)) (.avx (v l b)))
  | addW : VexBin l d a b .vpaddw (.vpadd .W16 (.avx (v l d)) (.avx (v l a)) (.avx (v l b)))
  | xor : VexBin l d a b .vpxor (.vpxor (.avx (v l d)) (.avx (v l a)) (.avx (v l b)))
  | or : VexBin l d a b .vpor (.vpor (.avx (v l d)) (.avx (v l a)) (.avx (v l b)))
  | and : VexBin l d a b .vpand (.vpand (.avx (v l d)) (.avx (v l a)) (.avx (v l b)))
  | andn : VexBin l d a b .vpandn (.vpandn (.avx (v l d)) (.avx (v l a)) (.avx (v l b)))
  | bytes : VexBin l d a b .vpshufb (.vpshufb (.avx (v l d)) (.avx (v l a)) (.avx (v l b)))
  | lowD : VexBin l d a b .vpunpckldq (.vpunpckl .W32 (.avx (v l d)) (.avx (v l a)) (.avx (v l b)))
  | highD : VexBin l d a b .vpunpckhdq (.vpunpckh .W32 (.avx (v l d)) (.avx (v l a)) (.avx (v l b)))
  | lowQ : VexBin l d a b .vpunpcklqdq (.vpunpckl .W64 (.avx (v l d)) (.avx (v l a)) (.avx (v l b)))
  | highQ : VexBin l d a b .vpunpckhqdq (.vpunpckh .W64 (.avx (v l d)) (.avx (v l a)) (.avx (v l b)))
  | lowW : VexBin l d a b .vpunpcklwd (.vpunpckl .W16 (.avx (v l d)) (.avx (v l a)) (.avx (v l b)))
  | highW : VexBin l d a b .vpunpckhwd (.vpunpckh .W16 (.avx (v l d)) (.avx (v l a)) (.avx (v l b)))

theorem VexBin.refines {l d a b op j} (form : VexBin l d a b op j) :
    Refines (.vop (.vbin op l d a b)) (.avx .W64 (wide l) j) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.VOp.exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  cases form <;>
    simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
      MachineData.setAvx, h.readV, join_xor, join_or, join_and, join_not, join_shuffle,
      shuffledBytes]
  -- `simp` does not index these lane lemmas, so `rw` applies them.
  all_goals
    first
    | rw [join_packed l _ _ (by decide)]
      first | rw [packedAdd, packedAdd] | rw [packedAddQ, packedAddQ] | rw [packedAddW, packedAddW]
    | rw [join_unpack]
      first
      | rw [unpackLowD, unpackLowD] | rw [unpackHighD, unpackHighD] | rw [unpackLowQ, unpackLowQ]
      | rw [unpackHighQ, unpackHighQ] | rw [unpackLowW, unpackLowW] | rw [unpackHighW, unpackHighW]
    | skip
    exact ⟨trivial, rfl, rfl, h.setV l d _ _⟩

/-- The encoder exchanges the inputs when that saves a VEX prefix byte. -/
def shortVex (a b : Xmm) : Bool := a.ctorIdx < 8 && 8 ≤ b.ctorIdx

open VG.X86_64 (XBinOp) in
theorem paddd_comm (u w : BitVec 128) : XBinOp.paddd.eval u w = XBinOp.paddd.eval w u := by
  simp only [XBinOp.eval, BitVec.add_comm]
open VG.X86_64 (XBinOp) in
theorem paddq_comm (u w : BitVec 128) : XBinOp.paddq.eval u w = XBinOp.paddq.eval w u := by
  simp only [XBinOp.eval, BitVec.add_comm]
open VG.X86_64 (XBinOp) in
theorem paddw_comm (u w : BitVec 128) : XBinOp.paddw.eval u w = XBinOp.paddw.eval w u := by
  simp only [XBinOp.eval, BitVec.add_comm]
open VG.X86_64 (XBinOp) in
theorem pxor_comm (u w : BitVec 128) : XBinOp.pxor.eval u w = XBinOp.pxor.eval w u :=
  BitVec.xor_comm u w
open VG.X86_64 (XBinOp) in
theorem por_comm (u w : BitVec 128) : XBinOp.por.eval u w = XBinOp.por.eval w u :=
  BitVec.or_comm u w
open VG.X86_64 (XBinOp) in
theorem pand_comm (u w : BitVec 128) : XBinOp.pand.eval u w = XBinOp.pand.eval w u :=
  BitVec.and_comm u w

/-- A commutative operation, with its sources in encoded order. -/
theorem VexBin.encoded {l d a b op} (form : ∀ a b, { j // VexBin l d a b op j })
    (comm : ∀ u w, op.sse.eval u w = op.sse.eval w u) :
    Refines (.vop (.vbin op l d a b)) (.avx .W64 (wide l)
      (form (if shortVex a b then b else a) (if shortVex a b then a else b)).val) := by
  -- `form`'s type depends on its arguments, so `rw` rather than `simp` picks the order.
  by_cases swap : shortVex a b
  · have src1 : (if shortVex a b then b else a) = b := by simp only [swap, ↓reduceIte]
    have src2 : (if shortVex a b then a else b) = a := by simp only [swap, ↓reduceIte]
    rw [src1, src2]
    intro s t k h e
    have same : VG.X86_64.exec (.vop (.vbin op l d b a)) s = VG.X86_64.exec (.vop (.vbin op l d a b)) s := by
      simp only [VG.X86_64.exec, VG.X86_64.VOp.exec, comm (s.lane b 0), comm (s.lane b 1)]
    exact (form b a).property.refines h (same.trans e)
  · have src1 : (if shortVex a b then b else a) = a := by
      simp only [swap, Bool.false_eq_true, ↓reduceIte]
    have src2 : (if shortVex a b then a else b) = b := by
      simp only [swap, Bool.false_eq_true, ↓reduceIte]
    rw [src1, src2]
    exact (form a b).property.refines

open VG.X86_64 (XShiftOp)

theorem join_map (l : VG.X86_64.VLen) {lw : LaneWidth} (f : BitVec lw.bits → BitVec lw.bits)
    (h : lw.bits < (wide l).bits) (h₂ : lw.bits < AvxWidth.W128.bits) (lo hi : BitVec 128) :
    BitVec.mapLanes lw f (join l lo hi) h =
      join l (lo.mapLanes lw f h₂) (hi.mapLanes lw f h₂) :=
  join_packed l (fun x _ => f x) h h₂ lo hi 0 0

/-- The VEX logical shifts by an immediate Kraken models. The full
immediate is the count, so counts from the lane width up clear the lane. -/
inductive VexShift (l : VG.X86_64.VLen) (d r : Xmm) (n : BitVec 8) : XShiftOp → AvxOperation (wide l) → Prop
  | leftD : VexShift l d r n .pslld (.vpsll .W32 (.avx (v l d)) (.avx (v l r)) (.imm8 (imm8 n)))
  | rightD : VexShift l d r n .psrld (.vpsrl .W32 (.avx (v l d)) (.avx (v l r)) (.imm8 (imm8 n)))
  | leftQ : VexShift l d r n .psllq (.vpsll .W64 (.avx (v l d)) (.avx (v l r)) (.imm8 (imm8 n)))
  | rightQ : VexShift l d r n .psrlq (.vpsrl .W64 (.avx (v l d)) (.avx (v l r)) (.imm8 (imm8 n)))
  | leftW : VexShift l d r n .psllw (.vpsll .W16 (.avx (v l d)) (.avx (v l r)) (.imm8 (imm8 n)))
  | rightW : VexShift l d r n .psrlw (.vpsrl .W16 (.avx (v l d)) (.avx (v l r)) (.imm8 (imm8 n)))

theorem VexShift.refines {l d r n op j} (form : VexShift l d r n op j) :
    Refines (.vop (.vshift op l d r n)) (.avx .W64 (wide l) j) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.VOp.exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  cases form <;>
    simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
      AvxShiftCount.interp, MachineData.setAvx, h.readV, imm8_bits]
  all_goals
    rw [join_map l _ _ (by decide)]
    first
    | rw [shiftLeftD, shiftLeftD] | rw [shiftRightD, shiftRightD] | rw [shiftLeftQ, shiftLeftQ]
    | rw [shiftRightQ, shiftRightQ] | rw [shiftLeftW, shiftLeftW] | rw [shiftRightW, shiftRightW]
    exact ⟨trivial, rfl, rfl, h.setV l d _ _⟩

/-- `vprorq` on EVEX.128 and EVEX.256 (AVX512VL). -/
theorem vprorq (l : VG.X86_64.VLen) (d r : Xmm) (n : BitVec 8) :
    Refines (.vop (.vprorq l d r n))
      (.avx .W64 (wide l) (.vpror .W64 (.avx (v l d)) (.avx (v l r)) (imm8 n))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.VOp.exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvx, h.readV, imm8_bits]
  rw [join_map l _ _ (by decide), rotateQwords, rotateQwords]
  exact ⟨trivial, rfl, rfl, h.setV l d _ _⟩

/-- EVEX.128 and EVEX.256 (AVX512VL). The destination is also the first input. -/
theorem vpternlogd (l : VG.X86_64.VLen) (d a b : Xmm) (n : BitVec 8) :
    Refines (.vop (.vpternlogd l d a b n))
      (.avx .W64 (wide l) (.vpternlogd (.avx (v l d)) (.avx (v l a)) (.avx (v l b)) (imm8 n))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.VOp.exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvx, h.readV, imm8_bits, join_ternary, ternlog_eq]
  exact ⟨trivial, rfl, rfl, h.setV l d _ _⟩

private theorem pack128 (lo hi : BitVec 128) : BitVec.ofBitVec128x2 (lo, hi) = hi ++ lo := by
  change (0#256 ||| lo.setWidth 256 <<< (128 * 0)) ||| hi.setWidth 256 <<< (128 * 1) = _
  simp only [Nat.reduceMul, BitVec.shiftLeft_zero, BitVec.zero_or]
  rw [BitVec.or_comm, ← BitVec.setWidth_append_eq_shiftLeft_setWidth_or, BitVec.setWidth_eq]

/-- Kraken names the halves through its lane tuples. -/
private theorem halves (x : BitVec 256) :
    x.toBitVec128x2 = (x.extractLsb' 0 128, x.extractLsb' 128 128) := rfl

private theorem permute2_append (a b : Nat → BitVec 128) (n : BitVec 8) :
    (a 1 ++ a 0).permute2Halves (b 1 ++ b 0) n =
      VG.X86_64.perm2Lanes a b n 1 ++ VG.X86_64.perm2Lanes a b n 0 := by
  have low (u w : BitVec 128) : (w ++ u).extractLsb' 0 128 = u :=
    BitVec.extractLsb'_append_eq_right
  have high (u w : BitVec 128) : (w ++ u).extractLsb' 128 128 = w :=
    BitVec.extractLsb'_append_eq_left
  have clear (j : Nat) : (n.extractLsb' j 4).getLsbD 3 = n.getLsbD (j + 3) := by simp
  have sel (j : Nat) : (n.extractLsb' j 4).extractLsb' 0 2 = n.extractLsb' j 2 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', Nat.zero_add]
    simp [hi, show i < 4 by omega]
  unfold BitVec.permute2Halves
  rw [halves, halves, low, high, low, high]
  dsimp only
  rw [pack128, clear, clear, sel, sel]
  unfold VG.X86_64.perm2Lanes
  simp only [Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.reduceAdd]
  have pick (c : BitVec 2) : (match c.toNat with | 0 => a 0 | 1 => a 1 | 2 => b 0 | _ => b 1) =
      if c.toNat < 2 then a (c.toNat % 2) else b (c.toNat % 2) := by
    have bound : c.toNat < 4 := c.isLt
    generalize c.toNat = m at bound ⊢
    obtain rfl | rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    all_goals rfl
  rw [← pick, ← pick]
  rfl

theorem permute2_join (a b : Nat → BitVec 128) (n : BitVec 8) :
    (join .l256 (a 0) (a 1)).permute2Halves (join .l256 (b 0) (b 1)) n =
      join .l256 (VG.X86_64.perm2Lanes a b n 0) (VG.X86_64.perm2Lanes a b n 1) :=
  permute2_append a b n

/-- Each immediate nibble selects one of the four source lanes or zero. -/
theorem vperm2i128 (d a b : Xmm) (n : BitVec 8) : Refines (.vop (.vperm2i128 d a b n))
    (.avx .W64 .W256 (.vperm2i128 (.avx (y d)) (.avx (y a)) (.avx (y b)) (imm8 n))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.VOp.exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  have ra := h.readV .l256 a
  have rb := h.readV .l256 b
  dsimp only [v] at ra rb
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvx, imm8_bits, ra, rb]
  have w := h.setV .l256 d (VG.X86_64.perm2Lanes (s.lane a) (s.lane b) n 0)
    (VG.X86_64.perm2Lanes (s.lane a) (s.lane b) n 1)
  rw [← permute2_join] at w
  exact ⟨trivial, rfl, rfl, w⟩

/-- `vmovq xmm, r64` (VEX.128.66.0F.W1 6E). -/
theorem vmovq (d : Xmm) (r : Gpr) : Refines (.vop (.vmovq d r))
    (.avx .W64 .W128 (.vmovIn .W64 (x d) (.reg (g r)))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.VOp.exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, RegOrMem.interp, h.read64]
  have low : (0 : BitVec 64) ++ s.gpr r = (s.gpr r).setWidth 128 := by
    rw [BitVec.setWidth_eq_append (by decide)]; rfl
  rw [low]
  exact ⟨trivial, rfl, rfl, h.setV .l128 d _ 0⟩

end Rind.X86_64.Ground
