module
public import Rind.X86_64.Kraken.Vex

/-!
# Unmasked EVEX forms Kraken models

VG applies each 512-bit operation to the four 128-bit lanes of the
register. Kraken applies it to the whole register.
-/

@[expose] public section
namespace Rind.X86_64.Ground

open VG.X86_64 (VReg)

/-- An EVEX register in Kraken's numbering. -/
def vreg : VReg → RegMm
  | .lo r => vec r
  | .hi r => high r

variable {s : Cpu} {k : MachineData}

theorem Related.readVy (h : Related s k) (r : VReg) :
    k.zmms.get (.ymm (vreg r)) = s.vy r := by
  cases r with
  | lo r => exact h.readY r
  | hi r =>
    change BitVec.extractLsb' 0 256 (k.zmms.get512 (high r)) = _
    rw [h.upper]
    change BitVec.extractLsb' 0 256 (s.zmmHiH r ++ s.ymmH r) = s.ymmH r
    exact BitVec.extractLsb'_append_eq_right

private theorem low_after_high (z : RegZmms) (r : VG.X86_64.HReg) (a : Xmm) (v : BitVec 512) :
    (z.set512 (high r) v).get512 (vec a) = z.get512 (vec a) := by
  cases r <;> cases a <;> rfl

private theorem high_after_high (z : RegZmms) (r a : VG.X86_64.HReg) (v : BitVec 512) :
    (z.set512 (high r) v).get512 (high a) =
      if a = r then v else z.get512 (high a) := by
  cases r <;> cases a <;> rfl

set_option exponentiation.threshold 512 in
theorem Related.setVy (h : Related s k) (r : VReg) (v : BitVec 256) :
    Related (s.setVy r v) (k.setAvxReg (.ymm (vreg r)) v) := by
  cases r with
  | lo r =>
    have w := h.writeV r (v.extractLsb' 0 128) (v.extractLsb' 128 128) .l256
    dsimp only at w
    rw [BitVec.extractLsb'_append_extractLsb'] at w
    exact w
  | hi r =>
    refine { h with zmm := fun a => ?_, upper := fun a => ?_ }
    · change (k.zmms.set512 (high r) _).get512 (vec a) = _
      rw [low_after_high, h.zmm]
      rfl
    · change (k.zmms.set512 (high r) _).get512 (high a) = _
      rw [high_after_high, h.upper]
      simp only [VG.X86_64.State.setVy]
      split
      · exact BitVec.setWidth_eq_append (by decide)
      · rfl

/-- VMOVQ clears the same upper bits via VG's YMM write and Kraken's XMM write. -/
private theorem Related.setQ (h : Related s k) (d : VReg) (q : BitVec 64) :
    Related (s.setVy d ((0 : BitVec 192) ++ q))
      (k.setAvxReg (.xmm (vreg d)) (q.zeroExtend 128)) := by
  have w := h.setVy d (q.setWidth 256)
  have eq : q.setWidth 256 = (0 : BitVec 192) ++ q := BitVec.setWidth_eq_append (by decide)
  rw [← eq]
  simp (disch := decide) only [MachineData.setAvxReg, RegZmms.set, BitVec.zeroExtend,
    BitVec.setWidth_setWidth] at w ⊢
  exact w

/-- VMOVQ from a general-purpose register, using EVEX for high destinations. -/
theorem evmovq (d : VReg) (r : Gpr) : Refines (.eop (.vmovq d r))
    (.avx .W64 .W128 (.vmovIn .W64 (.xmm (vreg d)) (.reg (g r)))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.EOp.exec, Option.some.injEq] at e
  subst t
  refine ⟨?_, ?_, ?_⟩
  · cases d <;> rfl
  · cases d <;> rfl
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, RegOrMem.interp, h.read64]
  exact ⟨trivial, rfl, rfl, h.setQ d _⟩

/-- VMOVQ between XMM registers, including an in-place clearing of the upper bits. -/
theorem vmovqx (d r : VReg) : Refines (.eop (.vmovqx d r))
    (.avx .W64 .W128 (.vmovq (.xmm (vreg d)) (.xmm (vreg r)))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.EOp.exec, Option.some.injEq] at e
  subst t
  refine ⟨?_, ?_, ?_⟩
  · cases d <;> rfl
  · cases d <;> rfl
  intro _ p
  have low : (k.zmms.get (.xmm (vreg r))).take 64 = VG.X86_64.qword256 (s.vy r) 0 := by
    rw [← h.readVy]
    simp (disch := decide) only [RegZmms.get, AvxReg.base, VG.X86_64.qword256,
      BitVec.take, Nat.mul_zero, BitVec.extractLsb'_extractLsb'_of_le]
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, low]
  exact ⟨trivial, rfl, rfl, h.setQ d _⟩

theorem vmovdqa64 (d r : VReg) : Refines (.eop (.vmovdqa64 d r))
    (.avx .W64 .W256 (.vmovdqa (.avx (.ymm (vreg d))) (.avx (.ymm (vreg r))))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.EOp.exec, Option.some.injEq] at e
  subst t
  refine ⟨?_, ?_, ?_⟩
  · cases d <;> cases r <;> rfl
  · cases d <;> rfl
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvx, h.readVy]
  exact ⟨trivial, rfl, rfl, h.setVy d _⟩

abbrev z (r : Xmm) := AvxReg.zmm (vec r)

/-- A 512-bit value from its four 128-bit lanes, lowest first. -/
abbrev quad (l0 l1 l2 l3 : BitVec 128) : BitVec 512 := (l3 ++ l2) ++ (l1 ++ l0)

variable {s : Cpu} {k : MachineData}

theorem Related.readZ (h : Related s k) (r : Xmm) : k.zmms.get (z r) = s.zmm r := by
  simp [RegZmms.get, AvxReg.base, h.zmm, BitVec.take]

theorem zmm_quad (s : Cpu) (r : Xmm) :
    s.zmm r = quad (s.zlane r 0) (s.zlane r 1) (s.zlane r 2) (s.zlane r 3) := by
  simp only [VG.X86_64.State.zmm, VG.X86_64.State.ymm, VG.X86_64.State.zlane,
    VG.X86_64.State.lane, ↓reduceIte, Nat.reduceLT, Nat.reduceSub, Nat.reduceMul, Nat.one_ne_zero, quad]
  rw [BitVec.extractLsb'_append_extractLsb' (w := 128) (len := 128)]

theorem quad_extract (v : BitVec 512) :
    quad (v.extractLsb' 0 128) (v.extractLsb' 128 128) (v.extractLsb' 256 128)
      (v.extractLsb' 384 128) = v := by
  rw [quad, BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  simp

theorem Related.setZ (h : Related s k) (r : Xmm) (l0 l1 l2 l3 : BitVec 128) :
    Related (s.setZ r l0 l1 l2 l3) (k.setAvxReg (z r) (quad l0 l1 l2 l3)) := by
  have low (a : Xmm) (v : BitVec 512) :
      (k.zmms.set512 (vec r) v).get512 (vec a) =
        if a = r then v else k.zmms.get512 (vec a) := by
    cases r <;> cases a <;> rfl
  have upper (a : VG.X86_64.HReg) (v : BitVec 512) :
      (k.zmms.set512 (vec r) v).get512 (high a) = k.zmms.get512 (high a) := by
    cases r <;> cases a <;> rfl
  refine { h with zmm := fun a => ?_, upper := fun a => ?_ }
  · change (k.zmms.set512 (vec r) _).get512 (vec a) = _
    simp only [low, h.zmm, VG.X86_64.State.zmm, VG.X86_64.State.ymm, VG.X86_64.State.setZ]
    split <;> rfl
  · change (k.zmms.set512 (vec r) _).get512 (high a) = _
    simp only [upper, h.upper, VG.X86_64.State.setZ]

theorem Related.readVz (h : Related s k) (r : VReg) :
    k.zmms.get (.zmm (vreg r)) = quad (s.vz r 0) (s.vz r 1) (s.vz r 2) (s.vz r 3) := by
  cases r with
  | lo r => exact (h.readZ r).trans (zmm_quad s r)
  | hi r =>
    change BitVec.extractLsb' 0 512 (k.zmms.get512 (high r)) = _
    rw [h.upper]
    change BitVec.extractLsb' 0 512 (s.zmmHiH r ++ s.ymmH r) = _
    simp only [VG.X86_64.State.vz, VG.X86_64.State.zlaneH, quad, ↓reduceIte,
      Nat.reduceLT, Nat.reduceSub, Nat.reduceMul]
    rw [BitVec.extractLsb'_eq_self]
    rw [BitVec.extractLsb'_append_extractLsb', BitVec.extractLsb'_append_extractLsb']

set_option exponentiation.threshold 512 in
theorem quad_append (l0 l1 l2 l3 : BitVec 128) :
    quad l0 l1 l2 l3 = l3 ++ l2 ++ l1 ++ l0 := by
  simp only [quad, BitVec.append_assoc', BitVec.cast_eq]

set_option exponentiation.threshold 512 in
theorem Related.setVz (h : Related s k) (r : VReg) (l0 l1 l2 l3 : BitVec 128) :
    Related (s.setVz r l0 l1 l2 l3) (k.setAvxReg (.zmm (vreg r)) (quad l0 l1 l2 l3)) := by
  cases r with
  | lo r => exact h.setZ r l0 l1 l2 l3
  | hi r =>
    refine { h with zmm := fun a => ?_, upper := fun a => ?_ }
    · change (k.zmms.set512 (high r) _).get512 (vec a) = _
      rw [low_after_high, h.zmm]
      rfl
    · change (k.zmms.set512 (high r) _).get512 (high a) = _
      rw [high_after_high, h.upper]
      simp only [VG.X86_64.State.setVz, VG.X86_64.State.setZH]
      split <;> rfl

set_option exponentiation.threshold 512 in
theorem Related.setVzWhole (h : Related s k) (r : VReg) (v : BitVec 512) :
    Related (s.setVz r (v.extractLsb' 0 128) (v.extractLsb' 128 128)
      (v.extractLsb' 256 128) (v.extractLsb' 384 128)) (k.setAvxReg (.zmm (vreg r)) v) := by
  have w := h.setVz r (v.extractLsb' 0 128) (v.extractLsb' 128 128)
    (v.extractLsb' 256 128) (v.extractLsb' 384 128)
  rw [quad_extract] at w
  exact w

/-- Unmasked EVEX.512 VMOVDQA64 copies all four lanes. -/
theorem vmovdqa64Z (d r : VReg) : Refines (.e5op (.vmovdqa64 d r))
    (.avx .W64 .W512 (.vmovdqa (.avx (.zmm (vreg d))) (.avx (.zmm (vreg r))))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.E5Op.exec, Option.some.injEq] at e
  subst t
  refine ⟨?_, ?_, ?_⟩
  · cases d <;> rfl
  · cases d <;> rfl
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvx, h.readVz]
  exact ⟨trivial, rfl, rfl, h.setVz d _ _ _ _⟩

/-- VG's low-register ZOp copy executes the same step as E5Op. -/
theorem zmovdqa64 (d r : Xmm) : Refines (.zop (.vmovdqa64 d r))
    (.avx .W64 .W512 (.vmovdqa (.avx (z d)) (.avx (z r)))) :=
  vmovdqa64Z (.lo d) (.lo r)

set_option exponentiation.threshold 512 in
/-- Kraken inserts one 256-bit half, which replaces two consecutive VG lanes. -/
theorem quad_insert (a : Nat → BitVec 128) (b : BitVec 256) (n : BitVec 8) :
    (BitVec.ofLanes 512 256 fun i =>
      if i == n.toNat % 2 then b else (quad (a 0) (a 1) (a 2) (a 3)).lane 256 i) =
    let f := VG.X86_64.insert64x4 a b n
    quad (f 0) (f 1) (f 2) (f 3) := by
  have halves (f : Nat → BitVec 256) : BitVec.ofLanes 512 256 f = f 1 ++ f 0 := by
    simp only [BitVec.ofLanes, show List.range (512 / 256) = [0, 1] by decide,
      List.foldl_cons, List.foldl_nil, Nat.reduceMul, BitVec.shiftLeft_zero, BitVec.zero_or]
    rw [BitVec.or_comm, ← BitVec.setWidth_append_eq_shiftLeft_setWidth_or, BitVec.setWidth_eq]
  rw [halves]
  rcases Nat.mod_two_eq_zero_or_one n.toNat with h | h <;>
    simp only [VG.X86_64.insert64x4, VG.X86_64.lane256, ← BitVec.testBit_toNat, Nat.testBit_zero,
      h, quad, BitVec.lane, Nat.reduceMul, Nat.reduceSub, Nat.reduceLT, Nat.reduceEqDiff,
      Nat.reduceBEq, Bool.false_eq_true, decide_true, decide_false, ↓reduceIte,
      BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left,
      BitVec.extractLsb'_append_extractLsb']

/-- Unmasked EVEX.512 VINSERTI64X4 with a register source. -/
theorem vinserti64x4 (d a b : VReg) (n : BitVec 8) : Refines (.e5op (.vinserti64x4 d a b n))
    (.avx .W64 .W512 (.vinserti64x4 (.avx (.zmm (vreg d))) (.avx (.zmm (vreg a)))
      (.avx (.ymm (vreg b))) (imm8 n))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.E5Op.exec, Option.some.injEq] at e
  subst t
  refine ⟨?_, ?_, ?_⟩
  · cases d <;> rfl
  · cases d <;> rfl
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvx, h.readVy, h.readVz, imm8_bits, quad_insert (s.vz a)]
  exact ⟨trivial, rfl, rfl, h.setVz d _ _ _ _⟩

theorem quad_packed {lw : LaneWidth} (op : BitVec lw.bits → BitVec lw.bits → BitVec lw.bits)
    (h₁ : lw.bits < AvxWidth.W512.bits) (h₂ : lw.bits < AvxWidth.W256.bits)
    (h₃ : lw.bits < AvxWidth.W128.bits) (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 128) :
    BitVec.packedBinOp lw op (quad a0 a1 a2 a3) (quad b0 b1 b2 b3) h₁ =
      quad (BitVec.packedBinOp lw op a0 b0 h₃) (BitVec.packedBinOp lw op a1 b1 h₃)
        (BitVec.packedBinOp lw op a2 b2 h₃) (BitVec.packedBinOp lw op a3 b3 h₃) := by
  have half := packed_append (sw := .W512) (sw' := .W256) rfl op h₁ h₂
    (a3 ++ a2) (a1 ++ a0) (b3 ++ b2) (b1 ++ b0)
  have hi := packed_append (sw := .W256) (sw' := .W128) rfl op h₂ h₃ a3 a2 b3 b2
  have lo := packed_append (sw := .W256) (sw' := .W128) rfl op h₂ h₃ a1 a0 b1 b0
  simp only [BitVec.cast_eq] at half hi lo
  rw [half, hi, lo]

theorem quad_shuffle (a0 a1 a2 a3 m0 m1 m2 m3 : BitVec 128) :
    (quad a0 a1 a2 a3).shuffleBytes (quad m0 m1 m2 m3) =
      quad (a0.shuffleBytes m0) (a1.shuffleBytes m1) (a2.shuffleBytes m2) (a3.shuffleBytes m3) := by
  rw [quad, quad, shuffle_append _ _ _ _ rfl, shuffle_append _ _ _ _ rfl,
    shuffle_append _ _ _ _ rfl]

theorem quad_ternary (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : BitVec 128) (imm : BitVec 8) :
    BitVec.ternaryLogic (quad a0 a1 a2 a3) (quad b0 b1 b2 b3) (quad c0 c1 c2 c3) imm =
      quad (BitVec.ternaryLogic a0 b0 c0 imm) (BitVec.ternaryLogic a1 b1 c1 imm)
        (BitVec.ternaryLogic a2 b2 c2 imm) (BitVec.ternaryLogic a3 b3 c3 imm) := by
  rw [quad, quad, quad, ternary_append, ternary_append, ternary_append]

theorem quad_map {lw : LaneWidth} (f : BitVec lw.bits → BitVec lw.bits)
    (h₁ : lw.bits < AvxWidth.W512.bits) (h₂ : lw.bits < AvxWidth.W256.bits)
    (h₃ : lw.bits < AvxWidth.W128.bits) (a0 a1 a2 a3 : BitVec 128) :
    BitVec.mapLanes lw f (quad a0 a1 a2 a3) h₁ =
      quad (a0.mapLanes lw f h₃) (a1.mapLanes lw f h₃) (a2.mapLanes lw f h₃) (a3.mapLanes lw f h₃) :=
  quad_packed (fun x _ => f x) h₁ h₂ h₃ a0 a1 a2 a3 0 0 0 0

theorem quad_unpack (lw : Width) (high : Bool) (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 128) :
    BitVec.unpack lw.bits high (quad a0 a1 a2 a3) (quad b0 b1 b2 b3) =
      quad (BitVec.unpack lw.bits high a0 b0) (BitVec.unpack lw.bits high a1 b1)
        (BitVec.unpack lw.bits high a2 b2) (BitVec.unpack lw.bits high a3 b3) := by
  rw [quad, quad, unpack_append _ _ _ _ _ _ rfl, unpack_append _ _ _ _ _ _ rfl,
    unpack_append _ _ _ _ _ _ rfl]

abbrev zv (r : VReg) := AvxReg.zmm (vreg r)

/-- The EVEX.512 operations on all 32 registers with Kraken semantics. -/
inductive ZBin (d a b : VReg) : VG.X86_64.ZBinOp → AvxOperation .W512 → Prop
  | addD : ZBin d a b .vpaddd (.vpadd .W32 (.avx (zv d)) (.avx (zv a)) (.avx (zv b)))
  | addQ : ZBin d a b .vpaddq (.vpadd .W64 (.avx (zv d)) (.avx (zv a)) (.avx (zv b)))
  | addW : ZBin d a b .vpaddw (.vpadd .W16 (.avx (zv d)) (.avx (zv a)) (.avx (zv b)))
  | bytes : ZBin d a b .vpshufb (.vpshufb (.avx (zv d)) (.avx (zv a)) (.avx (zv b)))
  | lowD : ZBin d a b .vpunpckldq (.vpunpckl .W32 (.avx (zv d)) (.avx (zv a)) (.avx (zv b)))
  | highD : ZBin d a b .vpunpckhdq (.vpunpckh .W32 (.avx (zv d)) (.avx (zv a)) (.avx (zv b)))
  | lowQ : ZBin d a b .vpunpcklqdq (.vpunpckl .W64 (.avx (zv d)) (.avx (zv a)) (.avx (zv b)))
  | highQ : ZBin d a b .vpunpckhqdq (.vpunpckh .W64 (.avx (zv d)) (.avx (zv a)) (.avx (zv b)))

theorem ZBin.step {d a b op j} (form : ZBin d a b op j) (h : Related s k) :
    let f (i : Nat) := op.sse.eval (s.vz a i) (s.vz b i)
    Step (.avx .W64 .W512 j) k (s.setVz d (f 0) (f 1) (f 2) (f 3)) := by
  intro _ _ p
  cases form <;>
    simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
      MachineData.setAvx, h.readVz, quad_shuffle, shuffledBytes]
  -- `simp` does not index these lane lemmas, so `rw` applies them.
  all_goals
    first
    | rw [quad_packed _ _ (by decide) (by decide)]
      first
      | rw [packedAdd, packedAdd, packedAdd, packedAdd]
      | rw [packedAddQ, packedAddQ, packedAddQ, packedAddQ]
      | rw [packedAddW, packedAddW, packedAddW, packedAddW]
    | rw [quad_unpack]
      first
      | rw [unpackLowD, unpackLowD, unpackLowD, unpackLowD]
      | rw [unpackHighD, unpackHighD, unpackHighD, unpackHighD]
      | rw [unpackLowQ, unpackLowQ, unpackLowQ, unpackLowQ]
      | rw [unpackHighQ, unpackHighQ, unpackHighQ, unpackHighQ]
    | skip
    exact ⟨trivial, rfl, rfl, h.setVz d _ _ _ _⟩

private theorem setVz_frame (s : Cpu) (d : VReg) (l0 l1 l2 l3 : BitVec 128) :
    let t := s.setVz d l0 l1 l2 l3
    (t.mem, t.rd, t.wr) = (s.mem, s.rd, s.wr) ∧ t.mxcsr = s.mxcsr := by
  cases d <;> exact ⟨rfl, rfl⟩

theorem ZBin.zop {d a b : Xmm} {op j} (form : ZBin (.lo d) (.lo a) (.lo b) op j) :
    Refines (.zop (.zbin op d a b)) (.avx .W64 .W512 j) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.ZOp.exec, Option.some.injEq] at e
  subst t
  exact ⟨rfl, rfl, form.step h⟩

/-- VG names the AES keys in `zmm16`–`zmm31` with a separate operation type. -/
theorem ZBin.zopH {d a : Xmm} {b : VG.X86_64.HReg} {op' op j} (same : op'.sse = op.sse)
    (form : ZBin (.lo d) (.lo a) (.hi b) op j) :
    Refines (.zop (.zbinH op' d a b)) (.avx .W64 .W512 j) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.ZOp.exec, Option.some.injEq, same] at e
  subst t
  exact ⟨rfl, rfl, form.step h⟩

theorem ZBin.e5op {d a b : VReg} {op' op j} (same : op'.sse = op.sse) (form : ZBin d a b op j) :
    Refines (.e5op (.bin op' d a b)) (.avx .W64 .W512 j) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.E5Op.exec, Option.some.injEq, same] at e
  subst t
  exact ⟨(setVz_frame ..).1, (setVz_frame ..).2, form.step h⟩

theorem ZBin.zv {d a b : VReg} {op j} (form : ZBin d a b op j) :
    RindRefines (.zv (.bin op d a b)) (.avx .W64 .W512 j) := by
  intro s t k h e
  simp only [exec, ZVOp.exec, Option.some.injEq] at e
  subst t
  exact ⟨rfl, rfl, (setVz_frame ..).1, (setVz_frame ..).2, form.step h⟩

/-- `vpsllq` and `vpsrlq` by an immediate (EVEX.512.66.0F.W1 73 /6 and /2). -/
inductive ZShift : VG.X86_64.ZShiftOp →
    (AvxDst .W512 → AvxRegOrMem .W512 → AvxShiftCount → AvxOperation .W512) → Prop
  | left : ZShift .vpsllq (.vpsll .W64)
  | right : ZShift .vpsrlq (.vpsrl .W64)

theorem ZShift.refines {op f} (form : ZShift op f) (d r : Xmm) (n : BitVec 8) :
    Refines (.zop (.vshift op d r n)) (.avx .W64 .W512 (f (.avx (z d)) (.avx (z r)) (.imm8 (imm8 n)))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.ZOp.exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  cases form <;>
    simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
      AvxShiftCount.interp, MachineData.setAvx, h.readZ, zmm_quad, imm8_bits]
  all_goals
    rw [quad_map _ _ (by decide) (by decide)]
    first
    | rw [shiftLeftQ, shiftLeftQ, shiftLeftQ, shiftLeftQ]
    | rw [shiftRightQ, shiftRightQ, shiftRightQ, shiftRightQ]
    exact ⟨trivial, rfl, rfl, h.setZ d _ _ _ _⟩

/-- `vprorq zmm, zmm, imm8` (EVEX.512.66.0F.W1 72 /0). -/
theorem zprorq (d r : Xmm) (n : BitVec 8) : Refines (.zop (.vprorq d r n))
    (.avx .W64 .W512 (.vpror .W64 (.avx (z d)) (.avx (z r)) (imm8 n))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.ZOp.exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvx, h.readZ, zmm_quad, imm8_bits]
  rw [quad_map _ _ (by decide) (by decide), rotateQwords, rotateQwords, rotateQwords, rotateQwords]
  exact ⟨trivial, rfl, rfl, h.setZ d _ _ _ _⟩

theorem ZShift.e5refines {op f} (form : ZShift op f) (d r : VReg) (n : BitVec 8) :
    Refines (.e5op (.shift op d r n))
      (.avx .W64 .W512 (f (.avx (.zmm (vreg d))) (.avx (.zmm (vreg r))) (.imm8 (imm8 n)))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.E5Op.exec, Option.some.injEq] at e
  subst t
  refine ⟨?_, ?_, ?_⟩
  · cases d <;> rfl
  · cases d <;> rfl
  intro _ p
  cases form <;>
    simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
      AvxShiftCount.interp, MachineData.setAvx, h.readVz, imm8_bits]
  all_goals
    rw [quad_map _ _ (by decide) (by decide)]
    first
    | rw [shiftLeftQ, shiftLeftQ, shiftLeftQ, shiftLeftQ]
    | rw [shiftRightQ, shiftRightQ, shiftRightQ, shiftRightQ]
    exact ⟨trivial, rfl, rfl, h.setVz d _ _ _ _⟩

/-- `vprorq zmm, zmm, imm8` on all 32 registers. -/
theorem e5prorq (d r : VReg) (n : BitVec 8) : Refines (.e5op (.vprorq d r n))
    (.avx .W64 .W512 (.vpror .W64 (.avx (.zmm (vreg d))) (.avx (.zmm (vreg r))) (imm8 n))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.E5Op.exec, Option.some.injEq] at e
  subst t
  refine ⟨?_, ?_, ?_⟩
  · cases d <;> rfl
  · cases d <;> rfl
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvx, h.readVz, imm8_bits]
  rw [quad_map _ _ (by decide) (by decide), rotateQwords, rotateQwords, rotateQwords, rotateQwords]
  exact ⟨trivial, rfl, rfl, h.setVz d _ _ _ _⟩

/-- A 256-bit value from VG's two 128-bit lanes. -/
theorem lanes_join (x : BitVec 256) :
    join .l256 (VG.X86_64.lane256 x 0) (VG.X86_64.lane256 x 1) = x :=
  BitVec.extractLsb'_append_extractLsb'

theorem packed256 {lw : LaneWidth} (op : BitVec lw.bits → BitVec lw.bits → BitVec lw.bits)
    (h₁ : lw.bits < AvxWidth.W256.bits) (h₂ : lw.bits < AvxWidth.W128.bits) (a b : BitVec 256) :
    BitVec.packedBinOp lw op a b h₁ = join .l256
      (BitVec.packedBinOp lw op (VG.X86_64.lane256 a 0) (VG.X86_64.lane256 b 0) h₂)
      (BitVec.packedBinOp lw op (VG.X86_64.lane256 a 1) (VG.X86_64.lane256 b 1) h₂) := by
  conv => lhs; rw [← lanes_join a, ← lanes_join b]
  exact join_packed .l256 op h₁ h₂ _ _ _ _

theorem shuffle256 (a m : BitVec 256) :
    a.shuffleBytes m = join .l256
      ((VG.X86_64.lane256 a 0).shuffleBytes (VG.X86_64.lane256 m 0))
      ((VG.X86_64.lane256 a 1).shuffleBytes (VG.X86_64.lane256 m 1)) := by
  conv => lhs; rw [← lanes_join a, ← lanes_join m]
  exact join_shuffle .l256 _ _ _ _

theorem map256 {lw : LaneWidth} (f : BitVec lw.bits → BitVec lw.bits)
    (h₁ : lw.bits < AvxWidth.W256.bits) (h₂ : lw.bits < AvxWidth.W128.bits) (a : BitVec 256) :
    BitVec.mapLanes lw f a h₁ = join .l256
      ((VG.X86_64.lane256 a 0).mapLanes lw f h₂) ((VG.X86_64.lane256 a 1).mapLanes lw f h₂) := by
  conv => lhs; rw [← lanes_join a]
  exact join_map .l256 f h₁ h₂ _ _

/-- The EVEX.256 operations on all 32 registers with Kraken semantics, sources
in VG's order. -/
inductive EBin (d a b : VReg) : VG.X86_64.EBinOp → AvxOperation .W256 → Prop
  | addQ : EBin d a b .vpaddq
      (.vpadd .W64 (.avx (.ymm (vreg d))) (.avx (.ymm (vreg a))) (.avx (.ymm (vreg b))))
  | bytes : EBin d a b .vpshufb
      (.vpshufb (.avx (.ymm (vreg d))) (.avx (.ymm (vreg a))) (.avx (.ymm (vreg b))))

theorem EBin.refines {d a b op j} (form : EBin d a b op j) :
    Refines (.eop (.bin op d a b)) (.avx .W64 .W256 j) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.EOp.exec, Option.some.injEq] at e
  subst t
  refine ⟨?_, ?_, ?_⟩
  · cases d <;> rfl
  · cases d <;> rfl
  intro _ p
  cases form <;>
    simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
      MachineData.setAvx, h.readVy, shuffle256, shuffledBytes]
  all_goals
    try rw [packed256 _ _ (by decide), packedAddQ, packedAddQ]
    exact ⟨trivial, rfl, rfl, h.setVy d _⟩

/-- The encoder uses VEX when every operand is in `ymm0`–`ymm15`, and then
exchanges commutative sources as `shortVex` says. -/
def shortEvex : VReg → VReg → VReg → Bool
  | .lo _, .lo a, .lo b => shortVex a b
  | _, _, _ => false

/-- A commutative EVEX.256 operation, with its sources in encoded order. -/
theorem EBin.encoded {d a b op} (form : ∀ a b, { j // EBin d a b op j })
    (comm : ∀ u w, op.sse.eval u w = op.sse.eval w u) :
    Refines (.eop (.bin op d a b)) (.avx .W64 .W256
      (form (if shortEvex d a b then b else a) (if shortEvex d a b then a else b)).val) := by
  by_cases swap : shortEvex d a b
  · have src1 : (if shortEvex d a b then b else a) = b := by simp only [swap, ↓reduceIte]
    have src2 : (if shortEvex d a b then a else b) = a := by simp only [swap, ↓reduceIte]
    rw [src1, src2]
    intro s t k h e
    have same : VG.X86_64.exec (.eop (.bin op d b a)) s = VG.X86_64.exec (.eop (.bin op d a b)) s := by
      simp only [VG.X86_64.exec, VG.X86_64.EOp.exec, VG.X86_64.lanes256,
        comm (VG.X86_64.lane256 (s.vy b) 0), comm (VG.X86_64.lane256 (s.vy b) 1)]
    exact (form b a).property.refines h (same.trans e)
  · have src1 : (if shortEvex d a b then b else a) = a := by
      simp only [swap, Bool.false_eq_true, ↓reduceIte]
    have src2 : (if shortEvex d a b then a else b) = b := by
      simp only [swap, Bool.false_eq_true, ↓reduceIte]
    rw [src1, src2]
    exact (form a b).property.refines

/-- `vpsllq` and `vpsrlq ymm, ymm, imm8`, VEX or EVEX. -/
inductive EShift : VG.X86_64.ZShiftOp →
    (AvxDst .W256 → AvxRegOrMem .W256 → AvxShiftCount → AvxOperation .W256) → Prop
  | left : EShift .vpsllq (.vpsll .W64)
  | right : EShift .vpsrlq (.vpsrl .W64)

theorem EShift.refines {op f} (form : EShift op f) (d r : VReg) (n : BitVec 8) :
    Refines (.eop (.shift op d r n))
      (.avx .W64 .W256 (f (.avx (.ymm (vreg d))) (.avx (.ymm (vreg r))) (.imm8 (imm8 n)))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.EOp.exec, Option.some.injEq] at e
  subst t
  refine ⟨?_, ?_, ?_⟩
  · cases d <;> rfl
  · cases d <;> rfl
  intro _ p
  cases form <;>
    simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
      AvxShiftCount.interp, MachineData.setAvx, h.readVy, imm8_bits]
  all_goals
    rw [map256 _ _ (by decide)]
    first | rw [shiftLeftQ, shiftLeftQ] | rw [shiftRightQ, shiftRightQ]
    exact ⟨trivial, rfl, rfl, h.setVy d _⟩

/-- `vprorq ymm, ymm, imm8` on all 32 registers. -/
theorem eprorq (d r : VReg) (n : BitVec 8) : Refines (.eop (.vprorq d r n))
    (.avx .W64 .W256 (.vpror .W64 (.avx (.ymm (vreg d))) (.avx (.ymm (vreg r))) (imm8 n))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.EOp.exec, Option.some.injEq] at e
  subst t
  refine ⟨?_, ?_, ?_⟩
  · cases d <;> rfl
  · cases d <;> rfl
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvx, h.readVy, imm8_bits]
  rw [map256 _ _ (by decide), rotateQwords, rotateQwords]
  exact ⟨trivial, rfl, rfl, h.setVy d _⟩

/-- `vpternlogd zmm, zmm, zmm, imm8` (EVEX.512.66.0F3A.W0 25). -/
abbrev ternaryZ (d a b : VReg) (n : BitVec 8) : _root_.Instr :=
  .avx .W64 .W512 (.vpternlogd (.avx (zv d)) (.avx (zv a)) (.avx (zv b)) (imm8 n))

theorem ternaryZ_step (h : Related s k) (d a b : VReg) (n : BitVec 8) :
    let f (i : Nat) := VG.X86_64.ternlog (s.vz d i) (s.vz a i) (s.vz b i) n
    Step (ternaryZ d a b n) k (s.setVz d (f 0) (f 1) (f 2) (f 3)) := by
  simp only [ternlog_eq]
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvx, h.readVz, imm8_bits, quad_ternary]
  exact ⟨trivial, rfl, rfl, h.setVz d _ _ _ _⟩

theorem zpternlogd (d a b : Xmm) (n : BitVec 8) :
    Refines (.zop (.vpternlogd d a b n)) (ternaryZ (.lo d) (.lo a) (.lo b) n) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.ZOp.exec, Option.some.injEq] at e
  subst t
  exact ⟨rfl, rfl, ternaryZ_step h (.lo d) (.lo a) (.lo b) n⟩

theorem zvpternlogd (d a b : VReg) (n : BitVec 8) :
    RindRefines (.zv (.vpternlogd d a b n)) (ternaryZ d a b n) := by
  intro s t k h e
  simp only [exec, ZVOp.exec, Option.some.injEq] at e
  subst t
  exact ⟨rfl, rfl, (setVz_frame ..).1, (setVz_frame ..).2, ternaryZ_step h d a b n⟩

end Rind.X86_64.Ground
