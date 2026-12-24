module
public import Rind.X86_64.Sha2Interleave
public import Rind.X86_64.Sha2Schedule
@[expose] public section

/-! # The machine's SIMD schedule update and the W + K ring store -/

open VG VG.X86_64 Rind.X86_64.Sha2 rind.x86_64.asm

namespace rind.x86_64.sha2asm

local notation "add4" => XBinOp.eval XBinOp.paddd

/-- Both encodings use just the low lane. The VEX form clears the upper lanes. -/
private def put (s : State) (avx : Bool) (d : XReg) (x : BitVec 128) :=
  if avx then s.setV .l128 d x 0 else s.setXmm d x

private theorem put_v (s : State) (d : XReg) (x y : BitVec 128) :
    s.setV .l128 d x y = put s true d x := rfl
private theorem put_x (s : State) (d : XReg) (x : BitVec 128) :
    s.setXmm d x = put s false d x := rfl
private theorem put_self (s : State) (avx : Bool) (d : XReg) (x : BitVec 128) :
    (put s avx d x).xmm d = x := by cases avx <;> simp [put, State.setV, State.setXmm]
private theorem put_other (s : State) (avx : Bool) (d : XReg) (x : BitVec 128) (e : XReg)
    (h : e ≠ d) : (put s avx d x).xmm e = s.xmm e := by
  cases avx <;> simp [put, State.setV, State.setXmm, h]
private theorem put_ea (s : State) (avx : Bool) (d : XReg) (x : BitVec 128) (a : MemOp) :
    (put s avx d x).ea a = s.ea a := by cases avx <;> rfl
private theorem put_load (s : State) (avx : Bool) (d : XReg) (x : BitVec 128) (a : Addr) :
    (put s avx d x).load128 a = s.load128 a := by cases avx <;> rfl
private theorem lane_zero (s : State) (d : XReg) : s.lane d 0 = s.xmm d := rfl
private theorem mov_eval (a b : BitVec 128) : XBinOp.eval .movdqa a b = b := rfl
private theorem xor_eval (a b : BitVec 128) : XBinOp.eval .pxor a b = a ^^^ b := rfl
theorem add_comm (a b : BitVec 128) : add4 a b = add4 b a := by
  simp only [XBinOp.eval, BitVec.add_comm]

def nextQuad (p : Path) (s : S) (j : Nat) :=
  update (p == .avx) (s.vg.xmm (msg j)) (s.vg.xmm (msg (j+1)))
    (s.vg.xmm (msg (j+2))) (s.vg.xmm (msg (j+3)))

def MaskRegs (p : Path) (s : S) : Prop :=
  p = .avx → s.vg.xmm .xmm8 = loMask ∧ s.vg.xmm .xmm9 = hiMask

set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000 in
theorem vectorOps_run (p : Path) (hp : p = .avx ∨ p = .ssse3) (j : Fin 4) (s : S)
    (k : BitVec 128) (hm : MaskRegs p s)
    (hk : s.vg.load128 (s.vg.ea (m .rbp (32*j.val))) = some k)
    (hal : (s.vg.ea (m .rbp (32*j.val))).toNat % 16 = 0) :
    ∃ u, Runs (vectorOps p j) s u ∧
      u.vg.xmm (msg j) = nextQuad p s j ∧
      u.vg.xmm .xmm6 = add4 (nextQuad p s j) k ∧
      u.vg.xmm (msg (j.val+1)) = s.vg.xmm (msg (j.val+1)) ∧
      u.vg.xmm (msg (j.val+2)) = s.vg.xmm (msg (j.val+2)) ∧
      u.vg.xmm (msg (j.val+3)) = s.vg.xmm (msg (j.val+3)) ∧ MaskRegs p u := by
  rcases hp with rfl | rfl <;> (
    simp only [MaskRegs, reduceCtorEq, true_implies, false_implies] at hm
    simp only [vectorOps, reduceCtorEq, ↓reduceIte, scheduleAvx, scheduleSsse3, List.dropLast_cons_cons,
      List.dropLast_singleton]
    apply runs_of_eq
    · rw [execBlock_acc]
      simp (disch := no_recover first | decide | (clear * - j; revert j; decide +kernel)) only
        [execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec,
         VG.X86_64.addrs, x, v, XOp.exec, VOp.exec, VBinOp.sse, put_v, put_x,
         put_self, put_other, put_ea, put_load, lane_zero, mov_eval, xor_eval, hk, hal, ↓reduceIte,
         Option.map_some, List.map_nil, List.append_nil, List.map_cons, List.nil_append]
      rfl)
  all_goals
    simp (disch := no_recover first | decide | (clear * - j; revert j; decide +kernel)) only
        [put_self, put_other, MaskRegs, true_implies, false_implies, reduceCtorEq, hm, and_true, true_and,
         nextQuad, update, sigma0, sigma1, lowPair, highPair, show (Path.avx == .avx) = true by rfl,
         show (Path.ssse3 == .avx) = false by rfl, ↓reduceIte, Bool.false_eq_true]
  exact add_comm _ _

end rind.x86_64.sha2asm
