module
public import Rind.Aarch64.AsmRuns
public import Rind.Aarch64.AesGcm8x192Ops
public import RindIsa.AArch64.GhashPmull
@[expose] public section

open VG VG.AArch64 rind.aarch64.asm rind.vale rind.simd rind.s2n
open Rind.AArch64.GhashPmull hiding swap
open rind.aarch64.gcm8x192 hiding swap_zero

/-!
# What the steps of rind's PMULL GHASH compute

Each lemma is about one assembler macro of `ghash_pmull.rs`, for any
registers that do not overlap its scratch ones: `multiply` and `square` are
the PMULL product `mulModel`, on factors in either half order, and
`accumulatePair` adds two products' Karatsuba terms, which `reduce` reduces
together.
-/

namespace rind.aarch64.ghashPmull

/-- The word both halves of v31 hold. -/
def poly : BitVec 128 := 0xc200000000000000c200000000000000#128

theorem lo_poly : lo poly = c64 := by decide

theorem lo_sum (x : BitVec 128) : lo (swap x ^^^ x) = lo x ^^^ hi x := by
  rw [lo_xor, lo_swap, BitVec.xor_comm]

theorem zip1_eq (x y : BitVec 128) : VPermOp.zip1.eval .d2 x y = lo y ++ lo x := by
  simp [VPermOp.eval, VArr.lanes, VArr.ofLanes, ofVDwords, vdword, lo]

theorem zip2_eq (x y : BitVec 128) : VPermOp.zip2.eval .d2 x y = hi y ++ hi x := by
  simp [VPermOp.eval, VArr.lanes, VArr.ofLanes, ofVDwords, vdword, hi]

/-- Squaring is linear in characteristic two. -/
theorem clmul_self_xor (x y : BitVec 64) : clmul (x ^^^ y) (x ^^^ y) = clmul x x ^^^ clmul y y := by
  apply toPoly_inj
  simp only [toPoly_clmul, toPoly_xor]
  rw [CharTwo.add_mul_self]

/-- A factor as a register holds it: `sw` if with its halves swapped. -/
def order (sw : Bool) (x : BitVec 128) : BitVec 128 := if sw then swap x else x

def scratch : List VReg := [.v5, .v6, .v7, .v28]

theorem middle_ok (s : S) (m x : VReg) (h : x ≠ m) :
    ∃ u, Runs (middle m x) s u ∧ u.vg.v m = swap (s.vg.v x) ^^^ s.vg.v x ∧ Keeps s u [m] [] := by
  apply runOf
  · rw [execBlock_acc]
    a64_run [middle, Rind.AArch64.GhashPmull.swap, eor, vop, h]
    rfl
  · unfold Keeps; a64_out; rw [ext_swap]

theorem reduce_ok (s : S) (out : VReg) (p : s.vg.v .v31 = poly) :
    ∃ u, Runs (reduce out) s u ∧
      u.vg.v out = reduceModel (s.vg.v .v5) (s.vg.v .v6) (s.vg.v .v7) ∧
      Keeps s u (out :: scratch) [] := by
  apply runOf
  · rw [execBlock_acc]
    a64_run [reduce, Rind.AArch64.GhashPmull.swap, eor, vop, p, polyMul_eq, vdword_zero, lo_poly]
    rfl
  · unfold Keeps scratch
    a64_out
    simp only [ext_swap, reduceModel, clmul_comm c64]
    ac_rfl

theorem multiply_ok (s : S) (sw : Bool) {out a am b bm : VReg} {x y : BitVec 128}
    (p : s.vg.v .v31 = poly)
    (ha : a ≠ .v5 ∧ a ≠ .v6 ∧ a ≠ .v7) (hb : b ≠ .v5 ∧ b ≠ .v6 ∧ b ≠ .v7)
    (ham : am ≠ .v5 ∧ am ≠ .v7) (hbm : bm ≠ .v5 ∧ bm ≠ .v7)
    (va : s.vg.v a = order sw x) (vb : s.vg.v b = order sw y)
    (vam : lo (s.vg.v am) = lo x ^^^ hi x) (vbm : lo (s.vg.v bm) = lo y ^^^ hi y) :
    ∃ u, Runs (multiply out a am b bm (if sw then .v7 else .v5) (if sw then .v5 else .v7)) s u ∧
      u.vg.v out = mulModel x y ∧ Keeps s u (out :: scratch) [] := by
  obtain ⟨u, r, ⟨v5, v6, v7⟩, k⟩ : ∃ u, Runs [vop (.pmull false (if sw then .v7 else .v5) a b),
      vop (.pmull false .v6 am bm), vop (.pmull true (if sw then .v5 else .v7) a b)] s u ∧
      (u.vg.v .v5 = (karaTerms x y).1 ∧ u.vg.v .v6 = (karaTerms x y).2.1 ∧
        u.vg.v .v7 = (karaTerms x y).2.2) ∧ Keeps s u scratch [] := by
    cases sw <;> apply runOf
    · rw [execBlock_acc]
      a64_run [vop, polyMul_eq, vdword_zero, vdword_one, ha, hb, ham, hbm, va, vb, vam, vbm, order,
        Bool.false_eq_true]
      rfl
    · unfold Keeps scratch; a64_out
      simp only [karaTerms, lo_sum]
    · rw [execBlock_acc]
      a64_run [vop, polyMul_eq, vdword_zero, vdword_one, ha, hb, ham, hbm, va, vb, vam, vbm, order,
        lo_swap, hi_swap]
      rfl
    · unfold Keeps scratch; a64_out
      simp only [karaTerms, lo_sum]
  obtain ⟨w, r', v, k'⟩ := reduce_ok u out (by rw [k.frame.v _ (by decide), p])
  exact ⟨w, r.append r', by rw [v, v5, v6, v7, mulModel_eq_reduce],
    (k.mono (fun _ h => List.mem_cons_of_mem _ h) (by simp)).trans k'⟩

theorem square_ok (s : S) {out a : VReg} (p : s.vg.v .v31 = poly) (ha : a ≠ .v5) :
    ∃ u, Runs (square out a) s u ∧ u.vg.v out = mulModel (s.vg.v a) (s.vg.v a) ∧
      Keeps s u (out :: scratch) [] := by
  apply runOf
  · rw [execBlock_acc]
    a64_run [square, Rind.AArch64.GhashPmull.swap, eor, vop, p, ha, polyMul_eq, vdword_zero,
      vdword_one, lo_poly]
    rfl
  · unfold Keeps scratch
    a64_out
    simp only [ext_swap, mulModel_eq_reduce, reduceModel, karaTerms, lo_sum, clmul_self_xor, clmul_comm c64]
    generalize clmul (lo (s.vg.v a)) (lo (s.vg.v a)) = l
    generalize clmul (hi (s.vg.v a)) (hi (s.vg.v a)) = h
    have e : l ^^^ h ^^^ l ^^^ h = 0 := by
      rw [show l ^^^ h ^^^ l ^^^ h = (l ^^^ l) ^^^ (h ^^^ h) by ac_rfl]; simp
    rw [e, show (0 : BitVec 128) ^^^ swap l = swap l from BitVec.zero_xor]
    ac_rfl

/-- Two blocks as `loadPair` leaves them. -/
theorem loadPair_ok (s : S) (off : Nat) (ho : off % 16 = 0 ∧ off < 1024)
    (r₀ : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x2 + BitVec.ofNat 64 off) 16)
    (r₁ : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x2 + BitVec.ofNat 64 (off + 16)) 16) :
    ∃ u, Runs (loadPair off) s u ∧
      u.vg.v .v0 = swap (reverseBytesQuad32 (s.vg.mem.read (s.vg.gpr .x2 + BitVec.ofNat 64 off) 16)) ∧
      u.vg.v .v1 = swap (reverseBytesQuad32 (s.vg.mem.read (s.vg.gpr .x2 + BitVec.ofNat 64 (off + 16)) 16)) ∧
      Keeps s u [.v0, .v1] [] := by
  have e : (BitVec.ofInt 64 ((off : Int) + 16)) = BitVec.ofNat 64 (off + 16) := by
    rw [← BitVec.ofInt_natCast]; congr 1
  apply runOf
  · rw [execBlock_acc]
    a64_run [loadPair, vop, Rind.AArch64.ldQ, BitVec.ofInt_natCast, e, rev64b_eq,
      show (off : Int) % 16 = 0 ∧ (-1024 : Int) ≤ off ∧ (off : Int) < 1024 by omega]
    rfl
  · unfold Keeps; a64_out

/-- Two products' terms added to the sums. -/
theorem accumulatePair_ok (s : S) {a m b : VReg} {x y p q : BitVec 128}
    (ha : a ∉ VReg.v2 :: .v3 :: .v29 :: .v30 :: scratch) (hm : m ∉ VReg.v2 :: .v3 :: .v29 :: .v30 :: scratch)
    (hb : b ∉ VReg.v2 :: .v3 :: .v29 :: .v30 :: scratch)
    (vx : s.vg.v .v0 = swap x) (vy : s.vg.v .v1 = swap y)
    (va : s.vg.v a = swap p) (vb : s.vg.v b = swap q)
    (vm : s.vg.v m = karatsubaMid p ++ karatsubaMid q) :
    ∃ u, Runs (accumulatePair a m b) s u ∧
      (u.vg.v .v5, u.vg.v .v6, u.vg.v .v7) =
        accum (s.vg.v .v5, s.vg.v .v6, s.vg.v .v7) [(x, p), (y, q)] ∧
      Keeps s u (.v2 :: .v3 :: .v29 :: .v30 :: scratch) [] := by
  simp only [scratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at ha hm hb
  apply runOf
  · rw [execBlock_acc]
    a64_run [accumulatePair, eor, vop, ha, hm, hb, vx, vy, va, vb, vm, zip1_eq, zip2_eq,
      polyMul_eq, vdword_zero, vdword_one, lo_xor, hi_xor, lo_swap, hi_swap, lo_append, hi_append]
    rfl
  · unfold Keeps scratch
    refine ⟨?_, ?_⟩
    · simp only [v_setV, ↓reduceIte, reduceCtorEq, accum, karaTerms, lo_sum, karatsubaMid_eq,
        BitVec.xor_comm (hi x), BitVec.xor_comm (hi y)]
      refine congrArg₂ Prod.mk ?_ (congrArg₂ Prod.mk ?_ ?_) <;> ac_rfl
    · a64_out

end rind.aarch64.ghashPmull
