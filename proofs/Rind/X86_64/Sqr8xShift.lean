module
public import Rind.X86_64.Sqr8xShiftLoop
@[expose] public section

/-! # bn_sqr8x_internal's shift and add

From the triangle's result, `TriPost`, to the reduction's entry, `RedPre`: `triEndB`, the shift loop, and
`shiftEnd` double `t`'s products `a_i·a_j`, `i < j`, each word taking the top bit of the one below, and add the
squares `a_i²`, which leaves `t` `a²`. -/

open VG VG.X86_64 Rind.X86_64.Mul4x rind.x86_64.asm rind.x86_64.acct rind.x86_64.mul4x rind.x86_64.sqrx8x

set_option exponentiation.threshold 4096

namespace rind.x86_64.sqr8x

/-- One more word. -/
theorem val_succ (f : Nat → BitVec 64) (n : Nat) : val f (n + 1) = val f n + (f n).toNat * 2 ^ (64 * n) := rfl

/-- A sum that `y` bounds, of `x` and a multiple of `P` above `y`, is `x`. -/
theorem fits (x y P C : Nat) (hy : y < P) (h : x + P * C = y) : x = y := by
  rcases Nat.eq_zero_or_pos C with h0 | h0
  · rw [h0, Nat.mul_zero, Nat.add_zero] at h; exact h
  · exfalso
    have := Nat.le_mul_of_pos_right P h0
    omega

/-- `shiftEnd`'s sum: the loop's invariant `hS`, the block's stores `e1`, its doubled words `f0` to `f3`, `t`'s
top word zero `hu7` and `ht3`, `t`'s words 1 to `2k - 1` `hv` doubled the triangle's products `hTv`, the squares
`hq`, and `a²` as both `hX`. -/
theorem end_arith (Vo H C B c tp tv0 tv7 So u4 u5 u6 u7 t0 t1 t2 t3 d0 d1 d2 d3 q2 q3 cr sk sq : Nat)
    (hS : Vo + B * 2 ^ 64 * (c + tp) = 2 * 2 ^ 64 * tv0 + So)
    (e1 : H + C * 2 ^ 256 = d0 + d1 * 2 ^ 64 + d2 * 2 ^ 128 + d3 * 2 ^ 192 + q2 + q3 * 2 ^ 128 + c)
    (f0 : d0 + 2 ^ 64 * t0 = 2 * u4 + tp) (f1 : d1 + 2 ^ 64 * t1 = 2 * u5 + t0)
    (f2 : d2 + 2 ^ 64 * t2 = 2 * u6 + t1) (f3 : d3 + 2 ^ 64 * t3 = 2 * u7 + t2) (hu7 : u7 = 0) (ht3 : t3 = 0)
    (hv : tv7 = tv0 + B * (u4 + u5 * 2 ^ 64 + u6 * 2 ^ 128 + u7 * 2 ^ 192)) (hTv : tv7 * 2 ^ 64 = cr)
    (hq : sk = So + B * 2 ^ 64 * (q2 + q3 * 2 ^ 128)) (hX : 2 * cr + sk = sq) :
    Vo + B * 2 ^ 64 * H + B * 2 ^ 320 * C = sq := by
  subst hu7 ht3
  zify at *
  linear_combination hS + B * 2 ^ 64 * e1 + B * 2 ^ 64 * f0 + B * 2 ^ 128 * f1 + B * 2 ^ 192 * f2 +
    B * 2 ^ 256 * f3 + 2 * hTv - 2 * 2 ^ 64 * hv - hq + hX

/-- `t`'s value after `shiftEnd`'s stores to it, `hsum [o0, o1, o2, o3]` at its word `8j + 4`, `4j + 4 = k`: the
loop's sum `hS`, `shiftEnd`'s `e1`, and the triangle's `tri` and `top` make it `a²`, its carry `C` out zero. -/
theorem end_val (M MT : Mem) (fp : Addr) (a : Nat → BitVec 64) (k j : Nat) (hjk : 4 * j + 4 = k)
    (o0 o1 o2 o3 : BitVec 64) (c : Bool) (C : Nat)
    (hS : val (tw M fp) (8 * j + 4) + 2 ^ (64 * (8 * j + 4)) * (c.toNat + (tw MT fp (8 * j + 3) >>> 63).toNat) =
      2 * 2 ^ 64 * tv MT fp (8 * j + 3) + sqs a (4 * j + 2))
    (e1 : o0.toNat + o1.toNat * 2 ^ 64 + o2.toNat * 2 ^ 128 + o3.toNat * 2 ^ 192 + C * 2 ^ 256 =
      (dw (tw MT fp (8 * j + 4)) (tw MT fp (8 * j + 3))).toNat +
      (dw (tw MT fp (8 * j + 5)) (tw MT fp (8 * j + 4))).toNat * 2 ^ 64 +
      (dw (tw MT fp (8 * j + 6)) (tw MT fp (8 * j + 5))).toNat * 2 ^ 128 +
      (dw (tw MT fp (8 * j + 7)) (tw MT fp (8 * j + 6))).toNat * 2 ^ 192 +
      (a (4 * j + 2)).toNat * (a (4 * j + 2)).toNat + (a (4 * j + 3)).toNat * (a (4 * j + 3)).toNat * 2 ^ 128 +
      c.toNat)
    (tri : val (fun i => tw MT fp (1 + i)) (2 * k - 2) * 2 ^ 64 = cross a k) (top : tw MT fp (2 * k - 1) = 0) :
    val (tw M fp) (8 * j + 4) + 2 ^ (64 * (8 * j + 4)) * hsum [o0, o1, o2, o3] = val a k * val a k := by
  -- `t`'s words 1 to `2k - 1`, doubled, are the triangle's products, its top word zero
  have hTv : tv MT fp (8 * j + 7) * 2 ^ 64 = cross a k := by
    have e : (fun i => tw MT fp (1 + i)) = (fun i => tw MT fp (i + 1)) := by
      funext i; rw [Nat.add_comm]
    have h := tri
    rw [e] at h
    have h1 : tv MT fp (8 * j + 7) = tv MT fp (8 * j + 6) +
        (tw MT fp (8 * j + 6 + 1)).toNat * 2 ^ (64 * (8 * j + 6)) :=
      val_succ (fun i => tw MT fp (i + 1)) (8 * j + 6)
    rw [h1, show 8 * j + 6 + 1 = 2 * k - 1 by omega, top, toNat_zero64, Nat.zero_mul, Nat.add_zero,
      show 8 * j + 6 = 2 * k - 2 by omega]
    exact h
  have ht : tw MT fp (8 * j + 7) = 0 := by rw [show 8 * j + 7 = 2 * k - 1 by omega]; exact top
  -- `hu7`, `ht3`, and `hv` go to `end_arith` as they are: rewriting `hv` with them, or `simp` on it, leaves a
  -- term the kernel's check recurses too deep on
  have hu7 : (tw MT fp (8 * j + 7)).toNat = 0 := by rw [ht]; rfl
  have ht3 : (tw MT fp (8 * j + 7) >>> 63).toNat = 0 := by rw [ht]; rfl
  have hv : tv MT fp (8 * j + 7) = tv MT fp (8 * j + 3) + 2 ^ (64 * (8 * j + 3)) *
      ((tw MT fp (8 * j + 4)).toNat + (tw MT fp (8 * j + 5)).toNat * 2 ^ 64 +
      (tw MT fp (8 * j + 6)).toNat * 2 ^ 128 + (tw MT fp (8 * j + 7)).toNat * 2 ^ 192) := by
    rw [show 8 * j + 7 = 8 * j + 3 + 4 by ring, tv, val_add4]
  have hq := sqs_add2 a (4 * j + 2)
  rw [show 4 * j + 2 + 2 = k by omega] at hq
  simp only [Nat.add_assoc, Nat.reduceAdd] at hq
  have eA : (2 : Nat) ^ (64 * (8 * j + 4)) = 2 ^ (64 * (8 * j + 3)) * 2 ^ 64 := by rw [← pow_add]; ring_nf
  have eB : (2 : Nat) ^ (64 * (2 * k)) = 2 ^ (64 * (8 * j + 3)) * 2 ^ 320 := by
    rw [← pow_add, show 64 * (8 * j + 3) + 320 = 64 * (2 * k) by omega]
  have eC : (2 : Nat) ^ (128 * (4 * j + 2)) = 2 ^ (64 * (8 * j + 3)) * 2 ^ 64 := by rw [← pow_add]; ring_nf
  have hlt : val a k * val a k < 2 ^ (64 * (2 * k)) := by
    have h := val_lt a k
    calc val a k * val a k < 2 ^ (64 * k) * 2 ^ (64 * k) := Nat.mul_lt_mul'' h h
      _ = 2 ^ (64 * (2 * k)) := by rw [← pow_add]; ring_nf
  have hH : hsum [o0, o1, o2, o3] = o0.toNat + o1.toNat * 2 ^ 64 + o2.toNat * 2 ^ 128 + o3.toNat * 2 ^ 192 := by
    simp only [hsum]; ring
  refine fits _ _ _ C hlt ?_
  rw [eB, eA, hH]
  rw [eA] at hS
  rw [eC] at hq
  exact end_arith (hS := hS) (e1 := e1) (f0 := dw_fact _ _) (f1 := dw_fact _ _) (f2 := dw_fact _ _)
    (f3 := dw_fact _ _) (hu7 := hu7) (ht3 := ht3) (hv := hv) (hTv := hTv) (hq := hq) (hX := sq_cross a k)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `shiftEnd`, after the shift loop's last run: `t`'s `2k` words are `a²`, the carry out of its top word zero as
`a²` fits, and the reduction's entry holds. -/
theorem si_end (s₀ sT : S) (k : Nat) (ap np fp : Addr) (a n : Nat → BitVec 64) (n0 : BitVec 64)
    (hT : TriPost s₀ sT k ap np fp a n n0) (s : S) (hI : SI sT s k ap fp a (k / 4 - 1)) :
    ∃ s', execBlock I Rind.X86_64.Sqr8x.shiftEnd s = some (s', seTrace ap fp (k / 4 - 1)) ∧
      RedPre s₀ s' k ap np fp a n n0 (val a k * val a k) := by
  have hC := hT.ctx
  obtain ⟨hk, hap, hnp, hfp, sepA, sepN, rA, rN, LF, hLF, rF⟩ := id hC.ar
  have hk8 := hC.k8
  have hk0 := hC.k0
  obtain ⟨j, hjk, hje⟩ : ∃ j, 4 * j + 4 = k ∧ k / 4 - 1 = j := ⟨k / 4 - 1, by omega, rfl⟩
  rw [hje] at hI ⊢
  have rsp : s.vg.gpr .rsp = fp := (hI.frame.gpr .rsp (by decide)).trans hT.rsp
  have hrsi : s.vg.gpr .rsi = wa ap (4 * j + 4) := by rw [hI.rsi, hjk]
  have hx2 : (s.vg.xmm .xmm2).extractLsb' 0 64 = np := by rw [extract_lo, hI.frame.xmm]; exact hC.x2
  obtain ⟨c, hr15, hS⟩ := hI.sum
  obtain ⟨s1, x1, o0, o1, o2, o3, m1, cx1, dx1, di1, bp1, ax1, r91, e1, F1⟩ :=
    se_ok s k j ap np fp a (tw sT.vg.mem fp (8 * j + 3)) c hjk (hC.ar.frame hI.frame) rsp hrsi hI.rdi hI.rcx
      hI.r9 hx2 hI.rax hI.r14 hr15 hI.hA
  have h13 : s.vg.mem.readW (wa fp (8 * j + 13)) 64 = tw sT.vg.mem fp (8 * j + 6) :=
    hI.rest _ (by omega) (by omega)
  have h14 : s.vg.mem.readW (wa fp (8 * j + 14)) 64 = tw sT.vg.mem fp (8 * j + 7) :=
    hI.rest _ (by omega) (by omega)
  rw [h13, h14, hI.r10, hI.r11] at e1
  have mw : s1.vg.mem = ((wrs s.vg.mem fp (8 * j + 4) [o0, o1, o2, o3]).writeW (wa fp 1) (s1.vg.gpr .rcx)).writeW
      (wa fp 2) (s1.vg.gpr .rdx) := by
    rw [m1]; simp only [wrs, Nat.add_assoc, Nat.reduceAdd]
  obtain ⟨K0, A0⟩ := keeps_wrs hI.keeps hI.hA hk hap hfp sepA (8 * j + 4) [o0, o1, o2, o3]
    (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨K1, A1⟩ := keeps_write K0 A0 hk hap hfp sepA 1 (by omega) (s1.vg.gpr .rcx)
  obtain ⟨K2, A2⟩ := keeps_write K1 A1 hk hap hfp sepA 2 (by omega) (s1.vg.gpr .rdx)
  rw [← mw] at K2 A2
  have hF1 : Frame sT s1 allRegs := hI.frame.trans (F1.mono (by decide))
  refine ⟨s1, x1, Ctx.keep hC hF1 K2 A2, (hF1.gpr .rsp (by decide)).trans hT.rsp, di1, dx1, r91, bp1, ax1, ?_, ?_,
    ?_, Keeps.trans hT.keeps K2, hT.frame.trans hF1⟩
  · rw [mw]; rd_simp; exact cx1
  · rw [mw, readW_writeW_self]; exact dx1
  · -- `t`'s value: the shift's sum, with the triangle's products doubled, is `a²`
    have V := val_wrs_top s.vg.mem fp (8 * j + 4) [o0, o1, o2, o3]
      (by simp only [List.length_cons, List.length_nil]; omega)
    rw [show [o0, o1, o2, o3].length = 4 from rfl] at V
    rw [mw, val_slot _ _ _ _ _ (by omega) (by omega), val_slot _ _ _ _ _ (by omega) (by omega),
      show 2 * k = 8 * j + 4 + 4 by omega, V]
    exact end_val s.vg.mem sT.vg.mem fp a k j hjk o0 o1 o2 o3 c _ hS e1 hT.tri hT.top

/-- `triEndB`'s trace. -/
def triEndBTrace (_k : Nat) (ap _np fp : Addr) : List Leak := tbTrace ap fp 0

/-- The shift loop's and `shiftEnd`'s trace: `k / 4 - 1` runs, then the end. -/
def shiftTrace (k : Nat) (ap _np fp : Addr) : List Leak :=
  loopTrace (shTrace ap fp) 1 0 (k / 4 - 2) ++ seTrace ap fp (k / 4 - 1)

/-- The shift and add, from the triangle's result to the reduction's entry with `t` `a²`. -/
theorem shift_ok (s₀ s : S) (k : Nat) (ap np fp : Addr) (a n : Nat → BitVec 64) (n0 : BitVec 64)
    (hT : TriPost s₀ s k ap np fp a n n0) :
    ∃ s₁ s₂, execBlock I triEndB s = some (s₁, triEndBTrace k ap np fp) ∧
      Exec I (.seq (.loop (.block Rind.X86_64.Sqr8x.shift) (Rind.X86_64.Cond.vg .ne))
        (.block Rind.X86_64.Sqr8x.shiftEnd)) s₁ (shiftTrace k ap np fp) s₂ ∧
      RedPre s₀ s₂ k ap np fp a n n0 (val a k * val a k) := by
  obtain ⟨s1, x1, hI⟩ := si_base s₀ s k ap np fp a n n0 hT
  obtain ⟨s2, x2, hI2⟩ := si_loop s k ap np fp a n n0 hT.ctx s1 hI
  obtain ⟨s3, x3, hR⟩ := si_end s₀ s k ap np fp a n n0 hT s2 hI2
  exact ⟨s1, s3, x1, Exec.seq x2 (Exec.block x3), hR⟩

end rind.x86_64.sqr8x

/-- info: 'rind.x86_64.sqr8x.shift_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.sqr8x.shift_ok
