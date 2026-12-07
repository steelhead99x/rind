module
public import Rind.X86_64.Sqr8xRedAsm
@[expose] public section

/-! # bn_sqr8x_internal's reduction loops

The sums a run of `red` and of `tail` keep, and their loops: `red`'s takes eight multipliers, which make the window
zero, storing them from the frame's word 14 down, and adds their multiples of `n`'s first eight words; `tail`'s adds
the same multipliers' multiples of `n`'s next eight words, storing the words they push out of the window. -/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.acct rind.x86_64.mul4x rind.x86_64.mulx4x rind.x86_64.sqrx8x

set_option linter.unusedSimpArgs false

namespace rind.x86_64.sqr8xred

/-! ## Sums -/

/-- The low word a Montgomery step drops: the low word of `n0·m` plus `w0`, for `m = w0·n0' mod 2^64` and
`n0' = -n0⁻¹ mod 2^64`, is `2^64` if `w0` is not zero and zero if it is, the carry `neg` takes of `w0`. -/
theorem lo_w0 (n0 m w0 n0' : BitVec 64) (hn : (n0.toNat * n0'.toNat + 1) % 2 ^ 64 = 0)
    (hm : m.toNat = w0.toNat * n0'.toNat % 2 ^ 64) :
    (mulLo n0 m).toNat + w0.toNat = 2 ^ 64 * (decide (w0 ≠ 0)).toNat := by
  have hz : ((mulLo n0 m).toNat + w0.toNat) % 2 ^ 64 = 0 := by
    have := redc_zero w0.toNat n0'.toNat n0.toNat hn
    simp only [mulLo, BitVec.toNat_ofNat, hm]
    rwa [Nat.mul_comm n0.toNat]
  have hl := (mulLo n0 m).isLt
  have hw := w0.isLt
  by_cases h : w0 = 0
  · have hw0 : w0.toNat = 0 := by rw [h]; rfl
    have hm0 : m.toNat = 0 := by rw [hm, hw0]; simp
    have hlo : (mulLo n0 m).toNat = 0 := by simp [mulLo, hm0]
    simp [h, hw0, hlo]
  · have hw0 : w0.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
    simp only [h, ne_eq, not_false_eq_true, decide_true, Bool.toNat_true]
    omega

set_option exponentiation.threshold 1024 in
set_option maxHeartbeats 1000000 in
/-- A run of `red`'s sum: the window plus `m` times `n`'s first eight words is `2^64` times the window it leaves,
given that the low word it drops carries out as `neg` says. -/
theorem redA_val (m n0 n1 n2 n3 n4 n5 n6 n7 w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64)
    (h0 : (mulLo n0 m).toNat + w0.toNat = 2 ^ 64 * (decide (w0 ≠ 0)).toNat) :
    let F := redA m n0 n1 n2 n3 n4 n5 n6 n7 w0 w1 w2 w3 w4 w5 w6 w7
    2 ^ 64 * hsum [F.r8, F.r9, F.r10, F.r11, F.r12, F.r13, F.r14, F.r15] =
      hsum [w0, w1, w2, w3, w4, w5, w6, w7] + m.toNat * hsum [n0, n1, n2, n3, n4, n5, n6, n7] := by
  intro F
  set c0 := mulHi n0 m + (BitVec.ofBool (decide (w0 ≠ 0))).setWidth 64 with hc0d
  have hc0 : c0.toNat = (mulHi n0 m).toNat + (decide (w0 ≠ 0)).toNat := by
    have := mulHi_le' n0 m; have := Bool.toNat_le (decide (w0 ≠ 0))
    rw [hc0d, BitVec.toNat_add, ofBool_toNat]; omega
  have hm0 := mul_toNat n0 m
  have e1 := rstep_nat n1 m w1 c0
  have e2 := rstep_nat n2 m w2 (rstep n1 m w1 c0).2
  have e3 := rstep_nat n3 m w3 (rstep n2 m w2 (rstep n1 m w1 c0).2).2
  have e4 := rstep_nat n4 m w4 (rstep n3 m w3 (rstep n2 m w2 (rstep n1 m w1 c0).2).2).2
  have e5 := rstep_nat n5 m w5 (rstep n4 m w4 (rstep n3 m w3 (rstep n2 m w2 (rstep n1 m w1 c0).2).2).2).2
  have e6 := rstep_nat n6 m w6
    (rstep n5 m w5 (rstep n4 m w4 (rstep n3 m w3 (rstep n2 m w2 (rstep n1 m w1 c0).2).2).2).2).2
  have e7 := rstep_nat n7 m w7
    (rstep n6 m w6 (rstep n5 m w5 (rstep n4 m w4 (rstep n3 m w3 (rstep n2 m w2 (rstep n1 m w1 c0).2).2).2).2).2).2
  simp only [F, redA, hsum, ← hc0d]
  generalize (rstep n1 m w1 c0) = s1 at *
  generalize (rstep n2 m w2 s1.2) = s2 at *
  generalize (rstep n3 m w3 s2.2) = s3 at *
  generalize (rstep n4 m w4 s3.2) = s4 at *
  generalize (rstep n5 m w5 s4.2) = s5 at *
  generalize (rstep n6 m w6 s5.2) = s6 at *
  generalize (rstep n7 m w7 s6.2) = s7 at *
  zify at *
  linear_combination (2 : ℤ) ^ 64 * e1 + (2 : ℤ) ^ 128 * e2 + (2 : ℤ) ^ 192 * e3 + (2 : ℤ) ^ 256 * e4 +
    (2 : ℤ) ^ 320 * e5 + (2 : ℤ) ^ 384 * e6 + (2 : ℤ) ^ 448 * e7 + (2 : ℤ) ^ 64 * hc0 + hm0 - h0

set_option exponentiation.threshold 1024 in
set_option maxHeartbeats 1000000 in
/-- A run of `tail`'s sum: the window plus `m` times `n`'s eight words is the word it stores plus `2^64` times the
window it leaves. -/
theorem tailA_val (m n0 n1 n2 n3 n4 n5 n6 n7 w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    let F := tailA m n0 n1 n2 n3 n4 n5 n6 n7 w0 w1 w2 w3 w4 w5 w6 w7
    F.1.toNat + 2 ^ 64 * hsum [F.2.r8, F.2.r9, F.2.r10, F.2.r11, F.2.r12, F.2.r13, F.2.r14, F.2.r15] =
      hsum [w0, w1, w2, w3, w4, w5, w6, w7] + m.toNat * hsum [n0, n1, n2, n3, n4, n5, n6, n7] := by
  intro F
  have e0 := mac_toNat n0 m w0
  have e1 := rstep_nat n1 m w1 (mac n0 m w0).2
  have e2 := rstep_nat n2 m w2 (rstep n1 m w1 (mac n0 m w0).2).2
  have e3 := rstep_nat n3 m w3 (rstep n2 m w2 (rstep n1 m w1 (mac n0 m w0).2).2).2
  have e4 := rstep_nat n4 m w4 (rstep n3 m w3 (rstep n2 m w2 (rstep n1 m w1 (mac n0 m w0).2).2).2).2
  have e5 := rstep_nat n5 m w5
    (rstep n4 m w4 (rstep n3 m w3 (rstep n2 m w2 (rstep n1 m w1 (mac n0 m w0).2).2).2).2).2
  have e6 := rstep_nat n6 m w6
    (rstep n5 m w5 (rstep n4 m w4 (rstep n3 m w3 (rstep n2 m w2 (rstep n1 m w1 (mac n0 m w0).2).2).2).2).2).2
  have e7 := rstep_nat n7 m w7 (rstep n6 m w6
    (rstep n5 m w5 (rstep n4 m w4 (rstep n3 m w3 (rstep n2 m w2 (rstep n1 m w1 (mac n0 m w0).2).2).2).2).2).2).2
  simp only [F, tailA, hsum]
  generalize (mac n0 m w0) = s0 at *
  generalize (rstep n1 m w1 s0.2) = s1 at *
  generalize (rstep n2 m w2 s1.2) = s2 at *
  generalize (rstep n3 m w3 s2.2) = s3 at *
  generalize (rstep n4 m w4 s3.2) = s4 at *
  generalize (rstep n5 m w5 s4.2) = s5 at *
  generalize (rstep n6 m w6 s5.2) = s6 at *
  generalize (rstep n7 m w7 s6.2) = s7 at *
  zify at *
  linear_combination e0 + (2 : ℤ) ^ 64 * e1 + (2 : ℤ) ^ 128 * e2 + (2 : ℤ) ^ 192 * e3 + (2 : ℤ) ^ 256 * e4 +
    (2 : ℤ) ^ 320 * e5 + (2 : ℤ) ^ 384 * e6 + (2 : ℤ) ^ 448 * e7

/-! ## Counters -/

/-- `dec ecx` on `8 - j` leaves `8 - (j + 1)`. -/
theorem dec32_succ (j : Nat) (hj : j < 8) :
    ((BitVec.ofNat 64 (8 - j)).setWidth 32 - 1).setWidth 64 = BitVec.ofNat 64 (8 - (j + 1)) := by
  interval_cases j <;> decide

/-- `dec ecx` on `8 - j` leaves ZF clear while runs remain. -/
theorem dec32_ne (j : Nat) (hj : j < 8) :
    (!((BitVec.ofNat 64 (8 - j)).setWidth 32 - 1 == 0)) = decide (j + 1 < 8) := by
  interval_cases j <;> decide

/-- `red`'s store of its multiplier, at the frame's word `14 - j`. -/
theorem red_store (fp : Addr) (j : Nat) (hj : j < 8) :
    fp + (BitVec.ofNat 64 (8 - j) + 6#64) * 8#64 = wa fp (14 - j) := by
  simp only [wa]; interval_cases j <;> rfl

/-- `tail`'s load of the next multiplier, at the frame's word `13 - j`. -/
theorem tail_load (fp : Addr) (j : Nat) (hj : j < 8) :
    fp + (BitVec.ofNat 64 (8 - j) + 5#64) * 8#64 = wa fp (13 - j) := by
  simp only [wa]; interval_cases j <;> rfl

/-! ## The multipliers' loop -/

/-- The trace of `red`'s loop. -/
def redLoopTrace (np fp : Addr) : List Leak := loopTrace (redTraceJ np fp) 1 0 7

/-- The multipliers stored, from the frame's word 14 down, the first `j` of them. -/
theorem val_rev_succ (g : Nat → BitVec 64) (j : Nat) (v : BitVec 64) (hj : j < 8) :
    val (fun i => Function.update g (14 - j) v (14 - i)) (j + 1) = val (fun i => g (14 - i)) j + v.toNat * 2 ^ (64 * j) := by
  have e1 : gsum (fun i => (Function.update g (14 - j) v (14 - i)).toNat) j = gsum (fun i => (g (14 - i)).toNat) j :=
    gsum_congr fun i hi => by rw [Function.update_of_ne (by omega)]
  simp only [val, gsum, Function.update_self, e1]

/-- `red`'s loop before its run `j`, from `s₀`: `j` multipliers stored from the frame's word 14 down, the next in
`rbx`, the window's low word times `n0'`, and the window times `2^(64j)` the window at the start plus their
multiples of `n`'s first eight words. -/
structure RedInv (s₀ s : S) (k : Nat) (np fp n0' : Addr) (n g : Nat → BitVec 64) (j : Nat) : Prop where
  frame : Frame s₀ s [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
  rcx : s.vg.gpr .rcx = BitVec.ofNat 64 (8 - j)
  rax : s.vg.gpr .rax = n 0
  rbx : (s.vg.gpr .rbx).toNat = (s.vg.gpr .r8).toNat * n0'.toNat % 2 ^ 64
  mem : ∃ g', Mems s₀.vg.mem s.vg.mem k np fp n g' ∧ (∀ i, (i < 15 - j ∨ 15 ≤ i) → g' i = g i) ∧
    2 ^ (64 * j) * regs s =
      regs s₀ + val (fun i => g' (14 - i)) j * hsum [n 0, n 1, n 2, n 3, n 4, n 5, n 6, n 7]

set_option maxHeartbeats 1000000 in
/-- `red`'s eight runs keep `RedInv`, from none of the multipliers to all eight. -/
theorem redLoop_ok (s₀ : S) (k : Nat) (ap np fp n0' : Addr) (n g : Nat → BitVec 64) (hk : 8 ≤ k)
    (ar : Arr s₀ k ap np fp) (hrsp : s₀.vg.gpr .rsp = fp) (hrbp : s₀.vg.gpr .rbp = np)
    (hg5 : g 5 = n0') (hn0 : ((n 0).toNat * n0'.toNat + 1) % 2 ^ 64 = 0)
    (hI : RedInv s₀ s₀ k np fp n0' n g 0) :
    ∃ s', Exec I (.loop (.block Rind.X86_64.Sqr8x.red) (.vg .ne)) s₀ (redLoopTrace np fp) s' ∧
      RedInv s₀ s' k np fp n0' n g 8 := by
  have hb := ar
  obtain ⟨hk', hap, hnp, hfp, sepA, sepN, -, -, -, -, -⟩ := hb
  have step : ∀ j s, RedInv s₀ s k np fp n0' n g j → j < 8 →
      ∃ s', Exec I (.block Rind.X86_64.Sqr8x.red) s (redTraceJ np fp j) s' ∧
        I.eval (.vg .ne) s' = some (decide (j + 1 < 8)) ∧ RedInv s₀ s' k np fp n0' n g (j + 1) := by
    intro j s hI hj
    obtain ⟨hF, hcx, hax, hbx, g', hM, hg', hv⟩ := hI
    have ar' := ar.frame hF
    have hsp : s.vg.gpr .rsp = fp := (hF.gpr .rsp (by simp)).trans hrsp
    have hbp : s.vg.gpr .rbp = np := (hF.gpr .rbp (by simp)).trans hrbp
    have hq : fp + (s.vg.gpr .rcx + 6#64) * 8#64 = wa fp (14 - j) := by rw [hcx]; exact red_store fp j hj
    have hN0 : s.vg.mem.readW np 64 = n 0 := by
      have := hM.nw 0 (by omega); rwa [wa_zero] at this
    obtain ⟨s', hx, omem, ocx, ozf, obx, oax, o8, o9, o10, o11, o12, o13, o14, o15, oF⟩ :=
      redBlock_ok s k j ap np fp (s.vg.gpr .rbx) n g' hj hk ar' hsp hbp rfl hax hq hN0 hM.nw hM.fw
    have h0 := lo_w0 (n 0) (s.vg.gpr .rbx) (s.vg.gpr .r8) n0' hn0 hbx
    have hs := redA_val (s.vg.gpr .rbx) (n 0) (n 1) (n 2) (n 3) (n 4) (n 5) (n 6) (n 7) (s.vg.gpr .r8)
      (s.vg.gpr .r9) (s.vg.gpr .r10) (s.vg.gpr .r11) (s.vg.gpr .r12) (s.vg.gpr .r13) (s.vg.gpr .r14)
      (s.vg.gpr .r15) h0
    dsimp only at hs
    have hg5' : g' 5 = n0' := by rw [hg' 5 (by omega), hg5]
    refine ⟨s', Exec.block hx, ?_, hF.trans oF, by rw [ocx, hcx, dec32_succ j hj], by rw [oax], ?_,
      Function.update g' (14 - j) (s.vg.gpr .rbx), ?_, ?_, ?_⟩
    · simp only [Rind.X86_64.isa, Rind.X86_64.eval, VG.X86_64.eval, ozf, hcx, Option.map_some]
      exact congrArg some (dec32_ne j hj)
    · rw [obx, o8, hg5', BitVec.toNat_mul, Nat.mul_comm]
    · rw [omem]; exact hM.write hnp hfp sepN (by omega) _
    · intro i hi; rw [Function.update_of_ne (by omega)]; exact hg' i (by omega)
    · simp only [regs] at hv ⊢
      rw [val_rev_succ g' j _ hj, o8, o9, o10, o11, o12, o13, o14, o15]
      exact red_arith _ _ _ _ _ _ j hs hv
  obtain ⟨s', hx, hI'⟩ := loop_ok (body := .block Rind.X86_64.Sqr8x.red) (c := .vg .ne)
    (fun j s => RedInv s₀ s k np fp n0' n g j) (fun j => j < 8) (fun j => decide (j + 1 < 8))
    (redTraceJ np fp) 1 step 7 0 s₀ hI (fun i hi => by omega) (fun i hi => by simp; omega) (by simp)
  exact ⟨s', hx, hI'⟩

/-! ## The tail's loop -/

/-- The trace of `tail`'s loop, at `n`'s word `c`, storing from the frame's word `D`. -/
def tailLoopTrace (np fp : Addr) (c D : Nat) : List Leak := loopTrace (fun j => tailTraceJ np fp c (D + j) j) 1 0 7

/-- `tail`'s loop before its run `j`, at `n`'s word `c`, storing from the frame's word `D`, from `s₀`: `j` words
stored, the multiplier `j` in `rbx`, and the window times `2^(64j)` plus the stores the window at the start plus
the first `j` multipliers' multiples of `n`'s eight words from `c`. -/
structure TailInv (s₀ s : S) (k : Nat) (np fp : Addr) (n g : Nat → BitVec 64) (c D j : Nat) : Prop where
  frame : Frame s₀ s [.rax, .rbx, .rcx, .rdx, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
  rcx : s.vg.gpr .rcx = BitVec.ofNat 64 (8 - j)
  rdi : s.vg.gpr .rdi = wa fp (D + j)
  rax : s.vg.gpr .rax = n c
  rbx : j < 8 → s.vg.gpr .rbx = g (14 - j)
  mem : ∃ g', Mems s₀.vg.mem s.vg.mem k np fp n g' ∧ (∀ i, (i < D ∨ D + j ≤ i) → g' i = g i) ∧
    2 ^ (64 * j) * regs s + val (fun i => g' (D + i)) j =
      regs s₀ + val (fun i => g (14 - i)) j *
        hsum [n c, n (c + 1), n (c + 2), n (c + 3), n (c + 4), n (c + 5), n (c + 6), n (c + 7)]

set_option maxHeartbeats 1000000 in
/-- `tail`'s eight runs keep `TailInv`, from none of the stores to all eight. -/
theorem tailLoop_ok (s₀ : S) (k c D : Nat) (ap np fp : Addr) (n g : Nat → BitVec 64)
    (hc : c + 8 ≤ k) (hD : 15 ≤ D) (hD' : D + 8 ≤ 2 * k + 9)
    (ar : Arr s₀ k ap np fp) (hrsp : s₀.vg.gpr .rsp = fp) (hrbp : s₀.vg.gpr .rbp = wa np c)
    (hI : TailInv s₀ s₀ k np fp n g c D 0) :
    ∃ s', Exec I (.loop (.block Rind.X86_64.Sqr8x.tail) (.vg .ne)) s₀ (tailLoopTrace np fp c D) s' ∧
      TailInv s₀ s' k np fp n g c D 8 := by
  have hb := ar
  obtain ⟨hk', hap, hnp, hfp, sepA, sepN, -, -, -, -, -⟩ := hb
  have step : ∀ j s, TailInv s₀ s k np fp n g c D j → j < 8 →
      ∃ s', Exec I (.block Rind.X86_64.Sqr8x.tail) s (tailTraceJ np fp c (D + j) j) s' ∧
        I.eval (.vg .ne) s' = some (decide (j + 1 < 8)) ∧ TailInv s₀ s' k np fp n g c D (j + 1) := by
    intro j s hI hj
    obtain ⟨hF, hcx, hdi, hax, hbx, g', hM, hg', hv⟩ := hI
    have ar' := ar.frame hF
    have hsp : s.vg.gpr .rsp = fp := (hF.gpr .rsp (by simp)).trans hrsp
    have hbp : s.vg.gpr .rbp = wa np c := (hF.gpr .rbp (by simp)).trans hrbp
    have hld : fp + (s.vg.gpr .rcx + 5#64) * 8#64 = wa fp (13 - j) := by rw [hcx]; exact tail_load fp j hj
    obtain ⟨s', hx, omem, ocx, ozf, obx, oax, odi, o8, o9, o10, o11, o12, o13, o14, o15, oF⟩ :=
      tailBlock_ok s k c (D + j) j ap np fp (s.vg.gpr .rbx) n g' hj hc (by omega) (by omega) ar' hsp hbp hdi rfl hax
        hld hM.nw hM.fw
    have hs := tailA_val (s.vg.gpr .rbx) (n c) (n (c + 1)) (n (c + 2)) (n (c + 3)) (n (c + 4)) (n (c + 5))
      (n (c + 6)) (n (c + 7)) (s.vg.gpr .r8) (s.vg.gpr .r9) (s.vg.gpr .r10) (s.vg.gpr .r11) (s.vg.gpr .r12)
      (s.vg.gpr .r13) (s.vg.gpr .r14) (s.vg.gpr .r15)
    dsimp only at hs
    set F := tailA (s.vg.gpr .rbx) (n c) (n (c + 1)) (n (c + 2)) (n (c + 3)) (n (c + 4)) (n (c + 5))
      (n (c + 6)) (n (c + 7)) (s.vg.gpr .r8) (s.vg.gpr .r9) (s.vg.gpr .r10) (s.vg.gpr .r11) (s.vg.gpr .r12)
      (s.vg.gpr .r13) (s.vg.gpr .r14) (s.vg.gpr .r15) with hFd
    refine ⟨s', Exec.block hx, ?_, hF.trans oF, by rw [ocx, hcx, dec32_succ j hj],
      by rw [odi, show D + j + 1 = D + (j + 1) by omega], by rw [oax], ?_, Function.update g' (D + j) F.1, ?_, ?_, ?_⟩
    · simp only [Rind.X86_64.isa, Rind.X86_64.eval, VG.X86_64.eval, ozf, hcx, Option.map_some]
      exact congrArg some (dec32_ne j hj)
    · intro hj'; rw [obx, hg' (13 - j) (by omega)]; exact congrArg g (by omega)
    · rw [omem]; exact hM.write hnp hfp sepN (by omega) _
    · intro i hi; rw [Function.update_of_ne (by omega)]; exact hg' i (by omega)
    · have e1 : gsum (fun i => (Function.update g' (D + j) F.1 (D + i)).toNat) j =
          gsum (fun i => (g' (D + i)).toNat) j :=
        gsum_congr fun i hi => by rw [Function.update_of_ne (by omega)]
      have e : val (fun i => Function.update g' (D + j) F.1 (D + i)) (j + 1) =
          val (fun i => g' (D + i)) j + F.1.toNat * 2 ^ (64 * j) := by
        simp only [val, gsum, Function.update_self, e1]
      have e2 : val (fun i => g (14 - i)) (j + 1) =
          val (fun i => g (14 - i)) j + (g (14 - j)).toNat * 2 ^ (64 * j) := by
        simp only [val, gsum]
      simp only [regs] at hv ⊢
      rw [e, e2, o8, o9, o10, o11, o12, o13, o14, o15, ← hbx hj]
      exact tail_arith _ _ _ _ _ _ _ _ j hs hv
  obtain ⟨s', hx, hI'⟩ := loop_ok (body := .block Rind.X86_64.Sqr8x.tail) (c := .vg .ne)
    (fun j s => TailInv s₀ s k np fp n g c D j) (fun j => j < 8) (fun j => decide (j + 1 < 8))
    (fun j => tailTraceJ np fp c (D + j) j) 1 step 7 0 s₀ hI (fun i hi => by omega) (fun i hi => by simp; omega)
    (by simp)
  exact ⟨s', hx, hI'⟩

end rind.x86_64.sqr8xred
