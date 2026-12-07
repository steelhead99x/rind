module
public import Rind.X86_64.Sqr8xShiftVal
@[expose] public section

/-! # bn_sqr8x_internal's shift loop

`triEndB` and the runs of `shift`, against `t` as the triangle left it, in `sT`: before run `j`, `t`'s words below
`8j + 4` hold the doubled words and the squares so far, the carry into word `8j + 4` in `r15`'s mask and the top
bit of word `8j + 3` in `r14`. -/

open VG VG.X86_64 Rind.X86_64.Mul4x rind.x86_64.asm rind.x86_64.acct rind.x86_64.mul4x rind.x86_64.sqrx8x

set_option exponentiation.threshold 4096

namespace rind.x86_64.sqr8x

/-- `t`'s words 1 to `n`, in `M`. -/
abbrev tv (M : Mem) (fp : Addr) (n : Nat) : Nat := val (fun i => tw M fp (i + 1)) n

/-- The shift loop before run `j`, or after the last for `4j + 4 = k`, against the triangle's state `sT`. -/
structure SI (sT s : S) (k : Nat) (ap fp : Addr) (a : Nat → BitVec 64) (j : Nat) : Prop where
  frame : Frame sT s allRegs
  keeps : Keeps sT.vg.mem s.vg.mem fp k
  hA : ∀ i < k, s.vg.mem.readW (wa ap i) 64 = a i
  hj : 4 * j + 4 ≤ k
  rsi : s.vg.gpr .rsi = wa ap k
  rbp : s.vg.gpr .rbp = BitVec.ofNat 64 (2 ^ 64 - 8 * k + 32 + 32 * j)
  rcx : s.vg.gpr .rcx = 0
  r9 : s.vg.gpr .r9 = BitVec.ofNat 64 (8 * k)
  rdi : s.vg.gpr .rdi = wa fp (8 * j + 15)
  rax : s.vg.gpr .rax = a (4 * j + 2)
  r10 : s.vg.gpr .r10 = tw sT.vg.mem fp (8 * j + 4)
  r11 : s.vg.gpr .r11 = tw sT.vg.mem fp (8 * j + 5)
  r14 : s.vg.gpr .r14 = tw sT.vg.mem fp (8 * j + 3) >>> 63
  rest : ∀ q, 8 * j + 6 ≤ q → q < 2 * k → tw s.vg.mem fp q = tw sT.vg.mem fp q
  sum : ∃ c : Bool, s.vg.gpr .r15 = 0 - (BitVec.ofBool c).setWidth 64 ∧
    val (tw s.vg.mem fp) (8 * j + 4) +
      2 ^ (64 * (8 * j + 4)) * (c.toNat + (tw sT.vg.mem fp (8 * j + 3) >>> 63).toNat) =
      2 * 2 ^ 64 * tv sT.vg.mem fp (8 * j + 3) + sqs a (4 * j + 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `triEndB`, from the triangle's result: the shift loop's invariant before its first run. -/
theorem si_base (s₀ s : S) (k : Nat) (ap np fp : Addr) (a n : Nat → BitVec 64) (n0 : BitVec 64)
    (hT : TriPost s₀ s k ap np fp a n n0) :
    ∃ s', execBlock I triEndB s = some (s', tbTrace ap fp 0) ∧ SI s s' k ap fp a 0 := by
  have hC := hT.ctx
  obtain ⟨hk, hap, hnp, hfp, sepA, sepN, rA, rN, LF, hLF, rF⟩ := id hC.ar
  have hk8 := hC.k8
  have hb : s.vg.gpr .rsi + s.vg.gpr .rbp * 1#64 = wa ap (0 + 2) := by
    rw [hT.rsi, hT.rbp]; simp only [wa]; bv_omega
  obtain ⟨s1, x1, o0, o1, o2, o3, c, m1, di1, bp1, ax1, r101, r111, r141, r151, e1, F1⟩ :=
    tb_ok s k 0 ap np fp a rfl hk8 hC.ar hT.rsp hb hT.rcx hT.r14 hT.r15 hC.hA
  have mw : s1.vg.mem = wrs s.vg.mem fp 0 [o0, o1, o2, o3] := by rw [m1]; rfl
  obtain ⟨K1, A1⟩ := keeps_wrs (Keeps.refl s.vg.mem fp k) hC.hA hk hap hfp sepA 0 [o0, o1, o2, o3]
    (by simp only [List.length_cons, List.length_nil]; omega)
  rw [← mw] at K1 A1
  refine ⟨s1, x1, F1.mono (by decide), K1, A1, by omega, ?_, ?_, ?_, ?_, di1, ax1, r101, r111, r141, ?_,
    ⟨c, r151, ?_⟩⟩
  · rw [F1.gpr .rsi (by decide)]; exact hT.rsi
  · rw [bp1, hT.rbp]; simp only [wa]; bv_omega
  · rw [F1.gpr .rcx (by decide)]; exact hT.rcx
  · rw [F1.gpr .r9 (by decide)]; exact hT.r9
  · intro q h1 h2
    show s1.vg.mem.readW _ 64 = _
    rw [mw]; rd_simp
  · have V := val_wrs_top s.vg.mem fp 0 [o0, o1, o2, o3] (by simp only [List.length_cons, List.length_nil]; omega)
    rw [← mw, show [o0, o1, o2, o3].length = 4 from rfl] at V
    have f1 := dw_fact (tw s.vg.mem fp 1) 0
    have f2 := dw_fact (tw s.vg.mem fp 2) (tw s.vg.mem fp 1)
    have f3 := dw_fact (tw s.vg.mem fp 3) (tw s.vg.mem fp 2)
    have z : ((0 : BitVec 64) >>> 63).toNat = 0 := by decide
    simp only [Nat.mul_zero, Nat.zero_add] at V e1 ⊢
    rw [V]
    simp only [tv, val, gsum, sqs, hsum, z] at f1 e1 ⊢
    zify at e1 f1 f2 f3 ⊢
    push_cast at e1 f1 f2 f3 ⊢
    linear_combination e1 + 2 ^ 64 * f1 + 2 ^ 128 * f2 + 2 ^ 192 * f3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Run `j` of the shift loop, `4j + 8 ≤ k`: the invariant before run `j + 1`, and whether that is the last. -/
theorem si_step (sT : S) (k : Nat) (ap np fp : Addr) (a n : Nat → BitVec 64) (n0 : BitVec 64)
    (hC : Ctx sT k ap np fp a n n0) (j : Nat) (s : S) (hI : SI sT s k ap fp a j) (hj : 4 * j + 8 ≤ k) :
    ∃ s', Exec I (.block Rind.X86_64.Sqr8x.shift) s (shTrace ap fp j) s' ∧
      I.eval (Rind.X86_64.Cond.vg .ne) s' = some (decide (4 * j + 8 < k)) ∧ SI sT s' k ap fp a (j + 1) := by
  obtain ⟨hk, hap, hnp, hfp, sepA, sepN, rA, rN, LF, hLF, rF⟩ := id hC.ar
  have hb : s.vg.gpr .rsi + s.vg.gpr .rbp * 1#64 = wa ap (4 * j + 4) := by
    rw [hI.rsi, hI.rbp]; simp only [wa]; bv_omega
  obtain ⟨c, hr15, hS⟩ := hI.sum
  obtain ⟨s1, x1, o0, o1, o2, o3, o4, o5, o6, o7, c', m1, di1, bp1, zf1, ax1, r101, r111, r141, r151, e1, F1⟩ :=
    sh_ok s k j ap np fp a (tw sT.vg.mem fp (8 * j + 3)) c hj (hC.ar.frame hI.frame) hb hI.rdi hI.rcx hI.rax
      hI.r14 hr15 hI.hA
  have hw : ∀ i, 6 ≤ i → i ≤ 13 → s.vg.mem.readW (wa fp (8 * j + i + 7)) 64 = tw sT.vg.mem fp (8 * j + i) :=
    fun i h1 h2 => hI.rest _ (by omega) (by omega)
  have h13 : s.vg.mem.readW (wa fp (8 * j + 13)) 64 = tw sT.vg.mem fp (8 * j + 6) := hw 6 (by omega) (by omega)
  have h14 : s.vg.mem.readW (wa fp (8 * j + 14)) 64 = tw sT.vg.mem fp (8 * j + 7) := hw 7 (by omega) (by omega)
  have h15 : s.vg.mem.readW (wa fp (8 * j + 15)) 64 = tw sT.vg.mem fp (8 * j + 8) := hw 8 (by omega) (by omega)
  have h16 : s.vg.mem.readW (wa fp (8 * j + 16)) 64 = tw sT.vg.mem fp (8 * j + 9) := hw 9 (by omega) (by omega)
  have h17 : s.vg.mem.readW (wa fp (8 * j + 17)) 64 = tw sT.vg.mem fp (8 * j + 10) := hw 10 (by omega) (by omega)
  have h18 : s.vg.mem.readW (wa fp (8 * j + 18)) 64 = tw sT.vg.mem fp (8 * j + 11) := hw 11 (by omega) (by omega)
  have h19 : s.vg.mem.readW (wa fp (8 * j + 19)) 64 = tw sT.vg.mem fp (8 * j + 12) := hw 12 (by omega) (by omega)
  have h20 : s.vg.mem.readW (wa fp (8 * j + 20)) 64 = tw sT.vg.mem fp (8 * j + 13) := hw 13 (by omega) (by omega)
  rw [h13, h14, h15, h16, h17, h18, hI.r10, hI.r11] at e1
  have mw : s1.vg.mem = wrs s.vg.mem fp (8 * j + 4) [o0, o1, o2, o3, o4, o5, o6, o7] := by
    rw [m1]; simp only [wrs, Nat.add_assoc, Nat.reduceAdd]
  obtain ⟨K1, A1⟩ := keeps_wrs hI.keeps hI.hA hk hap hfp sepA (8 * j + 4) [o0, o1, o2, o3, o4, o5, o6, o7]
    (by simp only [List.length_cons, List.length_nil]; omega)
  rw [← mw] at K1 A1
  refine ⟨s1, Exec.block x1, ?_, hI.frame.trans (F1.mono (by decide)), K1, A1, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ⟨c', r151, ?_⟩⟩
  · rw [rind.x86_64.sqrx8x.eval_ne zf1, hI.rbp, rbp_zero k j hj hk]
    by_cases h : 4 * j + 8 = k
    · simp [h]
    · simp [h]; omega
  · rw [F1.gpr .rsi (by decide)]; exact hI.rsi
  · rw [bp1, hI.rbp]; simp only [wa]; bv_omega
  · rw [F1.gpr .rcx (by decide)]; exact hI.rcx
  · rw [F1.gpr .r9 (by decide)]; exact hI.r9
  · rw [di1, show 8 * (j + 1) + 15 = 8 * j + 23 by ring]
  · rw [ax1, show 4 * (j + 1) + 2 = 4 * j + 6 by ring]
  · rw [r101, show 8 * (j + 1) + 4 = 8 * j + 12 by ring, h19]
  · rw [r111, show 8 * (j + 1) + 5 = 8 * j + 13 by ring, h20]
  · rw [r141, show 8 * (j + 1) + 3 = 8 * j + 11 by ring, h18]
  · intro q h1 h2
    rw [← hI.rest q (by omega) h2]
    show s1.vg.mem.readW _ 64 = s.vg.mem.readW _ 64
    rw [mw]; rd_simp
  · have V := val_wrs_top s.vg.mem fp (8 * j + 4) [o0, o1, o2, o3, o4, o5, o6, o7]
      (by simp only [List.length_cons, List.length_nil]; omega)
    rw [← mw, show [o0, o1, o2, o3, o4, o5, o6, o7].length = 8 from rfl] at V
    rw [show 8 * (j + 1) + 4 = 8 * j + 4 + 8 by ring, V, show 8 * (j + 1) + 3 = 8 * j + 3 + 8 by ring, tv, val_add8,
      show 4 * (j + 1) + 2 = 4 * j + 2 + 4 by ring, sqs_add4]
    rw [tv] at hS
    simp only [Nat.add_assoc, Nat.reduceAdd, hsum] at hS ⊢
    have f0 := dw_fact (tw sT.vg.mem fp (8 * j + 4)) (tw sT.vg.mem fp (8 * j + 3))
    have f1 := dw_fact (tw sT.vg.mem fp (8 * j + 5)) (tw sT.vg.mem fp (8 * j + 4))
    have f2 := dw_fact (tw sT.vg.mem fp (8 * j + 6)) (tw sT.vg.mem fp (8 * j + 5))
    have f3 := dw_fact (tw sT.vg.mem fp (8 * j + 7)) (tw sT.vg.mem fp (8 * j + 6))
    have f4 := dw_fact (tw sT.vg.mem fp (8 * j + 8)) (tw sT.vg.mem fp (8 * j + 7))
    have f5 := dw_fact (tw sT.vg.mem fp (8 * j + 9)) (tw sT.vg.mem fp (8 * j + 8))
    have f6 := dw_fact (tw sT.vg.mem fp (8 * j + 10)) (tw sT.vg.mem fp (8 * j + 9))
    have f7 := dw_fact (tw sT.vg.mem fp (8 * j + 11)) (tw sT.vg.mem fp (8 * j + 10))
    have eA : (2 : Nat) ^ (64 * (8 * j + 4)) = 2 ^ (64 * (8 * j + 3)) * 2 ^ 64 := by rw [← pow_add]; ring_nf
    have eB : (2 : Nat) ^ (64 * (8 * j + 12)) = 2 ^ (64 * (8 * j + 3)) * 2 ^ 576 := by rw [← pow_add]; ring_nf
    have eC : (2 : Nat) ^ (128 * (4 * j + 2)) = 2 ^ (64 * (8 * j + 3)) * 2 ^ 64 := by rw [← pow_add]; ring_nf
    rw [eA] at hS
    rw [eA, eB, eC]
    generalize (2 : Nat) ^ (64 * (8 * j + 3)) = B at hS ⊢
    zify at e1 hS f0 f1 f2 f3 f4 f5 f6 f7 ⊢
    push_cast at e1 hS f0 f1 f2 f3 f4 f5 f6 f7 ⊢
    linear_combination hS + B * 2 ^ 64 * e1 + B * 2 ^ 64 * f0 + B * 2 ^ 128 * f1 + B * 2 ^ 192 * f2 +
      B * 2 ^ 256 * f3 + B * 2 ^ 320 * f4 + B * 2 ^ 384 * f5 + B * 2 ^ 448 * f6 + B * 2 ^ 512 * f7

/-- The shift loop's runs, `k / 4 - 1` of them. -/
theorem si_loop (sT : S) (k : Nat) (ap np fp : Addr) (a n : Nat → BitVec 64) (n0 : BitVec 64)
    (hC : Ctx sT k ap np fp a n n0) (s : S) (hI : SI sT s k ap fp a 0) :
    ∃ s', Exec I (.loop (.block Rind.X86_64.Sqr8x.shift) (Rind.X86_64.Cond.vg .ne)) s
      (loopTrace (shTrace ap fp) 1 0 (k / 4 - 2)) s' ∧ SI sT s' k ap fp a (k / 4 - 1) := by
  have hk8 := hC.k8
  have hk0 := hC.k0
  obtain ⟨s', hx, hI'⟩ := loop_ok (body := .block Rind.X86_64.Sqr8x.shift) (c := Rind.X86_64.Cond.vg .ne)
    (fun j s => SI sT s k ap fp a j) (fun j => 4 * j + 8 ≤ k) (fun j => decide (4 * j + 8 < k)) (shTrace ap fp) 1
    (fun j s hI hj => si_step sT k ap np fp a n n0 hC j s hI hj)
    (k / 4 - 2) 0 s hI (fun i hi => by omega) (fun i hi => by simp only [decide_eq_true_eq]; omega)
    (by simp only [decide_eq_false_iff_not]; omega)
  refine ⟨s', hx, ?_⟩
  rwa [show 0 + 1 * (k / 4 - 2 + 1) = k / 4 - 1 by omega] at hI'

end rind.x86_64.sqr8x
