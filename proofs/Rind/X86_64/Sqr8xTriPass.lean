module
public import Rind.X86_64.Sqr8xTriInner
@[expose] public section

/-! # bn_sqr8x_internal's triangle: the outer loop

`firstEnd` closes rows 0 and 1, and each pass of the outer loop, `outerHead`, the inner loop, and `outerTail`,
adds the next two rows, until `t`'s words from 1 hold rows 0 to `k - 5`. -/

open VG VG.X86_64 Rind.X86_64.Mul4x rind.x86_64.asm rind.x86_64.acct rind.x86_64.mul4x rind.x86_64.sqrx8x

namespace rind.x86_64.sqr8x

/-- Rows 0 and 1 of the triangle. -/
theorem crossTo_two0 (a : Nat → BitVec 64) (k : Nat) :
    crossTo a k 2 = ((a 0).toNat * val (fun j => a (1 + j)) (k - 1) +
      (a 1).toNat * val (fun j => a (2 + j)) (k - 2) * 2 ^ 128) * 2 ^ 64 := by
  show 0 + (a 0).toNat * val (fun j => a (1 + j)) (k - 1) * 2 ^ (64 * (2 * 0 + 1)) +
    (a 1).toNat * val (fun j => a (2 + j)) (k - 2) * 2 ^ (64 * (2 * 1 + 1)) = _
  ring

/-- Two more rows of the triangle, `i` and `i + 1`. -/
theorem crossTo_two (a : Nat → BitVec 64) (k i : Nat) :
    crossTo a k (i + 2) = crossTo a k i + ((a i).toNat * val (fun j => a (i + 1 + j)) (k - i - 1) +
      (a (i + 1)).toNat * val (fun j => a (i + 2 + j)) (k - i - 2) * 2 ^ 128) * 2 ^ (64 * (2 * i + 1)) := by
  show crossTo a k i + (a i).toNat * val (fun j => a (i + 1 + j)) (k - i - 1) * 2 ^ (64 * (2 * i + 1)) +
    (a (i + 1)).toNat * val (fun j => a (i + 2 + j)) (k - i - 2) * 2 ^ (64 * (2 * (i + 1) + 1)) = _
  rw [show 64 * (2 * (i + 1) + 1) = 64 * (2 * i + 1) + 128 by ring, Nat.pow_add]
  ring

set_option exponentiation.threshold 4096 in
set_option maxHeartbeats 4000000 in
/-- `firstEnd` after the first loop: rows 0 and 1 in `t`, the outer loop's state before its pass 2. -/
theorem firstEnd_inv (s₀ : S) (k N : Nat) (ap np fp : Addr) (a : Nat → BitVec 64) (ar : Arr s₀ k ap np fp)
    (hrsp : s₀.vg.gpr .rsp = fp) (hN : 4 * N + 8 = k) (s : S) (hI : FInv s₀ s k ap fp a (N + 1)) :
    ∃ s', execBlock I Rind.X86_64.Sqr8x.firstEnd s = some (s', tailTrace fp (7 + k)) ∧ PInv s₀ s' k ap fp a 2 := by
  have hk := ar.k29
  have hf : FB fp k := ar.hfp
  obtain ⟨s', hx, w0, w1, hm, hr13, hr12, hrbp, hsum, hF⟩ :=
    firstEnd_ok s k (7 + k) ap np fp (by omega) (ar.frame hI.frame) hI.rdi
  have g : ∀ r, r ∉ [Reg.rax, .rdx, .rbp, .r12, .r13] → s'.vg.gpr r = s.vg.gpr r := hF.gpr
  refine ⟨s', hx, ⟨?_, hI.frame.trans (hF.mono (by decide)), (g .rsi (by decide)).trans hI.rsi, ?_, ?_,
    ((g .rsp (by decide)).trans (hI.frame.gpr .rsp (by decide))).trans hrsp, (g .r9 (by decide)).trans hI.r9, ?_,
    ?_, ?_, ?_⟩⟩
  · rw [hm]; exact (hI.mem.wr ar _ (by omega) w0).wr ar _ (by omega) w1
  · rw [g .rcx (by decide), hI.rcx, show 4 * (N + 1) + 4 = k by omega, off_self k hk]
  · rw [hrbp, hI.rbp, off_add]
  · rw [g .r10 (by decide), hI.r10, hm, tw_wr_ne _ fp k _ _ w1 hf (by omega) (by omega) (by omega),
      tw_wr_ne _ fp k _ _ w0 hf (by omega) (by omega) (by omega)]
    exact congrArg _ (by omega)
  · rw [hr13, hm, tw_wr_ne _ fp k _ _ w1 hf (by omega) (by omega) (by omega), tw_wr_eq _ fp _ _ w0 (by omega)]
  · rw [hr12, hm, tw_wr_eq _ fp _ _ w1 (by omega)]
  · subst hN
    have hS := hI.sum
    rw [hI.rax, hI.r15] at hsum
    rw [hm, show 2 + (4 * N + 8) = 4 * (N + 1) + 4 + 2 by ring,
      val_wr2 s.vg.mem fp _ (4 * (N + 1) + 4) (7 + (4 * N + 8)) w0 w1 hf (by omega) (by omega), crossTo_two0,
      show 4 * N + 8 - 1 = 4 * (N + 1) + 3 by omega, show 4 * N + 8 - 2 = 4 * (N + 1) + 1 + 1 by omega,
      val_one (fun j => a (2 + j)) (4 * (N + 1) + 1)]
    have ea : ∀ x y, x = y → a x = a y := fun _ _ h => h ▸ rfl
    rw [ea (2 + (4 * (N + 1) + 1)) (4 * (N + 1) + 3) (by omega)]
    rw [show (2 : ℕ) ^ (64 * (4 * (N + 1) + 4)) = 2 ^ (64 * (4 * (N + 1) + 1)) * 2 ^ 192 by ring] at hS ⊢
    generalize (2 : ℕ) ^ (64 * (4 * (N + 1) + 1)) = E at hS ⊢
    zify at hS hsum ⊢
    linear_combination hS + (E : ℤ) * 2 ^ 192 * hsum

/-- Pass `i`'s trace. -/
def passTr (ap fp : Addr) (k i : Nat) : List Leak :=
  headTrace ap fp i (2 * i + 1 + 7) ++ (innerLoopTr ap fp i ((k - i - 6) / 2) ++ tailTrace fp (i + 7 + k))

set_option exponentiation.threshold 4096 in
set_option maxHeartbeats 4000000 in
/-- A pass of the outer loop adds rows `i` and `i + 1`. -/
theorem pass_step (s₀ : S) (k : Nat) (ap np fp : Addr) (a : Nat → BitVec 64) (ar : Arr s₀ k ap np fp)
    (i : Nat) (s : S) (hP : PInv s₀ s k ap fp a i) (hR : i + 6 ≤ k ∧ (k - i) % 2 = 0) :
    ∃ s', Exec I Rind.X86_64.Sqr8x.outerPass s (passTr ap fp k i) s' ∧
      I.eval (Rind.X86_64.Cond.vg .ne) s' = some (decide (i + 4 + 2 < k)) ∧ PInv s₀ s' k ap fp a (i + 2) := by
  obtain ⟨D, hD⟩ : ∃ D, i + 6 + 2 * D = k := ⟨(k - i - 6) / 2, by omega⟩
  have hk := ar.k29
  have hf : FB fp k := ar.hfp
  obtain ⟨s₁, x1, h1⟩ := head_inv s₀ s k i ap np fp a ar hP hR.1
  obtain ⟨s₂, x2, h2⟩ := innerLoop_ok s₀ s k i D ap np fp a ar hD s₁ h1
  obtain ⟨s₃, x3, w0, w1, hm, hr13, hr12, hrbp, hzf, hsum, hF⟩ :=
    tail_ok s₂ k (i + 7 + k) ap np fp (by omega) (ar.frame h2.frame) h2.rdi
  have g : ∀ r, r ∉ [Reg.rax, .rdx, .rbp, .r12, .r13] → s₃.vg.gpr r = s₂.vg.gpr r := hF.gpr
  refine ⟨s₃, ?_, ?_, ⟨?_, h2.frame.trans (hF.mono (by decide)), (g .rsi (by decide)).trans h2.rsi, ?_, ?_,
    (g .rsp (by decide)).trans h2.rsp, (g .r9 (by decide)).trans h2.r9, ?_, ?_, ?_, ?_⟩⟩
  · rw [passTr, show (k - i - 6) / 2 = D by omega]
    exact Exec.seq (Exec.block x1) (Exec.seq x2 (Exec.block x3))
  · rw [sqrx8x.eval_ne hzf, h2.rbp, off_add, off_zf' _ _ (by omega) hk, not_dec_eq _ _ (by omega)]
  · rw [hm]; exact (h2.mem.wr ar _ (by omega) w0).wr ar _ (by omega) w1
  · rw [g .rcx (by decide), h2.rcx, show i + 4 + 2 * (D + 1) = k by omega, off_self k hk]
  · rw [hrbp, h2.rbp, off_add]
  · rw [g .r10 (by decide), h2.r10, hm, tw_wr_ne _ fp k _ _ w1 hf (by omega) (by omega) (by omega),
      tw_wr_ne _ fp k _ _ w0 hf (by omega) (by omega) (by omega)]
    exact congrArg _ (by omega)
  · rw [hr13, hm, tw_wr_ne _ fp k _ _ w1 hf (by omega) (by omega) (by omega), tw_wr_eq _ fp _ _ w0 (by omega)]
  · rw [hr12, hm, tw_wr_eq _ fp _ _ w1 (by omega)]
  · subst hD
    have hS := h2.sum
    have hPs := hP.sum
    rw [h2.rax, h2.r15] at hsum
    rw [hm, show i + 2 + (i + 6 + 2 * D) = 2 * i + 4 + 2 * (D + 1) + 2 by ring,
      val_wr2 s₂.vg.mem fp _ (2 * i + 4 + 2 * (D + 1)) (i + 7 + (i + 6 + 2 * D)) w0 w1 hf (by omega) (by omega),
      crossTo_two, show i + 6 + 2 * D - i - 1 = 2 * (D + 1) + 3 by omega,
      show i + 6 + 2 * D - i - 2 = 2 * (D + 1) + 1 + 1 by omega, val_one (fun j => a (i + 2 + j)) (2 * (D + 1) + 1)]
    have ea : ∀ x y, x = y → a x = a y := fun _ _ h => h ▸ rfl
    rw [ea (i + 2 + (2 * (D + 1) + 1)) (i + 3 + 2 * (D + 1)) (by omega)]
    rw [show i + (i + 6 + 2 * D) = 2 * i + 4 + 2 * (D + 1) by ring] at hPs
    rw [hPs] at hS
    rw [show (2 : ℕ) ^ (64 * (2 * i + 4 + 2 * (D + 1))) =
      2 ^ (64 * (2 * i + 1)) * 2 ^ (64 * (2 * (D + 1) + 1)) * 2 ^ 128 by ring] at hS ⊢
    generalize (2 : ℕ) ^ (64 * (2 * i + 1)) = F at hS ⊢
    generalize (2 : ℕ) ^ (64 * (2 * (D + 1) + 1)) = G at hS ⊢
    zify at hS hsum ⊢
    linear_combination hS + (F : ℤ) * G * 2 ^ 128 * hsum

/-- The outer loop's trace, `M + 1` passes from 2. -/
def outerLoopTr (ap fp : Addr) (k M : Nat) : List Leak := loopTrace (passTr ap fp k) 2 2 M

/-- The outer loop, `M + 1` passes, `k = 2M + 8`: rows 0 to `k - 5` in `t`. -/
theorem outerLoop_ok (s₀ : S) (k M : Nat) (ap np fp : Addr) (a : Nat → BitVec 64) (ar : Arr s₀ k ap np fp)
    (hM : 2 * M + 8 = k) (s : S) (h0 : PInv s₀ s k ap fp a 2) :
    ∃ s', Exec I (.loop Rind.X86_64.Sqr8x.outerPass (Rind.X86_64.Cond.vg .ne)) s (outerLoopTr ap fp k M) s' ∧
      PInv s₀ s' k ap fp a (k - 4) := by
  obtain ⟨s', hx, hI⟩ := loop_ok (body := Rind.X86_64.Sqr8x.outerPass) (c := Rind.X86_64.Cond.vg .ne)
    (fun i s => PInv s₀ s k ap fp a i) (fun i => i + 6 ≤ k ∧ (k - i) % 2 = 0) (fun i => decide (i + 4 + 2 < k))
    (passTr ap fp k) 2 (fun i s hI hR => pass_step s₀ k ap np fp a ar i s hI hR)
    M 2 s h0 (fun e he => ⟨by omega, by omega⟩) (fun e he => decide_eq_true (by omega)) (decide_eq_false (by omega))
  exact ⟨s', hx, by rwa [show 2 + 2 * (M + 1) = k - 4 by omega] at hI⟩

end rind.x86_64.sqr8x
