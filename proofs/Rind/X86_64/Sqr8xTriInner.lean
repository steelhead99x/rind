module
public import Rind.X86_64.Sqr8xTriLoop
@[expose] public section

/-! # bn_sqr8x_internal's triangle: a row pair's head and inner loop

A pass adds rows `i` and `i + 1`, `a_i` and `a_{i+1}` times the words of `a` above them, into `t` from word
`2i + 1`: `outerHead` its first products, then the loop of `inner` two words of `a` a run, keeping the two words
not yet stored in `r11` and `r13`, and `t`'s words above them as the pass found them. -/

open VG VG.X86_64 Rind.X86_64.Mul4x rind.x86_64.asm rind.x86_64.acct rind.x86_64.mul4x rind.x86_64.sqrx8x

namespace rind.x86_64.sqr8x

/-- The outer loop before its pass `i`: `t`'s words 1 to `i + k - 1` are rows 0 to `i - 1`, the last three also
in `r10`, `r13`, and `r12`; `rbp` at `a_{i+4}`. -/
structure PInv (s₀ s : S) (k : Nat) (ap fp : Addr) (a : Nat → BitVec 64) (i : Nat) : Prop where
  mem : MemOk s₀.vg.mem s.vg.mem k ap fp a
  frame : Frame s₀ s allRegs
  rsi : s.vg.gpr .rsi = wa ap k
  rcx : s.vg.gpr .rcx = 0
  rbp : s.vg.gpr .rbp = off k (i + 4)
  rsp : s.vg.gpr .rsp = fp
  r9 : s.vg.gpr .r9 = BitVec.ofNat 64 (8 * k)
  r10 : s.vg.gpr .r10 = tw s.vg.mem fp (i + k - 3)
  r13 : s.vg.gpr .r13 = tw s.vg.mem fp (i + k - 2)
  r12 : s.vg.gpr .r12 = tw s.vg.mem fp (i + k - 1)
  sum : val (tw s.vg.mem fp) (i + k) = val (tw s₀.vg.mem fp) 1 + crossTo a k i

/-- Pass `i`'s inner loop before its run `d`, from the pass's start `sp`: `t`'s words to `2i + 2d + 3` and
`r11 + r13` above them are `t`'s as `sp` had them plus rows `i` and `i + 1` so far, `a_i` times `a_{i+1}` to
`a_{i+2d+3}` and `a_{i+1}` times `a_{i+2}` to `a_{i+2d+2}`; the words above as `sp` had them; `rcx` at
`a_{i+2d+4}`, and `rax` and `r10` the last word of `a` read and of `t` stored. -/
structure IInv (s₀ sp s : S) (k : Nat) (ap fp : Addr) (a : Nat → BitVec 64) (i d : Nat) : Prop where
  mem : MemOk s₀.vg.mem s.vg.mem k ap fp a
  frame : Frame s₀ s allRegs
  rsi : s.vg.gpr .rsi = wa ap k
  rdi : s.vg.gpr .rdi = wa fp (i + 7 + k)
  rcx : s.vg.gpr .rcx = off k (i + 4 + 2 * d)
  rbp : s.vg.gpr .rbp = off k (i + 4)
  rsp : s.vg.gpr .rsp = fp
  r9 : s.vg.gpr .r9 = BitVec.ofNat 64 (8 * k)
  r14 : s.vg.gpr .r14 = a i
  r15 : s.vg.gpr .r15 = a (i + 1)
  rax : s.vg.gpr .rax = a (i + 3 + 2 * d)
  r10 : s.vg.gpr .r10 = tw s.vg.mem fp (2 * i + 3 + 2 * d)
  above : ∀ τ, 2 * i + 4 + 2 * d ≤ τ → τ < 2 * k + 2 → tw s.vg.mem fp τ = tw sp.vg.mem fp τ
  sum : val (tw s.vg.mem fp) (2 * i + 4 + 2 * d) +
      ((s.vg.gpr .r11).toNat + (s.vg.gpr .r13).toNat) * 2 ^ (64 * (2 * i + 4 + 2 * d)) =
    val (tw sp.vg.mem fp) (2 * i + 4 + 2 * d) + ((a i).toNat * val (fun j => a (i + 1 + j)) (2 * d + 3) +
      (a (i + 1)).toNat * val (fun j => a (i + 2 + j)) (2 * d + 1) * 2 ^ 128) * 2 ^ (64 * (2 * i + 1))

/-- `outerHead`'s sums for pass `i`. -/
theorem head_addrs (ap fp : Addr) (k i : Nat) (hk : k < 2 ^ 29) :
    wa ap k + off k (i + 4) * 1#64 = wa ap (i + 4) ∧
    fp + BitVec.ofNat 64 (8 * k) * 2#64 = wa fp (2 * k) ∧
    wa fp (2 * k + 7) + off k (i + 4) * 1#64 = wa fp (i + 7 + k + 4) ∧
    wa fp (i + 7 + k) + off k (i + 4) * 1#64 = wa fp (2 * i + 1 + 7 + 3) := by
  refine ⟨wa_off0 ap k _ hk, by simp only [wa]; bv_omega, ?_, wa_off fp (i + 7) k _ _ hk (by omega)⟩
  rw [show 2 * k + 7 = k + 7 + k by omega]
  exact wa_off fp (k + 7) k _ _ hk (by omega)

set_option exponentiation.threshold 4096 in
set_option maxHeartbeats 4000000 in
/-- `outerHead` for pass `i`: the inner loop's state before its first run. -/
theorem head_inv (s₀ sp : S) (k i : Nat) (ap np fp : Addr) (a : Nat → BitVec 64) (ar : Arr s₀ k ap np fp)
    (hP : PInv s₀ sp k ap fp a i) (hi : i + 6 ≤ k) :
    ∃ s₁, execBlock I Rind.X86_64.Sqr8x.outerHead sp = some (s₁, headTrace ap fp i (2 * i + 1 + 7)) ∧
      IInv s₀ sp s₁ k ap fp a i 0 := by
  have hk := ar.k29
  have hf : FB fp k := ar.hfp
  obtain ⟨e1, e2, e3, e4⟩ := head_addrs ap fp k i hk
  obtain ⟨s₁, hx, w0, w1, w2, hm, hrcx, hrdi, hrax, hr14, hr15, hr10, hsum, hF⟩ :=
    head_ok sp k i (2 * i + 1 + 7) (i + 7 + k) ap np fp a (by omega) (by omega) (ar.frame hP.frame)
      (by rw [hP.rsi, hP.rbp]; exact e1) (by rw [hP.rsp, hP.r9]; exact e2)
      (by rw [hP.rbp]; exact e3) (by rw [hP.rbp]; exact e4) hP.mem.hA
  have g : ∀ r, r ∉ [Reg.rax, .rbx, .rcx, .rdx, .rdi, .r10, .r11, .r12, .r13, .r14, .r15] →
      s₁.vg.gpr r = sp.vg.gpr r := hF.gpr
  refine ⟨s₁, hx, ⟨?_, hP.frame.trans (hF.mono (by decide)), (g .rsi (by decide)).trans hP.rsi, hrdi, ?_,
    (g .rbp (by decide)).trans hP.rbp, (g .rsp (by decide)).trans hP.rsp, (g .r9 (by decide)).trans hP.r9, hr14,
    hr15, ?_, ?_, ?_, ?_⟩⟩
  · rw [hm]; exact ((hP.mem.wr ar _ (by omega) w0).wr ar _ (by omega) w1).wr ar _ (by omega) w2
  · exact hrcx.trans (hP.rbp.trans (congrArg (off k) (by omega)))
  · exact hrax.trans (congrArg a (by omega))
  · rw [hr10, hm]; exact (tw_wr_eq _ fp _ _ w2 (by omega)).symm
  · intro τ h1 h2
    rw [hm, tw_wr_ne _ fp k _ τ w2 hf (by omega) (by omega) (by omega),
      tw_wr_ne _ fp k _ τ w1 hf (by omega) (by omega) (by omega),
      tw_wr_ne _ fp k _ τ w0 hf (by omega) (by omega) (by omega)]
  · have o1 : sp.vg.mem.readW (wa fp (2 * i + 1 + 7 + 1)) 64 = tw sp.vg.mem fp (2 * i + 1 + 1) := by
      rw [show 2 * i + 1 + 7 + 1 = 2 * i + 1 + 1 + 7 by omega]
    have o2 : sp.vg.mem.readW (wa fp (2 * i + 1 + 7 + 2)) 64 = tw sp.vg.mem fp (2 * i + 1 + 2) := by
      rw [show 2 * i + 1 + 7 + 2 = 2 * i + 1 + 2 + 7 by omega]
    have o0 : sp.vg.mem.readW (wa fp (2 * i + 1 + 7)) 64 = tw sp.vg.mem fp (2 * i + 1) := rfl
    rw [o0, o1, o2] at hsum
    have h1 : val (fun j => a (i + 1 + j)) (2 * 0 + 3) =
        0 + (a (i + 1)).toNat * 2 ^ (64 * 0) + (a (i + 2)).toNat * 2 ^ (64 * 1) +
          (a (i + 3)).toNat * 2 ^ (64 * 2) := rfl
    have h2 : val (fun j => a (i + 2 + j)) (2 * 0 + 1) = 0 + (a (i + 2)).toNat * 2 ^ (64 * 0) := rfl
    rw [hm, h1, h2, show 2 * i + 4 + 2 * 0 = 2 * i + 1 + 3 by ring,
      val_wr3 sp.vg.mem fp k (2 * i + 1) (2 * i + 1 + 7) w0 w1 w2 hf rfl (by omega),
      val_three (tw sp.vg.mem fp) (2 * i + 1),
      show (2 : ℕ) ^ (64 * (2 * i + 1 + 3)) = 2 ^ (64 * (2 * i + 1)) * 2 ^ 192 by ring]
    generalize (2 : ℕ) ^ (64 * (2 * i + 1)) = F
    zify at hsum ⊢
    linear_combination (F : ℤ) * hsum

/-- Pass `i`'s inner run `d`'s trace. -/
def innerTr (ap fp : Addr) (i d : Nat) : List Leak := innerTrace ap fp (i + 4 + 2 * d) (2 * i + 4 + 2 * d + 7)

set_option exponentiation.threshold 4096 in
set_option maxHeartbeats 4000000 in
/-- A run of `inner` keeps the loop's state, two words on. -/
theorem inner_step (s₀ sp : S) (k i : Nat) (ap np fp : Addr) (a : Nat → BitVec 64) (ar : Arr s₀ k ap np fp)
    (d : Nat) (s : S) (hI : IInv s₀ sp s k ap fp a i d) (hd : i + 6 + 2 * d ≤ k) :
    ∃ s', Exec I (.block Rind.X86_64.Sqr8x.inner) s (innerTr ap fp i d) s' ∧
      I.eval (Rind.X86_64.Cond.vg .ne) s' = some (decide (i + 4 + 2 * d + 2 < k)) ∧
      IInv s₀ sp s' k ap fp a i (d + 1) := by
  have hk := ar.k29
  have hf : FB fp k := ar.hfp
  obtain ⟨s', hx, w0, w1, hm, hrcx, hzf, hrax, hr10, hsum, hF⟩ :=
    inner_ok s k (i + 4 + 2 * d) (2 * i + 4 + 2 * d + 7) ap np fp a (by omega) (by omega) (ar.frame hI.frame)
      (by rw [hI.rsi, hI.rcx]; exact wa_off0 ap k _ hk)
      (by rw [hI.rdi, hI.rcx]; exact wa_off fp (i + 7) k _ _ hk (by omega))
      (by rw [hI.rdi, hI.rcx]; exact wa_off_c fp (i + 7) k _ 2 _ hk (by omega))
      hI.mem.hA
  have g : ∀ r, r ∉ [Reg.rax, .rbx, .rcx, .rdx, .r10, .r11, .r12, .r13] → s'.vg.gpr r = s.vg.gpr r := hF.gpr
  refine ⟨s', Exec.block hx, ?_, ⟨?_, hI.frame.trans (hF.mono (by decide)), (g .rsi (by decide)).trans hI.rsi,
    (g .rdi (by decide)).trans hI.rdi, ?_, (g .rbp (by decide)).trans hI.rbp, (g .rsp (by decide)).trans hI.rsp,
    (g .r9 (by decide)).trans hI.r9, (g .r14 (by decide)).trans hI.r14, (g .r15 (by decide)).trans hI.r15, ?_, ?_,
    ?_, ?_⟩⟩
  · rw [sqrx8x.eval_ne hzf, hI.rcx, off_add _ _ _, off_zf _ _ (by omega) hk, not_dec_eq _ _ (by omega)]
  · rw [hm]; exact (hI.mem.wr ar _ (by omega) w0).wr ar _ (by omega) w1
  · rw [hrcx, hI.rcx, off_add _ _ _]; exact congrArg (off k) (by omega)
  · rw [hrax]; exact congrArg a (by omega)
  · rw [hr10, hm]; exact (tw_wr_eq _ fp _ _ w1 (by omega)).symm
  · intro τ h1 h2
    rw [hm, tw_wr_ne _ fp k _ τ w1 hf (by omega) (by omega) (by omega),
      tw_wr_ne _ fp k _ τ w0 hf (by omega) (by omega) (by omega)]
    exact hI.above τ (by omega) h2
  · have hS := hI.sum
    have o0 : s.vg.mem.readW (wa fp (2 * i + 4 + 2 * d + 7)) 64 = tw sp.vg.mem fp (2 * i + 4 + 2 * d) :=
      hI.above _ (by omega) (by omega)
    have o1 : s.vg.mem.readW (wa fp (2 * i + 4 + 2 * d + 7 + 1)) 64 = tw sp.vg.mem fp (2 * i + 4 + 2 * d + 1) := by
      rw [show 2 * i + 4 + 2 * d + 7 + 1 = 2 * i + 4 + 2 * d + 1 + 7 by omega]
      exact hI.above _ (by omega) (by omega)
    rw [o0, o1, hI.r15, hI.rax, hI.r14] at hsum
    rw [hm, show 2 * i + 4 + 2 * (d + 1) = 2 * i + 4 + 2 * d + 2 by ring,
      val_wr2 s.vg.mem fp k (2 * i + 4 + 2 * d) (2 * i + 4 + 2 * d + 7) w0 w1 hf rfl (by omega),
      val_two (tw sp.vg.mem fp) (2 * i + 4 + 2 * d), show 2 * (d + 1) + 3 = 2 * d + 3 + 2 by ring,
      val_two (fun j => a (i + 1 + j)) (2 * d + 3), show 2 * (d + 1) + 1 = 2 * d + 1 + 2 by ring,
      val_two (fun j => a (i + 2 + j)) (2 * d + 1)]
    have ea : ∀ x y, x = y → a x = a y := fun _ _ h => h ▸ rfl
    rw [ea (i + 1 + (2 * d + 3)) (i + 4 + 2 * d) (by omega),
      ea (i + 1 + (2 * d + 3 + 1)) (i + 4 + 2 * d + 1) (by omega),
      ea (i + 2 + (2 * d + 1)) (i + 3 + 2 * d) (by omega), ea (i + 2 + (2 * d + 1 + 1)) (i + 4 + 2 * d) (by omega)]
    rw [show (2 : ℕ) ^ (64 * (2 * i + 4 + 2 * d)) = 2 ^ (64 * (2 * i + 1)) * 2 ^ (64 * (2 * d + 1)) * 2 ^ 128 by
      ring] at hS ⊢
    rw [show (2 : ℕ) ^ (64 * (2 * i + 4 + 2 * d + 2)) = 2 ^ (64 * (2 * i + 1)) * 2 ^ (64 * (2 * d + 1)) * 2 ^ 256 by
      ring, show (2 : ℕ) ^ (64 * (2 * d + 3)) = 2 ^ (64 * (2 * d + 1)) * 2 ^ 128 by ring]
    generalize (2 : ℕ) ^ (64 * (2 * i + 1)) = F at hS ⊢
    generalize (2 : ℕ) ^ (64 * (2 * d + 1)) = G at hS ⊢
    zify at hS hsum ⊢
    linear_combination hS + (F : ℤ) * G * 2 ^ 128 * hsum

/-- Pass `i`'s inner loop's trace, `D + 1` runs. -/
def innerLoopTr (ap fp : Addr) (i D : Nat) : List Leak := loopTrace (innerTr ap fp i) 1 0 D

/-- Pass `i`'s inner loop, `D + 1` runs to `a`'s end, `k = i + 2D + 6`. -/
theorem innerLoop_ok (s₀ sp : S) (k i D : Nat) (ap np fp : Addr) (a : Nat → BitVec 64) (ar : Arr s₀ k ap np fp)
    (hD : i + 6 + 2 * D = k) (s₁ : S) (h0 : IInv s₀ sp s₁ k ap fp a i 0) :
    ∃ s₂, Exec I (.loop (.block Rind.X86_64.Sqr8x.inner) (Rind.X86_64.Cond.vg .ne)) s₁ (innerLoopTr ap fp i D) s₂ ∧
      IInv s₀ sp s₂ k ap fp a i (D + 1) := by
  obtain ⟨s₂, hx, hI⟩ := loop_ok (body := .block Rind.X86_64.Sqr8x.inner) (c := Rind.X86_64.Cond.vg .ne)
    (fun d s => IInv s₀ sp s k ap fp a i d) (fun d => i + 6 + 2 * d ≤ k)
    (fun d => decide (i + 4 + 2 * d + 2 < k)) (innerTr ap fp i) 1
    (fun d s hI hd => inner_step s₀ sp k i ap np fp a ar d s hI hd)
    D 0 s₁ h0 (fun e he => by omega) (fun e he => decide_eq_true (by omega)) (decide_eq_false (by omega))
  exact ⟨s₂, hx, by simpa using hI⟩

end rind.x86_64.sqr8x
