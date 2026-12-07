module
public import Rind.X86_64.Sqr8xTriMem
@[expose] public section

/-! # bn_sqr8x_internal's triangle: its entry and first loop

`entry` and the loop of `first` add `a_0` times `a`'s words above it, and `a_1` times those above it, into `t`'s
words from 1, keeping the two words not yet stored in `r11` and `r13`. -/

open VG VG.X86_64 Rind.X86_64.Mul4x rind.x86_64.asm rind.x86_64.acct rind.x86_64.mul4x rind.x86_64.sqrx8x

namespace rind.x86_64.sqr8x

/-- Whether a loop goes on, as `cmp` and `jne` on an offset decide it. -/
theorem not_dec_eq (x k : Nat) (h : x ≤ k) : (!decide (x = k)) = decide (x < k) := by
  by_cases e : x = k
  · subst e; simp
  · simp only [e, decide_false, Bool.not_false]; exact (decide_eq_true (by omega)).symm

/-- `entry`'s sums and results, from the routine's entry registers. -/
theorem entry_addrs (ap fp : Addr) (k : Nat) (hk : k < 2 ^ 29) :
    ap + BitVec.ofNat 64 (8 * k) * 1#64 + (BitVec.ofNat 64 (2 ^ 64 - 8 * k) + 4#64 * 8#64) * 1#64 =
      wa ap (0 + 4) ∧
    fp + BitVec.ofNat 64 (8 * k) * 2#64 = wa fp (2 * k) ∧
    wa fp (2 * k + 7) + (BitVec.ofNat 64 (2 ^ 64 - 8 * k) + 4#64 * 8#64) * 1#64 = wa fp (7 + k + 4) ∧
    wa fp (7 + k) + (BitVec.ofNat 64 (2 ^ 64 - 8 * k) + 4#64 * 8#64) * 1#64 = wa fp (1 + 7 + 3) ∧
    ap + BitVec.ofNat 64 (8 * k) * 1#64 = wa ap k ∧
    BitVec.ofNat 64 (2 ^ 64 - 8 * k) + 4#64 * 8#64 = off k 4 := by
  simp only [wa, off]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

/-- The first loop before its run `n`: `t`'s words 1 to `4n + 3` and `r11 + r13` above them are row 0, `a_0`
times `a_1` to `a_{4n+3}`, and row 1, `a_1` times `a_2` to `a_{4n+2}`; `rcx` at `a_{4n+4}`, and `rax` and `r10`
the last word of `a` read and of `t` stored. -/
structure FInv (s₀ s : S) (k : Nat) (ap fp : Addr) (a : Nat → BitVec 64) (n : Nat) : Prop where
  mem : MemOk s₀.vg.mem s.vg.mem k ap fp a
  frame : Frame s₀ s allRegs
  rsi : s.vg.gpr .rsi = wa ap k
  rdi : s.vg.gpr .rdi = wa fp (7 + k)
  rcx : s.vg.gpr .rcx = off k (4 * n + 4)
  rbp : s.vg.gpr .rbp = off k 4
  r9 : s.vg.gpr .r9 = BitVec.ofNat 64 (8 * k)
  r14 : s.vg.gpr .r14 = a 0
  r15 : s.vg.gpr .r15 = a 1
  rax : s.vg.gpr .rax = a (4 * n + 3)
  r10 : s.vg.gpr .r10 = tw s.vg.mem fp (4 * n + 3)
  sum : val (tw s.vg.mem fp) (4 * n + 4) + ((s.vg.gpr .r11).toNat + (s.vg.gpr .r13).toNat) * 2 ^ (64 * (4 * n + 4)) =
    val (tw s₀.vg.mem fp) 1 + ((a 0).toNat * val (fun j => a (1 + j)) (4 * n + 3) +
      (a 1).toNat * val (fun j => a (2 + j)) (4 * n + 1) * 2 ^ 128) * 2 ^ 64

set_option maxHeartbeats 4000000 in
/-- `entry` from the routine's entry: the first loop's state before its first run. -/
theorem entry_inv (s₀ : S) (k : Nat) (ap np fp : Addr) (a n : Nat → BitVec 64) (n0 : BitVec 64)
    (hI : InPre s₀ k ap np fp a n n0) :
    ∃ s₁, execBlock I Rind.X86_64.Sqr8x.entry s₀ = some (s₁, entryTrace ap fp 0 (1 + 7)) ∧
      FInv s₀ s₁ k ap fp a 0 := by
  have ar := hI.ctx.ar
  have hk := ar.k29
  have k8 := hI.ctx.k8
  have hf : FB fp k := ar.hfp
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := entry_addrs ap fp k hk
  obtain ⟨s₁, hx, w0, w1, w2, hm, hrsi, hrbp, hrcx, hrdi, hrax, hr14, hr15, hr10, hsum, hF⟩ :=
    entry_ok s₀ k 0 (1 + 7) (7 + k) ap np fp a (by omega) (by omega) ar
      (by rw [hI.rsi, hI.r9, hI.r10]; exact e1) (by rw [hI.rsp, hI.r9]; exact e2)
      (by rw [hI.r10]; exact e3) (by rw [hI.r10]; exact e4) hI.ctx.hA
  have m0 : MemOk s₀.vg.mem s₀.vg.mem k ap fp a := ⟨Keeps.refl _ _ _, hI.ctx.hA⟩
  refine ⟨s₁, hx, ⟨?_, hF.mono (by decide), ?_, hrdi, ?_, ?_, (hF.gpr .r9 (by decide)).trans hI.r9, hr14, hr15,
    hrax, ?_, ?_⟩⟩
  · rw [hm]; exact ((m0.wr ar _ (by omega) w0).wr ar _ (by omega) w1).wr ar _ (by omega) w2
  · rw [hrsi, hI.rsi, hI.r9]; exact e5
  · rw [hrcx, hI.r10]; exact e6
  · rw [hrbp, hI.r10]; exact e6
  · rw [hr10, hm]; exact (tw_wr_eq _ fp _ _ w2 (by decide)).symm
  · rw [hm, show 4 * 0 + 4 = 1 + 3 from rfl, val_wr3 s₀.vg.mem fp k 1 (1 + 7) w0 w1 w2 hf rfl (by omega)]
    have h1 : val (fun j => a (1 + j)) (4 * 0 + 3) =
        (a 1).toNat + (a 2).toNat * 2 ^ 64 + (a 3).toNat * 2 ^ 128 := by
      simp only [gsum]; ring_nf
    have h2 : val (fun j => a (2 + j)) (4 * 0 + 1) = (a 2).toNat := by simp only [gsum]; ring_nf
    rw [h1, h2]
    simp only [Nat.zero_add] at hsum
    zify at hsum ⊢
    linear_combination (2 : ℤ) ^ 64 * hsum

/-- `first`'s run `n`'s trace. -/
def firstTr (ap fp : Addr) (n : Nat) : List Leak := firstTrace ap fp (4 * n + 4) (4 * n + 4 + 7)

set_option exponentiation.threshold 4096 in
set_option maxHeartbeats 4000000 in
/-- A run of `first` keeps the loop's state, four words on. -/
theorem first_step (s₀ : S) (k : Nat) (ap np fp : Addr) (a : Nat → BitVec 64) (ar : Arr s₀ k ap np fp)
    (n : Nat) (s : S) (hI : FInv s₀ s k ap fp a n) (hn : 4 * n + 8 ≤ k) :
    ∃ s', Exec I (.block Rind.X86_64.Sqr8x.first) s (firstTr ap fp n) s' ∧
      I.eval (Rind.X86_64.Cond.vg .ne) s' = some (decide (4 * n + 4 + 4 < k)) ∧ FInv s₀ s' k ap fp a (n + 1) := by
  have hk := ar.k29
  have hf : FB fp k := ar.hfp
  obtain ⟨s', hx, w0, w1, w2, w3, hm, hrcx, hzf, hrax, hr10, hsum, hF⟩ :=
    first_ok s k (4 * n + 4) (4 * n + 4 + 7) ap np fp a (by omega) (by omega) (ar.frame hI.frame)
      (by rw [hI.rsi, hI.rcx]; exact wa_off0 ap k _ hk)
      (by rw [hI.rdi, hI.rcx]; exact wa_off fp 7 k _ _ hk (by omega))
      (by rw [hI.rdi, hI.rcx]; exact wa_off_c fp 7 k _ 4 _ hk (by omega))
      hI.mem.hA
  have g : ∀ r, r ∉ [Reg.rax, .rbx, .rcx, .rdx, .r10, .r11, .r12, .r13] → s'.vg.gpr r = s.vg.gpr r := hF.gpr
  refine ⟨s', Exec.block hx, ?_, ⟨?_, hI.frame.trans (hF.mono (by decide)), (g .rsi (by decide)).trans hI.rsi,
    (g .rdi (by decide)).trans hI.rdi, ?_, (g .rbp (by decide)).trans hI.rbp, (g .r9 (by decide)).trans hI.r9,
    (g .r14 (by decide)).trans hI.r14, (g .r15 (by decide)).trans hI.r15, ?_, ?_, ?_⟩⟩
  · rw [sqrx8x.eval_ne hzf, hI.rcx, off_add _ _ _, off_zf _ _ (by omega) hk, not_dec_eq _ _ (by omega)]
  · rw [hm]
    exact (((hI.mem.wr ar _ (by omega) w0).wr ar _ (by omega) w1).wr ar _ (by omega) w2).wr ar _ (by omega) w3
  · rw [hrcx, hI.rcx, off_add _ _ _]; exact congrArg (off k) (by omega)
  · rw [hrax]; exact congrArg a (by omega)
  · rw [hr10, hm]; exact (tw_wr_eq _ fp _ _ w3 (by omega)).symm
  · have hS := hI.sum
    rw [hI.r15, hI.rax, hI.r14] at hsum
    rw [hm, show 4 * (n + 1) + 4 = 4 * n + 4 + 4 by ring,
      val_wr4 s.vg.mem fp k (4 * n + 4) (4 * n + 4 + 7) w0 w1 w2 w3 hf rfl (by omega),
      show 4 * (n + 1) + 3 = 4 * n + 3 + 4 by ring, val_four (fun j => a (1 + j)) (4 * n + 3),
      show 4 * (n + 1) + 1 = 4 * n + 1 + 4 by ring, val_four (fun j => a (2 + j)) (4 * n + 1)]
    have ea : ∀ x y, x = y → a x = a y := fun _ _ h => h ▸ rfl
    rw [ea (1 + (4 * n + 3)) (4 * n + 4) (by omega), ea (1 + (4 * n + 3 + 1)) (4 * n + 4 + 1) (by omega),
      ea (1 + (4 * n + 3 + 2)) (4 * n + 4 + 2) (by omega), ea (1 + (4 * n + 3 + 3)) (4 * n + 4 + 3) (by omega),
      ea (2 + (4 * n + 1)) (4 * n + 3) (by omega), ea (2 + (4 * n + 1 + 1)) (4 * n + 4) (by omega),
      ea (2 + (4 * n + 1 + 2)) (4 * n + 4 + 1) (by omega), ea (2 + (4 * n + 1 + 3)) (4 * n + 4 + 2) (by omega)]
    rw [show (2 : ℕ) ^ (64 * (4 * n + 4 + 4)) = 2 ^ (64 * (4 * n + 1)) * 2 ^ 448 by ring,
      show (2 : ℕ) ^ (64 * (4 * n + 4)) = 2 ^ (64 * (4 * n + 1)) * 2 ^ 192 by ring,
      show (2 : ℕ) ^ (64 * (4 * n + 3)) = 2 ^ (64 * (4 * n + 1)) * 2 ^ 128 by ring] at *
    generalize (2 : ℕ) ^ (64 * (4 * n + 1)) = E at *
    zify at hS hsum ⊢
    linear_combination hS + (E : ℤ) * 2 ^ 192 * hsum

/-- The first loop's trace, `N + 1` runs. -/
def firstLoopTr (ap fp : Addr) (N : Nat) : List Leak := loopTrace (firstTr ap fp) 1 0 N

/-- The first loop, `N + 1` runs to `a`'s end, `k = 4N + 8`. -/
theorem firstLoop_ok (s₀ : S) (k N : Nat) (ap np fp : Addr) (a : Nat → BitVec 64) (ar : Arr s₀ k ap np fp)
    (hN : 4 * N + 8 = k) (s₁ : S) (h0 : FInv s₀ s₁ k ap fp a 0) :
    ∃ s₂, Exec I (.loop (.block Rind.X86_64.Sqr8x.first) (Rind.X86_64.Cond.vg .ne)) s₁ (firstLoopTr ap fp N) s₂ ∧
      FInv s₀ s₂ k ap fp a (N + 1) := by
  obtain ⟨s₂, hx, hI⟩ := loop_ok (body := .block Rind.X86_64.Sqr8x.first) (c := Rind.X86_64.Cond.vg .ne)
    (fun n s => FInv s₀ s k ap fp a n) (fun n => 4 * n + 8 ≤ k) (fun n => decide (4 * n + 4 + 4 < k))
    (firstTr ap fp) 1 (fun n s hI hn => first_step s₀ k ap np fp a ar n s hI hn)
    N 0 s₁ h0 (fun i hi => by omega) (fun i hi => decide_eq_true (by omega)) (decide_eq_false (by omega))
  exact ⟨s₂, hx, by simpa using hI⟩

end rind.x86_64.sqr8x
