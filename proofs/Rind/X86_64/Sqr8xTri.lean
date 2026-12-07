module
public import Rind.X86_64.Sqr8xTriPass
@[expose] public section

/-! # bn_sqr8x_internal's triangle

The routine's first phase, from its entry: `entry`, the loop of `first`, `firstEnd`, the outer loop, and
`triEndA` add the products `a_i·a_j`, `i < j`, into `t`'s words 1 to `2k - 2` and clear its word `2k - 1`, as
`TriPost` states. -/

open VG VG.X86_64 Rind.X86_64.Mul4x rind.x86_64.asm rind.x86_64.acct rind.x86_64.mul4x rind.x86_64.sqrx8x

namespace rind.x86_64.sqr8x

/-- The triangle's trace up to `triEndA`: `entry`, the first loop's `k / 4 - 1` runs, `firstEnd`, and the outer
loop's `k / 2 - 3` passes. -/
def triTrace (k : Nat) (ap _np fp : Addr) : List Leak :=
  entryTrace ap fp 0 (1 + 7) ++
    (firstLoopTr ap fp ((k - 8) / 4) ++ (tailTrace fp (7 + k) ++ outerLoopTr ap fp k ((k - 8) / 2)))

/-- `triEndA`'s trace. -/
def triEndATrace (k : Nat) (ap _np fp : Addr) : List Leak := endATrace ap fp (k - 4) (2 * k)

/-- Each row of the triangle has weight at least `2^64`. -/
theorem crossTo_dvd (a : Nat → BitVec 64) (k r : Nat) : 2 ^ 64 ∣ crossTo a k r := by
  induction r with
  | zero => exact dvd_zero _
  | succ r ih => exact dvd_add ih (Dvd.dvd.mul_left (pow_dvd_pow 2 (by omega)) _)

/-- One word's value is the word. -/
theorem val_tw1 (f : Nat → BitVec 64) : val f 1 = (f 0).toNat := by
  show 0 + (f 0).toNat * 2 ^ (64 * 0) = _
  simp

set_option exponentiation.threshold 4096 in
set_option maxHeartbeats 4000000 in
/-- `triEndA` after the outer loop adds rows `k - 4` to `k - 1`, leaving `TriPost`. -/
theorem endA_post (s₀ : S) (k : Nat) (ap np fp : Addr) (a n : Nat → BitVec 64) (n0 : BitVec 64)
    (hI : InPre s₀ k ap np fp a n n0) (s : S) (hP : PInv s₀ s k ap fp a (k - 4)) :
    ∃ s', execBlock I triEndA s = some (s', triEndATrace k ap np fp) ∧ TriPost s₀ s' k ap np fp a n n0 := by
  have ar := hI.ctx.ar
  have k8 := hI.ctx.k8
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
  have hk := ar.k29
  have hf : FB fp (m + 4) := ar.hfp
  have hrbp0 : s.vg.gpr .rbp = 0 := by rw [hP.rbp, show m + 4 - 4 + 4 = m + 4 by omega, off_self _ hk]
  have hd0 : s.vg.gpr .rsp + s.vg.gpr .r9 * 2#64 = wa fp (2 * (m + 4)) := by
    rw [hP.rsp, hP.r9]; simp only [wa]; bv_omega
  have hdb : wa fp (2 * (m + 4) + 7) + s.vg.gpr .rbp * 1#64 = wa fp (2 * (m + 4) + 7) := by
    rw [hrbp0]; simp
  obtain ⟨s', hx, w0, w1, w2, w3, v, w4, w5, z, hm, hz, hrbp, hr14, hr15, hsum, hF⟩ :=
    endA_ok s (m + 4) m (2 * (m + 4)) ap np fp a (by omega) (by omega) (ar.frame hP.frame) hP.rsi hd0 hdb
      hP.mem.hA
  have g : ∀ r, r ∉ [Reg.rax, .rbx, .rdx, .rdi, .rbp, .r10, .r11, .r12, .r13, .r14, .r15] →
      s'.vg.gpr r = s.vg.gpr r := hF.gpr
  have F' : Frame s₀ s' allRegs := hP.frame.trans (hF.mono (by decide))
  have mem' : MemOk s₀.vg.mem s'.vg.mem (m + 4) ap fp a := by
    rw [hm]
    exact (((((((hP.mem.wr ar (2 * (m + 4)) (by omega) w0).wr ar (2 * (m + 4) + 1) (by omega) w1).wr ar
      (2 * (m + 4) + 2) (by omega) w2).wr ar (2 * (m + 4) + 3) (by omega) w3).wr ar (2 * (m + 4) + 4) (by omega)
      v).wr ar (2 * (m + 4) + 4) (by omega) w4).wr ar (2 * (m + 4) + 5) (by omega) w5).wr ar (2 * (m + 4) + 6)
      (by omega) z
  refine ⟨s', by rw [triEndATrace, show m + 4 - 4 = m by omega]; exact hx,
    ⟨Ctx.keep hI.ctx F' mem'.keeps mem'.hA, (g .rsp (by decide)).trans hP.rsp, (g .rsi (by decide)).trans hP.rsi,
      ?_, (g .rcx (by decide)).trans hP.rcx, (g .r9 (by decide)).trans hP.r9, hr14, hr15, ?_, ?_, mem'.keeps, F'⟩⟩
  · rw [hrbp, hrbp0, hP.r9]; bv_omega
  · -- `t`'s words 0 to `2m + 6`: its first word as the routine found it plus the triangle.
    have te : ∀ x y, x = y → tw s.vg.mem fp x = tw s.vg.mem fp y := fun _ _ h => h ▸ rfl
    have r10 : s.vg.gpr .r10 = tw s.vg.mem fp (2 * m + 1) := hP.r10.trans (te _ _ (by omega))
    have r13 : s.vg.gpr .r13 = tw s.vg.mem fp (2 * m + 1 + 1) := hP.r13.trans (te _ _ (by omega))
    have r12 : s.vg.gpr .r12 = tw s.vg.mem fp (2 * m + 1 + 2) := hP.r12.trans (te _ _ (by omega))
    rw [r10, r13, r12] at hsum
    have e1 : val (tw s'.vg.mem fp) (2 * m + 7) = val (tw s.vg.mem fp) (2 * m + 1) +
        (w0.toNat + w1.toNat * 2 ^ 64 + w2.toNat * 2 ^ 128 + w3.toNat * 2 ^ 192) * 2 ^ (64 * (2 * m + 1)) +
        w4.toNat * 2 ^ (64 * (2 * m + 5)) + w5.toNat * 2 ^ (64 * (2 * m + 6)) := by
      rw [hm, val_wr_low _ fp (m + 4) (2 * m + 7) _ z hf (by omega) (by omega),
        show 2 * m + 7 = 2 * m + 6 + 1 by omega, val_wr_top _ fp (m + 4) (2 * m + 6) _ w5 hf (by omega) (by omega),
        show 2 * m + 6 = 2 * m + 5 + 1 by omega, val_wr_top _ fp (m + 4) (2 * m + 5) _ w4 hf (by omega) (by omega),
        val_wr_low _ fp (m + 4) (2 * m + 5) _ v hf (by omega) (by omega), show 2 * m + 5 = 2 * m + 1 + 4 by omega,
        val_wr4 s.vg.mem fp (m + 4) (2 * m + 1) (2 * (m + 4)) w0 w1 w2 w3 hf (by omega) (by omega)]
    have e2 := val_three (tw s.vg.mem fp) (2 * m + 1)
    have hS := hP.sum
    rw [show m + 4 - 4 + (m + 4) = 2 * m + 1 + 3 by omega, show m + 4 - 4 = m by omega] at hS
    have v3 : val (fun j => a (m + 1 + j)) (m + 4 - m - 1) =
        0 + (a (m + 1 + 0)).toNat * 2 ^ (64 * 0) + (a (m + 1 + 1)).toNat * 2 ^ (64 * 1) +
          (a (m + 1 + 2)).toNat * 2 ^ (64 * 2) := by
      rw [show m + 4 - m - 1 = 3 by omega]; rfl
    have v2 : val (fun j => a (m + 2 + j)) (m + 4 - m - 2) =
        0 + (a (m + 2 + 0)).toNat * 2 ^ (64 * 0) + (a (m + 2 + 1)).toNat * 2 ^ (64 * 1) := by
      rw [show m + 4 - m - 2 = 2 by omega]; rfl
    have v1 : val (fun j => a (m + 2 + 1 + j)) (m + 4 - (m + 2) - 1) =
        0 + (a (m + 2 + 1 + 0)).toNat * 2 ^ (64 * 0) := by
      rw [show m + 4 - (m + 2) - 1 = 1 by omega]; rfl
    have v0 : val (fun j => a (m + 2 + 2 + j)) (m + 4 - (m + 2) - 2) = 0 := by
      rw [show m + 4 - (m + 2) - 2 = 0 by omega]; rfl
    have ea : ∀ x y, x = y → (a x).toNat = (a y).toNat := fun _ _ h => h ▸ rfl
    rw [ea (m + 1 + 0) (m + 1) (by omega), ea (m + 1 + 1) (m + 2) (by omega), ea (m + 1 + 2) (m + 3) (by omega)]
      at v3
    rw [ea (m + 2 + 0) (m + 2) (by omega), ea (m + 2 + 1) (m + 3) (by omega)] at v2
    rw [ea (m + 2 + 1 + 0) (m + 3) (by omega)] at v1
    have key : val (tw s'.vg.mem fp) (2 * m + 7) = val (tw s₀.vg.mem fp) 1 + crossTo a (m + 4) (m + 4) := by
      rw [e1, show crossTo a (m + 4) (m + 4) = crossTo a (m + 4) (m + 2 + 2) from congrArg _ (by omega), crossTo_two,
        crossTo_two a (m + 4) m, v3, v2, v1, v0, ea (m + 2 + 1) (m + 3) (by omega)]
      rw [show (2 : ℕ) ^ (64 * (2 * m + 5)) = 2 ^ (64 * (2 * m + 1)) * 2 ^ 256 by ring,
        show (2 : ℕ) ^ (64 * (2 * m + 6)) = 2 ^ (64 * (2 * m + 1)) * 2 ^ 320 by ring,
        show (2 : ℕ) ^ (64 * (2 * (m + 2) + 1)) = 2 ^ (64 * (2 * m + 1)) * 2 ^ 256 by ring]
      generalize (2 : ℕ) ^ (64 * (2 * m + 1)) = F at e2 ⊢
      zify at hsum e2 hS ⊢
      linear_combination (F : ℤ) * hsum + hS - e2
    have hsplit := val_split (tw s'.vg.mem fp) 1 (2 * m + 6)
    rw [show 1 + (2 * m + 6) = 2 * m + 7 by omega, key, val_tw1, val_tw1, show 64 * 1 = 64 from rfl] at hsplit
    obtain ⟨C, hC⟩ := crossTo_dvd a (m + 4) (m + 4)
    have b1 := (tw s'.vg.mem fp 0).isLt
    have b2 := (tw s₀.vg.mem fp 0).isLt
    rw [show 2 * (m + 4) - 2 = 2 * m + 6 by omega]
    generalize val (fun i => tw s'.vg.mem fp (1 + i)) (2 * m + 6) = V at hsplit ⊢
    show V * 2 ^ 64 = crossTo a (m + 4) (m + 4)
    generalize crossTo a (m + 4) (m + 4) = X at hsplit hC ⊢
    generalize (tw s'.vg.mem fp 0).toNat = x at hsplit b1
    generalize (tw s₀.vg.mem fp 0).toNat = y at hsplit b2
    clear * - hsplit hC b1 b2
    omega
  · rw [hm, tw_wr_eq _ fp _ _ z (by omega), hz]

/-- The triangle: from the routine's entry, `entry`, the first loop, `firstEnd`, and the outer loop, then
`triEndA`, leave `t`'s words 1 to `2k - 2` the products `a_i·a_j`, `i < j`, over `2^64`, and its word `2k - 1`
zero. -/
theorem tri_ok (s₀ : S) (k : Nat) (ap np fp : Addr) (a n : Nat → BitVec 64) (n0 : BitVec 64)
    (hI : InPre s₀ k ap np fp a n n0) :
    ∃ s₁ s₂, Exec I (.seq (.block Rind.X86_64.Sqr8x.entry) <|
        .seq (.loop (.block Rind.X86_64.Sqr8x.first) (Rind.X86_64.Cond.vg .ne)) <|
        .seq (.block Rind.X86_64.Sqr8x.firstEnd) <|
        .loop Rind.X86_64.Sqr8x.outerPass (Rind.X86_64.Cond.vg .ne)) s₀ (triTrace k ap np fp) s₁ ∧
      execBlock I triEndA s₁ = some (s₂, triEndATrace k ap np fp) ∧ TriPost s₀ s₂ k ap np fp a n n0 := by
  have ar := hI.ctx.ar
  have k8 := hI.ctx.k8
  have k0 := hI.ctx.k0
  obtain ⟨N, hN⟩ : ∃ N, 4 * N + 8 = k := ⟨(k - 8) / 4, by omega⟩
  obtain ⟨s₁, x1, f0⟩ := entry_inv s₀ k ap np fp a n n0 hI
  obtain ⟨s₂, x2, f1⟩ := firstLoop_ok s₀ k N ap np fp a ar hN s₁ f0
  obtain ⟨s₃, x3, p2⟩ := firstEnd_inv s₀ k N ap np fp a ar hI.rsp hN s₂ f1
  obtain ⟨s₄, x4, p4⟩ := outerLoop_ok s₀ k (2 * N) ap np fp a ar (by omega) s₃ p2
  obtain ⟨s₅, x5, post⟩ := endA_post s₀ k ap np fp a n n0 hI s₄ p4
  refine ⟨s₄, s₅, ?_, x5, post⟩
  rw [triTrace, show (k - 8) / 4 = N by omega, show (k - 8) / 2 = 2 * N by omega]
  exact Exec.seq (Exec.block x1) (Exec.seq x2 (Exec.seq (Exec.block x3) x4))

/-- info: 'rind.x86_64.sqr8x.tri_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.sqr8x.tri_ok

end rind.x86_64.sqr8x
