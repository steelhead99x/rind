module
public import RindIsa.X86_64.Sqr8xMont
public import Rind.X86_64.Sqrx8xMontFinal
public import Rind.X86_64.Sqr8xSpec
@[expose] public section

/-! # bn_sqr8x_mont's blocks around the call, run

`bn_sqr8x_mont` shares `bn_sqrx8x_mont`'s blocks but `setup`, which zeroes no words of `t`, and `post`, which takes
`t`'s upper half from the registers `bn_sqr8x_internal` returns: `rdi` at `t`'s end and `r9` `-8k`. So this file
runs those two, and `tail8_ok` is `Sqrx8xMontFinal.tail_ok` with this `post`. -/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.mul4x rind.x86_64.mulx4x rind.x86_64.sqrx8xmont

set_option linter.unusedSimpArgs false

namespace rind.x86_64.sqr8xmont

/-- The words `setup` stores: `n0` and the stack pointer, in slots 4 and 5. -/
def setup8Trace (wsp : Addr) : List Leak := [.addr (wa wsp 4), .addr (wa wsp 5)]

set_option maxHeartbeats 4000000 in
/-- `setup` stores `n0` and the stack pointer, makes `r9` `8k` and `r10` `-8k`, and passes `rp`, `np`, and `-8k` in
XMM registers. -/
theorem setup8_ok (s : S) (k : Nat) (wsp np rp sp0 n0' : Addr) (L : Nat) (rest : List Region)
    (hk : k < 2 ^ 29) (hL : 8 * (2 * k + 8) ≤ L)
    (hwr : s.vg.wr = ⟨wsp, L⟩ :: rest)
    (hrsp : s.vg.gpr .rsp = wsp) (hr9 : s.vg.gpr .r9 = 0 - BitVec.ofNat 64 (8 * k)) (hr8 : s.vg.gpr .r8 = n0')
    (hrax : s.vg.gpr .rax = sp0) (hrcx : s.vg.gpr .rcx = np) (hrdi : s.vg.gpr .rdi = rp) :
    ∃ s', execBlock I Rind.X86_64.Sqr8xMont.setup s = some (s', setup8Trace wsp) ∧
      s'.vg.mem = (s.vg.mem.writeW (wa wsp 4) n0').writeW (wa wsp 5) sp0 ∧
      s'.vg.gpr .r9 = BitVec.ofNat 64 (8 * k) ∧ s'.vg.gpr .r10 = 0 - BitVec.ofNat 64 (8 * k) ∧
      sqrx8x.xlo s' .xmm1 = rp ∧ sqrx8x.xlo s' .xmm2 = np ∧
      sqrx8x.xlo s' .xmm3 = 0 - BitVec.ofNat 64 (8 * k) ∧
      s'.vg.wr = s.vg.wr ∧ s'.lo = s.lo ∧ others s'.vg = others s.vg ∧
      (∀ r, r ∉ [Reg.r9, .r10] → s'.vg.gpr r = s.vg.gpr r) := by
  have rF : (⟨wsp, L⟩ : Region) ∈ s.vg.wr := by rw [hwr]; exact List.mem_cons_self
  apply ex_of_eq
  · rw [execBlock_acc]
    wt_run [Rind.X86_64.Sqr8xMont.setup, hrsp, hr9, hr8, hrax, hrcx, hrdi, zero_sub_zero_sub, signExtend_32',
      signExtend_40, pxor_self]
    rfl
  · rfl
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, fun r hr => ?_⟩
    all_goals try (simp only [xmm_setXmm', xmm_setMem, reduceCtorEq, ↓reduceIte, sqrx8x.xlo, setWidth_zero_append]; done)
    all_goals try (simp only [gpr_setReg, gpr_arithFlags, gpr_setMem, gpr_setXmm, reduceCtorEq, ↓reduceIte]; done)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [gpr_setReg, gpr_arithFlags, gpr_setMem, gpr_setXmm, hr.1, hr.2, ↓reduceIte]

/-- `post` points `rbx` at `t`'s upper half, from `rdi` at `t`'s end and `r9` `-8k`, and `rdi` at `rp`, and counts
the subtraction's steps in `rcx`, leaving CF clear. -/
theorem post8_ok (s : S) (k : Nat) (wsp rp : Addr) (hk8 : 8 ≤ k) (hk : k < 2 ^ 29) (h8 : k % 8 = 0)
    (hrdi : s.vg.gpr .rdi = wa (wsp - 8#64) (2 * k + 7)) (hr9 : s.vg.gpr .r9 = BitVec.ofNat 64 (2 ^ 64 - 8 * k))
    (hx1 : sqrx8x.xlo s .xmm1 = rp) :
    ∃ s', execBlock I Rind.X86_64.Sqr8xMont.post s = some (s', []) ∧
      s'.vg.gpr .rbx = wa wsp (k + 6) ∧ s'.vg.gpr .r9 = BitVec.ofNat 64 (2 ^ 64 - 8 * k) ∧
      s'.vg.gpr .rdx = BitVec.ofNat 64 (2 ^ 64 - 8 * k) ∧ s'.vg.gpr .rdi = rp ∧
      s'.vg.gpr .rcx = BitVec.ofNat 64 (2 ^ 64 - k / 4) ∧ s'.vg.cf = some false ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' [.rbx, .rcx, .rdx, .rdi, .r9] := by
  simp only [sqrx8x.xlo] at hx1
  apply ex_of_eq
  · rw [execBlock_acc]
    reg_run [Rind.X86_64.Sqr8xMont.post, hrdi, hr9, hx1, mul_ofNat_one, post_rbx (wsp) k hk, sar5 k hk8 hk h8,
      lsb4 k hk8 hk h8, Nat.reduceLeDiff, and_self, sqrx8x.extract_lo, gpr_setFlags, cf_setFlags, xmm_setReg]
    rfl
  · rfl
  · refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
    · simp only [gpr_setReg, gpr_setFlags, reduceCtorEq, ↓reduceIte, hr9]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [gpr_setReg, gpr_setFlags, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2, ↓reduceIte]

set_option maxHeartbeats 4000000 in
/-- `post`, the loop of `sub`, `subTail`, and the loop of `copy`, after the internal routine's return: `rp` is
`t`'s upper half and top bit modulo `n`, for that below `2n`. -/
theorem tail8_ok (s : S) (k : Nat) (np rp wsp fp sp0 : Addr) (n : Nat → BitVec 64)
    (hk8 : 8 ≤ k) (hk0 : k % 8 = 0) (ar : TArr s k np rp wsp) (al : wsp.toNat % 16 = 0) (hfp : wsp - 8#64 = fp)
    (hrsp : s.vg.gpr .rsp = wsp) (hrdi : s.vg.gpr .rdi = wa fp (2 * k + 7))
    (hr9 : s.vg.gpr .r9 = BitVec.ofNat 64 (2 ^ 64 - 8 * k)) (hx1 : sqrx8x.xlo s .xmm1 = rp)
    (hrbp : s.vg.gpr .rbp = np) (hrax : (s.vg.gpr .rax).toNat ≤ 1)
    (hN : ∀ i < k, s.vg.mem.readW (wa np i) 64 = n i) (h5 : s.vg.mem.readW (wa wsp 5) 64 = sp0)
    (hlt : val (ut s.vg.mem wsp k (decide ((s.vg.gpr .rax).toNat = 1))) (k + 1) < 2 * val n k) :
    ∃ s₁ s₂ s₃ s₄, Exec I (.block Rind.X86_64.Sqr8xMont.post) s [] s₁ ∧
      Exec I (.loop (.block Rind.X86_64.Sqrx8xMont.sub) (Rind.X86_64.Cond.vg .ne)) s₁ (sqrx8xmont.subLoopTrace np rp wsp k) s₂ ∧
      Exec I (.block Rind.X86_64.Sqrx8xMont.subTail) s₂ (sqrx8xmont.subTailTrace wsp) s₃ ∧
      Exec I (.loop (.block Rind.X86_64.Sqrx8xMont.copy) (Rind.X86_64.Cond.vg .ne)) s₃ (sqrx8xmont.copyLoopTrace rp wsp k) s₄ ∧
      s₄.vg.gpr .rsp = wsp ∧ s₄.vg.gpr .rsi = sp0 ∧ s₄.vg.wr = s.vg.wr ∧ others s₄.vg = others s.vg ∧
      s₄.lo = s.lo ∧
      (∀ y, 8 * (2 * k + 8) ≤ (y - wsp).toNat → 8 * k ≤ (y - rp).toNat → s₄.vg.mem y = s.vg.mem y) ∧
      val (fun i => s₄.vg.mem.readW (wa rp i) 64) k < val n k ∧
      val (fun i => s₄.vg.mem.readW (wa rp i) 64) k % val n k =
        val (ut s.vg.mem wsp k (decide ((s.vg.gpr .rax).toNat = 1))) (k + 1) % val n k := by
  have hrp := ar.hrp
  have hw := ar.hw
  have hk := ar.k29
  have sepP := ar.sepP
  subst hfp
  obtain ⟨s₁, hx1', p_bx, p_9, p_dx, p_di, p_cx, p_cf, pmem, pF⟩ := post8_ok s k wsp rp hk8 hk hk0 hrdi hr9 hx1
  generalize hc : decide ((s.vg.gpr .rax).toNat = 1) = c at hlt ⊢
  let t := ut s.vg.mem wsp k c
  have ar1 := ar.frame pF
  have hT1 : ∀ i < k, s₁.vg.mem.readW (wa wsp (k + 6 + i)) 64 = t i := fun i hi => by
    rw [pmem]; simp only [t, ut, hi, ↓reduceIte]
  have hN1 : ∀ i < k, s₁.vg.mem.readW (wa np i) 64 = n i := fun i hi => by rw [pmem]; exact hN i hi
  -- The loop of `sub`.
  have hI1 : SubInv s₁ s₁ k np rp wsp t n 0 :=
    ⟨rfl, Frame.refl _ _, by rw [p_bx], by rw [pF.gpr .rbp (by decide), hrbp, wa_zero], by rw [p_di, wa_zero],
      by rw [p_cx, Nat.sub_zero], p_cf, Agree.refl _ _ _, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  obtain ⟨s₂, hx2, hI2⟩ := loop_ok (body := .block Rind.X86_64.Sqrx8xMont.sub) (c := Rind.X86_64.Cond.vg .ne)
    (fun j s' => SubInv s₁ s' k np rp wsp t n j) (fun j => j + 4 ≤ k) (fun j => decide (j + 4 < k))
    (fun j => subTrace np rp wsp (k + 6 + j) j) 4
    (fun j s' hI hR => sub_step s₁ k np rp wsp t n hk0 ar1 hN1 hT1 j s' hI hR)
    (k / 4 - 1) 0 s₁ hI1 (fun i hi => by omega) (fun i hi => by simp; omega) (by simp; omega)
  rw [show 0 + 4 * (k / 4 - 1 + 1) = k by omega] at hI2
  have F2 := hI2.frame
  have keepT : ∀ i < 2 * k + 8, s₂.vg.mem.readW (wa wsp i) 64 = s₁.vg.mem.readW (wa wsp i) 64 := fun i hi =>
    apartW hI2.agree le_rfl hrp hw (by rcases sepP with h | h <;> omega) hi
  -- `subTail`.
  have hrax2 : s₂.vg.gpr .rax = (BitVec.ofBool c).setWidth 64 := by
    rw [F2.gpr .rax (by decide), pF.gpr .rax (by decide), ← hc]; exact bit_eq _ hrax
  obtain ⟨s₃, hx3, o_ax, o_bx, o_di, o_si, o_x1, o_x0, omem, oF⟩ :=
    subTail_ok s₂ k np rp wsp sp0 c (borrow t n k) (ar1.frame F2)
      (by rw [F2.gpr .rsp (by decide), pF.gpr .rsp (by decide), hrsp]) hrax2 hI2.cf
      (by rw [hI2.rbx, show k + 6 + k = 2 * k + 6 by omega]) hI2.rdi (by rw [F2.gpr .r9 (by decide), p_9])
      (by rw [keepT 5 (by omega), pmem]; exact h5)
  rw [← ut_mask] at o_x1
  -- The arithmetic.
  have hpos : 0 < val n k := by omega
  obtain ⟨hm, hsl, hsm⟩ := select_nat t n k hpos hlt
  -- The loop of `copy`.
  have ar3 := (ar1.frame F2).frameX oF
  have hT3 : ∀ i < k, s₃.vg.mem.readW (wa wsp (k + 6 + i)) 64 = t i := fun i hi => by
    rw [omem, keepT _ (by omega)]; exact hT1 i hi
  have hD3 : ∀ i < k, s₃.vg.mem.readW (wa rp i) 64 = diff t n i := fun i hi => by rw [omem]; exact hI2.words i hi
  have hdx3 : s₃.vg.gpr .rdx = BitVec.ofNat 64 (2 ^ 64 - 8 * k) := by
    rw [oF.gpr .rdx (by decide), F2.gpr .rdx (by decide), p_dx]
  have hI3 : sqrx8xmont.CopyInv s₃ s₃ k rp wsp (select t n k) 0 :=
    ⟨rfl, ⟨fun _ _ => rfl, rfl, rfl, rfl⟩, o_x0, rfl, by rw [o_bx], by rw [o_di, wa_zero],
      by rw [oF.gpr .r9 (by decide), F2.gpr .r9 (by decide), p_9, Nat.sub_zero], fun _ _ _ _ => rfl,
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  obtain ⟨s₄, hx4, hI4⟩ := loop_ok (body := .block Rind.X86_64.Sqrx8xMont.copy) (c := Rind.X86_64.Cond.vg .ne)
    (fun j s' => sqrx8xmont.CopyInv s₃ s' k rp wsp (select t n k) j) (fun j => j + 4 ≤ k) (fun j => decide (j + 4 < k))
    (fun j => copyTrace rp wsp (k + 6 + j) k j) 4
    (fun j s' hI hR => copy_step s₃ k np rp wsp t n hk0 ar3 al hm o_x1 hT3 hD3 hdx3 j s' hI hR)
    (k / 4 - 1) 0 s₃ hI3 (fun i hi => by omega) (fun i hi => by simp; omega) (by simp; omega)
  rw [show 0 + 4 * (k / 4 - 1 + 1) = k by omega] at hI4
  have F4 := hI4.frame
  have hR : val (fun i => s₄.vg.mem.readW (wa rp i) 64) k = val (select t n k) k :=
    gsum_congr fun i hi => by dsimp only; rw [hI4.words i hi]
  refine ⟨s₁, s₂, s₃, s₄, Exec.block hx1', hx2, Exec.block hx3, hx4,
    by rw [F4.gpr .rsp (by decide), oF.gpr .rsp (by decide), F2.gpr .rsp (by decide), pF.gpr .rsp (by decide), hrsp],
    by rw [F4.gpr .rsi (by decide), o_si], by rw [F4.wr, oF.wr, F2.wr, pF.wr],
    by rw [F4.others, oF.others, F2.others, pF.others], by rw [F4.lo, oF.lo, F2.lo, pF.lo], ?_,
    by rw [hR]; exact hsl, by rw [hR]; exact hsm⟩
  intro y hy1 hy2
  have W6 : (wa wsp 6).toNat = wsp.toNat + 48 := wa_toNat hw (by omega)
  have Wk : (wa wsp (k + 6)).toNat = wsp.toNat + 8 * (k + 6) := wa_toNat hw (by omega)
  have := y.isLt
  have := wsp.isLt
  rw [dist] at hy1
  rw [hI4.agree y (by rw [dist, W6]; omega) (by rw [dist, Wk]; omega) hy2, omem, hI2.agree y hy2, pmem]

end rind.x86_64.sqr8xmont
