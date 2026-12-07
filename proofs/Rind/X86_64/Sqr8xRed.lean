module
public import Rind.X86_64.Sqr8xRedTail
@[expose] public section

/-! # bn_sqr8x_internal's reduction

`redPass`'s loop, which reduces `t`'s `2k` words by `n` eight words at a time. Each round takes the window at
`t`'s word `p`: eight multipliers, which make it zero, saved in `t`'s first eight words; their products with all of
`n`; and the next `k` words of `t`, which the round leaves as the sum shifted down eight words, its top carry in
`rax`, which the next round spills to the frame's word `2k + 7` for its tail to add back. After `k / 8` rounds,
`t`'s upper `k` words and `rax` are `(A + Q·n) / 2^(64k)`. -/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.acct rind.x86_64.mul4x rind.x86_64.mulx4x rind.x86_64.sqrx8x

set_option linter.unusedSimpArgs false

namespace rind.x86_64.sqr8xred

/-- `redHead`'s step back from `t`'s word `p + k`, where `rdi` points, to the window at `t`'s word `p`. -/
theorem head_addr (fp : Addr) (k p : Nat) (_hp : p + 8 ≤ k) (hk' : k < 2 ^ 29)
    (_hfp : fp.toNat + 8 * (2 * k + 9) ≤ 2 ^ 64) :
    wa fp (p + k + 7) + BitVec.ofNat 64 (2 ^ 64 - 8 * k) * 1#64 = wa fp (p + 7) := by
  simp only [wa]; bv_omega

/-- `noTail`'s load of `n`'s last word, eight bytes below its end. -/
theorem wa_pred (np : Addr) (k : Nat) (hk : 8 ≤ k) (hk' : k < 2 ^ 29) :
    wa np k + 18446744073709551608#64 = wa np (k - 1) := by
  simp only [wa]; bv_omega

/-! ## A round's multipliers -/

set_option maxHeartbeats 1000000 in
/-- A round's first part, at the window `t`'s word `p`, `R` the top carry: `redHead`, `red`'s loop, and `redEnd`. -/
theorem roundA_ok (s : S) (k p : Nat) (ap np fp n0 R : Addr) (n g : Nat → BitVec 64) (hk : 8 ≤ k)
    (hp : p + 8 ≤ k) (ar : Arr s k ap np fp) (hrsp : s.vg.gpr .rsp = fp)
    (hrdi : s.vg.gpr .rdi = wa fp (p + k + 7)) (hr9 : s.vg.gpr .r9 = BitVec.ofNat 64 (2 ^ 64 - 8 * k))
    (hrdx : s.vg.gpr .rdx = wa fp (2 * k + 7)) (hrbp : s.vg.gpr .rbp = np) (hrax : s.vg.gpr .rax = R)
    (hM : Mems s.vg.mem s.vg.mem k np fp n g) (hg1 : g 1 = wa np k) (hg2 : g 2 = wa fp (2 * k + 7))
    (hg5 : g 5 = n0) (hn0 : ((n 0).toNat * n0.toNat + 1) % 2 ^ 64 = 0) (hnE : np.toNat + 8 * k < 2 ^ 64) :
    ∃ sh sr se, Exec I (.block Rind.X86_64.Sqr8x.redHead) s (redHeadTrace np fp (p + 7) (2 * k + 7)) sh ∧
      Exec I (.loop (.block Rind.X86_64.Sqr8x.red) (.vg .ne)) sh (redLoopTrace np fp) sr ∧
      Exec I (.block Rind.X86_64.Sqr8x.redEnd) sr (sqr8x.redEndTrace fp) se ∧
      Frame s se RL ∧ se.vg.gpr .rdi = wa fp (p + 15) ∧ se.vg.gpr .rbp = wa np 8 ∧ se.vg.gpr .rax = 0 ∧
      se.vg.gpr .rdx = wa fp (2 * k + 7) ∧ se.vg.cf = some (decide (8 < k)) ∧
      ∃ ge, Mems s.vg.mem se.vg.mem k np fp n ge ∧ (∀ i, i ≠ 2 * k + 7 → (i < 7 ∨ 15 ≤ i) → ge i = g i) ∧
        ge (2 * k + 7) = R ∧
        2 ^ 512 * regs se = val (fun i => g (p + 7 + i)) 8 + val (fun i => ge (14 - i)) 8 * val n 8 := by
  have hb := ar
  obtain ⟨hk', hap, hnp, hfp, sepA, sepN, -, -, -, -, -⟩ := hb
  have hN0 : s.vg.mem.readW np 64 = n 0 := by
    have := hM.nw 0 (by omega); rwa [wa_zero] at this
  obtain ⟨sh, xh, h8, h9, h10, h11, h12, h13, h14, h15, hbx, hdi, hcx, hax, hmem, hF⟩ :=
    redHead_ok s k (p + k + 7) (p + 7) (2 * k + 7) ap np fp (BitVec.ofNat 64 (2 ^ 64 - 8 * k)) n g hk (by omega)
      (by omega) (by omega) ar hrsp hrdi hr9 (head_addr fp k p hp hk' hfp) hrdx hrbp hN0 hM.fw
  set gh := Function.update g (2 * k + 7) R with hghd
  have hMh : Mems s.vg.mem sh.vg.mem k np fp n gh := by
    rw [hmem, hrax]; exact hM.write hnp hfp sepN (by omega) _
  have arh := ar.frame hF
  have hsph : sh.vg.gpr .rsp = fp := (hF.gpr .rsp (by simp)).trans hrsp
  have hbph : sh.vg.gpr .rbp = np := (hF.gpr .rbp (by simp)).trans hrbp
  have hgh : ∀ i, i ≠ 2 * k + 7 → gh i = g i := fun i hi => by rw [hghd, Function.update_of_ne hi]
  have hI0 : RedInv sh sh k np fp n0 n gh 0 :=
    ⟨Frame.refl _ _, by rw [hcx], hax, by rw [hbx, h8, hg5, BitVec.toNat_mul], gh, hMh.refl,
      fun _ _ => rfl, by simp [val, gsum]⟩
  obtain ⟨sr, xr, hIr⟩ := redLoop_ok sh k ap np fp n0 n gh hk arh hsph hbph
    (by rw [hgh 5 (by omega), hg5]) hn0 hI0
  obtain ⟨hFr, -, -, -, gr, hMr, hgr, hvr⟩ := hIr
  have arr := arh.frame hFr
  have hspr : sr.vg.gpr .rsp = fp := (hFr.gpr .rsp (by simp)).trans hsph
  have hbpr : sr.vg.gpr .rbp = np := (hFr.gpr .rbp (by simp)).trans hbph
  obtain ⟨se, xe, ebp, eax, edx, ecf, emem, eF⟩ := sqr8x.redEnd_ok sr k ap np fp arr hspr
  have hgr_g : ∀ i, i ≠ 2 * k + 7 → (i < 7 ∨ 15 ≤ i) → gr i = g i := fun i h4 hi => by
    rw [hgr i (by omega), hgh i h4]
  have hnp8 : np + 64 = wa np 8 := by simp [wa]
  refine ⟨sh, sr, se, Exec.block xh, xr, Exec.block xe, (hF.toRL.trans hFr.toRL).trans eF.toRL, ?_, ?_, eax, ?_, ?_,
    gr, ?_, hgr_g, ?_, ?_⟩
  · rw [eF.gpr .rdi (by simp), hFr.gpr .rdi (by simp), hdi, show p + 7 + 8 = p + 15 by omega]
  · rw [ebp, hbpr, hnp8]
  · rw [edx, hMr.fw 2 (by omega), hgr_g 2 (by omega) (by omega), hg2]
  · rw [ecf, hbpr, hnp8, hMr.fw 1 (by omega), hgr_g 1 (by omega) (by omega), hg1,
      wa_toNat' (i := 8) hnE hk, wa_toNat' (i := k) hnE (le_refl _)]
    congr 1; exact decide_eq_decide.mpr (by omega)
  · rw [emem]; exact hMh.trans hMr
  · rw [hgr _ (by omega), hghd, Function.update_self]
  · have hre : regs se = regs sr := by
      simp only [regs, eF.gpr .r8 (by simp), eF.gpr .r9 (by simp), eF.gpr .r10 (by simp), eF.gpr .r11 (by simp),
        eF.gpr .r12 (by simp), eF.gpr .r13 (by simp), eF.gpr .r14 (by simp), eF.gpr .r15 (by simp)]
    have hrh : regs sh = val (fun i => g (p + 7 + i)) 8 := by
      rw [← hsum8_val g (p + 7)]
      simp only [regs, h8, h9, h10, h11, h12, h13, h14, h15]
    have hn8 : hsum [n 0, n 1, n 2, n 3, n 4, n 5, n 6, n 7] = val n 8 := by
      rw [show hsum [n 0, n 1, n 2, n 3, n 4, n 5, n 6, n 7] = hsum [n 0, n (0 + 1), n (0 + 2), n (0 + 3),
        n (0 + 4), n (0 + 5), n (0 + 6), n (0 + 7)] from rfl, hsum8_val n 0]
      exact val_eq fun i _ => congrArg n (by omega)
    rw [hrh, hn8] at hvr
    norm_num only at hvr
    rw [hre, hvr]

/-! ## A round -/

/-- A round's trace, at the window `t`'s word `p`. -/
def roundTrace (np fp : Addr) (k p : Nat) : List Leak :=
  redHeadTrace np fp (p + 7) (2 * k + 7) ++ (redLoopTrace np fp ++ (sqr8x.redEndTrace fp ++
    ((if k = 8 then [.branch true] else .branch false :: tailSegTrace np fp k p) ++
      noTailTrace np fp k (p + k + 7))))

/-- The reduction before the round at the window `t`'s word `p`, from `s₀`: `rdi` at `t`'s word `p + k`, `r9`
`-8k`, `rdx` at the top carry's word, `rbp` at `n`, `rax` zero before the first round, slots 1, 2, and 5 as the
reduction found them, and `2^(64p)` times `t` from the window and `rax` at `t`'s word `p + k` as much as `A` plus
a multiple `Q < 2^(64p)` of `n`. -/
structure OInv (s₀ s : S) (k : Nat) (np fp n0 : Addr) (n : Nat → BitVec 64) (A p : Nat) : Prop where
  frame : Frame s₀ s RL
  rdi : s.vg.gpr .rdi = wa fp (p + k + 7)
  r9 : s.vg.gpr .r9 = BitVec.ofNat 64 (2 ^ 64 - 8 * k)
  rdx : s.vg.gpr .rdx = wa fp (2 * k + 7)
  rbp : s.vg.gpr .rbp = np
  rax0 : p = 0 → s.vg.gpr .rax = 0
  mem : ∃ g, Mems s₀.vg.mem s.vg.mem k np fp n g ∧ g 1 = wa np k ∧ g 2 = wa fp (2 * k + 7) ∧ g 5 = n0 ∧
    ∃ Q, Q < 2 ^ (64 * p) ∧
      2 ^ (64 * p) * (val (fun i => g (p + 7 + i)) (2 * k - p) + 2 ^ (64 * k) * (s.vg.gpr .rax).toNat) =
        A + Q * val n k

set_option exponentiation.threshold 1024 in
set_option maxHeartbeats 4000000 in
/-- A round keeps `OInv`, from the window at `t`'s word `p` to the next. -/
theorem oinv_step (s₀ s : S) (k p : Nat) (ap np fp n0 : Addr) (n : Nat → BitVec 64) (A : Nat)
    (hk : 8 ≤ k) (hk8 : k % 8 = 0) (hp : p + 8 ≤ k) (ar₀ : Arr s₀ k ap np fp) (hrsp : s₀.vg.gpr .rsp = fp)
    (hx2 : xlo s₀ .xmm2 = np) (hx3 : xlo s₀ .xmm3 = BitVec.ofNat 64 (2 ^ 64 - 8 * k))
    (hn0 : ((n 0).toNat * n0.toNat + 1) % 2 ^ 64 = 0) (hnE : np.toNat + 8 * k < 2 ^ 64)
    (hI : OInv s₀ s k np fp n0 n A p) :
    ∃ s', Exec I Rind.X86_64.Sqr8x.redPass s (roundTrace np fp k p) s' ∧
      I.eval (.vg .b) s' = some (decide (p + 8 < k)) ∧ OInv s₀ s' k np fp n0 n A (p + 8) := by
  have hb := ar₀
  obtain ⟨hk', hap, hnp, hfp, sepA, sepN, -, -, -, -, -⟩ := hb
  obtain ⟨hF, hdi, hr9, hdx, hbp, hax0, g, hM, hg1, hg2, hg5, Q, hQ, hv⟩ := hI
  have ar := ar₀.frame hF
  have hsp : s.vg.gpr .rsp = fp := (hF.gpr .rsp (by simp)).trans hrsp
  obtain ⟨sh, sr, se, xh, xr, xe, hFe, edi, ebp, eax, edx, ecf, ge, hMe, hge, hge4, hve⟩ :=
    roundA_ok s k p ap np fp n0 (s.vg.gpr .rax) n g hk hp ar hsp hdi hr9 hdx hbp rfl hM.refl hg1 hg2 hg5 hn0 hnE
  have are := ar.frame hFe
  have hspe : se.vg.gpr .rsp = fp := (hFe.gpr .rsp (by simp)).trans hsp
  have hge1 : ge 1 = wa np k := by rw [hge 1 (by omega) (by omega), hg1]
  have hge2 : ge 2 = wa fp (2 * k + 7) := by rw [hge 2 (by omega) (by omega), hg2]
  -- the tail, if `n` has more than eight words
  have hT : ∃ s₂ cc, Exec I (.ite (.vg .ae) (.block []) tailSeg) se
      (if k = 8 then [.branch true] else .branch false :: tailSegTrace np fp k p) s₂ ∧
      PreNT se s₂ k p np fp n ge cc := by
    by_cases h8 : k = 8
    · subst h8
      refine ⟨se, false, ?_, Frame.refl _ _, by rw [edi], by rw [ebp], by rw [edx], by rw [eax]; simp,
        by rw [ecf]; rfl, ge, hMe.refl, fun _ _ => rfl, ?_⟩
      · simp only [↓reduceIte]
        exact Exec.iteT (by simp [Rind.X86_64.isa, Rind.X86_64.eval, VG.X86_64.eval, ecf])
          (Exec.block (is := []) (s := se) (s' := se) (t := []) rfl)
      · -- the only round, whose top carry is the zero `rax` the reduction starts with
        rw [eax, hge4, hax0 (by omega)]; simp [val, gsum]
    · simp only [h8, ↓reduceIte]
      obtain ⟨s₂, cc, x2, hP⟩ := tailSeg_ok se k p ap np fp n ge (by omega) hk8 hp are hspe edi ebp hMe.refl
        hge1 hge2 hnE
      exact ⟨s₂, cc, Exec.iteF (by simp [Rind.X86_64.isa, Rind.X86_64.eval, VG.X86_64.eval, ecf]; omega) x2, hP⟩
  obtain ⟨s₂, cc, xT, hF2, di2, bp2, dx2, ax2, cf2, g₂, hM2, hg₂, hv2⟩ := hT
  have ar2 := are.frame hF2
  have hxmm : s₂.vg.xmm = s₀.vg.xmm := ((hF.trans hFe).trans hF2).xmm
  obtain ⟨s', xN, nmem, nax, -, nbp, n9, ndi, ncf, nF⟩ :=
    noTail_ok s₂ k (p + k + 7) ap np fp (s₂.vg.gpr .rax) (wa np k) (wa fp (2 * k + 7)) g₂ cc hk (by omega)
      (by omega) ar2 di2 bp2 (wa_pred np k hk hk') dx2 rfl cf2 hM2.fw
  set A2 := add8 (s₂.vg.gpr .r8) (s₂.vg.gpr .r9) (s₂.vg.gpr .r10) (s₂.vg.gpr .r11) (s₂.vg.gpr .r12)
    (s₂.vg.gpr .r13) (s₂.vg.gpr .r14) (s₂.vg.gpr .r15) (g₂ (p + k + 7)) (g₂ (p + k + 7 + 1)) (g₂ (p + k + 7 + 2))
    (g₂ (p + k + 7 + 3)) (g₂ (p + k + 7 + 4)) (g₂ (p + k + 7 + 5)) (g₂ (p + k + 7 + 6)) (g₂ (p + k + 7 + 7)) cc
    with hA2
  have hM' : Mems s₀.vg.mem s'.vg.mem k np fp n (upd8 g₂ (p + k + 7) A2) := by
    rw [nmem]; exact ((hM.trans hMe).trans hM2).store8 hnp hfp sepN (by omega) (by omega) A2
  -- the frame's words the round leaves alone
  have hgg : ∀ i, i ≠ 2 * k + 7 → (i < 7 ∨ p + k + 15 ≤ i) → upd8 g₂ (p + k + 7) A2 i = g i := by
    intro i h4 hi
    rw [upd8_out _ _ _ (by omega), hg₂ i (by omega), hge i h4 (by omega)]
  have hg₂e : ∀ i, p + k + 7 ≤ i → i < 2 * k + 7 → g₂ i = g i := fun i hi hi' => by
    rw [hg₂ i (by omega), hge i (by omega) (by omega)]
  refine ⟨s', Exec.seq xh (Exec.seq xr (Exec.seq xe (Exec.seq xT (Exec.block xN)))), ?_,
    ((hF.trans hFe).trans hF2).trans nF.toRL, ?_, ?_, ?_, ?_, fun h => absurd h (by omega),
    upd8 g₂ (p + k + 7) A2, hM', ?_, ?_, ?_, Q + 2 ^ (64 * p) * val (fun i => ge (14 - i)) 8, ?_, ?_⟩
  · simp only [Rind.X86_64.isa, Rind.X86_64.eval, VG.X86_64.eval, ncf]
    rw [wa_toNat hfp (by omega), wa_toNat hfp (by omega)]
    congr 1; exact decide_eq_decide.mpr (by omega)
  · rw [ndi, show p + k + 7 + 8 = p + 8 + k + 7 by omega]
  · rw [n9, show xlo s₂ .xmm3 = xlo s₀ .xmm3 by simp only [xlo, hxmm], hx3]
  · rw [nF.gpr .rdx (by simp), dx2]
  · rw [nbp, show xlo s₂ .xmm2 = xlo s₀ .xmm2 by simp only [xlo, hxmm], hx2]
  · rw [hgg 1 (by omega) (by omega), hg1]
  · rw [hgg 2 (by omega) (by omega), hg2]
  · rw [hgg 5 (by omega) (by omega), hg5]
  · rw [show 64 * (p + 8) = 64 * p + 512 by ring, pow_add]
    have hQ8 := val_lt (fun i => ge (14 - i)) 8
    simp only [Nat.reduceMul] at hQ8
    exact q_lt _ _ _ hQ hQ8
  · -- the sums
    have hNT := add8_acct (s₂.vg.gpr .r8) (s₂.vg.gpr .r9) (s₂.vg.gpr .r10) (s₂.vg.gpr .r11) (s₂.vg.gpr .r12)
      (s₂.vg.gpr .r13) (s₂.vg.gpr .r14) (s₂.vg.gpr .r15) (g₂ (p + k + 7)) (g₂ (p + k + 7 + 1))
      (g₂ (p + k + 7 + 2)) (g₂ (p + k + 7 + 3)) (g₂ (p + k + 7 + 4)) (g₂ (p + k + 7 + 5)) (g₂ (p + k + 7 + 6))
      (g₂ (p + k + 7 + 7)) cc
    dsimp only at hNT
    rw [← hA2, hsum8_val g₂ (p + k + 7)] at hNT
    have hG8 : val (fun i => g₂ (p + k + 7 + i)) 8 = val (fun i => g (p + 15 + (k - 8) + i)) 8 :=
      val_eq fun i _ => by rw [hg₂e _ (by omega) (by omega)]; exact congrArg g (by omega)
    have hV1 : val (fun i => ge (p + 15 + i)) (k - 8) = val (fun i => g (p + 15 + i)) (k - 8) :=
      val_eq fun i _ => hge _ (by omega) (by omega)
    have hrax' : (s'.vg.gpr .rax).toNat = (s₂.vg.gpr .rax).toNat + A2.c.toNat := by
      rw [nax]; exact adcS0_toNat _ _ ax2
    rw [hge4, hV1] at hv2
    rw [hG8] at hNT
    -- the round's sum, `2^512` times `t` from the next window and `rax`
    have hW : 2 ^ (64 * k) = 2 ^ (64 * (k - 8)) * 2 ^ 512 := by
      rw [← pow_add, show 64 * (k - 8) + 512 = 64 * k by omega]
    have hVk : val (fun i => upd8 g₂ (p + k + 7) A2 (p + 15 + i)) k =
        val (fun i => g₂ (p + 15 + i)) (k - 8) + 2 ^ (64 * (k - 8)) * A2.val := by
      have e1 : val (fun i => upd8 g₂ (p + k + 7) A2 (p + 15 + i)) (k - 8) =
          val (fun i => g₂ (p + 15 + i)) (k - 8) := val_eq fun i _ => upd8_out _ _ _ (by omega)
      have e2 : val (fun i => upd8 g₂ (p + k + 7) A2 (p + 15 + (k - 8 + i))) (k - (k - 8)) = A2.val := by
        rw [Nat.sub_sub_self hk, ← upd8_val g₂ (p + k + 7) A2]
        exact val_eq fun i _ => congrArg _ (by omega)
      rw [val_split' _ (k - 8) k (by omega)]
      rw [e1, e2]
    have hX : val (fun i => g (p + 7 + i)) (k + 8) = val (fun i => g (p + 7 + i)) 8 +
        2 ^ 512 * (val (fun i => g (p + 15 + i)) (k - 8) +
          2 ^ (64 * (k - 8)) * val (fun i => g (p + 15 + (k - 8) + i)) 8) := by
      have f1 : val (fun i => g (p + 7 + (8 + i))) (k + 8 - 8) = val (fun i => g (p + 15 + i)) k := by
        rw [show k + 8 - 8 = k by omega]; exact val_eq fun i _ => congrArg g (by omega)
      have f3 : val (fun i => g (p + 15 + (k - 8 + i))) (k - (k - 8)) =
          val (fun i => g (p + 15 + (k - 8) + i)) 8 := by
        rw [Nat.sub_sub_self hk]; exact val_eq fun i _ => congrArg g (by omega)
      have f2 : val (fun i => g (p + 15 + i)) k = val (fun i => g (p + 15 + i)) (k - 8) +
          2 ^ (64 * (k - 8)) * val (fun i => g (p + 15 + (k - 8) + i)) 8 := by
        rw [val_split' _ (k - 8) k (by omega)]
        rw [f3]
      rw [val_split' _ 8 (k + 8) (by omega)]
      rw [f1, f2]
    have hN : val n k = val n 8 + 2 ^ 512 * val (fun i => n (8 + i)) (k - 8) := by
      rw [val_split' n 8 k (by omega)]
    have eR : 2 ^ 512 * (val (fun i => upd8 g₂ (p + k + 7) A2 (p + 15 + i)) k +
        2 ^ (64 * k) * (s'.vg.gpr .rax).toNat) =
        val (fun i => g (p + 7 + i)) (k + 8) + val (fun i => ge (14 - i)) 8 * val n k +
          2 ^ (64 * k) * (s.vg.gpr .rax).toNat := by
      rw [hVk, hrax', hX, hN, hW]
      exact round_arith _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hNT hv2 hve
    -- the rest of `t`, which the round leaves alone
    have hT1 : val (fun i => upd8 g₂ (p + k + 7) A2 (p + 8 + 7 + i)) (2 * k - (p + 8)) =
        val (fun i => upd8 g₂ (p + k + 7) A2 (p + 15 + i)) k +
          2 ^ (64 * k) * val (fun i => g (p + 7 + (k + 8 + i))) (k - p - 8) := by
      have h1 : val (fun i => upd8 g₂ (p + k + 7) A2 (p + 8 + 7 + i)) k =
          val (fun i => upd8 g₂ (p + k + 7) A2 (p + 15 + i)) k :=
        val_eq fun i _ => congrArg _ (by omega)
      have h2 : val (fun i => upd8 g₂ (p + k + 7) A2 (p + 8 + 7 + (k + i))) (2 * k - (p + 8) - k) =
          val (fun i => g (p + 7 + (k + 8 + i))) (k - p - 8) := by
        rw [show 2 * k - (p + 8) - k = k - p - 8 by omega]
        exact val_eq fun i _ => by
          rw [upd8_out _ _ _ (by omega), hg₂e _ (by omega) (by omega)]; exact congrArg g (by omega)
      rw [val_split' _ k (2 * k - (p + 8)) (by omega)]
      rw [h1, h2]
    have hT0 : val (fun i => g (p + 7 + i)) (2 * k - p) = val (fun i => g (p + 7 + i)) (k + 8) +
        2 ^ (64 * k) * 2 ^ 512 * val (fun i => g (p + 7 + (k + 8 + i))) (k - p - 8) := by
      rw [val_split' _ (k + 8) (2 * k - p) (by omega), show 2 * k - p - (k + 8) = k - p - 8 by omega,
        show 64 * (k + 8) = 64 * k + 512 by ring, pow_add]
    rw [hT0] at hv
    rw [hT1, show 64 * (p + 8) = 64 * p + 512 by ring, pow_add]
    exact oinv_arith _ _ _ _ _ _ _ _ _ _ _ eR hv

end rind.x86_64.sqr8xred

namespace rind.x86_64.sqr8x

/-- The reduction's trace: `k / 8` rounds, each a function of `k`, `np`, and `fp` alone. -/
def redTrace (k : Nat) (_ap np fp : Addr) : List Leak := loopTrace (sqr8xred.roundTrace np fp k) 8 0 (k / 8 - 1)

/-- `bn_sqr8x_internal`'s reduction: from `RedPre`, `redPass`'s loop leaves `RedPost`, on `redTrace`. -/
theorem red_ok (s₀ s : S) (k : Nat) (ap np fp : Addr) (a n : Nat → BitVec 64) (n0 : BitVec 64) (A : Nat)
    (hnE : np.toNat + 8 * k < 2 ^ 64) (h : RedPre s₀ s k ap np fp a n n0 A) :
    ∃ s', Exec I (.loop Rind.X86_64.Sqr8x.redPass (.vg .b)) s (redTrace k ap np fp) s' ∧ RedPost s₀ s' k np fp n A := by
  have ctx := h.ctx
  have hk := ctx.k8
  have hk8 := ctx.k0
  have hb := ctx.ar
  obtain ⟨hk', hap, hnp, hfp, sepA, sepN, -, -, -, -, -⟩ := hb
  set g₀ : Nat → BitVec 64 := fun i => s.vg.mem.readW (wa fp i) 64 with hg₀
  have hI0 : sqr8xred.OInv s s k np fp n0 n A 0 := by
    refine ⟨Frame.refl _ _, by rw [h.rdi, Nat.zero_add], h.r9, h.rdx, h.rbp, fun _ => h.rax, g₀,
      ⟨fun _ _ => rfl, ctx.hN, Keeps.refl _ _ _⟩, h.s1, h.s2, ctx.s5, 0, by simp, ?_⟩
    rw [h.rax, ← h.val]
    simp only [Nat.mul_zero, BitVec.toNat_zero, Nat.add_zero, pow_zero, Nat.one_mul, Nat.zero_mul, Nat.sub_zero]
    exact val_eq fun i _ => by simp only [hg₀, tw]; exact congrArg (fun j => s.vg.mem.readW (wa fp j) 64) (by omega)
  obtain ⟨s', hx, hI⟩ := loop_ok (body := Rind.X86_64.Sqr8x.redPass) (c := .vg .b)
    (fun p s' => sqr8xred.OInv s s' k np fp n0 n A p) (fun p => p + 8 ≤ k) (fun p => decide (p + 8 < k))
    (sqr8xred.roundTrace np fp k) 8
    (fun p s' hI hp => sqr8xred.oinv_step s s' k p ap np fp n0 n A hk hk8 hp ctx.ar h.rsp ctx.x2 ctx.x3 ctx.n0 hnE hI)
    (k / 8 - 1) 0 s hI0 (fun i hi => by omega) (fun i hi => by simp; omega) (by simp; omega)
  rw [show 0 + 8 * (k / 8 - 1 + 1) = k by omega] at hI
  obtain ⟨hF, hdi, hr9, -, hbp, -, g, hM, -, -, -, Q, hQ, hv⟩ := hI
  rw [show 2 * k - k = k by omega] at hv
  have hV : val (fun i => tw s'.vg.mem fp (k + i)) k = val (fun i => g (k + 7 + i)) k :=
    val_eq fun i _ => by rw [tw, show k + i + 7 = k + 7 + i by omega]; exact hM.fw _ (by omega)
  refine ⟨s', hx, ⟨Q, hQ, ?_⟩, ?_, by rw [hdi, show k + k + 7 = 2 * k + 7 by omega], hr9, hbp,
    h.keeps.trans hM.keeps, h.frame.trans hF⟩
  · rw [hV]; rw [← hv]; ring
  · -- `rax` is a bit, as `A + Q·n < 2·2^(128k)`
    have hA : A < 2 ^ (64 * k) * 2 ^ (64 * k) := by
      rw [← h.val, ← pow_add, show 64 * k + 64 * k = 64 * (2 * k) by ring]; exact val_lt _ _
    have hN := val_lt n k
    have hQN : Q * val n k ≤ 2 ^ (64 * k) * 2 ^ (64 * k) :=
      Nat.mul_le_mul (Nat.le_of_lt hQ) (Nat.le_of_lt hN)
    by_contra hr
    have hr2 : 2 ≤ (s'.vg.gpr .rax).toNat := by omega
    have h1 : 2 ^ (64 * k) * (2 ^ (64 * k) * 2) ≤
        2 ^ (64 * k) * (val (fun i => g (k + 7 + i)) k + 2 ^ (64 * k) * (s'.vg.gpr .rax).toNat) :=
      Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ hr2) (Nat.le_add_left _ _))
    rw [hv, show 2 ^ (64 * k) * (2 ^ (64 * k) * 2) = 2 * (2 ^ (64 * k) * 2 ^ (64 * k)) by ring] at h1
    generalize 2 ^ (64 * k) * 2 ^ (64 * k) = Z at h1 hA hQN
    generalize Q * val n k = P at h1 hQN
    omega

end rind.x86_64.sqr8x

/-- info: 'rind.x86_64.sqr8x.red_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.sqr8x.red_ok
