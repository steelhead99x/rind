module
public import Rind.X86_64.Sqr8xRedLoop
@[expose] public section

/-! # bn_sqr8x_internal's reduction tail

After a round's eight multipliers, their products with `n`'s words past its first eight, eight words of `n` at a
time: `tailHead` and a loop of `tail` for the first eight, then a loop of `tailPass` for each eight after, and
`tailDone`, which adds the previous round's top carry. Each adds the next eight words of `t` to the accumulator,
keeping their carry's mask in `rsi`, and stores the eight words the multipliers' products push out of it over them. -/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.acct rind.x86_64.mul4x rind.x86_64.mulx4x rind.x86_64.sqrx8x

set_option linter.unusedSimpArgs false

namespace rind.x86_64.sqr8xred

/-- A word of `n` up to its end, whose address does not wrap since `n` ends below the top of the address space. -/
theorem wa_toNat' {p : Addr} {k i : Nat} (h : p.toNat + 8 * k < 2 ^ 64) (hi : i ≤ k) :
    (wa p i).toNat = p.toNat + 8 * i := by
  simp only [wa]; bv_omega

/-- The carry a mask in `rsi` keeps, which `neg rsi` puts back in CF. -/
theorem mask_ne (c : Bool) : decide (mask c ≠ 0) = c := by cases c <;> decide

/-! ## A pass of the tail -/

/-- The tail after its passes for `c` of `n`'s words past its first eight, the round's window at `t`'s word `p` and
`s₁` the state it started from: `c` words stored from `t`'s word `p + 8`, `rdi` past them, `rbp` at `n`'s word
`c + 8`, `rdx` at the top carry, and the accumulator and `rsi`'s carry, at the next word, as much as the words they
replaced, the accumulator at the start, and the multipliers' multiples of `n`'s words from 8 to `c + 8`. -/
structure TPInv (s₁ s : S) (k p : Nat) (np fp : Addr) (n g₁ : Nat → BitVec 64) (c : Nat) : Prop where
  frame : Frame s₁ s RL
  rbp : s.vg.gpr .rbp = wa np (c + 8)
  rdi : s.vg.gpr .rdi = wa fp (p + c + 15)
  rdx : s.vg.gpr .rdx = wa fp (2 * k + 7)
  cf : s.vg.cf = some (decide (c + 8 < k))
  mem : ∃ g', Mems s₁.vg.mem s.vg.mem k np fp n g' ∧
    (∀ i, (i < p + 15 ∨ p + c + 15 ≤ i) → g' i = g₁ i) ∧
    val (fun i => g' (p + 15 + i)) c + 2 ^ (64 * c) * (regs s + (decide (s.vg.gpr .rsi ≠ 0)).toNat) =
      val (fun i => g₁ (p + 15 + i)) c + regs s₁ + val (fun i => g₁ (14 - i)) 8 * val (fun i => n (8 + i)) c

/-- The trace of a `tailPass` after `c` of `n`'s words past its first eight. -/
def tailPassTrace (np fp : Addr) (p c : Nat) : List Leak :=
  tailNextTrace np fp (c + 8) (p + c + 15) ++ (tailLoopTrace np fp (c + 8) (p + c + 15) ++ tailEndTrace fp)

set_option maxHeartbeats 1000000 in
/-- A `tailPass` keeps `TPInv`, eight more words of `n` along. -/
theorem tailPass_step (s₁ s : S) (k p c : Nat) (ap np fp : Addr) (n g₁ : Nat → BitVec 64)
    (hk : 8 ≤ k) (hp : p + 8 ≤ k) (hc : c + 16 ≤ k) (ar : Arr s₁ k ap np fp) (hrsp : s₁.vg.gpr .rsp = fp)
    (hg1 : g₁ 1 = wa np k) (hg2 : g₁ 2 = wa fp (2 * k + 7)) (hnE : np.toNat + 8 * k < 2 ^ 64)
    (hI : TPInv s₁ s k p np fp n g₁ c) :
    ∃ s', Exec I Rind.X86_64.Sqr8x.tailPass s (tailPassTrace np fp p c) s' ∧
      I.eval (.vg .b) s' = some (decide (c + 16 < k)) ∧ TPInv s₁ s' k p np fp n g₁ (c + 8) := by
  have hb := ar
  obtain ⟨hk', hap, hnp, hfp, sepA, sepN, -, -, -, -, -⟩ := hb
  obtain ⟨hF, hbp, hdi, -, -, g', hM, hg', hv⟩ := hI
  have ar' := ar.frame hF
  have hsp : s.vg.gpr .rsp = fp := (hF.gpr .rsp (by simp)).trans hrsp
  obtain ⟨sa, hxa, amem, a8, a9, a10, a11, a12, a13, a14, a15, asi, abx, acx, aax, aF⟩ :=
    tailNext_ok s k (c + 8) (p + c + 15) ap np fp n g' hk (by omega) (by omega) ar' hsp hdi hbp hM.nw hM.fw
  set A := add8 (s.vg.gpr .r8) (s.vg.gpr .r9) (s.vg.gpr .r10) (s.vg.gpr .r11) (s.vg.gpr .r12)
    (s.vg.gpr .r13) (s.vg.gpr .r14) (s.vg.gpr .r15) (g' (p + c + 15)) (g' (p + c + 15 + 1)) (g' (p + c + 15 + 2))
    (g' (p + c + 15 + 3)) (g' (p + c + 15 + 4)) (g' (p + c + 15 + 5)) (g' (p + c + 15 + 6))
    (g' (p + c + 15 + 7)) (decide (s.vg.gpr .rsi ≠ 0)) with hA
  have hMa : Mems s₁.vg.mem sa.vg.mem k np fp n g' := by rw [amem]; exact hM
  have ara := ar.frame (hF.trans aF.toRL)
  have hspa : sa.vg.gpr .rsp = fp := (aF.gpr .rsp (by simp)).trans hsp
  have hI0 : TailInv sa sa k np fp n g' (c + 8) (p + c + 15) 0 :=
    ⟨Frame.refl _ _, by rw [acx], (aF.gpr .rdi (by simp)).trans hdi, aax, fun _ => abx, g',
      hMa.refl, fun _ _ => rfl, by simp [val, gsum]⟩
  obtain ⟨sb, hxb, hIb⟩ := tailLoop_ok sa k (c + 8) (p + c + 15) ap np fp n g' (by omega) (by omega) (by omega)
    ara hspa (by rw [aF.gpr .rbp (by simp), hbp]) hI0
  obtain ⟨hFb, -, hdib, -, -, gb, hMb, hgb, hvb⟩ := hIb
  have arb := ara.frame hFb
  have hspb : sb.vg.gpr .rsp = fp := (hFb.gpr .rsp (by simp)).trans hspa
  have hbpb : sb.vg.gpr .rbp = wa np (c + 8) :=
    (hFb.gpr .rbp (by simp)).trans ((aF.gpr .rbp (by simp)).trans hbp)
  obtain ⟨sc, hxc, cbp, cdx, ccf, cmem, cF⟩ := tailEnd_ok sb k (c + 8) ap np fp gb arb hspb hbpb hMb.fw
  have hgb_g : ∀ i, i < p + c + 15 → gb i = g' i := fun i hi => hgb i (Or.inl hi)
  have hgb1 : gb 1 = wa np k := by rw [hgb_g 1 (by omega), hg' 1 (by omega), hg1]
  have hgb2 : gb 2 = wa fp (2 * k + 7) := by rw [hgb_g 2 (by omega), hg' 2 (by omega), hg2]
  have hcmp : decide ((wa np (c + 8 + 8)).toNat < (gb 1).toNat) = decide (c + 8 + 8 < k) := by
    rw [hgb1, wa_toNat' (i := c + 8 + 8) hnE (by omega), wa_toNat' (i := k) hnE (le_refl _)]
    exact decide_eq_decide.mpr (by omega)
  refine ⟨sc, Exec.seq (Exec.block hxa) (Exec.seq hxb (Exec.block hxc)), ?_,
    ((hF.trans aF.toRL).trans hFb.toRL).trans cF.toRL, cbp, ?_, by rw [cdx, hgb2], by rw [ccf, hcmp], gb, ?_, ?_, ?_⟩
  · simp only [Rind.X86_64.isa, Rind.X86_64.eval, VG.X86_64.eval, ccf, hcmp]
  · rw [cF.gpr .rdi (by simp), hdib, show p + c + 15 + 8 = p + (c + 8) + 15 by omega]
  · rw [cmem]; exact hMa.trans hMb
  · intro i hi
    rw [hgb i (by omega)]; exact hg' i (by omega)
  · -- the pass's sum
    have hregs : regs sc = regs sb := by
      simp only [regs, cF.gpr .r8 (by simp), cF.gpr .r9 (by simp), cF.gpr .r10 (by simp), cF.gpr .r11 (by simp),
        cF.gpr .r12 (by simp), cF.gpr .r13 (by simp), cF.gpr .r14 (by simp), cF.gpr .r15 (by simp)]
    have hrega : regs sa = A.val := by simp only [regs, a8, a9, a10, a11, a12, a13, a14, a15, Acc.val]
    have hadd := add8_acct (s.vg.gpr .r8) (s.vg.gpr .r9) (s.vg.gpr .r10) (s.vg.gpr .r11) (s.vg.gpr .r12)
      (s.vg.gpr .r13) (s.vg.gpr .r14) (s.vg.gpr .r15) (g' (p + c + 15)) (g' (p + c + 15 + 1))
      (g' (p + c + 15 + 2)) (g' (p + c + 15 + 3)) (g' (p + c + 15 + 4)) (g' (p + c + 15 + 5))
      (g' (p + c + 15 + 6)) (g' (p + c + 15 + 7)) (decide (s.vg.gpr .rsi ≠ 0))
    dsimp only at hadd
    rw [← hA, hsum8_val g' (p + c + 15)] at hadd
    have hG8 : val (fun i => g' (p + c + 15 + i)) 8 = val (fun i => g₁ (p + 15 + (c + i))) 8 :=
      val_eq fun i _ => by rw [hg' _ (by omega)]; exact congrArg g₁ (by omega)
    have hQ : val (fun i => g' (14 - i)) 8 = val (fun i => g₁ (14 - i)) 8 :=
      val_eq fun i _ => hg' _ (by omega)
    have hNn : hsum [n (c + 8), n (c + 8 + 1), n (c + 8 + 2), n (c + 8 + 3), n (c + 8 + 4), n (c + 8 + 5),
        n (c + 8 + 6), n (c + 8 + 7)] = val (fun i => n (8 + (c + i))) 8 := by
      rw [hsum8_val n (c + 8)]; exact val_eq fun i _ => congrArg n (by omega)
    have hVb : val (fun i => gb (p + 15 + (c + i))) 8 = val (fun i => gb (p + c + 15 + i)) 8 :=
      val_eq fun i _ => congrArg gb (by omega)
    have hVc : val (fun i => gb (p + 15 + i)) c = val (fun i => g' (p + 15 + i)) c :=
      val_eq fun i _ => hgb_g _ (by omega)
    have hu : decide (sc.vg.gpr .rsi ≠ 0) = A.c := by
      rw [cF.gpr .rsi (by simp), hFb.gpr .rsi (by simp), asi, mask_ne]
    rw [hrega, hQ, hNn] at hvb
    norm_num only at hvb
    rw [val_split (fun i => gb (p + 15 + i)) c 8, val_split (fun i => g₁ (p + 15 + i)) c 8,
      val_split (fun i => n (8 + i)) c 8, hregs, hu, hVc, hVb, ← hG8,
      show 64 * (c + 8) = 64 * c + 512 by ring, pow_add]
    exact tp_arith _ _ _ _ _ _ _ _ _ _ _ _ _ _ hvb hadd hv

set_option maxHeartbeats 1000000 in
/-- The tail's first pass, for `n`'s words 8 to 16. -/
theorem tailFirst_ok (s₁ : S) (k p : Nat) (ap np fp : Addr) (n g₁ : Nat → BitVec 64)
    (hk : 16 ≤ k) (hp : p + 8 ≤ k) (ar : Arr s₁ k ap np fp) (hrsp : s₁.vg.gpr .rsp = fp)
    (hrdi : s₁.vg.gpr .rdi = wa fp (p + 15)) (hrbp : s₁.vg.gpr .rbp = wa np 8)
    (hM : Mems s₁.vg.mem s₁.vg.mem k np fp n g₁) (hg1 : g₁ 1 = wa np k) (hg2 : g₁ 2 = wa fp (2 * k + 7))
    (hnE : np.toNat + 8 * k < 2 ^ 64) :
    ∃ sa sb sc, Exec I (.block Rind.X86_64.Sqr8x.tailHead) s₁ (tailHeadTrace np fp 8 (p + 15)) sa ∧
      Exec I (.loop (.block Rind.X86_64.Sqr8x.tail) (.vg .ne)) sa (tailLoopTrace np fp 8 (p + 15)) sb ∧
      Exec I (.block Rind.X86_64.Sqr8x.tailEnd) sb (tailEndTrace fp) sc ∧ TPInv s₁ sc k p np fp n g₁ 8 := by
  have hb := ar
  obtain ⟨hk', hap, hnp, hfp, sepA, sepN, -, -, -, -, -⟩ := hb
  obtain ⟨sa, hxa, amem, a8, a9, a10, a11, a12, a13, a14, a15, asi, abx, acx, aax, aF⟩ :=
    tailHead_ok s₁ k 8 (p + 15) ap np fp n g₁ (by omega) (by omega) (by omega) ar hrsp hrdi hrbp hM.nw hM.fw
  set A := add8' (s₁.vg.gpr .r8) (s₁.vg.gpr .r9) (s₁.vg.gpr .r10) (s₁.vg.gpr .r11) (s₁.vg.gpr .r12)
    (s₁.vg.gpr .r13) (s₁.vg.gpr .r14) (s₁.vg.gpr .r15) (g₁ (p + 15)) (g₁ (p + 15 + 1)) (g₁ (p + 15 + 2))
    (g₁ (p + 15 + 3)) (g₁ (p + 15 + 4)) (g₁ (p + 15 + 5)) (g₁ (p + 15 + 6)) (g₁ (p + 15 + 7)) with hA
  have hMa : Mems s₁.vg.mem sa.vg.mem k np fp n g₁ := by rw [amem]; exact hM
  have ara := ar.frame aF
  have hspa : sa.vg.gpr .rsp = fp := (aF.gpr .rsp (by simp)).trans hrsp
  have hI0 : TailInv sa sa k np fp n g₁ 8 (p + 15) 0 :=
    ⟨Frame.refl _ _, by rw [acx], (aF.gpr .rdi (by simp)).trans hrdi, aax, fun _ => abx, g₁,
      hMa.refl, fun _ _ => rfl, by simp [val, gsum]⟩
  obtain ⟨sb, hxb, hIb⟩ := tailLoop_ok sa k 8 (p + 15) ap np fp n g₁ (by omega) (by omega) (by omega)
    ara hspa (by rw [aF.gpr .rbp (by simp), hrbp]) hI0
  obtain ⟨hFb, -, hdib, -, -, gb, hMb, hgb, hvb⟩ := hIb
  have arb := ara.frame hFb
  have hspb : sb.vg.gpr .rsp = fp := (hFb.gpr .rsp (by simp)).trans hspa
  have hbpb : sb.vg.gpr .rbp = wa np 8 := (hFb.gpr .rbp (by simp)).trans ((aF.gpr .rbp (by simp)).trans hrbp)
  obtain ⟨sc, hxc, cbp, cdx, ccf, cmem, cF⟩ := tailEnd_ok sb k 8 ap np fp gb arb hspb hbpb hMb.fw
  have hgb_g : ∀ i, i < p + 15 → gb i = g₁ i := fun i hi => hgb i (Or.inl hi)
  refine ⟨sa, sb, sc, Exec.block hxa, hxb, Exec.block hxc, (aF.toRL.trans hFb.toRL).trans cF.toRL, cbp, ?_, ?_, ?_,
    gb, ?_, fun i hi => hgb i (by omega), ?_⟩
  · rw [cF.gpr .rdi (by simp), hdib, show p + 15 + 8 = p + 8 + 15 by omega]
  · rw [cdx, hgb_g 2 (by omega), hg2]
  · rw [ccf, hgb_g 1 (by omega), hg1, wa_toNat' (i := 8 + 8) hnE (by omega), wa_toNat' (i := k) hnE (le_refl _)]
    congr 1; exact decide_eq_decide.mpr (by omega)
  · rw [cmem]; exact hMa.trans hMb
  · have hregs : regs sc = regs sb := by
      simp only [regs, cF.gpr .r8 (by simp), cF.gpr .r9 (by simp), cF.gpr .r10 (by simp), cF.gpr .r11 (by simp),
        cF.gpr .r12 (by simp), cF.gpr .r13 (by simp), cF.gpr .r14 (by simp), cF.gpr .r15 (by simp)]
    have hrega : regs sa = A.val := by simp only [regs, a8, a9, a10, a11, a12, a13, a14, a15, Acc.val]
    have hadd := add8'_acct (s₁.vg.gpr .r8) (s₁.vg.gpr .r9) (s₁.vg.gpr .r10) (s₁.vg.gpr .r11) (s₁.vg.gpr .r12)
      (s₁.vg.gpr .r13) (s₁.vg.gpr .r14) (s₁.vg.gpr .r15) (g₁ (p + 15)) (g₁ (p + 15 + 1)) (g₁ (p + 15 + 2))
      (g₁ (p + 15 + 3)) (g₁ (p + 15 + 4)) (g₁ (p + 15 + 5)) (g₁ (p + 15 + 6)) (g₁ (p + 15 + 7))
    dsimp only at hadd
    rw [← hA, hsum8_val g₁ (p + 15)] at hadd
    have hNn : hsum [n 8, n (8 + 1), n (8 + 2), n (8 + 3), n (8 + 4), n (8 + 5), n (8 + 6), n (8 + 7)] =
        val (fun i => n (8 + i)) 8 := hsum8_val n 8
    have hu : decide (sc.vg.gpr .rsi ≠ 0) = A.c := by
      rw [cF.gpr .rsi (by simp), hFb.gpr .rsi (by simp), asi, mask_ne]
    rw [hrega, hNn] at hvb
    norm_num only at hvb
    rw [hregs, hu]
    norm_num only
    exact tf_arith _ _ _ _ _ _ _ _ hvb hadd

/-- What the tail leaves for `noTail`, from `s₁`, after `redEnd`, with the window at `t`'s word `p`: `rdi` at
`t`'s word `p + k`, `rbp` at `n`'s end, `rdx` at the top carry, `rax` a bit and the carry `cc` in CF, `t`'s words
`p + 8` to `p + k` changed, and the stores, accumulator, `rax`, and carry as much as the words they replaced, the
accumulator at the start, the multipliers' multiples of `n`'s words from 8, and the top carry. -/
structure PreNT (s₁ s : S) (k p : Nat) (np fp : Addr) (n g₁ : Nat → BitVec 64) (cc : Bool) : Prop where
  frame : Frame s₁ s RL
  rdi : s.vg.gpr .rdi = wa fp (p + k + 7)
  rbp : s.vg.gpr .rbp = wa np k
  rdx : s.vg.gpr .rdx = wa fp (2 * k + 7)
  rax : (s.vg.gpr .rax).toNat ≤ 1
  cf : s.vg.cf = some cc
  mem : ∃ g', Mems s₁.vg.mem s.vg.mem k np fp n g' ∧
    (∀ i, (i < p + 15 ∨ p + k + 7 ≤ i) → g' i = g₁ i) ∧
    val (fun i => g' (p + 15 + i)) (k - 8) +
        2 ^ (64 * (k - 8)) * (regs s + 2 ^ 512 * (s.vg.gpr .rax).toNat + cc.toNat) =
      val (fun i => g₁ (p + 15 + i)) (k - 8) + regs s₁ +
        val (fun i => g₁ (14 - i)) 8 * val (fun i => n (8 + i)) (k - 8) +
          2 ^ (64 * (k - 8)) * (g₁ (2 * k + 7)).toNat

/-- The tail's trace. -/
def tailSegTrace (np fp : Addr) (k p : Nat) : List Leak :=
  tailHeadTrace np fp 8 (p + 15) ++ (tailLoopTrace np fp 8 (p + 15) ++ (tailEndTrace fp ++
    ((if k = 16 then [.branch true] else .branch false :: loopTrace (tailPassTrace np fp p) 8 8 (k / 8 - 3)) ++
      tailDoneTrace fp (2 * k + 7))))

/-- The tail's program. -/
abbrev tailSeg : Prog I :=
  .seq (.block Rind.X86_64.Sqr8x.tailHead) (.seq (.loop (.block Rind.X86_64.Sqr8x.tail) (.vg .ne))
    (.seq (.block Rind.X86_64.Sqr8x.tailEnd) (.seq (.ite (.vg .ae) (.block [])
      (.loop Rind.X86_64.Sqr8x.tailPass (.vg .b))) (.block Rind.X86_64.Sqr8x.tailDone))))

set_option maxHeartbeats 1000000 in
/-- The tail, for `k` from 16. -/
theorem tailSeg_ok (s₁ : S) (k p : Nat) (ap np fp : Addr) (n g₁ : Nat → BitVec 64)
    (hk : 16 ≤ k) (hk8 : k % 8 = 0) (hp : p + 8 ≤ k) (ar : Arr s₁ k ap np fp) (hrsp : s₁.vg.gpr .rsp = fp)
    (hrdi : s₁.vg.gpr .rdi = wa fp (p + 15)) (hrbp : s₁.vg.gpr .rbp = wa np 8)
    (hM : Mems s₁.vg.mem s₁.vg.mem k np fp n g₁) (hg1 : g₁ 1 = wa np k) (hg2 : g₁ 2 = wa fp (2 * k + 7))
    (hnE : np.toNat + 8 * k < 2 ^ 64) :
    ∃ s₂ cc, Exec I tailSeg s₁ (tailSegTrace np fp k p) s₂ ∧ PreNT s₁ s₂ k p np fp n g₁ cc := by
  obtain ⟨sa, sb, sc, xa, xb, xc, hI8⟩ := tailFirst_ok s₁ k p ap np fp n g₁ hk hp ar hrsp hrdi hrbp hM hg1 hg2 hnE
  have hT : ∃ st, Exec I (.ite (.vg .ae) (.block []) (.loop Rind.X86_64.Sqr8x.tailPass (.vg .b))) sc
      (if k = 16 then [.branch true] else .branch false :: loopTrace (tailPassTrace np fp p) 8 8 (k / 8 - 3)) st ∧
      TPInv s₁ st k p np fp n g₁ (k - 8) := by
    have hcf := hI8.cf
    by_cases h16 : k = 16
    · subst h16
      refine ⟨sc, ?_, hI8⟩
      simp only [↓reduceIte]
      exact Exec.iteT (by simp [Rind.X86_64.isa, Rind.X86_64.eval, VG.X86_64.eval, hcf])
        (Exec.block (is := []) (s := sc) (s' := sc) (t := []) rfl)
    · simp only [h16, ↓reduceIte]
      obtain ⟨st, hx, hI⟩ := loop_ok (body := Rind.X86_64.Sqr8x.tailPass) (c := .vg .b)
        (fun c s => TPInv s₁ s k p np fp n g₁ c) (fun c => c + 16 ≤ k) (fun c => decide (c + 16 < k))
        (tailPassTrace np fp p) 8
        (fun c s hI hc => tailPass_step s₁ s k p c ap np fp n g₁ (by omega) hp hc ar hrsp hg1 hg2 hnE hI)
        (k / 8 - 3) 8 sc hI8 (fun i hi => by omega) (fun i hi => by simp; omega) (by simp; omega)
      refine ⟨st, Exec.iteF (by simp [Rind.X86_64.isa, Rind.X86_64.eval, VG.X86_64.eval, hcf]; omega) hx, ?_⟩
      rwa [show 8 + 8 * (k / 8 - 3 + 1) = k - 8 by omega] at hI
  obtain ⟨st, xt, hIt⟩ := hT
  obtain ⟨hFt, hbpt, hdit, hdxt, -, g', hM', hg', hv⟩ := hIt
  have art := ar.frame hFt
  obtain ⟨sd, xd, dmem, d8, d9, d10, d11, d12, d13, d14, d15, dax, dcf, dF⟩ :=
    tailDone_ok st k (2 * k + 7) ap np fp g' (by omega) art hdxt hM'.fw
  set A := add8' (st.vg.gpr .r8) (st.vg.gpr .r9) (st.vg.gpr .r10) (st.vg.gpr .r11) (st.vg.gpr .r12)
    (st.vg.gpr .r13) (st.vg.gpr .r14) (st.vg.gpr .r15) (g' (2 * k + 7)) 0 0 0 0 0 0 0 with hA
  refine ⟨sd, decide (st.vg.gpr .rsi ≠ 0),
    Exec.seq xa (Exec.seq xb (Exec.seq xc (Exec.seq xt (Exec.block xd)))), hFt.trans dF.toRL, ?_, ?_, ?_, ?_, dcf,
    g', ?_, fun i hi => hg' i (by omega), ?_⟩
  · rw [dF.gpr .rdi (by simp), hdit, show p + (k - 8) + 15 = p + k + 7 by omega]
  · rw [dF.gpr .rbp (by simp), hbpt, show k - 8 + 8 = k by omega]
  · rw [dF.gpr .rdx (by simp), hdxt]
  · rw [dax, ofBool_toNat]; exact Bool.toNat_le _
  · rw [dmem]; exact hM'
  · have hadd := add8'_acct (st.vg.gpr .r8) (st.vg.gpr .r9) (st.vg.gpr .r10) (st.vg.gpr .r11) (st.vg.gpr .r12)
      (st.vg.gpr .r13) (st.vg.gpr .r14) (st.vg.gpr .r15) (g' (2 * k + 7)) 0 0 0 0 0 0 0
    dsimp only at hadd
    rw [← hA] at hadd
    have hrd : regs sd = A.val := by simp only [regs, d8, d9, d10, d11, d12, d13, d14, d15, Acc.val]
    have h4 : hsum [g' (2 * k + 7), 0, 0, 0, 0, 0, 0, 0] = (g₁ (2 * k + 7)).toNat := by
      rw [hg' (2 * k + 7) (by omega)]; simp [hsum]
    rw [h4] at hadd
    rw [hrd, dax, ofBool_toNat]
    exact td_arith _ _ _ _ _ _ _ _ hadd hv

end rind.x86_64.sqr8xred
