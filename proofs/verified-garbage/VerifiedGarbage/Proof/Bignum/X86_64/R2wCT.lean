module

import VerifiedGarbage.Proof.Framework.Omega
public import VerifiedGarbage.Proof.Bignum.X86_64.R2wFast
public import VerifiedGarbage.Proof.Bignum.X86_64.CTR2
import VerifiedGarbage.Proof.Bignum.X86_64.R2wDiv
import VerifiedGarbage.Proof.Bignum.X86_64.R2wStep
import VerifiedGarbage.Proof.Bignum.X86_64.CTExp
import VerifiedGarbage.Proof.Bignum.X86_64.Row
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Bignum.X86_64.R2wFast
meta import VerifiedGarbage.Proof.Bignum.X86_64.CTR2
meta import VerifiedGarbage.Proof.Bignum.X86_64.R2wDiv
meta import VerifiedGarbage.Proof.Bignum.X86_64.R2wStep
meta import VerifiedGarbage.Proof.Bignum.X86_64.CTExp
meta import VerifiedGarbage.Proof.Bignum.X86_64.Row
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Bignum.WordStep
meta import VerifiedGarbage.Proof.Bignum.WordStep
meta import VerifiedGarbage.Impl.Bignum.X86_64.R2Squares
meta import VerifiedGarbage.Proof.Framework.Omega
public import VerifiedGarbage.Impl.Bignum.X86_64.R2Squares
public import VerifiedGarbage.Proof.Bignum.X86_64.Mont

/-! ### `Bignum.X86_64.R2SquaresCT`, which this module and modules that import it used -/

section

/-! # Setup's counted squarings use only a public fixed count -/

@[expose] public section
namespace VG.Proof.Bignum.X86_64
open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Proof.MlKem.X86_64

def R2SqCount (p : Lay × Nat) (s : State) : Prop :=
  SqPre p.1 s ∧ word s.mem p.1.B (8 * sCnt) = BitVec.ofNat 64 p.2

theorem sqPre_counter {L : Lay} {s t : State} {v : Nat} (h : SqPre L s)
    (hm : t.mem = s.mem.writeW (off L.B (8 * sCnt)) (BitVec.ofNat 64 v))
    (hk : Keep [.rax] s t) : SqPre L t := by
  obtain ⟨hg, hw, hw', hinv, hlt⟩ := h
  obtain ⟨hgt, _, values, wordN, _⟩ := r2Counter_change hg.1 hg.2 hm hk
  refine ⟨⟨hgt, hg.2⟩, hw, hw', ?_, ?_⟩
  · rw [wordN]; exact hinv
  · rw [values aR2 (by decide), values aN (by decide)]; exact hlt

theorem r2Sq_count_post (M : Mont) {p : Lay × Nat} {s : State} (h : R2SqCount p s) :
    WP isa (M.mm aR2 aR2 aR2) s (R2SqCount p) := by
  obtain ⟨⟨hg, hw, hw', hinv, hlt⟩, count⟩ := h
  refine WP.mono (mm_mid M hg hw hw' (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hinv hlt) ?_
  intro t ⟨hgt, nEq, inv, lt, arr⟩
  exact ⟨⟨hgt, hw, hw', inv, by rw [nEq]; exact lt⟩,
    (arr.hslot (by decide)).trans count⟩

theorem rolled_sqs_ct_of (M : Mont) (n : Nat) (hn32 : n + 1 < 2 ^ 32)
    {hc : VG.Taint.Hint VG.X86_64.Taint.T}
    (ht : (taint.check (Taint.ofRegs [.rdi]) (.block (R2Squares.init n)) hc).isSome = true) :
    RelCT isa (Two SqPre) (R2Squares.run M.mm n) (fun _ _ => True) := by
  have pin : ∀ L s, SqPre L s → s.gpr .rdi = L.B := fun _ _ h => h.1.1.rdi
  have one : RelCT isa (Two R2SqCount) (M.mm aR2 aR2 aR2) (Two R2SqCount) :=
    two_post (two_map (fun p : Lay × Nat => p.1) (fun _ _ h => h.1)
      (sqs_ct M 0)) (fun _ _ h => r2Sq_count_post M h)
  unfold R2Squares.run
  refine RelCT.seq (two_piece (Ψ := fun L s => R2SqCount (L, n + 1) s)
    [.rdi] (fun L s t hs ht r hr => by
      obtain rfl := List.mem_singleton.mp hr
      exact (pin L s hs).trans (pin L t ht).symm) ht ?_) ?_
  · intro L s h
    exact WP.mono (r2Squares_init h.1.1 h.1.2 hn32) fun t ⟨hm, hk⟩ =>
      ⟨sqPre_counter h hm hk, by rw [hm, word_writeW_self]⟩
  · have loop := two_loop (body := .seq (M.mm aR2 aR2 aR2) (.block R2Squares.next)) (cond := .ne)
      (Φ := fun (L : Lay) j s => R2SqCount (L, n + 1 - j) s)
      (Ψ := fun _ _ => True) (fun _ => n + 1) ?_ ?_
    exact loop.mono (by
      rintro s t ⟨L, hs, ht⟩
      exact ⟨L, ⟨by omega_using [], hs⟩, ⟨by omega_using [], ht⟩⟩) (fun _ _ _ => trivial)
    · refine RelCT.seq (two_post (Ψ := fun (p : Lay × Nat) s =>
        p.2 < n + 1 ∧ R2SqCount (p.1, n + 1 - p.2) s)
        (two_map (fun p : Lay × Nat => (p.1, n + 1 - p.2))
          (fun _ _ h => h.2) (one.mono (fun _ _ h => h) (fun _ _ _ => True.intro))) ?_) ?_
      · intro p s ⟨hj, h⟩
        exact WP.mono (r2Sq_count_post M h) fun t ht => ⟨hj, ht⟩
      · exact two_taint [.rdi] (fun p s t hs ht r hr => by
          obtain rfl := List.mem_singleton.mp hr
          exact (pin p.1 s hs.2.1).trans (pin p.1 t ht.2.1).symm) (by taint_decide)
    · intro L j s hj h
      refine WP.seq (WP.mono (r2Sq_count_post M h) fun t ht => ?_)
      refine WP.mono (r2Squares_next ht.1.1.1 ht.1.1.2 ht.2 (by omega) (by omega))
        fun u ⟨hm, hz, hk⟩ => ?_
      have hu : R2SqCount (L, n + 1 - j - 1) u :=
        ⟨sqPre_counter ht.1 hm hk, by rw [hm, word_writeW_self]⟩
      refine ⟨?_, ?_, fun _ => True.intro⟩
      · by_cases hnext : j + 1 < n + 1
        · simp [eval, hz, hnext, show n + 1 - j - 1 ≠ 0 by omega_using [hnext]]
        · simp [eval, hz, hnext, show n + 1 - j - 1 = 0 by omega_using [hnext]]
      · intro _
        simpa only [Nat.sub_sub, Nat.add_comm j 1] using hu

theorem rolled_sqs_ct (M : Mont) (n : Nat) (hn : n = 1 ∨ n = 5) :
    RelCT isa (Two SqPre) (R2Squares.run M.mm n) (fun _ _ => True) := by
  rcases hn with rfl | rfl
  all_goals exact rolled_sqs_ct_of M _ (by decide) (by taint_decide)

end VG.Proof.Bignum.X86_64

end

end

/-!
# `R² mod m` by word steps on x86-64: constant time but for `m`

A step's addresses and branches depend only on the working space and `w`
(`step_ct`): its arithmetic on the words of `m` and `x` is branch-free, the
division's 64 bits counted in a register. The steps' count is `w / 4`
(`steps_ct`), and `choice` branches on the top bit of `m` and on `w`
(`choice_ct`), which are public.
-/

@[expose] public section

namespace VG.Proof.Bignum.X86_64.R2w

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.R2Words VG.Impl.Bignum.X86_64.Public
open VG.Proof.MlKem.X86_64 VG.Proof.Bignum.WordStep

/-- After a step's loads. -/
def StepB (L : Lay) (t : State) : Prop :=
  GoodL L t ∧ t.gpr .rbx = off L.B (slot L.w aR2) ∧ t.gpr .r10 = off L.B (slot L.w aN) ∧
    t.gpr .r8 = off L.B (slot L.w aAcc) ∧ t.gpr .r12 = BitVec.ofNat 64 L.w ∧
    t.gpr .rbp = off L.B (slot L.w aTmp)

theorem pins_stepB : Pins StepB [.rbx, .r10, .r8, .r12, .rbp] := by
  intro L s₁ s₂ h₁ h₂ r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · rw [h₁.2.1, h₂.2.1]
  · rw [h₁.2.2.1, h₂.2.2.1]
  · rw [h₁.2.2.2.1, h₂.2.2.2.1]
  · rw [h₁.2.2.2.2.1, h₂.2.2.2.2.1]
  · rw [h₁.2.2.2.2.2, h₂.2.2.2.2.2]

theorem step_eq : step =
    .seq (.block R2Words.bases) (.seq (.block quot) (.seq (.block refine3) (.seq mulSub (.seq addBack copyBack)))) := rfl

/-- A step leaks the same in runs with the same working space. -/
theorem step_ct : RelCT isa (Two GoodL) step fun _ _ => True := by
  rw [step_eq]
  refine RelCT.seq (two_piece (Ψ := StepB) _ pins_good (by taint_decide) fun L s hg => ?_)
    (two_taint _ pins_stepB (by taint_decide))
  exact WP.mono (stepBases_ok hg) fun t ⟨h1, h2, h3, h4, h5, hm, k⟩ =>
    ⟨⟨⟨hg.1.scr.congr k.2.2, (k.gpr (by decide)).trans hg.1.rdi, hm ▸ hg.1.hdr⟩, hg.2⟩, h1, h2, h3, h4, h5⟩

/-! ## The steps -/

/-- The public data of `steps`: the working space and the count. -/
structure StPub where
  L : Lay
  c : Nat

/-- What `steps` keeps, after `j` steps. -/
def StepsAt (p : StPub) (j : Nat) (t : State) : Prop :=
  ∃ (σ : State) (X M T : Nat), StepsInv σ p.L.B p.L.Z p.L.w p.L.minv p.c X M T j t ∧
    slot p.L.w 8 ≤ p.L.Z ∧ 3 ≤ p.L.w ∧ p.L.w < 2 ^ 30 ∧ p.c < 2 ^ 31 ∧ 0 < M ∧ 2 ^ 63 ≤ T

theorem stepsAt_good {p : StPub} {j : Nat} {t : State} (h : StepsAt p j t) : GoodL p.L t :=
  let ⟨_, _, _, _, hI, hZ, _⟩ := h; ⟨⟨hI.scr, hI.rdi, hI.hdr⟩, hZ⟩

/-- `steps`' hypotheses. -/
def StepsPre (p : StPub) (s : State) : Prop :=
  GoodL p.L s ∧ 3 ≤ p.L.w ∧ p.L.w < 2 ^ 30 ∧ 1 ≤ p.c ∧ p.c < 2 ^ 31 ∧ s.gpr .rcx = BitVec.ofNat 64 p.c ∧
    2 ^ 63 ≤ (word s.mem p.L.B (slot p.L.w aN + 8 * (p.L.w - 1))).toNat ∧
    (word s.mem p.L.B (slot p.L.w aTmp)).toNat =
      (2 ^ 128 - 1) / (word s.mem p.L.B (slot p.L.w aN + 8 * (p.L.w - 1))).toNat - 2 ^ 64 ∧
    wv s.mem p.L.B (slot p.L.w aR2) p.L.w < wv s.mem p.L.B (slot p.L.w aN) p.L.w

/-- `fast`'s hypotheses: `r2_ok`'s, `m`'s top bit set and `w` a multiple of 4. -/
def FPre (p : R2Pub) (s : State) : Prop := R2Pre p s ∧ 2 ^ 63 ≤ p.top ∧ p.L.w % 4 = 0

/-- After `fast`'s loads. -/
def F1 (p : R2Pub) (s : State) : Prop :=
  FPre p s ∧ s.gpr .rbx = off p.L.B (slot p.L.w aR2) ∧ s.gpr .rbp = mask false ∧
    s.gpr .r8 = off p.L.B (slot p.L.w aTmp)

/-- What `fast` keeps from `R - m` on. -/
def FB (p : R2Pub) (s : State) : Prop :=
  GoodL p.L s ∧ 2 ≤ p.L.w ∧ p.L.w < 2 ^ 30 ∧ p.L.w % 4 = 0 ∧ wv s.mem p.L.B (slot p.L.w aN) p.L.w = p.N ∧
    ((word s.mem p.L.B (slot p.L.w aN)).toNat * p.L.minv.toNat + 1) % 2 ^ 64 = 0 ∧
    2 ^ 63 ≤ (word s.mem p.L.B (slot p.L.w aN + 8 * (p.L.w - 1))).toNat ∧
    wv s.mem p.L.B (slot p.L.w aR2) p.L.w < p.N

/-- After `R - m`. -/
def F2 (p : R2Pub) (s : State) : Prop :=
  FB p s ∧ s.gpr .r10 = off p.L.B (slot p.L.w aN) ∧ s.gpr .r12 = BitVec.ofNat 64 p.L.w ∧
    s.gpr .r8 = off p.L.B (slot p.L.w aTmp)

/-- After `v`. -/
def F2v (p : R2Pub) (s : State) : Prop :=
  FB p s ∧ (word s.mem p.L.B (slot p.L.w aTmp)).toNat =
    (2 ^ 128 - 1) / (word s.mem p.L.B (slot p.L.w aN + 8 * (p.L.w - 1))).toNat - 2 ^ 64

/-- Before the steps. -/
def F3 (p : R2Pub) (s : State) : Prop := F2v p s ∧ s.gpr .rcx = BitVec.ofNat 64 (p.L.w / 4)

theorem pins_F1 : Pins F1 [.rbx, .r10, .r12, .r8] := by
  intro p s₁ s₂ h₁ h₂ r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · rw [h₁.2.1, h₂.2.1]
  · rw [h₁.1.1.2.2.2.2.2.2.1, h₂.1.1.2.2.2.2.2.2.1]
  · rw [h₁.1.1.2.2.2.2.2.1, h₂.1.1.2.2.2.2.2.1]
  · rw [h₁.2.2.2, h₂.2.2.2]

theorem pins_F2 : Pins F2 [.r10, .r12, .r8] := by
  intro p s₁ s₂ h₁ h₂ r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · rw [h₁.2.1, h₂.2.1]
  · rw [h₁.2.2.1, h₂.2.2.1]
  · rw [h₁.2.2.2, h₂.2.2.2]

/-- After `fastTest`. -/
def R2t (p : R2Pub) (s : State) : Prop :=
  R2Pre p s ∧ s.zf = some (decide (2 ^ 63 ≤ p.top ∧ p.L.w % 4 = 0))

end VG.Proof.Bignum.X86_64.R2w
