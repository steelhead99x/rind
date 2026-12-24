module

import VerifiedGarbage.Proof.Gcm.X86_64.Pclmul.Ghash
public import VerifiedGarbage.Proof.Gcm.X86_64.StitchAvx8.TailD
public import VerifiedGarbage.Proof.Gcm.X86_64.Prepared.Context
import VerifiedGarbage.Proof.Gcm.X86_64.Stitch.Base
import VerifiedGarbage.Proof.Aes.X86_64.AesNi.Ctr32
import VerifiedGarbage.Proof.Gcm.X86_64.Cached.RemLoopOneD
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86_64.Exec
public import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Gcm.X86_64.Prepared.Load
import VerifiedGarbage.Proof.Gcm.Powers
public import VerifiedGarbage.Proof.Gcm.X86_64.Stitch.SpecTo
public import VerifiedGarbage.Proof.Gcm.X86_64.Stitch.SpecToDec
public import VerifiedGarbage.Proof.Framework.X86_64.Lane0
public import VerifiedGarbage.Proof.Gcm.Poly
public import VerifiedGarbage.Proof.Gcm.X86_64.StitchZ.Cvt
import VerifiedGarbage.Proof.Gcm.X86_64.Stitch.Aes
import VerifiedGarbage.Proof.Aes.X86_64.CodeLit
import VerifiedGarbage.Proof.Framework.Taint
public import VerifiedGarbage.Impl.Gcm.X86_64.StitchAvx8
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Spec.Gcm.Precomputed

/-! ### `Gcm.X86_64.StitchAvx8.Small`, which only this module used -/

section

/-!
# The pipeline's loops on fewer blocks than it takes

With a prepared key context, `StitchAvx8.encRS` and `decRS` take fewer than 16
blocks, from 1 on, without the pipeline (`StitchAvx8.small`): from the state
the setup leaves (`Ready`), `ksTail` stores the keystream of the eight
counters it prepared at `scratch + 384`; from 9 blocks on, the next eight
counters are prepared (`prepTemplates_ok`), their keystream stored at
`scratch + 512`, and the powers `H'⁹` … `H'¹⁵` copied from the key context
below the setup's `H'⁸` … `H'` (`highs_ok`). From there (`KsDone`), the
blocks go through `StitchZH`'s loop as the blocks after the pipeline's do
(`Tail.lean`), with the keystream at `r11 + 768` once `r11` is moved down
384 bytes, and the powers `H'ⁿ` … `H'` at `scratch + 256 - 16 n`, for
powers whose products add up to `GHASH` (`SmallLaw`, which `Ok.lean`
proves).
-/

@[expose] public section

namespace VG.Proof.Gcm.X86_64.StitchAvx8
open VG VG.X86_64 VG.X86_64.RegUpd
open VG.Proof.Gcm.X86_64.Stitch
open VG.Impl.Gcm.X86_64.StitchAvx8 (ksTail highs smallSetup small prepCounter prepOff tailEnd finish)
open VG.Impl.Aes.X86_64.AesNi (at_)
open VG.Spec.Gcm (Block inc32 blockAt ghashFrom)
open VG.Proof.Gcm.X86_64 (revMask blockAt_eq)
open VG.Proof.Aes.X86_64.AesNi (ea_at)
open VG.Proof.Gcm.X86_64.Pclmul (prod reduceB)
open VG.Impl.Gcm.X86_64.Pclmul (poly)

/-- `H'ᵏ`, for `k` from 1 to 15: the setup's `P (8 - k)` up to `H'⁸`, and
the prepared key context's above it. -/
def smallPow (s₀ : State) (P : Nat → Block) (k : Nat) : Block :=
  if k ≤ 8 then P (8 - k) else s₀.mem.readW (kp s₀ + BitVec.ofNat 64 (prepOff k)) 128

/-- What the products of `r ≤ 15` blocks with the powers `smallPow` add up
to: `GHASH` over the blocks (`Ok.lean` proves it of the setup's powers). -/
def SmallLaw (s₀ : State) (P : Nat → Block) : Prop :=
  ∀ r, 1 ≤ r → r ≤ 15 → ∀ (X : Nat → Block) (y : Block),
    reduceB (StitchZH.accR X (fun j => smallPow s₀ P (r - j)) y r) = ghashFrom (hk s₀) y ((List.range r).map X)

/-! ## The powers above `H'⁸` -/

/-- One power: loaded from `rdi + a` into `xmm12`, stored to `r11 + b`. -/
theorem highPair_ok (t : State) (a b : Nat)
    (hin : InRegions (t.rd ++ t.wr) (t.gpr .rdi + BitVec.ofNat 64 a) 16)
    (hw : InRegions t.wr (t.gpr .r11 + BitVec.ofNat 64 b) 16) :
    WP isa (.block [.vmovdquLoad .l128 .xmm12 (at_ .rdi a), .vmovdquStore .l128 (at_ .r11 b) .xmm12]) t fun u =>
      u.mem = t.mem.writeW (t.gpr .r11 + BitVec.ofNat 64 b) (t.mem.readW (t.gpr .rdi + BitVec.ofNat 64 a) 128) ∧
      u.gpr = t.gpr ∧ (∀ r, r ≠ .xmm12 → u.lane r 0 = t.lane r 0) ∧ u.rd = t.rd ∧ u.wr = t.wr := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, isa, State.load128, State.store128_eq, ea_at,
    gpr_setV, mem_setV, rd_setV, wr_setV, hin, hw, Option.map_some,
    Option.some.injEq, exists_eq_left', BitVec.ofInt_natCast, State.setMem_mem, State.setMem_gpr,
    State.setMem_rd, State.setMem_wr, State.setMem_xmm, State.lane, xmm_setV, ↓reduceIte]
  exact ⟨trivial, trivial, fun r hr => by simp only [hr, ↓reduceIte], trivial, trivial⟩

/-- The first `n` of `highs`' seven pairs, with the working space at `p` and
the key context at `k`: the powers they copy, from the key context as it
was, which nothing they write overlaps. -/
theorem highsN_ok (s : State) (p k : Addr) (hr11 : s.gpr .r11 = p) (hrdi : s.gpr .rdi = k)
    (hin : ∀ i < 7, InRegions (s.rd ++ s.wr) (k + BitVec.ofNat 64 (prepOff (i + 9))) 16)
    (hw : ∀ i < 7, InRegions s.wr (p + BitVec.ofNat 64 (112 - 16 * i)) 16)
    (hd : ∀ i < 7, Region.Disjoint ⟨p + BitVec.ofNat 64 16, 112⟩ ⟨k + BitVec.ofNat 64 (prepOff (i + 9)), 16⟩)
    (hwrap : p.toNat + 1024 ≤ 2 ^ 64) :
    ∀ n ≤ 7, WP isa (.block ((List.range n).flatMap fun i =>
      [.vmovdquLoad .l128 .xmm12 (at_ .rdi (prepOff (i + 9))), .vmovdquStore .l128 (at_ .r11 (112 - 16 * i)) .xmm12]))
      s fun t =>
      (∀ i < n, t.mem.readW (p + BitVec.ofNat 64 (112 - 16 * i)) 128 =
        s.mem.readW (k + BitVec.ofNat 64 (prepOff (i + 9))) 128) ∧
      Frame [⟨p + BitVec.ofNat 64 16, 112⟩] s.mem t.mem ∧ t.gpr = s.gpr ∧
      (∀ r, r ≠ .xmm12 → t.lane r 0 = s.lane r 0) ∧ t.rd = s.rd ∧ t.wr = s.wr
  | 0, _ => WP.block_nil ⟨fun _ h => absurd h (by omega_arith), Frame.refl _ _, rfl, fun _ _ => rfl, rfl, rfl⟩
  | n + 1, hn => by
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (highsN_ok s p k hr11 hrdi hin hw hd hwrap n (by omega_arith)) fun t ⟨v, f, g, l, rd, wr⟩ => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine WP.mono (highPair_ok t _ _ (by rw [g, rd, wr, hrdi]; exact hin n (by omega_arith))
      (by rw [g, wr, hr11]; exact hw n (by omega_arith))) fun u ⟨um, ug, ul, urd, uwr⟩ => ?_
    rw [g, hrdi, hr11] at um
    obtain hval : t.mem.readW (k + BitVec.ofNat 64 (prepOff (n + 9))) 128 =
        s.mem.readW (k + BitVec.ofNat 64 (prepOff (n + 9))) 128 := by
      refine f.readW (r := ⟨k + BitVec.ofNat 64 (prepOff (n + 9)), 16⟩) (Region.contains_self _ _)
        (fun r hr => ?_) (by decide)
      simp only [List.mem_singleton] at hr; subst r
      exact (hd n (by omega_arith)).symm
    refine ⟨fun i hi => ?_, ?_, ug.trans g, fun r hr => (ul r hr).trans (l r hr), urd.trans rd, uwr.trans wr⟩
    · rw [um]
      by_cases he : i = n
      · subst he; rw [Mem.readW_writeW_self _ _ 16 _ (by decide), hval]
      · rw [Mem.readW_writeW_sep (Offset.sep p (by omega_arith) (by omega_arith) (by omega_arith)) (by decide)]
        exact v i (by omega_arith)
    · rw [um]
      exact f.writeW (List.mem_singleton_self _) _ (Offset.contains p (by omega_arith) (by omega_arith) (by omega_arith))

/-! ## The working space -/

/-- A write of `n` bytes at `scratch + d` keeps what the working space holds
outside them. -/
theorem scratch_read {s₀ : State} {d n : Nat} {m m' : Mem} (hf : Frame [⟨pp s₀ + BitVec.ofNat 64 d, n⟩] m m')
    (hdn : d + n ≤ 1024) (e k : Nat) (hd : e + k ≤ d ∨ d + n ≤ e) (hek : e + k ≤ 1024) :
    m'.readW (pp s₀ + BitVec.ofNat 64 e) (8 * k) = m.readW (pp s₀ + BitVec.ofNat 64 e) (8 * k) := by
  apply hf.readW (r := ⟨pp s₀ + BitVec.ofNat 64 e, k⟩)
  · simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; omega_arith
  · intro r hr; simp only [List.mem_singleton] at hr; subst r
    exact Offset.disjoint (pp s₀) hd (by omega_arith) (by omega_arith)
  · omega_arith

/-- A write to the working space outside what `Env` keeps there (the powers
at 128 … 255, the constants and saved values at 768 … 823) keeps `Env`. -/
theorem Env.scratchFrame {s₀ u v : State} {P : Nat → Block} {d n : Nat}
    (hd : d + n ≤ 128 ∨ (256 ≤ d ∧ d + n ≤ 768) ∨ 824 ≤ d) (hn : d + n ≤ 1024) (h : Env s₀ P u)
    (hf : Frame [⟨pp s₀ + BitVec.ofNat 64 d, n⟩] u.mem v.mem)
    (hg : v.gpr = u.gpr) (hrd : v.rd = u.rd) (hwr : v.wr = u.wr) : Env s₀ P v :=
  ⟨by rw [hg]; exact h.rdi, by rw [hg]; exact h.rsi, by rw [hg]; exact h.rcx,
    by rw [hg]; exact h.r11, by rw [hg]; exact h.r10,
    fun r h1 h2 h3 h4 h5 h6 => by rw [hg]; exact h.other r h1 h2 h3 h4 h5 h6,
    h.frame.trans (hf.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst r
      exact ⟨pR s₀, by simp, Offset.sub_base _ hn⟩),
    fun k hk => (scratch_read hf hn (128 + 16 * k) 16 (by omega_arith) (by omega_arith)).trans (h.powers k hk),
    (scratch_read hf hn 768 16 (by omega_arith) (by omega_arith)).trans h.mask,
    (scratch_read hf hn 784 16 (by omega_arith) (by omega_arith)).trans h.poly,
    (scratch_read hf hn 800 8 (by omega_arith) (by omega_arith)).trans h.rounds,
    (scratch_read hf hn 808 8 (by omega_arith) (by omega_arith)).trans h.data,
    (scratch_read hf hn 816 8 (by omega_arith) (by omega_arith)).trans h.saved,
    by rw [hrd]; exact h.rd, by rw [hwr]; exact h.wr⟩

/-! ## The keystream and the powers -/

/-- What the front of `small` leaves, from a state `s` after the setup: the
keystream of the blocks at `scratch + 384`, and their powers below `H'`. -/
structure KsDone (s₀ : State) (P : Nat → Block) (s u : State) : Prop where
  env : Env s₀ P u
  ks : ∀ j < nb s₀, blockAt u.mem (pp s₀ + BitVec.ofNat 64 (384 + 16 * j)) = ciph s₀ (Nat.repeat inc32 j (cb s₀))
  pw : ∀ k, 1 ≤ k → k ≤ nb s₀ → u.mem.readW (pp s₀ + BitVec.ofNat 64 (256 - 16 * k)) 128 = smallPow s₀ P k
  frame : Frame [pR s₀] s.mem u.mem
  gpr : ∀ q, q ≠ .rax → u.gpr q = s.gpr q
  y : u.lane .xmm2 0 = s.lane .xmm2 0

/-- `cmp r9, 9`. -/
theorem cmpCount_ok (cut : Nat) (hc : cut = 9 ∨ cut = 16) (s : State) :
    WP isa (.block [.alu .cmp .r9 (.imm (BitVec.ofNat 32 cut))]) s fun s' =>
      s'.cf = some (decide ((s.gpr .r9).toNat < cut)) ∧ s'.gpr = s.gpr ∧ (∀ r l, s'.lane r l = s.lane r l) ∧
        s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  obtain e9 : BitVec.signExtend 64 (BitVec.ofNat 32 cut) = BitVec.ofNat 64 cut := by rcases hc with rfl | rfl <;> decide
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, arithFlags, State.setFlags, isa,
    e9, Option.bind_some, Option.some.injEq, exists_eq_left']
  exact ⟨by rcases hc with rfl | rfl <;> rfl, trivial, fun _ _ => rfl, trivial, trivial, trivial⟩

theorem cmpNine_ok (s : State) :
    WP isa (.block [.alu .cmp .r9 (.imm 9)]) s fun s' =>
      s'.cf = some (decide ((s.gpr .r9).toNat < 9)) ∧ s'.gpr = s.gpr ∧ (∀ r l, s'.lane r l = s.lane r l) ∧
        s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := cmpCount_ok 9 (Or.inl rfl) s

/-- The powers up to `H'⁸` are the setup's. -/
theorem Env.lowPow {s₀ s : State} {P : Nat → Block} (h : Env s₀ P s) {k : Nat} (h1 : 1 ≤ k) (h8 : k ≤ 8) :
    s.mem.readW (pp s₀ + BitVec.ofNat 64 (256 - 16 * k)) 128 = smallPow s₀ P k := by
  simp only [smallPow, h8, ↓reduceIte]
  rw [show 256 - 16 * k = 128 + 16 * (8 - k) by omega_arith]
  exact h.powers _ (by omega_arith)

/-- The front of `small`, up to its loop `R`: from the state the setup
leaves, `KsDone`. -/
theorem smallFront_ok {s₀ s : State} {lo np : Nat} {P : Nat → Block} (hp : SPrePrepared s₀ lo np)
    (hR : ReadyC s₀ P s) (hlt : nb s₀ < 16) {R : Prog isa} {Q : State → Prop}
    (hk : ∀ u, KsDone s₀ P s u → WP isa R u Q) :
    WP isa (.seq (ksTail (nr s₀) 384) (.seq (.block [.alu .cmp .r9 (.imm 9)])
      (.seq (.ite .b (.block []) (.seq (.block ((List.range 8).flatMap prepCounter))
        (.seq (ksTail (nr s₀) 512) (.block highs)))) R))) s Q := by
  have hb := hp.base
  have hwp := hb.wrap_p
  refine WP.seq (WP.mono (ksTail_ok hb (.inl rfl) hR.env hR.templates)
    fun s₁ ⟨hE₁, hks₁, hF₁, hg₁, hy₁, hrd₁, hwr₁⟩ => ?_)
  refine WP.seq (WP.mono (cmpNine_ok s₁) fun s₂ ⟨cf₂, g₂, l₂, m₂, rd₂, wr₂⟩ => ?_)
  obtain h9 : s₁.gpr .r9 = s₀.gpr .r9 := by rw [hg₁, hR.remaining]
  rw [h9] at cf₂
  obtain hE₂ : Env s₀ P s₂ := hE₁.move (fun r _ _ _ _ => by rw [g₂]) m₂ rd₂ wr₂
  obtain hF₂ : Frame [pR s₀] s.mem s₂.mem := by
    rw [m₂]
    exact hF₁.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst r
      exact ⟨pR s₀, by simp, Offset.sub_base _ (by decide)⟩
  obtain hks₂ : ∀ j < 8, blockAt s₂.mem (pp s₀ + BitVec.ofNat 64 (384 + 16 * j)) =
      ciph s₀ (Nat.repeat inc32 j (cb s₀)) := fun j hj => by
    rw [m₂]; simpa only [Nat.zero_add] using hks₁ j hj
  refine WP.seq (WP.mono (Q := KsDone s₀ P s) ?_ fun u hu => hk u hu)
  refine WP.ite (decide (nb s₀ < 9)) (by simp only [eval, cf₂]) (fun h => ?_) (fun h => ?_)
  · -- Up to 8 blocks: the first keystream and the setup's powers.
    obtain h8 : nb s₀ < 9 := by simpa using h
    exact WP.block_nil ⟨hE₂, fun j hj => hks₂ j (by omega_arith), fun k h1 hk => hE₂.lowPow h1 (by omega_arith), hF₂,
      fun q _ => by rw [g₂, hg₁], by rw [l₂, hy₁]⟩
  -- From 9 blocks: the next eight counters, their keystream, and `H'⁹` … `H'¹⁵`.
  obtain h9' : 9 ≤ nb s₀ := by simp at h; omega_arith
  obtain hv₂ : (s₂.gpr .r8).setWidth 32 = (cb s₀).extractLsb' 0 32 + BitVec.ofNat 32 (0 + 8) := by
    rw [g₂, hg₁, hR.counter]; rfl
  obtain hT₂ : Templates s₀ 0 0 s₂.mem := m₂ ▸ hR.templates.frame hF₁ (fun r hr => by
    simp only [List.mem_singleton] at hr; subst r
    show Region.Disjoint ⟨pp s₀ + BitVec.ofNat 64 640, 128⟩ ⟨pp s₀ + BitVec.ofNat 64 384, 128⟩
    exact Offset.disjoint (pp s₀) (.inr (by omega_arith)) (by omega_arith) (by omega_arith))
  obtain hprep : ((List.range 8).flatMap prepCounter) = (List.range 8).flatMap fun i => prepCounter (0 + i) := by
    simp only [Nat.zero_add]
  rw [hprep]
  refine WP.seq (WP.mono (prepTemplates_ok hb 0 0 8 (by omega_arith) s₂ hE₂ hT₂ hv₂) fun s₃ ⟨hE₃, hT₃, hB₃, hC₃⟩ => ?_)
  obtain hT₃' : Templates s₀ 8 0 s₃.mem := Templates.next (c := 0) (by simpa only [Nat.zero_add] using hT₃)
  refine WP.seq (WP.mono (ksTail_ok hb (.inr (.inl rfl)) hE₃ hT₃')
    fun s₄ ⟨hE₄, hks₄, hF₄, hg₄, hy₄, hrd₄, hwr₄⟩ => ?_)
  refine WP.mono (highsN_ok s₄ (pp s₀) (kp s₀) hE₄.r11 hE₄.rdi (fun i hi => ?_) (fun i hi => ?_)
    (fun i hi => ?_) hwp 7 (by decide)) fun s₅ ⟨hv₅, hF₅, hg₅, hl₅, hrd₅, hwr₅⟩ => ?_
  · rw [hE₄.rd, hE₄.wr]
    exact in_sub hp.k_in (by simp only [prepOff]; split <;> omega_arith)
  · rw [hE₄.wr]; exact in_sub hb.p_in (by omega_arith)
  · exact (hp.p_k.sub_left (Offset.sub_base (pp s₀) (d := 16) (n := 112) (k := 1024) (by decide))).sub_right
      (Offset.sub_base (kp s₀) (by simp only [prepOff]; split <;> omega_arith))
  obtain hE₅ : Env s₀ P s₅ := hE₄.scratchFrame (d := 16) (n := 112) (by omega_arith) (by omega_arith) hF₅ hg₅ hrd₅ hwr₅
  obtain hpR : ∀ {d n : Nat}, d + n ≤ 1024 → Region.Sub ⟨pp s₀ + BitVec.ofNat 64 d, n⟩ (pR s₀) :=
    fun h => Offset.sub_base _ h
  refine ⟨hE₅, fun j hj => ?_, fun k h1 hk => ?_, ?_, fun q hq => ?_, ?_⟩
  · -- The keystream.
    rw [VG.Proof.Aes.X86_64.AesNi.blockAt_frame hF₅ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst r
      exact Offset.disjoint (pp s₀) (.inr (by omega_arith)) (by omega_arith) (by omega_arith))]
    by_cases hj8 : j < 8
    · rw [VG.Proof.Aes.X86_64.AesNi.blockAt_frame hF₄ (fun r hr => by
          simp only [List.mem_singleton] at hr; subst r
          exact Offset.disjoint (pp s₀) (.inl (by omega_arith)) (by omega_arith) (by omega_arith)),
        VG.Proof.Aes.X86_64.AesNi.blockAt_frame hC₃ (fun r hr => by
          simp only [List.mem_singleton] at hr; subst r
          show Region.Disjoint ⟨pp s₀ + BitVec.ofNat 64 (384 + 16 * j), 16⟩ ⟨pp s₀ + BitVec.ofNat 64 640, 128⟩
          exact Offset.disjoint (pp s₀) (.inl (by omega_arith)) (by omega_arith) (by omega_arith))]
      exact hks₂ j hj8
    · have := hks₄ (j - 8) (by omega_arith)
      rw [ksAddr, show 512 + 16 * (j - 8) = 384 + 16 * j by omega_arith, show 8 + (j - 8) = j by omega_arith] at this
      exact this
  · -- The powers.
    by_cases hk8 : k ≤ 8
    · exact hE₅.lowPow h1 hk8
    · have hv := hv₅ (k - 9) (by omega_arith)
      rw [show 112 - 16 * (k - 9) = 256 - 16 * k by omega_arith, show k - 9 + 9 = k by omega_arith] at hv
      rw [hv]
      simp only [smallPow, hk8, ↓reduceIte]
      refine hE₄.frame.readW (r := ⟨kp s₀ + BitVec.ofNat 64 (prepOff k), 16⟩) (Region.contains_self _ _)
        (fun r hr => ?_) (by decide)
      obtain hsub : Region.Sub ⟨kp s₀ + BitVec.ofNat 64 (prepOff k), 16⟩ (kPR s₀) :=
        Offset.sub_base _ (by simp only [prepOff]; split <;> omega_arith)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hp.d_k.symm.sub_left hsub
      · exact hp.p_k.symm.sub_left hsub
  · -- Only the working space is written.
    obtain hS : ∀ (R : Region), Region.Sub R (pR s₀) → ∀ r ∈ [R], ∃ r' ∈ [pR s₀], Region.Sub r r' :=
      fun R hR r hr => ⟨pR s₀, List.mem_singleton_self _, by simp only [List.mem_singleton] at hr; subst r; exact hR⟩
    exact ((hF₂.trans (hC₃.sub (hS _ (hpR (d := 640) (n := 128) (by decide))))).trans
      (hF₄.sub (hS _ (hpR (by decide))))).trans (hF₅.sub (hS _ (hpR (by decide))))
  · rw [hg₅, hg₄, hB₃.gpr q hq, g₂, hg₁]
  · rw [hl₅ _ (by decide), hy₄, show State.lane s₃ .xmm2 0 = State.lane s₂ .xmm2 0 by
      simp only [State.lane, hB₃.xmm, hB₃.ymmHi], l₂, hy₁]

/-! ## Before and after the loop -/

theorem smallSetup_ok (s : State) {t : Nat} (ht : t ≤ 15) (h9 : s.gpr .r9 = BitVec.ofNat 64 t)
    (hin0 : InRegions (s.rd ++ s.wr) (s.gpr .r11 + BitVec.ofNat 64 768) 16)
    (hin1 : InRegions (s.rd ++ s.wr) (s.gpr .r11 + BitVec.ofNat 64 784) 16) :
    WP isa (.block smallSetup) s fun u =>
      u.gpr .r10 = BitVec.ofNat 64 (16 * 0) ∧
      u.gpr .rax = s.gpr .r11 + BitVec.ofNat 64 (256 - 16 * t) ∧
      u.gpr .r9 = BitVec.ofNat 64 (16 + t) ∧ u.gpr .r11 = s.gpr .r11 - BitVec.ofNat 64 384 ∧
      (u.gpr .r8).setWidth 32 = (s.gpr .r8).setWidth 32 + BitVec.ofNat 32 t ∧
      (∀ q, q ≠ .r10 → q ≠ .rax → q ≠ .r9 → q ≠ .r11 → q ≠ .r8 → u.gpr q = s.gpr q) ∧
      u.lane .xmm0 0 = s.mem.readW (s.gpr .r11 + BitVec.ofNat 64 768) 128 ∧
      u.lane .xmm1 0 = s.mem.readW (s.gpr .r11 + BitVec.ofNat 64 784) 128 ∧
      (∀ r, r ≠ .xmm0 → r ≠ .xmm1 → u.lane r 0 = s.lane r 0) ∧
      u.mem = s.mem ∧ u.rd = s.rd ∧ u.wr = s.wr := by
  obtain e16 : BitVec.signExtend 64 (16 : BitVec 32) = BitVec.ofNat 64 16 := by decide
  obtain e256 : BitVec.signExtend 64 (256 : BitVec 32) = 256 := by decide
  obtain e384 : BitVec.signExtend 64 (384 : BitVec 32) = BitVec.ofNat 64 384 := by decide
  obtain sh : BitVec.ofNat 64 t <<< 4 = BitVec.ofNat 64 (16 * t) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (show t < 2 ^ 64 by omega_arith)]
    omega_arith
  obtain hax : s.gpr .r11 + 256 - BitVec.ofNat 64 (16 * t) = s.gpr .r11 + BitVec.ofNat 64 (256 - 16 * t) := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg,
      show (256 : BitVec 64) = BitVec.ofNat 64 256 from rfl, Offset.ofNat_sub_ofNat (by omega_arith)]
  obtain a9 : BitVec.ofNat 64 t + BitVec.ofNat 64 16 = BitVec.ofNat 64 (16 + t) := by
    rw [← BitVec.ofNat_add]; congr 1; omega_arith
  obtain hin0' : InRegions (s.rd ++ s.wr) (s.gpr .r11 + BitVec.ofInt 64 ((768 : Nat) : Int)) 16 := by
    rw [BitVec.ofInt_natCast]; exact hin0
  obtain hin1' : InRegions (s.rd ++ s.wr) (s.gpr .r11 + BitVec.ofInt 64 ((784 : Nat) : Int)) 16 := by
    rw [BitVec.ofInt_natCast]; exact hin1
  obtain w32 : (BitVec.ofNat 64 t).setWidth 32 = BitVec.ofNat 32 t := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega_arith
  apply WP.of_runBlock
  simp only [smallSetup, runBlock_cons, runStep_some, runBlock_nil, exec, isa, execAlu, ↓execAlu32_xor_self, execAlu32, execShift,
    show 1 ≤ 4 ∧ 4 ≤ 63 from by decide, and_self, readSrc, readSrc32,
    State.setReg32, State.load128, ea_at, gpr_setReg, gpr_arithFlags, gpr_setFlags, mem_setReg, mem_arithFlags,
    mem_setFlags, rd_setReg, rd_arithFlags, rd_setFlags, wr_setReg, wr_arithFlags, wr_setFlags,
    gpr_setV, mem_setV, rd_setV, wr_setV, e16, e256, e384, State.lane, xmm_setV,
    xmm_setReg, xmm_arithFlags, xmm_setFlags,
    setWidth_setWidth_32, w32, hax, reduceCtorEq, ↓reduceIte, Option.map_some, Option.bind_some, Option.some.injEq,
    exists_eq_left', h9, a9, sh, hin0', hin1']
  exact ⟨by decide, trivial, trivial, trivial, trivial,
    fun q h1 h2 h3 h4 h5 => by simp only [h1, h2, h3, h4, h5, ↓reduceIte],
    by rw [BitVec.ofInt_natCast], by rw [BitVec.ofInt_natCast],
    fun r h0 h1 => by simp only [h0, h1, ↓reduceIte], trivial⟩

/-- `add r11, 384`. -/
theorem add384_ok (s : State) :
    WP isa (.block [.alu .add .r11 (.imm 384)]) s fun s₁ =>
      s₁.gpr .r11 = s.gpr .r11 + BitVec.ofNat 64 384 ∧ (∀ q, q ≠ .r11 → s₁.gpr q = s.gpr q) ∧
      (∀ r l, s₁.lane r l = s.lane r l) ∧ s₁.mem = s.mem ∧ s₁.rd = s.rd ∧ s₁.wr = s.wr := by
  obtain e384 : BitVec.signExtend 64 (384 : BitVec 32) = BitVec.ofNat 64 384 := by decide
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, isa, e384, gpr_setReg,
    gpr_arithFlags, mem_setReg, mem_arithFlags, rd_setReg, rd_arithFlags, wr_setReg, wr_arithFlags,
    ↓reduceIte, Option.bind_some, Option.some.injEq, exists_eq_left']
  exact ⟨trivial, fun q h => by simp only [h, ↓reduceIte], fun _ _ => rfl, trivial, trivial, trivial⟩

/-- The keystream of block `j`, from `r11` moved down 384 bytes. -/
theorem ksAddr_small (p : Addr) (j : Nat) :
    p - BitVec.ofNat 64 384 + BitVec.ofNat 64 (768 + 16 * j) = p + BitVec.ofNat 64 (384 + 16 * j) := by
  rw [show 768 + 16 * j = 384 + (384 + 16 * j) by omega_arith, ← Offset.add_add, BitVec.sub_add_cancel]

/-! ## Encryption -/

/-- Encryption of 1 to 15 blocks, from the state the setup leaves. -/
theorem smallBuffersCore_ok {s₀ s : State} {lo np : Nat} {P : Nat → Block} (hp : SPrePrepared s₀ lo np)
    (hlaw : SmallLaw s₀ P) (hR : ReadyC s₀ P s) (h1 : 1 ≤ nb s₀) (hlt : nb s₀ < 16)
    {base : Addr} (cursor : s.gpr .rbx = base)
    (readable : ∀ j < nb s₀, InRegions (s₀.rd ++ s₀.wr) (base + BitVec.ofNat 64 (16*j)) 16)
    (unread : ∀ j < nb s₀, ∀ i ≤ j, Region.Disjoint ⟨base + BitVec.ofNat 64 (16*j), 16⟩ ⟨dp s₀, 16*i⟩)
    (scratch : ∀ j < nb s₀, Region.Disjoint ⟨base + BitVec.ofNat 64 (16*j),16⟩ (pR s₀))
    (plain : ∀ j < nb s₀, blockAt s.mem (base + BitVec.ofNat 64 (16*j)) = blk s₀ j) :
    WP isa (small (nr s₀) false) s fun t => EPost s₀ t ∧
      t.mem.readW (pp s₀ + 816) 64 = s₀.mem.readW (pp s₀ + 816) 64 := by
  have hb := hp.base
  have hw := hb.wrap_d
  have hwp := hb.wrap_p
  simp only [small, Bool.false_eq_true, ↓reduceIte]
  refine smallFront_ok hp hR hlt fun u hu => ?_
  obtain h9u : u.gpr .r9 = BitVec.ofNat 64 (nb s₀) := by
    rw [hu.gpr _ (by decide), hR.remaining]
    simp only [nb, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hE := hu.env
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (smallSetup_ok u (t := nb s₀) (by omega_arith) h9u
    (by rw [hE.rd, hE.wr, hE.r11]; exact in_rdwr (in_sub hb.p_in (by decide)))
    (by rw [hE.rd, hE.wr, hE.r11]; exact in_rdwr (in_sub hb.p_in (by decide))))
    fun s₃ ⟨a10, aax, a9, a11, a8, ag, a0, a1, al, am, ard, awr⟩ => ?_
  refine WP.mono (StitchAvx.zero_ok s₃) fun s₄ ⟨p₄, f₄⟩ => ?_
  obtain hd0 : bAddr s₀ 0 = dp s₀ := by simp only [bAddr, Nat.mul_zero, BitVec.add_zero]
  let E : StitchZH.REnv := ⟨nb s₀, .rbx, base, bAddr s₀ 0, pp s₀ - BitVec.ofNat 64 384,
    pp s₀ + BitVec.ofNat 64 (256 - 16 * nb s₀), s₄.mem, s₄.gpr, s₄.rd, s₄.wr, s₄.lane .xmm2 0⟩
  obtain rd₄ : s₄.rd = s₀.rd := by rw [f₄.rd, ard, hE.rd]
  obtain wr₄ : s₄.wr = s₀.wr := by rw [f₄.wr, awr, hE.wr]
  obtain m₄ : s₄.mem = u.mem := by rw [f₄.mem, am]
  obtain rdx₄ : s₄.gpr .rdx = bAddr s₀ 0 := by
    rw [f₄.gpr, ag _ (by decide) (by decide) (by decide) (by decide) (by decide), hu.gpr _ (by decide),
      hR.cursor, hd0]
  obtain hEok : E.Ok :=
    { r1 := h1, r15 := show nb s₀ ≤ 15 by omega_arith, gS := by
        show s₄.gpr .rbx = base
        rw [f₄.gpr, ag _ (by decide) (by decide) (by decide) (by decide) (by decide),
          hu.gpr _ (by decide), cursor], gA := rdx₄
      gP := by show s₄.gpr .r11 = _; rw [f₄.gpr, a11, hE.r11]
      gW := by show s₄.gpr .rax = _; rw [f₄.gpr, aax, hE.r11]
      src9 := show Reg.rbx ≠ .r9 by decide
      src10 := show Reg.rbx ≠ .r10 by decide
      inS := fun j (hj : j < nb s₀) => by
        show InRegions (s₄.rd ++ s₄.wr) (base + BitVec.ofNat 64 (16*j)) 16
        rw [rd₄,wr₄]; exact readable j hj
      inK := fun j (hj : j < nb s₀) => by
        show InRegions (s₄.rd ++ s₄.wr) (pp s₀ - BitVec.ofNat 64 384 + BitVec.ofNat 64 (768 + 16 * j)) 16
        rw [rd₄, wr₄, ksAddr_small]
        exact in_rdwr (in_sub hb.p_in (by omega_arith))
      inD := fun j (hj : j < nb s₀) => by
        show InRegions s₄.wr (bAddr s₀ 0 + BitVec.ofNat 64 (16 * j)) 16
        rw [wr₄, bAddr_add]
        exact in_sub hb.d_in (by omega_arith)
      inW := fun j (hj : j < nb s₀) => by
        show InRegions (s₄.rd ++ s₄.wr)
          (pp s₀ + BitVec.ofNat 64 (256 - 16 * nb s₀) + BitVec.ofNat 64 (16 * j)) 16
        rw [rd₄, wr₄, Offset.add_add]
        exact in_rdwr (in_sub hb.p_in (by omega_arith))
      dS := fun j (hj : j < nb s₀) i hi => by
        simpa only [E, StitchZH.REnv.aS, hd0] using unread j hj i hi
      dK := fun j (hj : j < nb s₀) => by
        show Region.Disjoint ⟨pp s₀ - BitVec.ofNat 64 384 + BitVec.ofNat 64 (768 + 16 * j), 16⟩
          ⟨bAddr s₀ 0, 16 * nb s₀⟩
        rw [ksAddr_small]
        exact (hb.d_p.symm.sub_left (Offset.sub_base _ (by omega_arith))).sub_right (Offset.sub_base _ (by omega_arith))
      dW := fun j (hj : j < nb s₀) => by
        show Region.Disjoint ⟨pp s₀ + BitVec.ofNat 64 (256 - 16 * nb s₀) + BitVec.ofNat 64 (16 * j), 16⟩
          ⟨bAddr s₀ 0, 16 * nb s₀⟩
        rw [Offset.add_add]
        exact (hb.d_p.symm.sub_left (Offset.sub_base _ (by omega_arith))).sub_right (Offset.sub_base _ (by omega_arith)) }
  obtain hI₄ : StitchZH.RInv E 0 s₄ :=
    { le := Nat.zero_le _
      r10 := by rw [f₄.gpr]; exact a10
      r9 := by show s₄.gpr .r9 = _; rw [f₄.gpr, a9, Nat.sub_zero]
      gpr := fun _ _ _ => rfl, rd := rfl, wr := rfl
      frame := Frame.refl _ _
      ct := fun j hj => absurd hj (Nat.not_lt_zero _)
      prod := p₄
      y := by simp only [↓reduceIte]; rfl
      m0 := by rw [f₄.lane _ (by decide) 0 (by decide), a0, hE.r11]; exact hE.mask
      m1 := by rw [f₄.lane _ (by decide) 0 (by decide), a1, hE.r11]; exact hE.poly }
  refine WP.seq (WP.mono (StitchZH.remLoop_ok hEok hI₄) fun s₅ hI₅ => ?_)
  rw [WP.block_append_iff]
  refine WP.mono (tailEndWith_ok s₅ hb.rounds hI₅.m1 (add384_ok s₅))
    fun s₆ ⟨y₆, r11₆, r10₆, g₆, m₆, rd₆, wr₆⟩ => ?_
  -- What the loop leaves.
  obtain g₆₄ : ∀ q, q ≠ .r11 → q ≠ .r10 → q ≠ .r9 → s₆.gpr q = s₄.gpr q := fun q h11 h10 h9' => by
    rw [g₆ q h11 h10, hI₅.gpr q h9' h10]
  obtain hR₀ : Region.Sub ⟨bAddr s₀ 0, 16 * nb s₀⟩ (dR s₀) :=
    Offset.sub_base (dp s₀) (d := 16 * 0) (n := 16 * nb s₀) (k := 16 * nb s₀) (by omega_arith)
  obtain hF : Frame [⟨bAddr s₀ 0, 16 * nb s₀⟩] u.mem s₆.mem := by
    rw [m₆, ← m₄]; exact hI₅.frame
  obtain hE₆ : Env s₀ P s₆ := hE.dataWrite hb hR₀ hF (fun q h1 h2 h3 h4 => by
      by_cases h11 : q = .r11
      · subst h11
        rw [r11₆, hI₅.gpr _ (by decide) (by decide)]
        show s₄.gpr .r11 + _ = _
        rw [f₄.gpr, a11, BitVec.sub_add_cancel]
      by_cases h10 : q = .r10
      · subst h10
        rw [r10₆, hI₅.gpr _ (by decide) (by decide)]
        show s₄.gpr .rdi + _ = _
        rw [f₄.gpr, ag _ (by decide) (by decide) (by decide) (by decide) (by decide), hE.rdi, hE.r10]
      · rw [g₆₄ q h11 h10 h4, f₄.gpr, ag q h10 h1 h4 h11 h3])
    (by rw [rd₆, hI₅.rd]; exact f₄.rd.trans ard)
    (by rw [wr₆, hI₅.wr]; exact f₄.wr.trans awr)
  -- The blocks the loop read.
  obtain hX : ∀ j < nb s₀, E.X j = ctb s₀ j := fun j hj => by
    show blockAt s₄.mem (base + BitVec.ofNat 64 (16*j)) ^^^
      blockAt s₄.mem (pp s₀ - BitVec.ofNat 64 384 + BitVec.ofNat 64 (768 + 16*j)) = _
    rw [m₄, VG.Proof.Aes.X86_64.AesNi.blockAt_frame hu.frame (fun r hr => by
      simp only [List.mem_singleton] at hr; subst r; exact scratch j hj), plain j hj, ksAddr_small, hu.ks j hj]
  obtain hT : ∀ j < nb s₀, E.T j = smallPow s₀ P (nb s₀ - j) := fun j hj => by
    show s₄.mem.readW (pp s₀ + BitVec.ofNat 64 (256 - 16 * nb s₀) + BitVec.ofNat 64 (16 * j)) 128 = _
    rw [m₄, Offset.add_add, show 256 - 16 * nb s₀ + 16 * j = 256 - 16 * (nb s₀ - j) by omega_arith]
    exact hu.pw _ (by omega_arith) (by omega_arith)
  refine WP.mono (finish_complete (ix := false) hb false hE₆
    (fun k hk => ⟨fun _ => ?_, fun hk' => absurd hk (by omega_arith)⟩) ?_ ?_) fun t ht => ?_
  · have ct := hI₅.ct k hk
    rw [show E.aD k = bAddr s₀ k by
      show bAddr s₀ 0 + BitVec.ofNat 64 (16 * k) = _; rw [bAddr_add, Nat.zero_add], ← m₆] at ct
    rw [ct, hX k hk]
  · rw [g₆₄ _ (by decide) (by decide) (by decide), f₄.gpr, a8, hu.gpr _ (by decide), hR.counter,
      BitVec.add_assoc, show (8 : BitVec 32) = BitVec.ofNat 32 8 from rfl, BitVec.ofNat_add_ofNat,
      Nat.add_comm 8]
  · rw [y₆, hI₅.prod, StitchZH.accR_congr _ (nb s₀) hX hT, hlaw _ h1 (by omega_arith)]
    obtain hy : E.y = y₀ s₀ := by
      show s₄.lane .xmm2 0 = _
      rw [f₄.lane _ (by decide) 0 (by decide), al _ (by decide) (by decide), hu.y, hR.hash]
    rw [hy]
    rfl
  · exact ht

/-! ## Decryption -/

/-- Decryption of 1 to 15 blocks, from the state the setup leaves. -/
theorem smallD_ok {s₀ s : State} {lo np : Nat} {P : Nat → Block} (hp : SPrePrepared s₀ lo np)
    (hlaw : SmallLaw s₀ P) (hR : Ready s₀ P s) (h1 : 1 ≤ nb s₀) (hlt : nb s₀ < 16) :
    WP isa (small (nr s₀) true) s (DPost s₀) := by
  have hb := hp.base
  have hw := hb.wrap_d
  have hwp := hb.wrap_p
  simp only [small, ↓reduceIte]
  refine smallFront_ok hp hR.toC hlt fun u hu => ?_
  obtain h9u : u.gpr .r9 = BitVec.ofNat 64 (nb s₀) := by
    rw [hu.gpr _ (by decide), hR.remaining]
    simp only [nb, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hE := hu.env
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (smallSetup_ok u (t := nb s₀) (by omega_arith) h9u
    (by rw [hE.rd, hE.wr, hE.r11]; exact in_rdwr (in_sub hb.p_in (by decide)))
    (by rw [hE.rd, hE.wr, hE.r11]; exact in_rdwr (in_sub hb.p_in (by decide))))
    fun s₃ ⟨a10, aax, a9, a11, a8, ag, a0, a1, al, am, ard, awr⟩ => ?_
  refine WP.mono (StitchAvx.zero_ok s₃) fun s₄ ⟨p₄, f₄⟩ => ?_
  obtain hd0 : bAddr s₀ 0 = dp s₀ := by simp only [bAddr, Nat.mul_zero, BitVec.add_zero]
  let E : StitchZH.REnv := ⟨nb s₀, .rdx, bAddr s₀ 0, bAddr s₀ 0, pp s₀ - BitVec.ofNat 64 384,
    pp s₀ + BitVec.ofNat 64 (256 - 16 * nb s₀), s₄.mem, s₄.gpr, s₄.rd, s₄.wr, s₄.lane .xmm2 0⟩
  obtain rd₄ : s₄.rd = s₀.rd := by rw [f₄.rd, ard, hE.rd]
  obtain wr₄ : s₄.wr = s₀.wr := by rw [f₄.wr, awr, hE.wr]
  obtain m₄ : s₄.mem = u.mem := by rw [f₄.mem, am]
  obtain rdx₄ : s₄.gpr .rdx = bAddr s₀ 0 := by
    rw [f₄.gpr, ag _ (by decide) (by decide) (by decide) (by decide) (by decide), hu.gpr _ (by decide),
      hR.cursor, hd0]
  obtain hEok : E.Ok :=
    { r1 := h1, r15 := show nb s₀ ≤ 15 by omega_arith, gS := rdx₄, gA := rdx₄
      gP := by show s₄.gpr .r11 = _; rw [f₄.gpr, a11, hE.r11]
      gW := by show s₄.gpr .rax = _; rw [f₄.gpr, aax, hE.r11]
      src9 := show Reg.rdx ≠ .r9 by decide
      src10 := show Reg.rdx ≠ .r10 by decide
      inS := fun j (hj : j < nb s₀) => by
        show InRegions (s₄.rd ++ s₄.wr) (bAddr s₀ 0 + BitVec.ofNat 64 (16 * j)) 16
        rw [rd₄, wr₄, bAddr_add]
        exact in_rdwr (in_sub hb.d_in (by omega_arith))
      inK := fun j (hj : j < nb s₀) => by
        show InRegions (s₄.rd ++ s₄.wr) (pp s₀ - BitVec.ofNat 64 384 + BitVec.ofNat 64 (768 + 16 * j)) 16
        rw [rd₄, wr₄, ksAddr_small]
        exact in_rdwr (in_sub hb.p_in (by omega_arith))
      inD := fun j (hj : j < nb s₀) => by
        show InRegions s₄.wr (bAddr s₀ 0 + BitVec.ofNat 64 (16 * j)) 16
        rw [wr₄, bAddr_add]
        exact in_sub hb.d_in (by omega_arith)
      inW := fun j (hj : j < nb s₀) => by
        show InRegions (s₄.rd ++ s₄.wr)
          (pp s₀ + BitVec.ofNat 64 (256 - 16 * nb s₀) + BitVec.ofNat 64 (16 * j)) 16
        rw [rd₄, wr₄, Offset.add_add]
        exact in_rdwr (in_sub hb.p_in (by omega_arith))
      dS := fun j (hj : j < nb s₀) i hi => by
        show Region.Disjoint ⟨bAddr s₀ 0 + BitVec.ofNat 64 (16 * j), 16⟩ ⟨bAddr s₀ 0, 16 * i⟩
        rw [bAddr_add]
        exact Offset.disjoint _ (.inr (by omega_arith)) (by omega_arith) (by omega_arith)
      dK := fun j (hj : j < nb s₀) => by
        show Region.Disjoint ⟨pp s₀ - BitVec.ofNat 64 384 + BitVec.ofNat 64 (768 + 16 * j), 16⟩
          ⟨bAddr s₀ 0, 16 * nb s₀⟩
        rw [ksAddr_small]
        exact (hb.d_p.symm.sub_left (Offset.sub_base _ (by omega_arith))).sub_right (Offset.sub_base _ (by omega_arith))
      dW := fun j (hj : j < nb s₀) => by
        show Region.Disjoint ⟨pp s₀ + BitVec.ofNat 64 (256 - 16 * nb s₀) + BitVec.ofNat 64 (16 * j), 16⟩
          ⟨bAddr s₀ 0, 16 * nb s₀⟩
        rw [Offset.add_add]
        exact (hb.d_p.symm.sub_left (Offset.sub_base _ (by omega_arith))).sub_right (Offset.sub_base _ (by omega_arith)) }
  obtain hI₄ : StitchZH.RInvD E 0 s₄ :=
    { le := Nat.zero_le _
      r10 := by rw [f₄.gpr]; exact a10
      r9 := by show s₄.gpr .r9 = _; rw [f₄.gpr, a9, Nat.sub_zero]
      gpr := fun _ _ _ => rfl, rd := rfl, wr := rfl
      frame := Frame.refl _ _
      ct := fun j hj => absurd hj (Nat.not_lt_zero _)
      prod := p₄
      y := by simp only [↓reduceIte]; rfl
      m0 := by rw [f₄.lane _ (by decide) 0 (by decide), a0, hE.r11]; exact hE.mask
      m1 := by rw [f₄.lane _ (by decide) 0 (by decide), a1, hE.r11]; exact hE.poly }
  refine WP.seq (WP.mono (StitchZH.remLoopD1_ok hEok hI₄) fun s₅ hI₅ => ?_)
  rw [WP.block_append_iff]
  refine WP.mono (tailEndWith_ok s₅ hb.rounds hI₅.m1 (add384_ok s₅))
    fun s₆ ⟨y₆, r11₆, r10₆, g₆, m₆, rd₆, wr₆⟩ => ?_
  -- What the loop leaves.
  obtain g₆₄ : ∀ q, q ≠ .r11 → q ≠ .r10 → q ≠ .r9 → s₆.gpr q = s₄.gpr q := fun q h11 h10 h9' => by
    rw [g₆ q h11 h10, hI₅.gpr q h9' h10]
  obtain hR₀ : Region.Sub ⟨bAddr s₀ 0, 16 * nb s₀⟩ (dR s₀) :=
    Offset.sub_base (dp s₀) (d := 16 * 0) (n := 16 * nb s₀) (k := 16 * nb s₀) (by omega_arith)
  obtain hF : Frame [⟨bAddr s₀ 0, 16 * nb s₀⟩] u.mem s₆.mem := by
    rw [m₆, ← m₄]; exact hI₅.frame
  obtain hE₆ : Env s₀ P s₆ := hE.dataWrite hb hR₀ hF (fun q h1 h2 h3 h4 => by
      by_cases h11 : q = .r11
      · subst h11
        rw [r11₆, hI₅.gpr _ (by decide) (by decide)]
        show s₄.gpr .r11 + _ = _
        rw [f₄.gpr, a11, BitVec.sub_add_cancel]
      by_cases h10 : q = .r10
      · subst h10
        rw [r10₆, hI₅.gpr _ (by decide) (by decide)]
        show s₄.gpr .rdi + _ = _
        rw [f₄.gpr, ag _ (by decide) (by decide) (by decide) (by decide) (by decide), hE.rdi, hE.r10]
      · rw [g₆₄ q h11 h10 h4, f₄.gpr, ag q h10 h1 h4 h11 h3])
    (by rw [rd₆, hI₅.rd]; exact f₄.rd.trans ard)
    (by rw [wr₆, hI₅.wr]; exact f₄.wr.trans awr)
  -- The blocks the loop read.
  obtain hsrc : ∀ k < nb s₀, blockAt u.mem (bAddr s₀ k) = blk s₀ k := fun k hk => by
    rw [VG.Proof.Aes.X86_64.AesNi.blockAt_frame hu.frame (fun r hr => by
      simp only [List.mem_singleton] at hr; subst r
      exact hb.d_p.sub_left (Offset.sub_base (dp s₀) (d := 16 * k) (n := 16) (k := 16 * nb s₀) (by omega_arith))),
      ← srcBlk_false]
    exact hR.src hb k hk
  obtain hB : ∀ j < nb s₀, E.H j = blk s₀ j := fun j hj => by
    show blockAt s₄.mem (bAddr s₀ 0 + BitVec.ofNat 64 (16 * j)) = _
    rw [m₄, bAddr_add, Nat.zero_add, hsrc j hj]
  obtain hX : ∀ j < nb s₀, E.X j = ctb s₀ j := fun j hj => by
    show blockAt s₄.mem (bAddr s₀ 0 + BitVec.ofNat 64 (16 * j)) ^^^
      blockAt s₄.mem (pp s₀ - BitVec.ofNat 64 384 + BitVec.ofNat 64 (768 + 16 * j)) = _
    rw [m₄, bAddr_add, Nat.zero_add, hsrc j hj, ksAddr_small, hu.ks j hj]
  obtain hT : ∀ j < nb s₀, E.T j = smallPow s₀ P (nb s₀ - j) := fun j hj => by
    show s₄.mem.readW (pp s₀ + BitVec.ofNat 64 (256 - 16 * nb s₀) + BitVec.ofNat 64 (16 * j)) 128 = _
    rw [m₄, Offset.add_add, show 256 - 16 * nb s₀ + 16 * j = 256 - 16 * (nb s₀ - j) by omega_arith]
    exact hu.pw _ (by omega_arith) (by omega_arith)
  refine WP.mono (finish_complete (ix := false) hb true hE₆
    (fun k hk => ⟨fun _ => ?_, fun hk' => absurd hk (by omega_arith)⟩) ?_ ?_) fun t ht => ?_
  · have ct := hI₅.ct k hk
    rw [show E.aD k = bAddr s₀ k by
      show bAddr s₀ 0 + BitVec.ofNat 64 (16 * k) = _; rw [bAddr_add, Nat.zero_add], ← m₆] at ct
    rw [ct, hX k hk]
  · rw [g₆₄ _ (by decide) (by decide) (by decide), f₄.gpr, a8, hu.gpr _ (by decide), hR.counter,
      BitVec.add_assoc, show (8 : BitVec 32) = BitVec.ofNat 32 8 from rfl, BitVec.ofNat_add_ofNat,
      Nat.add_comm 8]
  · rw [y₆, hI₅.prod, StitchZH.accR_congr _ (nb s₀) hB hT, hlaw _ h1 (by omega_arith)]
    obtain hy : E.y = y₀ s₀ := by
      show s₄.lane .xmm2 0 = _
      rw [f₄.lane _ (by decide) 0 (by decide), al _ (by decide) (by decide), hu.y, hR.hash]
    rw [hy]
    rfl
  · simpa only [Post, ↓reduceIte] using ht.1

end VG.Proof.Gcm.X86_64.StitchAvx8

end

end


/-! # Eight-state AES-NI/GHASH correctness

Field algebra is confined to this boundary module. The power-tree helpers
are reused from the retired sixteen-state AVX proof; loop modules use the
abstract `HashLaw` and never import polynomial algebra.
-/

@[expose] public section

namespace VG.Proof.Gcm.X86_64.StitchAvx

open VG VG.X86_64 VG.Proof.Gcm.Poly
open VG.Proof.Gcm.X86_64.Pclmul (Prod reduceB prod φ_reduceB mul_ok constImm_ok ldrev_ok hInvImm_ok Only rev_eq)
open VG.Impl.Gcm.X86_64.Pclmul (at_ poly)
open VG.Impl.Gcm.X86_64.StitchAvx (preg setupG lows highs setupC setup ordE ordD enc dec)
open VG.Proof.Gcm.X86_64.Stitch (SPre EPost DPost StitchOk StitchOkSmall kp nr cp yp dp nb pp kR cR yR dR pR hk y₀ bAddr blk
  in_sub in_sub_int in_rdwr ghash16)
open VG.Proof.Aes.X86_64.AesNi (one blockAt_frame)
open VG.Proof.Gcm.X86_64 (revMask)
open VG.Spec.Gcm (Block blockAt ghashFrom mul)

/-! ## The powers -/

/-- A register of a power: none `mul` writes but its destination, nor the
mask, the reduction constant or `xmm2`. -/
theorem preg_ne (i : Nat) : preg i ≠ .xmm7 ∧ preg i ≠ .xmm8 ∧ preg i ≠ .xmm9 ∧ preg i ≠ .xmm10 ∧
    preg i ≠ .xmm11 ∧ preg i ≠ .xmm0 ∧ preg i ≠ .xmm1 ∧ preg i ≠ .xmm2 := by
  unfold preg; split <;> decide

theorem preg_inj : ∀ i < 8, ∀ j < 8, preg i = preg j → i = j := by decide

theorem pow_mul_pair {H a b d : Q} {m n : Nat} (hd : d = x * a * b) (ha : x * a = H ^ m) (hb : x * b = H ^ n) :
    x * d = H ^ (m + n) := by
  rw [hd, show x * (x * a * b) = (x * a) * (x * b) by ring, ha, hb, pow_add]

/-- One step of the tree: `H'ᵏ⁺¹ = mul(H'ᵃ⁺¹, H'ᵇ⁺¹)` into `preg k`. -/
theorem tree_ok {H : Q} (k a b : Nat) (hk8 : k < 8) (ha : a < k) (hb : b < k) (hab : a + b + 1 = k) (s : State)
    (h1 : s.xmm .xmm1 = poly) (hI : ∀ i < k, x * φ (s.xmm (preg i)) = H ^ (i + 1)) :
    WP isa (.block (Impl.Gcm.X86_64.Pclmul.mul (preg k) (preg a) (preg b))) s fun s' =>
      s'.xmm .xmm1 = poly ∧ (∀ i < k + 1, i < 8 → x * φ (s'.xmm (preg i)) = H ^ (i + 1)) ∧
      Only [.xmm8, .xmm9, .xmm10, .xmm11, preg k] s s' := by
  obtain ⟨-, a8, a9, a10, a11, -⟩ := preg_ne a
  obtain ⟨-, b8, b9, b10, b11, -⟩ := preg_ne b
  obtain ⟨-, k8, k9, k10, k11, -, k1, -⟩ := preg_ne k
  refine WP.mono (mul_ok (preg k) (preg a) (preg b) s a8 a9 a10 a11 b8 b9 b10 b11 k8 k9 k10 k11 h1)
    fun s' ⟨m, o⟩ => ⟨by rw [o.xmm _ (by simp [Ne.symm k1])]; exact h1, fun i hi hi8 => ?_, o⟩
  by_cases hik : i = k
  · subst hik
    rw [pow_mul_pair m (hI a ha) (hI b hb), show a + 1 + (b + 1) = i + 1 by omega_arith]
  · rw [o.xmm _ (by
      obtain ⟨-, i8, i9, i10, i11, -⟩ := preg_ne i
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨i8, i9, i10, i11, fun h => hik (preg_inj i hi8 k hk8 h)⟩)]
    exact hI i (by omega_arith)

/-- The SSE code of `setupG`. -/
def setupGS : List Instr :=
  Impl.Gcm.X86_64.Pclmul.constImm .xmm0 Impl.Gcm.X86_64.Pclmul.revMask ++
  Impl.Gcm.X86_64.Pclmul.constImm .xmm1 poly ++
  [.movdquLoad .xmm7 (at_ .rdi 240), .xop (.bin .pshufb .xmm7 .xmm0)] ++ Impl.Gcm.X86_64.Pclmul.hInvImm ++
  Impl.Gcm.X86_64.Pclmul.mul (preg 1) (preg 0) (preg 0) ++ Impl.Gcm.X86_64.Pclmul.mul (preg 2) (preg 1) (preg 0) ++
  Impl.Gcm.X86_64.Pclmul.mul (preg 3) (preg 1) (preg 1) ++ Impl.Gcm.X86_64.Pclmul.mul (preg 4) (preg 3) (preg 0) ++
  Impl.Gcm.X86_64.Pclmul.mul (preg 5) (preg 3) (preg 1) ++ Impl.Gcm.X86_64.Pclmul.mul (preg 6) (preg 3) (preg 2) ++
  Impl.Gcm.X86_64.Pclmul.mul (preg 7) (preg 3) (preg 3)

/-- The SSE code of `lows n`. -/
def lowsS (n : Nat) : List Instr :=
  (List.range n).map fun i => .movdquStore (at_ .r11 (16 * (15 - i))) (preg i)

theorem setupGS_ok (t : State) (hin : InRegions (t.rd ++ t.wr) (t.gpr .rdi + BitVec.ofInt 64 ((240 : Nat) : Int)) 16) :
    WP isa (.block setupGS) t fun t' =>
      t'.xmm .xmm0 = revMask ∧ t'.xmm .xmm1 = poly ∧
      (∀ i < 8, x * φ (t'.xmm (preg i)) =
        φ (blockAt t.mem (t.gpr .rdi + BitVec.ofInt 64 ((240 : Nat) : Int))) ^ (i + 1)) ∧
      (∀ r, r ≠ .rax → t'.gpr r = t.gpr r) ∧ t'.mem = t.mem ∧ t'.rd = t.rd ∧ t'.wr = t.wr := by
  simp only [setupGS, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (constImm_ok .xmm0 _ t (by decide)) fun t₁ ⟨c₁, o₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (constImm_ok .xmm1 _ t₁ (by decide)) fun t₂ ⟨c₂, o₂⟩ => ?_
  obtain o₁₂ := o₁.trans o₂
  rw [WP.block_append_iff]
  refine WP.mono (ldrev_ok .xmm7 .rdi 240 t₂ (by decide) (by rw [o₂.xmm _ (by decide), c₁, rev_eq])
    (by rw [o₁₂.rd, o₁₂.wr, o₁₂.gpr _ (by decide)]; exact hin)) fun t₃ ⟨l₃, o₃⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (hInvImm_ok t₃) fun t₄ ⟨h₄, o₄⟩ => ?_
  obtain o₁₄ := (o₁₂.trans o₃).trans o₄
  rw [o₁₂.mem, o₁₂.gpr _ (by decide)] at l₃
  let H := φ (blockAt t.mem (t.gpr .rdi + BitVec.ofInt 64 ((240 : Nat) : Int)))
  obtain hH : x * φ (t₄.xmm (preg 0)) = H := by rw [show preg 0 = .xmm3 from rfl, h₄, l₃]
  obtain p₄ : t₄.xmm .xmm1 = poly := by rw [o₄.xmm _ (by decide), o₃.xmm _ (by decide), c₂]
  obtain m0 : t₄.xmm .xmm0 = revMask := by
    rw [o₄.xmm _ (by decide), o₃.xmm _ (by decide), o₂.xmm _ (by decide), c₁, rev_eq]
  -- The tree.
  obtain step : ∀ {k a b : Nat} (hk8 : k < 8) (ha : a < k) (hb : b < k) (hab : a + b + 1 = k) {L : List Instr} {u : State}
      (h1 : u.xmm .xmm1 = poly) (h0 : u.xmm .xmm0 = revMask)
      (hI : ∀ i < k, x * φ (u.xmm (preg i)) = H ^ (i + 1))
      {Q : State → Prop}
      (hq : ∀ u', u'.xmm .xmm1 = poly → u'.xmm .xmm0 = revMask →
        (∀ i < k + 1, i < 8 → x * φ (u'.xmm (preg i)) = H ^ (i + 1)) →
        Only [.xmm8, .xmm9, .xmm10, .xmm11, preg k] u u' → WP isa (.block L) u' Q),
      WP isa (.block (Impl.Gcm.X86_64.Pclmul.mul (preg k) (preg a) (preg b) ++ L)) u Q := by
    intro k a b hk8 ha hb hab L u h1 h0 hI Q hq
    rw [WP.block_append_iff]
    refine WP.mono (tree_ok k a b hk8 ha hb hab u h1 hI) fun u' ⟨h1', hI', o'⟩ => hq u' h1' ?_ hI' o'
    rw [o'.xmm _ (by obtain ⟨-, -, -, -, -, h, -⟩ := preg_ne k; simp [Ne.symm h])]; exact h0
  obtain f₀ : ∀ i < 1, x * φ (t₄.xmm (preg i)) = H ^ (i + 1) := fun i hi => by
    obtain rfl : i = 0 := by omega_arith
    rw [hH, pow_one]
  refine step (k := 1) (a := 0) (b := 0) (by decide) (by decide) (by decide) rfl p₄ m0 f₀ fun t₅ p₅ m₅ f₅ o₅ => ?_
  refine step (k := 2) (a := 1) (b := 0) (by decide) (by decide) (by decide) rfl p₅ m₅ (fun i hi => f₅ i hi (by omega_arith))
    fun t₆ p₆ m₆ f₆ o₆ => ?_
  refine step (k := 3) (a := 1) (b := 1) (by decide) (by decide) (by decide) rfl p₆ m₆ (fun i hi => f₆ i hi (by omega_arith))
    fun t₇ p₇ m₇ f₇ o₇ => ?_
  refine step (k := 4) (a := 3) (b := 0) (by decide) (by decide) (by decide) rfl p₇ m₇ (fun i hi => f₇ i hi (by omega_arith))
    fun t₈ p₈ m₈ f₈ o₈ => ?_
  refine step (k := 5) (a := 3) (b := 1) (by decide) (by decide) (by decide) rfl p₈ m₈ (fun i hi => f₈ i hi (by omega_arith))
    fun t₉ p₉ m₉ f₉ o₉ => ?_
  refine step (k := 6) (a := 3) (b := 2) (by decide) (by decide) (by decide) rfl p₉ m₉ (fun i hi => f₉ i hi (by omega_arith))
    fun t₁₀ p₁₀ m₁₀ f₁₀ o₁₀ => ?_
  rw [← List.append_nil (Impl.Gcm.X86_64.Pclmul.mul (preg 7) (preg 3) (preg 3))]
  refine step (k := 7) (a := 3) (b := 3) (by decide) (by decide) (by decide) rfl p₁₀ m₁₀ (fun i hi => f₁₀ i hi (by omega_arith))
    fun t' p' m' f' o' => WP.block_nil ?_
  obtain o := o₁₄.trans (o₅.trans (o₆.trans (o₇.trans (o₈.trans (o₉.trans (o₁₀.trans o'))))))
  exact ⟨m', p', fun i hi => f' i (by omega_arith) hi, o.gpr, o.mem, o.rd, o.wr⟩

/-- A 16-byte store to `[r11 + d]`. -/
theorem st_ok (r : XReg) (d : Nat) (t : State)
    (hin : InRegions t.wr (t.gpr .r11 + BitVec.ofInt 64 (d : Int)) 16) :
    WP isa (.block [.movdquStore (at_ .r11 d) r]) t fun t' =>
      t'.mem = t.mem.writeW (t.gpr .r11 + BitVec.ofInt 64 (d : Int)) (t.xmm r) ∧ t'.gpr = t.gpr ∧
      t'.xmm = t.xmm ∧ t'.rd = t.rd ∧ t'.wr = t.wr := by
  rw [WP.block_cons_iff]
  refine ⟨{ t with mem := t.mem.writeW (t.gpr .r11 + BitVec.ofInt 64 (d : Int)) (t.xmm r) },
    by simp only [isa, exec, State.store128, Pclmul.ea_at, hin, ite_true], WP.block_nil ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The address of slot `k` of the working space. -/
theorem slot_eq (p : Addr) (k : Nat) : p + BitVec.ofInt 64 ((16 * k : Nat) : Int) = p + BitVec.ofNat 64 (16 * k) := by
  rw [BitVec.ofInt_natCast]

theorem readW_slot_self {m : Mem} {p : Addr} {k : Nat} {v : BitVec 128} :
    (m.writeW (p + BitVec.ofNat 64 (16 * k)) v).readW (p + BitVec.ofNat 64 (16 * k)) 128 = v :=
  Mem.readW_writeW_self m _ 16 _ (by decide)

theorem readW_slot_sep {m : Mem} {p : Addr} {k j : Nat} {v : BitVec 128} (hk : k < 16) (hj : j < 16)
    (h : k ≠ j) :
    (m.writeW (p + BitVec.ofNat 64 (16 * j)) v).readW (p + BitVec.ofNat 64 (16 * k)) 128 =
      m.readW (p + BitVec.ofNat 64 (16 * k)) 128 :=
  Mem.readW_writeW_sep (Offset.sep p (by omega_arith) (by omega_arith) (by omega_arith)) (by decide)

/-- The stores of `lowsS n`, with the working space at `r11`. -/
theorem lowsS_ok (t : State) (hr : ∀ k < 16, InRegions t.wr (t.gpr .r11 + BitVec.ofInt 64 ((16 * k : Nat) : Int)) 16)
    (hp : (t.gpr .r11).toNat + 256 ≤ 2 ^ 64) :
    ∀ n ≤ 8, WP isa (.block (lowsS n)) t fun t' =>
      (∀ j < n, t'.mem.readW (t.gpr .r11 + BitVec.ofNat 64 (16 * (15 - j))) 128 = t.xmm (preg j)) ∧
      (∀ k < 16, k + n < 16 → t'.mem.readW (t.gpr .r11 + BitVec.ofNat 64 (16 * k)) 128 =
        t.mem.readW (t.gpr .r11 + BitVec.ofNat 64 (16 * k)) 128) ∧
      Frame [⟨t.gpr .r11, 256⟩] t.mem t'.mem ∧ t'.gpr = t.gpr ∧ t'.xmm = t.xmm ∧ t'.rd = t.rd ∧ t'.wr = t.wr
  | 0, _ => WP.block_nil ⟨fun _ h => absurd h (by omega_arith), fun _ _ _ => rfl, Frame.refl _ _, rfl, rfl, rfl, rfl⟩
  | n + 1, hn => by
    rw [lowsS, List.range_succ, List.map_append, WP.block_append_iff]
    refine WP.mono (lowsS_ok t hr hp n (by omega_arith)) fun t₁ ⟨v₁, k₁, f₁, g₁, x₁, rd₁, wr₁⟩ => ?_
    simp only [List.map_cons, List.map_nil]
    refine WP.mono (st_ok (preg n) (16 * (15 - n)) t₁ (by rw [g₁, wr₁]; exact hr _ (by omega_arith)))
      fun t' ⟨m', g', x', rd', wr'⟩ => ?_
    rw [g₁, x₁, slot_eq] at m'
    refine ⟨fun j hj => ?_, fun k hk hkn => ?_, ?_, g'.trans g₁, x'.trans x₁, rd'.trans rd₁, wr'.trans wr₁⟩
    · rw [m']
      by_cases hjn : j = n
      · subst hjn; exact readW_slot_self
      · rw [readW_slot_sep (by omega_arith) (by omega_arith) (by omega_arith)]; exact v₁ j (by omega_arith)
    · rw [m', readW_slot_sep hk (by omega_arith) (by omega_arith)]; exact k₁ k hk (by omega_arith)
    · rw [m']
      exact f₁.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_arith) (by omega_arith))

end VG.Proof.Gcm.X86_64.StitchAvx

/-!
# The eight powers of the GHASH key

The pipeline uses the first half of the existing power tree. Its VEX.128
instructions have the same lower-lane behavior as the checked SSE tree.
-/

namespace VG.Proof.Gcm.X86_64.StitchAvx8

open VG VG.X86_64 VG.Proof.Gcm.Poly
open VG.Impl.Gcm.X86_64.StitchAvx8 (setupG lows preg)
open VG.Impl.Gcm.X86_64.Pclmul (poly revMask)
open VG.Spec.Gcm (blockAt)

theorem setupG_ok (s : State)
    (hin : InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 240) 16) :
    WP isa (.block setupG) s fun t =>
      t.lane .xmm0 0 = revMask ∧ t.lane .xmm1 0 = poly ∧
      (∀ i < 8, x * φ (t.lane (preg i) 0) =
        φ (blockAt s.mem (s.gpr .rdi + BitVec.ofNat 64 240)) ^ (i + 1)) ∧
      (∀ r, r ≠ .rax → t.gpr r = s.gpr r) ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  refine WP.mono (WP.lane0 (ss := StitchAvx.setupGS) (by decide +kernel)
    (StitchAvx.setupGS_ok (s.proj 0) hin)) fun t ⟨⟨hm, hc, hp, hg, hmem, hrd, hwr⟩, _, _⟩ => ?_
  exact ⟨hm, hc, hp, hg, hmem, hrd, hwr⟩

theorem lows_ok (s : State)
    (hr : ∀ k < 16, InRegions s.wr (s.gpr .r11 + BitVec.ofInt 64 ((16 * k : Nat) : Int)) 16)
    (hp : (s.gpr .r11).toNat + 256 ≤ 2 ^ 64) :
    WP isa (.block (lows 8)) s fun t =>
      (∀ j < 8, t.mem.readW (s.gpr .r11 + BitVec.ofNat 64 (16 * (15 - j))) 128 = s.lane (preg j) 0) ∧
      Frame [⟨s.gpr .r11, 256⟩] s.mem t.mem ∧ t.gpr = s.gpr ∧
      (∀ r, t.lane r 0 = s.lane r 0) ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  refine WP.mono (WP.lane0 (ss := StitchAvx.lowsS 8) rfl
    (StitchAvx.lowsS_ok (s.proj 0) hr hp 8 (by decide)))
    fun t ⟨⟨hv, _, hf, hg, hx, hd, hw⟩, _, _⟩ => ?_
  exact ⟨hv, hf, hg, fun r => congrFun hx r, hd, hw⟩

end VG.Proof.Gcm.X86_64.StitchAvx8

/-!
# The reordered eight-block GHASH sum

Block 1 initializes the sum; block 0, including the incoming hash value,
is added last. The powers compensate for this order, and one reduction
computes the same result as eight sequential GHASH steps.
-/

namespace VG.Proof.Gcm.X86_64.StitchAvx8

open VG VG.Proof.Gcm.Poly
open VG.Proof.Gcm.X86_64.Pclmul (Prod reduceB φ_reduceB)
open VG.Spec.Gcm (Block ghashFrom)

theorem finishHash (X P : Nat → Block) (H y : Block)
    (hP : ∀ k < 8, x * φ (P k) = φ H ^ (8 - k)) :
    reduceB (accN X P y 8) = ghashFrom H y ((List.range 8).map X) := by
  apply φ_inj
  simp only [accN, hashInput, ghashFrom, List.range_succ, List.range_zero,
    List.map_append, List.map_cons, List.map_nil, List.foldl_append,
    List.foldl_cons, List.foldl_nil, Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff,
    ite_true, ite_false]
  simp only [φ_reduceB, Prod.val_acc, Prod.val_zero, φ_xor, φ_mul, φ_zero]
  obtain h0 := hP 0 (by decide)
  obtain h1 := hP 1 (by decide)
  obtain h2 := hP 2 (by decide)
  obtain h3 := hP 3 (by decide)
  obtain h4 := hP 4 (by decide)
  obtain h5 := hP 5 (by decide)
  obtain h6 := hP 6 (by decide)
  obtain h7 := hP 7 (by decide)
  simp only [Nat.reduceSub, pow_one] at h0 h1 h2 h3 h4 h5 h6 h7
  linear_combination (φ (X 0) + φ y) * h0 + φ (X 1) * h1 + φ (X 2) * h2 + φ (X 3) * h3 +
    φ (X 4) * h4 + φ (X 5) * h5 + φ (X 6) * h6 + φ (X 7) * h7

end VG.Proof.Gcm.X86_64.StitchAvx8

/-! # Complete setup and the eight GHASH powers -/

namespace VG.Proof.Gcm.X86_64.StitchAvx8
open VG VG.X86_64 VG.Proof.Gcm.Poly
open VG.Proof.Gcm.X86_64.Stitch
open VG.Impl.Gcm.X86_64.StitchAvx8 (setup setupG lows setupC initCounter preg)
open VG.Impl.Gcm.X86_64.Pclmul (poly)
open VG.Proof.Gcm.X86_64 (revMask)
open VG.Spec.Gcm (blockAt)
open VG.Spec.Gcm (Block)

theorem setup_split : setup = setupG ++ lows 8 ++ (setupC ++ metaCode ++ counterHead) ++ counterTail := by
  simp only [setup, initCounter, metaCode, counterHead, counterTail, List.append_assoc,
    List.cons_append, List.nil_append]

/-- What `setupG` leaves: the constants, and `H'` … `H'⁸` in `preg`. -/
def GPost (s₀ t : State) : Prop :=
  t.lane .xmm0 0 = revMask ∧ t.lane .xmm1 0 = poly ∧
    (∀ i < 8, x * φ (t.lane (preg i) 0) = φ (blockAt s₀.mem (s₀.gpr .rdi + BitVec.ofNat 64 240)) ^ (i + 1)) ∧
    (∀ r, r ≠ .rax → t.gpr r = s₀.gpr r) ∧ t.mem = s₀.mem ∧ t.rd = s₀.rd ∧ t.wr = s₀.wr

/-- The setup, from any code `g` that leaves what `setupG` does. -/
theorem setupWith_ok {s₀ : State} {lo : Nat} (hp : SPre s₀ lo) {g : List Instr} (hg : WP isa (.block g) s₀ (GPost s₀)) :
    WP isa (.block (g ++ lows 8 ++ (setupC ++ metaCode ++ counterHead) ++ counterTail)) s₀ fun s =>
      ∃ P : Nat → Block, Ready s₀ P s ∧ ∀ k < 8, x * φ (P k) = φ (hk s₀) ^ (8 - k) := by
  rw [List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono hg fun t ⟨ht0, ht1, htP, htG, htM, htR, htW⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (lows_ok t (fun k hk => by
    rw [htW, htG .r11 (by decide)]
    exact in_sub_int hp.p_in (by omega_arith)) (by
      rw [htG .r11 (by decide)]
      change (pp s₀).toNat + 256 ≤ 2 ^ 64
      have := hp.wrap_p; omega_arith))
    fun u ⟨huP, huF, huG, huX, huR, huW⟩ => ?_
  let P : Nat → Block := fun k => u.mem.readW (pp s₀ + BitVec.ofNat 64 (128 + 16 * k)) 128
  obtain huF' : Frame [pR s₀] s₀.mem u.mem := by
    rw [htG .r11 (by decide), htM] at huF
    exact huF.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst r
      exact ⟨pR s₀, List.mem_singleton_self _, by
        intro a ha
        simp only [Region.Contains, pp] at ha ⊢
        omega_arith⟩
  obtain hP : ∀ k < 8, x * φ (P k) = φ (hk s₀) ^ (8 - k) := by
    intro k hk
    obtain he := huP (7 - k) (by omega_arith)
    rw [htG .r11 (by decide), show 16 * (15 - (7 - k)) = 128 + 16 * k by omega_arith] at he
    change x * φ (u.mem.readW (pp s₀ + BitVec.ofNat 64 (128 + 16 * k)) 128) = _
    rw [he]
    obtain hp' := htP (7 - k) (by omega_arith)
    change x * φ (t.lane (Impl.Gcm.X86_64.StitchAvx8.preg (7 - k)) 0) = φ (Stitch.hk s₀) ^ (7 - k + 1) at hp'
    rw [show 7 - k + 1 = 8 - k by omega_arith] at hp'
    exact hp'
  obtain hsv : u.mem.readW (pp s₀ + 816) 64 = s₀.mem.readW (pp s₀ + 816) 64 := by
    have hF := huF
    rw [htG .r11 (by decide), htM] at hF
    exact hF.readW (r := ⟨pp s₀ + BitVec.ofNat 64 816, 8⟩) (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst r
      exact Offset.disjoint_base _ (by decide) (by have := hp.wrap_p; omega_arith)) (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (setupPrefix_ok hp u P (fun r hr => by rw [huG]; exact htG r hr)
    huF' (huR.trans htR) (huW.trans htW) ((huX _).trans ht0) ((huX _).trans ht1)
    (fun _ _ => rfl) hsv) fun v ⟨hvE, hvF, hvD, hvN, hv8, hvC, hvY, hv0⟩ => ?_
  refine WP.mono (counterTail_ok hp hvE hvC hv8) fun s ⟨hsE, hsT, hs8, hsG, hsX, hsF⟩ => ?_
  refine ⟨P, ⟨hsE, hsT, hs8, (hsG _ (by decide) (by decide)).trans hvD,
    (hsG _ (by decide) (by decide)).trans hvN, (hsX _ _).trans hvY,
    hvF.trans (hsF.sub fun r hr => ?_), (hsX _ _).trans hv0, by rw [hsX]; exact hvC⟩, hP⟩
  simp only [List.mem_singleton] at hr; subst r
  exact ⟨pR s₀, List.mem_singleton_self _, Offset.sub_base (pp s₀) (d := 640) (n := 128) (k := 1024) (by decide)⟩


theorem setup_ok {s₀ : State} (hp : SPre s₀) :
    WP isa (.block setup) s₀ fun s => ∃ P : Nat → Block,
      Ready s₀ P s ∧ ∀ k < 8, x * φ (P k) = φ (hk s₀) ^ (8 - k) := by
  rw [setup_split]
  exact setupWith_ok hp (setupG_ok s₀ (in_sub hp.k_in (off := 240) (by decide)))
end VG.Proof.Gcm.X86_64.StitchAvx8

/-!
# The powers of the blocks after the pipeline's

The products of the last `r < 8` blocks with the powers `H'ʳ` … `H'` of the
pipeline (`P (8 - r)` … `P 7`), added and reduced, are `GHASH` over them.
-/

namespace VG.Proof.Gcm.X86_64.StitchAvx8

open VG VG.Proof.Gcm.Poly
open VG.Proof.Gcm.X86_64.Stitch (hk)
open VG.Proof.Gcm.X86_64.Pclmul (Prod φ_reduceB reduceB)
open VG.Proof.Gcm.X86_64.StitchZH (accR)
open VG.Spec.Gcm (Block ghashFrom)

/-- Products of `r` blocks with powers `T j` whose `x`-multiples are `Hʳ⁻ʲ`,
added and reduced, are `GHASH` over the blocks. -/
theorem accLaw {H : Block} {r : Nat} (hr1 : 1 ≤ r) {T : Nat → Block}
    (hT : ∀ j < r, x * φ (T j) = φ H ^ (r - j)) (X : Nat → Block) (y : Block) :
    reduceB (accR X T y r) = ghashFrom H y ((List.range r).map X) := by
  obtain key : ∀ n, 1 ≤ n → n ≤ r →
      (accR X T y n).val = φ H ^ (r - n) * φ (ghashFrom H y ((List.range n).map X)) := by
    intro n
    induction n with
    | zero => intro h; omega_arith
    | succ n ih =>
      intro _ hn
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · have h0 := hT 0 (by omega_arith)
        simp only [accR, ↓reduceIte, Prod.val_acc, Prod.val_zero, zero_add, List.range_one, List.map_cons,
          List.map_nil, ghashFrom, List.foldl_cons, List.foldl_nil, φ_mul, Nat.sub_zero] at h0 ⊢
        rw [show r = (r - (0 + 1)) + 1 by omega_arith, pow_succ] at h0
        linear_combination φ (y ^^^ X 0) * h0
      · have hn' := hT n (by omega_arith)
        rw [show r - n = (r - (n + 1)) + 1 by omega_arith, pow_succ] at hn'
        simp only [accR, show n ≠ 0 by omega_arith, ↓reduceIte, Prod.val_acc, ih hpos (by omega_arith), List.range_succ,
          List.map_append, List.map_cons, List.map_nil, ghashFrom, List.foldl_append, List.foldl_cons,
          List.foldl_nil, φ_mul, φ_xor, φ_zero, zero_add]
        rw [show r - n = (r - (n + 1)) + 1 by omega_arith, pow_succ]
        linear_combination φ (X n) * hn'
  apply φ_inj
  rw [φ_reduceB, key r hr1 (Nat.le_refl _), Nat.sub_self, pow_zero, one_mul]

theorem tailLaw {s₀ : X86_64.State} {P : Nat → Block}
    (hP : ∀ k < 8, x * φ (P k) = φ (hk s₀) ^ (8 - k)) : TailLaw s₀ P := by
  intro r hr1 hr7 X y
  refine accLaw hr1 (fun j hj => ?_) X y
  have := hP (8 - r + j) (by omega_arith)
  rwa [show 8 - (8 - r + j) = r - j by omega_arith] at this

end VG.Proof.Gcm.X86_64.StitchAvx8

/-! # Complete fixed-key-size encrypt and decrypt loops -/

namespace VG.Proof.Gcm.X86_64.StitchAvx8
open VG VG.X86_64
open VG.Proof.Gcm.X86_64.Stitch
open VG.Impl.Gcm.X86_64.StitchAvx8 (encRest decRest)
open VG.Proof.Gcm.Poly
open VG.Spec.Gcm (Block)

/-- Encryption, from a state `s` (`s₀` itself in place) where the setup
has left what `setup` does of `s₀`, with the data where the loop reads it
(`srcBlk s₀ ix`); the 8 bytes at `scratch + 816` as in `s₀`. -/
theorem encRestI_ok {s₀ s : State} {ix : Bool} (hp : SPre s₀) (hS : SrcOk s₀ ix) {P : Nat → Block}
    (hR : ReadyC s₀ P s) (hsrc : ∀ k < nb s₀, Spec.Gcm.blockAt s.mem (srcBlk s₀ ix k) = blk s₀ k)
    (hP : ∀ k < 8, x * φ (P k) = φ (hk s₀) ^ (8 - k)) :
    WP isa (encRest (nr s₀) ix) s fun t =>
      EPost s₀ t ∧ t.mem.readW (pp s₀ + 816) 64 = s₀.mem.readW (pp s₀ + 816) 64 := by
  rw [encRest, ← body8_enc]
  obtain hlaw : HashLaw s₀ P := fun X y => finishHash X P (hk s₀) y hP
  refine WP.seq (WP.mono (WP.seq_iff.mp (firstEnc_ok hp hS hR hsrc)) fun t ht =>
    WP.seq (WP.mono ht fun t hI => ?_))
  refine WP.seq (WP.mono hI.compare fun u ⟨hu, hcf⟩ => ?_)
  refine WP.seq (WP.mono (loopMaybe_ok hp hS hlaw hu hcf) fun v ⟨g, hg, hv⟩ => ?_)
  exact WP.seq (WP.mono (finalHash_ok hp hlaw hv hg) fun w hw => tail_ok hp hS (tailLaw hP) hw)

/-- Encryption in place, after a setup that leaves what `setup` does. -/
theorem encRest_ok {s₀ s : State} (hp : SPre s₀) {P : Nat → Block} (hR : Ready s₀ P s)
    (hP : ∀ k < 8, x * φ (P k) = φ (hk s₀) ^ (8 - k)) :
    WP isa (encRest (nr s₀)) s (EPost s₀) :=
  WP.mono (encRestI_ok (ix := false) hp (SrcOk.inplace hp) hR.toC (hR.src hp) hP) fun _ h => h.1

/-- Decryption, from a state `s` (`s₀` itself in place) where the setup
has left what `setup` does of `s₀`, with the data where the loop reads and
hashes it (`srcBlk s₀ ix`): of any number of blocks from 16 on with `rem`,
and of a multiple of 16 without it; the 8 bytes at `scratch + 816` as in
`s₀`. -/
theorem decRestI_ok {s₀ s : State} {ix : Bool} (hp : SPre s₀) (hS : SrcOk s₀ ix) {rem : Bool}
    (hm : rem = false → nb s₀ % 16 = 0) {P : Nat → Block} (hR : ReadyC s₀ P s)
    (hsrc : ∀ k < nb s₀, Spec.Gcm.blockAt s.mem (srcBlk s₀ ix k) = blk s₀ k)
    (hP : ∀ k < 8, x * φ (P k) = φ (hk s₀) ^ (8 - k)) :
    WP isa (decRest (nr s₀) rem ix) s fun t =>
      DPost s₀ t ∧ t.mem.readW (pp s₀ + 816) 64 = s₀.mem.readW (pp s₀ + 816) 64 := by
  rw [decRest, ← body8_dec]
  obtain hlaw : HashLaw s₀ P := fun X y => finishHash X P (hk s₀) y hP
  refine WP.seq (WP.mono (firstDec_ok hp hR hsrc) fun t hI => ?_)
  obtain hl := loopRun_ok hp hS hlaw hI hp.nb16
  refine WP.seq (WP.mono hl fun u ⟨g, hg, hu⟩ => ?_)
  simp only [threshold, ite_true] at hg
  refine WP.seq (WP.block_nil (WP.seq (WP.mono (finalDec_ok hp hS hlaw hu hg) fun w hw => ?_)))
  cases rem with
  | false =>
    have h8 := hu.multiple
    have ht := hu.tail_le
    obtain h16 := hm rfl
    simp only [tailSize, ite_true] at ht
    exact WP.seq (WP.block_nil (tailNone_ok hp hw (by omega_arith)))
  | true => exact tailD_ok hp hS (tailLaw hP) hw

/-- Decryption in place, after a setup that leaves what `setup` does: of any
number of blocks from 16 on with `rem`, and of a multiple of 16 without it. -/
theorem decRest_ok {s₀ s : State} (hp : SPre s₀) {rem : Bool} (hm : rem = false → nb s₀ % 16 = 0)
    {P : Nat → Block} (hR : Ready s₀ P s) (hP : ∀ k < 8, x * φ (P k) = φ (hk s₀) ^ (8 - k)) :
    WP isa (decRest (nr s₀) rem) s (DPost s₀) :=
  WP.mono (decRestI_ok (ix := false) hp (SrcOk.inplace hp) hm hR.toC (hR.src hp) hP) fun _ h => h.1

/-- The setup leaves the end of the key schedule, which `dispatch` compares. -/
theorem ready_rounds {s₀ s : State} {P : Nat → Block} (h : Ready s₀ P s) :
    s.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 (16 * nr s₀) := by
  rw [h.env.r10, h.env.rdi]

end VG.Proof.Gcm.X86_64.StitchAvx8

/-! # Correctness of the eight-state AES-NI/GHASH pipeline -/

namespace VG.Proof.Gcm.X86_64.StitchAvx8
open VG VG.X86_64
open VG.Proof.Gcm.X86_64.Stitch
open VG.Impl.Gcm.X86_64.StitchAvx8 (enc dec)

/-- Encryption of any number of blocks from 16 on. -/
theorem enc_ok {s₀ : State} (hp : SPre s₀) : WP isa enc s₀ (EPost s₀) := by
  refine dispatch_ok hp (setup_ok hp) (fun s ⟨P, hR, _⟩ => ready_rounds hR) ?_ ?_ ?_
  all_goals
    intro s t ⟨P, hR, hP⟩ ht hn
    obtain hw := encRest_ok hp (hR.rax ht) hP
    rw [hn] at hw
    exact hw

theorem stitch_ok : StitchOk enc dec := by
  constructor
  · intro s₀ hp _
    exact enc_ok hp
  · intro s₀ hp hm
    refine dispatch_ok hp (setup_ok hp) (fun s ⟨P, hR, _⟩ => ready_rounds hR) ?_ ?_ ?_
    all_goals
      intro s t ⟨P, hR, hP⟩ ht hn
      obtain hw := decRest_ok hp (rem := false) (fun _ => hm) (hR.rax ht) hP
      rw [hn] at hw
      exact hw

end VG.Proof.Gcm.X86_64.StitchAvx8

/-!
# The eight-state loop with a prepared key context

Untrusted: everything here is checked by Lean. `encR` is `enc` with
`setupR`, which loads `H'` … `H'⁸` from the prepared key context
(`Spec.Gcm.PreparedPowersRepr`) rather than computing them: what it loads
is `hInvF (Hⁿ)` (`pair_values`), and `x · φ (hInvF (Hⁿ)) = φ (H)ⁿ`, so it
leaves what `setupG` does (`setupGR_ok`), and the rest is `enc`'s
(`setupWith_ok`, `encRest_ok`): `stitchR_ok`.
-/

namespace VG.Proof.Gcm.X86_64.StitchAvx8

open VG VG.X86_64 VG.Proof.Gcm.Poly
open VG.Proof.Gcm.X86_64.Stitch
open VG.Proof.Gcm.X86_64.Pclmul (constImm_ok Only rev_eq)
open VG.Impl.Gcm.X86_64.StitchAvx8 (setupGR setupR prepOff preg lows setupC initCounter encR dec decR encRS decRS)
open VG.Impl.Gcm.X86_64.Pclmul (at_ poly)
open VG.Proof.Gcm.X86_64 (revMask)
open VG.Proof.Gcm.X86_64.StitchZP (hInvF)
open VG.Spec.Gcm (Block blockAt hpow)

/-- The SSE code of `setupGR`. -/
def setupGRS : List Instr :=
  Impl.Gcm.X86_64.Pclmul.constImm .xmm0 Impl.Gcm.X86_64.Pclmul.revMask ++
  Impl.Gcm.X86_64.Pclmul.constImm .xmm1 poly ++
  (List.range 8).map fun i => .movdquLoad (preg i) (at_ .rdi (prepOff (i + 1)))

theorem lane0_setupGR : lane0Block setupGR = some setupGRS := by decide +kernel

/-- The first `n` loads of `setupGRS`. -/
theorem loadsS_ok (s : State) (n : Nat) (hn : n ≤ 8)
    (hin : ∀ i < 8, InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofInt 64 ((prepOff (i + 1) : Nat) : Int)) 16) :
    WP isa (.block ((List.range n).map fun i => .movdquLoad (preg i) (at_ .rdi (prepOff (i + 1))))) s fun t =>
      (∀ i < n, t.xmm (preg i) = s.mem.readW (s.gpr .rdi + BitVec.ofInt 64 ((prepOff (i + 1) : Nat) : Int)) 128) ∧
      Only ((List.range n).map preg) s t := by
  induction n with
  | zero => exact WP.block_nil ⟨fun i hi => absurd hi (Nat.not_lt_zero _), ⟨fun _ _ => rfl, rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | succ n ih =>
    rw [List.range_succ, List.map_append, WP.block_append_iff]
    refine WP.mono (ih (by omega_arith)) fun t ⟨hv, ho⟩ => ?_
    simp only [List.map_cons, List.map_nil]
    apply WP.of_runBlock
    obtain hi : InRegions (t.rd ++ t.wr) (t.gpr .rdi + BitVec.ofInt 64 ((prepOff (n + 1) : Nat) : Int)) 16 := by
      rw [ho.rd, ho.wr, ho.gpr .rdi (by decide)]; exact hin n (by omega_arith)
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, isa, State.load128,
      VG.Proof.Gcm.X86_64.Pclmul.ea_at, hi, ite_true, Option.map_some, Option.some.injEq, exists_eq_left']
    refine ⟨fun i hi' => ?_, ?_⟩
    · by_cases he : i = n
      · subst he
        simp only [State.setXmm, ite_true, ho.mem, ho.gpr .rdi (by decide)]
      · have hne : preg i ≠ preg n := fun h => he (StitchAvx.preg_inj i (by omega_arith) n (by omega_arith) h)
        simp only [State.setXmm, hne, ite_false]
        exact hv i (by omega_arith)
    · rw [List.map_append, List.map_cons, List.map_nil]
      refine ho.trans (rs' := [preg n]) ⟨fun _ _ => rfl, rfl, rfl, rfl, fun r hr => ?_⟩
      have : r ≠ preg n := fun h => hr (h ▸ List.mem_singleton_self _)
      simp only [State.setXmm, this, ite_false]

/-- `setupGRS`: the constants, and the eight powers loaded. -/
theorem setupGRS_ok (t : State)
    (hin : ∀ i < 8, InRegions (t.rd ++ t.wr) (t.gpr .rdi + BitVec.ofInt 64 ((prepOff (i + 1) : Nat) : Int)) 16) :
    WP isa (.block setupGRS) t fun t' =>
      t'.xmm .xmm0 = revMask ∧ t'.xmm .xmm1 = poly ∧
      (∀ i < 8, t'.xmm (preg i) = t.mem.readW (t.gpr .rdi + BitVec.ofInt 64 ((prepOff (i + 1) : Nat) : Int)) 128) ∧
      (∀ r, r ≠ .rax → t'.gpr r = t.gpr r) ∧ t'.mem = t.mem ∧ t'.rd = t.rd ∧ t'.wr = t.wr := by
  simp only [setupGRS, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (constImm_ok .xmm0 _ t (by decide)) fun t₁ ⟨c₁, o₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (constImm_ok .xmm1 _ t₁ (by decide)) fun t₂ ⟨c₂, o₂⟩ => ?_
  obtain o₁₂ := o₁.trans o₂
  refine WP.mono (loadsS_ok t₂ 8 (by decide) (fun i hi => by
    rw [o₁₂.rd, o₁₂.wr, o₁₂.gpr .rdi (by decide)]; exact hin i hi)) fun t₃ ⟨l₃, o₃⟩ => ?_
  obtain hp : ∀ r ∈ List.map preg (List.range 8), r ≠ .xmm0 ∧ r ≠ .xmm1 := by decide
  refine ⟨?_, ?_, fun i hi => ?_, fun r hr => ?_, ?_, ?_, ?_⟩
  · rw [o₃.xmm _ (fun h => (hp _ h).1 rfl), o₂.xmm _ (by decide), c₁, rev_eq]
  · rw [o₃.xmm _ (fun h => (hp _ h).2 rfl), c₂]
  · rw [l₃ i hi, o₁₂.mem, o₁₂.gpr .rdi (by decide)]
  · rw [o₃.gpr r hr, o₁₂.gpr r hr]
  · rw [o₃.mem, o₁₂.mem]
  · rw [o₃.rd, o₁₂.rd]
  · rw [o₃.wr, o₁₂.wr]

/-- What a prepared key context holds at `prepOff n`. -/
theorem prep_val {np : Nat} {m : Mem} {p : Addr} (hp : Stitch.PowersN np m p) (hnp : 8 ≤ np)
    {n : Nat} (h1 : 1 ≤ n) (h8 : n ≤ 15) : m.readW (p + BitVec.ofNat 64 (prepOff n)) 128 = hInvF (hpow (Spec.Gcm.ctxH m p) n) := by
  by_cases he : n % 2 = 0
  · have h := StitchZR.pair_values hp (j := n - 1) (l := 0) (by omega_arith) (by omega_arith) (by decide)
    rw [show prepOff n = 240 + 16 * (n - 1) + 16 * 0 by simp only [prepOff, he, ite_true]; omega_arith, h]
    congr 2; omega_arith
  · have h := StitchZR.pair_values hp (j := n) (l := 1) (by omega_arith) (by omega_arith) (by decide)
    rw [show prepOff n = 240 + 16 * n + 16 * 1 by simp only [prepOff, he, ite_false]; omega_arith, h]
    congr 2

/-- `Hⁿ · x⁻¹`, times `x`, is `Hⁿ`. -/
theorem x_φ_hInvF (H : Block) (n : Nat) : x * φ (hInvF (hpow H n)) = φ H ^ n := by
  rw [hInvF, Pclmul.x_φ_hInv, φ_hpow]

/-- `setupGR` leaves what `setupG` does, from a prepared key context. -/
theorem setupGR_ok {s₀ : State} {lo np : Nat} (hp : SPrePrepared s₀ lo np) (hnp : 8 ≤ np) : WP isa (.block setupGR) s₀ (GPost s₀) := by
  obtain hin : ∀ i < 8, InRegions (s₀.rd ++ s₀.wr) (s₀.gpr .rdi + BitVec.ofInt 64 ((prepOff (i + 1) : Nat) : Int)) 16 :=
    fun i hi => by
      rw [BitVec.ofInt_natCast]
      exact in_sub hp.k_in (by simp only [prepOff]; split <;> omega_arith)
  refine WP.mono (WP.lane0 lane0_setupGR (setupGRS_ok (s₀.proj 0) hin))
    fun t ⟨⟨h0, h1, hl, hg, hm, hrd, hwr⟩, _, _⟩ => ⟨h0, h1, fun i hi => ?_, hg, hm, hrd, hwr⟩
  change x * φ ((t.proj 0).xmm (preg i)) = _
  rw [hl i hi, BitVec.ofInt_natCast]
  change x * φ (s₀.mem.readW (kp s₀ + BitVec.ofNat 64 (prepOff (i + 1))) 128) = _
  rw [prep_val hp.pow hnp (by omega_arith) (by omega_arith), x_φ_hInvF]
  rfl

theorem setupR_split : setupR = setupGR ++ lows 8 ++ (setupC ++ metaCode ++ counterHead) ++ counterTail := by
  simp only [setupR, initCounter, metaCode, counterHead, counterTail, List.append_assoc,
    List.cons_append, List.nil_append]

theorem setupR_ok {s₀ : State} {lo np : Nat} (hp : SPrePrepared s₀ lo np) (hnp : 8 ≤ np) :
    WP isa (.block setupR) s₀ fun s => ∃ P : Nat → Block,
      Ready s₀ P s ∧ ∀ k < 8, x * φ (P k) = φ (hk s₀) ^ (8 - k) := by
  rw [setupR_split]
  exact setupWith_ok hp.base (setupGR_ok hp hnp)

/-- The powers `smallPow` of a prepared key context: the setup's up to
`H'⁸`, the key context's above it. -/
theorem smallLaw {s₀ : State} {lo np : Nat} {P : Nat → Block} (hp : SPrePrepared s₀ lo np) (hnp : 8 ≤ np)
    (hP : ∀ k < 8, x * φ (P k) = φ (hk s₀) ^ (8 - k)) : SmallLaw s₀ P := by
  intro r hr1 hr15 X y
  refine accLaw hr1 (fun j hj => ?_) X y
  by_cases h8 : r - j ≤ 8
  · simp only [smallPow, h8, ↓reduceIte]
    have := hP (8 - (r - j)) (by omega_arith)
    rwa [show 8 - (8 - (r - j)) = r - j by omega_arith] at this
  · simp only [smallPow, h8, ↓reduceIte]
    rw [prep_val hp.pow hnp (by omega_arith) (by omega_arith), x_φ_hInvF]
    rfl

/-- Encryption with a prepared key context, of any number of blocks from 16 on. -/
theorem encR_ok {s₀ : State} {np : Nat} (hp : SPrePrepared s₀ 16 np) (hnp : 8 ≤ np) :
    WP isa encR s₀ (EPost s₀) := by
  refine dispatch_ok hp.base (setupR_ok hp hnp) (fun s ⟨P, hR, _⟩ => ready_rounds hR) ?_ ?_ ?_
  all_goals
    intro s t ⟨P, hR, hP⟩ ht hn
    obtain hw := encRest_ok hp.base (hR.rax ht) hP
    rw [hn] at hw
    exact hw

/-- Decryption with a prepared key context, of any number of blocks from 16 on. -/
theorem decR_ok {s₀ : State} {np : Nat} (hp : SPrePrepared s₀ 16 np) (hnp : 8 ≤ np) :
    WP isa decR s₀ (DPost s₀) := by
  refine dispatch_ok hp.base (setupR_ok hp hnp) (fun s ⟨P, hR, _⟩ => ready_rounds hR) ?_ ?_ ?_
  all_goals
    intro s t ⟨P, hR, hP⟩ ht hn
    obtain hw := decRest_ok hp.base (rem := true) (fun h => Bool.noConfusion h) (hR.rax ht) hP
    rw [hn] at hw
    exact hw

/-- Both in-place loops, for a prepared key context holding at least its
first 8 pairs (they read `H'⁹`–`H'¹⁵` from it). -/
theorem stitchR_okN (np : Nat) (hn : 8 ≤ np ∧ np ≤ 24 := by decide) :
    StitchOkM (CtxMode.preparedN np hn) encR decR 1 1 :=
  ⟨fun _ hp _ => encR_ok hp.toPrepared hn.1, fun _ hp _ => decR_ok hp.toPrepared hn.1⟩

theorem stitchR_ok : StitchOkM CtxMode.prepared encR decR 1 1 := stitchR_okN 24

/-- Decryption with a prepared key context, of 1 to 15 blocks. -/
theorem decRS_ok {s₀ : State} {lo np : Nat} (hp : SPrePrepared s₀ lo np) (hnp : 8 ≤ np) (h1 : 1 ≤ nb s₀)
    (h16 : nb s₀ < 16) : WP isa decRS s₀ (DPost s₀) := by
  refine dispatch_ok hp.base (setupR_ok hp hnp) (fun s ⟨P, hR, _⟩ => ready_rounds hR) ?_ ?_ ?_
  all_goals
    intro s t ⟨P, hR, hP⟩ ht hn
    obtain hw := smallD_ok hp (smallLaw hp hnp hP) (hR.rax ht) h1 h16
    rw [hn] at hw
    exact hw


end VG.Proof.Gcm.X86_64.StitchAvx8

/-!
# Out of place

Untrusted: everything here is checked by Lean. `encToWith su` runs from a
state `s₀` meeting `SPreTo` (`src` in `r8`, `dst` in `r10`). `toEntry` keeps
`rbx` at `scratch + 816` and leaves `src - dst` in `rbx` and `dst` in `r8`
(`toEntry_ok`); from there the setup `su` runs, then the loop
`encRest nr true`, which reads the data at `rdx + rbx`. Its proof is the
in-place one (`encRestI_ok`) for the view `view t` of the state `t` the
setup starts from: `t` with the
output holding the data (`viewMem`), which meets `SPre` and on which the
data the loop reads (`srcBlk _ true`, at `src`) is the view's (`blk`). What
the in-place proof concludes of the view is `EPostTo` of `s₀`
(`epostTo_of_view`), once `toExit` has restored `rbx` from `scratch + 816`,
which the loop keeps (`Env.saved`).
-/

namespace VG.Proof.Gcm.X86_64.StitchAvx8
open VG VG.X86_64 VG.X86_64.RegUpd VG.Proof.Gcm.Poly
open VG.Proof.Gcm.X86_64.Stitch
open VG.Impl.Gcm.X86_64.StitchAvx8 (toEntry toExit encToWith encTo encToR encRest setup setupR)
open VG.Impl.Aes.X86_64.AesNi (at_)
open VG.Proof.Aes.X86_64.AesNi (ea_at blockAt_frame)
open VG.Spec.Gcm (Block blockAt blocksAt)

private theorem store64_eq' (s : State) (a : Addr) (v : BitVec 64) :
    s.store64 a v = if InRegions s.wr a 8 then some (s.setMem (s.mem.writeW a v)) else none := rfl

theorem toEntry_ok (s : State) (hw : InRegions s.wr (s.gpr .r11 + BitVec.ofNat 64 816) 8) :
    WP isa (.block toEntry) s fun t =>
      t.mem = s.mem.writeW (s.gpr .r11 + BitVec.ofNat 64 816) (s.gpr .rbx) ∧
      t.gpr .rbx = s.gpr .r8 - s.gpr .r10 ∧ t.gpr .r8 = s.gpr .r10 ∧
      (∀ r, r ≠ .rbx → r ≠ .r8 → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  apply WP.of_runBlock
  simp only [toEntry, runBlock_cons, runStep_some, runBlock_nil, exec, isa, store64_eq', ea_at,
    BitVec.ofInt_natCast, hw, execAlu, readSrc, gpr_setReg, gpr_arithFlags, mem_setReg,
    mem_arithFlags, rd_setReg, rd_arithFlags, wr_setReg, wr_arithFlags, State.setMem_gpr, State.setMem_mem,
    State.setMem_rd, State.setMem_wr, reduceCtorEq, ↓reduceIte, Option.bind_some, Option.map_some,
    Option.some.injEq, exists_eq_left']
  exact ⟨trivial, trivial, trivial, fun r h1 h2 => by simp only [h1, h2, ↓reduceIte], trivial, trivial⟩

theorem shortEntry_ok (s : State) (hw : InRegions s.wr (s.gpr .r11 + BitVec.ofNat 64 816) 8) :
    WP isa (.block [.store (at_ .r11 816) .rbx, .mov .rbx (.reg .r8), .mov .r8 (.reg .r10)]) s fun t =>
      t.mem = s.mem.writeW (s.gpr .r11 + BitVec.ofNat 64 816) (s.gpr .rbx) ∧
      t.gpr .rbx = s.gpr .r8 ∧ t.gpr .r8 = s.gpr .r10 ∧
      (∀ r, r ≠ .rbx → r ≠ .r8 → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, isa, store64_eq', ea_at,
    BitVec.ofInt_natCast, hw, readSrc, gpr_setReg, mem_setReg, rd_setReg, wr_setReg, State.setMem_gpr, State.setMem_mem,
    State.setMem_rd, State.setMem_wr, reduceCtorEq, ↓reduceIte, Option.map_some,
    Option.some.injEq, exists_eq_left']
  exact ⟨trivial, trivial, trivial, fun r h1 h2 => by simp only [h1, h2, ↓reduceIte], trivial, trivial⟩

theorem toExit_ok (s : State) (hr : InRegions (s.rd ++ s.wr) (s.gpr .r11 + BitVec.ofNat 64 816) 8) :
    WP isa (.block toExit) s fun t =>
      t.gpr .rbx = s.mem.readW (s.gpr .r11 + BitVec.ofNat 64 816) 64 ∧
      (∀ r, r ≠ .rbx → t.gpr r = s.gpr r) ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  apply WP.of_runBlock
  simp only [toExit, runBlock_cons, runStep_some, runBlock_nil, exec, isa,
    readSrc, State.load64, ea_at, BitVec.ofInt_natCast, gpr_setReg, mem_setReg, rd_setReg, wr_setReg,
    ↓reduceIte, hr, Option.map_some, Option.some.injEq, exists_eq_left']
  exact ⟨trivial, fun r h => by simp only [h, ite_false], trivial, trivial, trivial⟩

/-! ## The view -/

/-- `m` with the bytes of `R` replaced by those `δ` past them. -/
def viewMem (m : Mem) (R : Region) (δ : Addr) : Mem := fun a => if R.Contains a 1 then m (a + δ) else m a

theorem viewMem_frame (m : Mem) (R : Region) (δ : Addr) : Frame [R] m (viewMem m R δ) := fun x hx => by
  have : ¬ R.Contains x 1 := hx R (List.mem_singleton_self _)
  simp only [viewMem, this, ite_false]

theorem viewMem_frame' (m : Mem) (R : Region) (δ : Addr) : Frame [R] (viewMem m R δ) m :=
  fun x hx => (viewMem_frame m R δ x hx).symm

theorem viewMem_block (m : Mem) (p δ : Addr) {n d : Nat} (hd : d + 16 ≤ n) (hn : n ≤ 2 ^ 64) :
    blockAt (viewMem m ⟨p, n⟩ δ) (p + BitVec.ofNat 64 d) = blockAt m (p + BitVec.ofNat 64 d + δ) := by
  simp only [blockAt, Spec.Aes.bytesAt]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  simp only [List.mem_range] at hi
  obtain hc : (⟨p, n⟩ : Region).Contains (p + BitVec.ofNat 64 d + BitVec.ofNat 64 i) 1 := by
    rw [Offset.add_add]; exact Offset.contains_base p (by omega_arith) (by omega_arith)
  simp only [viewMem, hc, ite_true]
  rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 i), ← BitVec.add_assoc]

/-- The view of the loop's start `t` (`dst` in `r8`, `src - dst` in `rbx`):
the output holding the data. -/
def sourceOffset (t : State) (absolute : Bool) : Addr :=
  if absolute then t.gpr .rbx - t.gpr .r8 else t.gpr .rbx

def view (t : State) (absolute : Bool := false) : State :=
  t.setMem (viewMem t.mem ⟨t.gpr .r8, 16 * (t.gpr .r9).toNat⟩ (sourceOffset t absolute))

theorem view_gpr (t : State) {absolute : Bool} : (view t absolute).gpr = t.gpr := rfl
theorem view_rd (t : State) {absolute : Bool} : (view t absolute).rd = t.rd := rfl
theorem view_wr (t : State) {absolute : Bool} : (view t absolute).wr = t.wr := rfl

/-- The view's memory is `t`'s but on the output. -/
theorem view_frame (t : State) {absolute : Bool} : Frame [dR t] (view t absolute).mem t.mem := viewMem_frame' _ _ _
theorem view_frame' (t : State) {absolute : Bool} : Frame [dR t] t.mem (view t absolute).mem := viewMem_frame _ _ _

theorem spre_view {t : State} {absolute : Bool} {lo : Nat} (hp : SPre t lo) : SPre (view t absolute) lo := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20⟩ := hp
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20⟩

/-! ## The start of the loop -/

private theorem inRegions_prefix' {rs : List Region} {a : Addr} {n L : Nat} (h : InRegions rs a L)
    (hn : n ≤ L) : InRegions rs a n := by
  obtain ⟨r, hr, hc⟩ := h; exact ⟨r, hr, by unfold Region.Contains at *; omega_arith⟩

/-- The state `t` the setup starts from, after `toEntry`, from `s₀`. -/
structure Start (M : CtxMode) (s₀ t : State) (lo : Nat := 16) (absolute : Bool := false) : Prop where
  pre : Stitch.SPreTo M s₀ lo
  rbx : t.gpr .rbx = if absolute then sp s₀ else sp s₀ - op s₀
  r8 : t.gpr .r8 = op s₀
  gpr : ∀ r, r ≠ .rbx → r ≠ .r8 → t.gpr r = s₀.gpr r
  mem : t.mem = s₀.mem.writeW (pp s₀ + BitVec.ofNat 64 816) (s₀.gpr .rbx)
  rd : t.rd = s₀.rd
  wr : t.wr = s₀.wr

section
variable {M : CtxMode} {s₀ t : State} {lo : Nat} {absolute : Bool} (h : Start M s₀ t lo absolute)
include h

theorem Start.kp_eq : kp t = kp s₀ := h.gpr _ (by decide) (by decide)
theorem Start.nr_eq : nr t = nr s₀ := by simp only [Stitch.nr, h.gpr .rsi (by decide) (by decide)]
theorem Start.cp_eq : cp t = cp s₀ := h.gpr _ (by decide) (by decide)
theorem Start.yp_eq : yp t = yp s₀ := h.gpr _ (by decide) (by decide)
theorem Start.dp_eq : dp t = op s₀ := h.r8
theorem Start.nb_eq : nb t = nb s₀ := by simp only [Stitch.nb, h.gpr .r9 (by decide) (by decide)]
theorem Start.pp_eq : pp t = pp s₀ := h.gpr _ (by decide) (by decide)

omit h in
/-- The 8 bytes at `scratch + 816`, where `rbx` is kept. -/
theorem Start.slotR : Region.Sub ⟨pp s₀ + BitVec.ofNat 64 816, 8⟩ (pR s₀) :=
  Offset.sub_base (pp s₀) (d := 816) (n := 8) (k := 1024) (by decide)

theorem Start.frame : Frame [⟨pp s₀ + BitVec.ofNat 64 816, 8⟩] s₀.mem t.mem := by
  rw [h.mem]
  exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)

theorem Start.spre : SPre t lo := by
  have hp := h.pre
  obtain ek := h.kp_eq; have er := h.nr_eq; have ec := h.cp_eq; have ey := h.yp_eq; have ed := h.dp_eq; have en := h.nb_eq
  have ep := h.pp_eq
  exact { rounds := by rw [er]; exact hp.rounds
          nb16 := by rw [en]; exact hp.nb16
          k_in := by rw [h.rd, h.wr, ek]; exact inRegions_prefix' hp.k_in M.ge
          c_in := by rw [h.wr, ec]; exact hp.c_in
          y_in := by rw [h.wr, ey]; exact hp.y_in
          d_in := by rw [h.wr, ed, en]; exact hp.o_in
          p_in := by rw [h.wr, ep]; exact hp.p_in
          d_k := by
            simp only [Stitch.dR, Stitch.kR, ed, en, ek]
            exact hp.k_o.symm.sub_right (Region.sub_prefix M.ge)
          d_c := by simp only [Stitch.dR, Stitch.cR, ed, en, ec]; exact hp.o_c
          d_y := by simp only [Stitch.dR, Stitch.yR, ed, en, ey]; exact hp.o_y
          d_p := by simp only [Stitch.dR, Stitch.pR, ed, en, ep]; exact hp.o_p
          p_k := by
            simp only [Stitch.pR, Stitch.kR, ep, ek]
            exact hp.k_p.symm.sub_right (Region.sub_prefix M.ge)
          p_c := by simp only [Stitch.pR, Stitch.cR, ep, ec]; exact hp.p_c
          p_y := by simp only [Stitch.pR, Stitch.yR, ep, ey]; exact hp.p_y
          c_y := by simp only [Stitch.cR, Stitch.yR, ec, ey]; exact hp.c_y
          c_k := by
            simp only [Stitch.cR, Stitch.kR, ec, ek]
            exact hp.k_c.symm.sub_right (Region.sub_prefix M.ge)
          y_k := by
            simp only [Stitch.yR, Stitch.kR, ey, ek]
            exact hp.k_y.symm.sub_right (Region.sub_prefix M.ge)
          wrap_d := by rw [ed, en]; exact hp.wrap_o
          wrap_k := by rw [ek]; have := hp.wrap_k; have := M.ge; omega_arith
          wrap_p := by rw [ep]; exact hp.wrap_p }

theorem Start.spreM : SPreM M t lo := by
  have hp := h.pre
  refine ⟨h.spre, by rw [h.rd, h.wr, h.kp_eq]; exact hp.k_in, by rw [h.kp_eq]; exact hp.wrap_k, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [kMR, Stitch.dR, h.dp_eq, h.nb_eq, h.kp_eq]; exact hp.k_o.symm
  · simp only [kMR, Stitch.pR, h.pp_eq, h.kp_eq]; exact hp.k_p.symm
  · rw [h.kp_eq]
    exact M.frame h.frame (fun r hr => by
      simp only [List.mem_singleton] at hr; subst r
      exact hp.k_p.sub_right (Start.slotR (s₀ := s₀))) hp.wrap_k hp.ok
  · simp only [kMR, Stitch.cR, h.kp_eq, h.cp_eq]; exact hp.k_c.symm
  · simp only [kMR, Stitch.yR, h.kp_eq, h.yp_eq]; exact hp.k_y.symm

end

/-! ## The view of the start -/

section
variable {M : CtxMode} {s₀ t : State} {lo : Nat} {absolute : Bool} (h : Start M s₀ t lo absolute)
include h

omit h in
/-- Out of place, block `k`'s data is at `src + 16 k`. -/
theorem Start.srcBlk_eq (h : Start M s₀ t lo false) (k : Nat) : srcBlk (view t false) true k = sp s₀ + BitVec.ofNat 64 (16 * k) := by
  simp only [srcBlk, off, view_gpr, Stitch.bAddr, Stitch.dp, h.r8, h.rbx, Bool.false_eq_true, ↓reduceIte]
  rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (16 * k)), ← BitVec.add_assoc,
    BitVec.add_comm (op s₀), BitVec.sub_add_cancel]

omit h in
theorem Start.srcOk (h : Start M s₀ t lo false) : SrcOk (view t false) true where
  rd k hk := by
    rw [h.srcBlk_eq, view_rd, view_wr, h.rd, h.wr]
    obtain hn : k < nb s₀ := by rw [← h.nb_eq]; exact hk
    exact in_sub h.pre.s_in (by omega_arith)
  sep k hk := by
    rw [h.srcBlk_eq]
    obtain hn : k < nb s₀ := by rw [← h.nb_eq]; exact hk
    have hw := h.pre.wrap_s
    show Region.Disjoint ⟨t.gpr .r8, 16 * k⟩ _
    rw [h.r8]
    rcases h.pre.s_o with eq | disj
    · rw [← eq]
      exact (Offset.disjoint_base _ (Nat.le_refl _) (by omega_arith)).symm
    · exact (disj.symm.sub_left (Region.sub_prefix (by omega_arith))).sub_right
        (Offset.sub_base (sp s₀) (d := 16 * k) (n := 16) (k := 16 * nb s₀) (by omega_arith))
  p k hk := by
    rw [h.srcBlk_eq]
    obtain hn : k < nb s₀ := by rw [← h.nb_eq]; exact hk
    show Region.Disjoint _ ⟨t.gpr .r11, 1024⟩
    rw [h.gpr .r11 (by decide) (by decide)]
    exact h.pre.s_p.sub_left (Offset.sub_base (sp s₀) (d := 16 * k) (n := 16) (k := 16 * nb s₀) (by omega_arith))

omit h in
/-- The view keeps all but the output. -/
theorem Start.blockAt_view {a : Addr} (hd : Region.Disjoint ⟨a, 16⟩ (dR t)) :
    blockAt (view t absolute).mem a = blockAt t.mem a :=
  blockAt_frame (view_frame' t (absolute := absolute)) (fun r hr => by simp only [List.mem_singleton] at hr; subst r; exact hd)

theorem Start.cb_view : cb (view t absolute) = cb t := Start.blockAt_view h.spre.d_c.symm
theorem Start.y₀_view : y₀ (view t absolute) = y₀ t := Start.blockAt_view h.spre.d_y.symm
theorem Start.hk_view : hk (view t absolute) = hk t :=
  Start.blockAt_view (h.spre.d_k.symm.sub_left (Offset.sub_base (kp t) (d := 240) (n := 16) (k := 256) (by decide)))

theorem Start.env {P : Nat → Block} {u : State} (hE : Env t P u) : Env (view t absolute) P u := by
  have hp := h.spre
  refine ⟨hE.rdi, hE.rsi, hE.rcx, hE.r11, hE.r10, hE.other,
    ((view_frame t (absolute := absolute)).mono (fun r hr => by
      simp only [List.mem_singleton] at hr; subst r; exact List.mem_cons_self)).trans hE.frame, hE.powers, hE.mask, hE.poly, hE.rounds, hE.data,
    hE.saved.trans ((view_frame t (absolute := absolute)).readW (r := ⟨pp t + BitVec.ofNat 64 816, 8⟩) (Region.contains_self _ _)
      (fun r hr => by
        simp only [List.mem_singleton] at hr; subst r
        exact hp.d_p.symm.sub_left (Offset.sub_base (pp t) (d := 816) (n := 8) (k := 1024) (by decide)))
      (by decide)), hE.rd, hE.wr⟩

theorem Start.readyC {P : Nat → Block} {u : State} (hR : Ready t P u) : ReadyC (view t absolute) P u :=
  ⟨h.env hR.env, by unfold Templates; rw [h.cb_view]; exact hR.templates, by rw [h.cb_view]; exact hR.counter,
    hR.cursor, hR.remaining, by rw [h.y₀_view]; exact hR.hash, hR.mask, by rw [h.cb_view]; exact hR.base⟩

omit h in
theorem Start.src (h : Start M s₀ t lo false) {P : Nat → Block} {u : State} (hR : Ready t P u) :
    ∀ k < nb (view t false), blockAt u.mem (srcBlk (view t false) true k) = blk (view t false) k := by
  intro k hk
  obtain hn : k < nb s₀ := by rw [← h.nb_eq]; exact hk
  have hw := h.pre.wrap_o
  obtain hsp : Region.Disjoint ⟨sp s₀ + BitVec.ofNat 64 (16 * k), 16⟩ (pR s₀) :=
    h.pre.s_p.sub_left (Offset.sub_base (sp s₀) (d := 16 * k) (n := 16) (k := 16 * nb s₀) (by omega_arith))
  rw [h.srcBlk_eq, blockAt_frame hR.frame (fun r hr => by
      simp only [List.mem_singleton] at hr; subst r; rw [Stitch.pR, h.pp_eq]; exact hsp),
    show blk (view t false) k = blockAt (viewMem t.mem ⟨t.gpr .r8, 16 * (t.gpr .r9).toNat⟩ (sourceOffset t false))
      (t.gpr .r8 + BitVec.ofNat 64 (16 * k)) from rfl,
    viewMem_block _ _ _ (by rw [show (t.gpr .r9).toNat = nb t from rfl, h.nb_eq]; omega_arith)
      (by rw [show (t.gpr .r9).toNat = nb t from rfl, h.nb_eq]; omega_arith),
    show sourceOffset t false = sp s₀ - op s₀ from h.rbx, h.r8, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (16 * k)), ← BitVec.add_assoc,
    BitVec.add_comm (op s₀), BitVec.sub_add_cancel]

end

/-! ## The loop out of place -/

section
variable {M : CtxMode} {s₀ t : State} {lo : Nat} {absolute : Bool} (h : Start M s₀ t lo absolute)
include h

/-- The view's memory is `s₀`'s but on the output and at `scratch + 816`. -/
theorem Start.frameV : Frame [oR s₀, pR s₀] s₀.mem (view t absolute).mem := by
  refine (h.frame.sub fun r hr => ?_).trans ((view_frame' t (absolute := absolute)).sub fun r hr => ?_)
  · simp only [List.mem_singleton] at hr; subst r
    exact ⟨pR s₀, by simp, Start.slotR⟩
  · simp only [List.mem_singleton] at hr; subst r
    refine ⟨oR s₀, by simp, ?_⟩
    simp only [Stitch.dR, Stitch.oR, h.dp_eq, h.nb_eq]
    exact fun _ h => h

theorem Start.blockAt_s₀ {a : Addr} (hd : Region.Disjoint ⟨a, 16⟩ (oR s₀))
    (hp : Region.Disjoint ⟨a, 16⟩ (pR s₀)) : blockAt (view t absolute).mem a = blockAt s₀.mem a :=
  blockAt_frame h.frameV (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hd
    · exact hp)

theorem Start.blk_view (k : Nat) (hk : k < nb s₀) :
    blk (view t absolute) k = blockAt s₀.mem (sp s₀ + BitVec.ofNat 64 (16 * k)) := by
  have delta : sourceOffset t absolute = sp s₀ - op s₀ := by cases absolute <;> simp [sourceOffset,h.rbx,h.r8]
  have hw := h.pre.wrap_o
  rw [show blk (view t absolute) k = blockAt (viewMem t.mem ⟨t.gpr .r8, 16 * (t.gpr .r9).toNat⟩ (sourceOffset t absolute))
      (t.gpr .r8 + BitVec.ofNat 64 (16 * k)) from rfl,
    viewMem_block _ _ _ (by rw [show (t.gpr .r9).toNat = nb t from rfl, h.nb_eq]; omega_arith)
      (by rw [show (t.gpr .r9).toNat = nb t from rfl, h.nb_eq]; omega_arith),
    h.r8, delta, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (16 * k)), ← BitVec.add_assoc,
    BitVec.add_comm (op s₀), BitVec.sub_add_cancel]
  exact blockAt_frame h.frame (fun r hr => by
    simp only [List.mem_singleton] at hr; subst r
    exact (h.pre.s_p.sub_left (Offset.sub_base (sp s₀) (d := 16 * k) (n := 16) (k := 16 * nb s₀) (by omega_arith))).sub_right
      Start.slotR)

/-- What the in-place proof concludes of the view, once `rbx` is restored,
is `EPostTo` of `s₀` (encrypting), or `DPostTo` (decrypting, `dec`). -/
theorem postTo_of_view {dec : Bool} {w x : State} (hw : Post (view t absolute) dec w)
    (hs : w.mem.readW (pp (view t absolute) + 816) 64 = (view t absolute).mem.readW (pp (view t absolute) + 816) 64)
    (hx : x.gpr .rbx = w.mem.readW (w.gpr .r11 + BitVec.ofNat 64 816) 64)
    (hg : ∀ r, r ≠ .rbx → x.gpr r = w.gpr r) (hm : x.mem = w.mem) (hrd : x.rd = w.rd) (hwr : x.wr = w.wr) :
    if dec then DPostTo s₀ x else EPostTo s₀ x := by
  -- What `EPost` and `DPost` both state.
  obtain hw' : blocksAt w.mem (dp (view t absolute)) (nb (view t absolute)) =
        Spec.Gcm.ctr32 (ciph (view t absolute)) (cb (view t absolute)) (blocksAt (view t absolute).mem (dp (view t absolute)) (nb (view t absolute))) ∧
      blockAt w.mem (cp (view t absolute)) = Nat.repeat Spec.Gcm.inc32 (nb (view t absolute)) (cb (view t absolute)) ∧
      Frame [cR (view t absolute), yR (view t absolute), dR (view t absolute), pR (view t absolute)] (view t absolute).mem w.mem ∧
      (∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .r9 → r ≠ .r10 → w.gpr r = (view t absolute).gpr r) ∧
      w.rd = (view t absolute).rd ∧ w.wr = (view t absolute).wr := by
    cases dec with
    | false => exact ⟨hw.data, hw.ctr, hw.frame, hw.gpr, hw.rd, hw.wr⟩
    | true => exact ⟨hw.data, hw.ctr, hw.frame, hw.gpr, hw.rd, hw.wr⟩
  obtain ⟨wdata, wctr, wframe, wgpr, wrd, wwr⟩ := hw'
  have hp := h.pre
  obtain hv := spre_view (absolute := absolute) h.spre
  have hkp : kp (view t absolute) = kp s₀ := h.kp_eq
  have hn : nr (view t absolute) = nr s₀ := h.nr_eq
  have hc : cp (view t absolute) = cp s₀ := h.cp_eq
  have hy : yp (view t absolute) = yp s₀ := h.yp_eq
  have hd : dp (view t absolute) = op s₀ := h.dp_eq
  have hb : nb (view t absolute) = nb s₀ := h.nb_eq
  have hpp : pp (view t absolute) = pp s₀ := h.pp_eq
  -- What the view reads of the key context, the counter and `Y` is `s₀`'s.
  obtain hsch : sch (view t absolute) = sch s₀ := by
    rw [← sch_frame hv (m := s₀.mem) (fun x hx => (h.frameV x fun r hr => hx r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl
      · left; simp only [Stitch.dR, Stitch.oR, hd, hb]
      · right; simp only [Stitch.pR, hpp])).symm), hkp, hn]
  obtain hcb : cb (view t absolute) = cb s₀ := by
    rw [Stitch.cb, hc]
    exact h.blockAt_s₀ hp.o_c.symm hp.p_c.symm
  obtain hy₀ : y₀ (view t absolute) = y₀ s₀ := by
    rw [Stitch.y₀, hy]
    exact h.blockAt_s₀ hp.o_y.symm hp.p_y.symm
  obtain hhk : hk (view t absolute) = hk s₀ := by
    rw [Stitch.hk, hkp]
    obtain hk240 : Region.Sub ⟨kp s₀ + BitVec.ofNat 64 240, 16⟩ ⟨kp s₀, M.len⟩ :=
      Offset.sub_base (kp s₀) (d := 240) (n := 16) (k := M.len) (by have := M.ge; omega_arith)
    exact h.blockAt_s₀ (hp.k_o.sub_left hk240) (hp.k_p.sub_left hk240)
  obtain hci : ciph (view t absolute) = ciph s₀ := by rw [Stitch.ciph, hsch, hn]
  obtain hsrc : blocksAt (view t absolute).mem (dp (view t absolute)) (nb (view t absolute)) = blocksAt s₀.mem (sp s₀) (nb s₀) := by
    rw [hb]
    refine List.map_congr_left fun k hk' => ?_
    obtain hk'' := List.mem_range.mp hk'
    exact h.blk_view k hk''
  obtain hr11 : w.gpr .r11 = pp s₀ :=
    (wgpr _ (by decide) (by decide) (by decide) (by decide)).trans hpp
  obtain hdata : blocksAt x.mem (op s₀) (nb s₀) = Spec.Gcm.ctr32 (ciph s₀) (cb s₀) (blocksAt s₀.mem (sp s₀) (nb s₀)) := by
    rw [hm, ← hd, ← hb, wdata, hci, hcb, hsrc, hb]
  obtain hctr : blockAt x.mem (cp s₀) = Nat.repeat Spec.Gcm.inc32 (nb s₀) (cb s₀) := by
    rw [hm, ← hc, wctr, hb, hcb]
  obtain hframe : Frame [cR s₀, yR s₀, oR s₀, pR s₀] s₀.mem x.mem := by
    refine (h.frameV.sub fun r hr => ?_).trans (wframe.sub fun r hr => ?_) |>.trans (hm ▸ Frame.refl _ _)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨oR s₀, by simp, fun _ h => h⟩
      · exact ⟨pR s₀, by simp, fun _ h => h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨cR s₀, by simp, by simp only [Stitch.cR, hc]; exact fun _ h => h⟩
      · exact ⟨yR s₀, by simp, by simp only [Stitch.yR, hy]; exact fun _ h => h⟩
      · exact ⟨oR s₀, by simp, by simp only [Stitch.dR, Stitch.oR, hd, hb]; exact fun _ h => h⟩
      · exact ⟨pR s₀, by simp, by simp only [Stitch.pR, hpp]; exact fun _ h => h⟩
  obtain hgpr : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → x.gpr r = s₀.gpr r := by
    intro r h1 h2 h3 h4 h5
    by_cases hbx : r = .rbx
    · subst hbx
      have hs' : w.mem.readW (pp (view t absolute) + BitVec.ofNat 64 816) 64 =
          (view t absolute).mem.readW (pp (view t absolute) + BitVec.ofNat 64 816) 64 := hs
      rw [hx, hr11, ← hpp, hs', hpp]
      obtain e : (view t absolute).mem.readW (pp s₀ + BitVec.ofNat 64 816) 64 =
          t.mem.readW (pp s₀ + BitVec.ofNat 64 816) 64 :=
        (view_frame t (absolute := absolute)).readW (r := ⟨pp s₀ + BitVec.ofNat 64 816, 8⟩) (Region.contains_self _ _) (fun r hr => by
          simp only [List.mem_singleton] at hr; subst r
          simp only [Stitch.dR, h.dp_eq, h.nb_eq]
          exact hp.o_p.symm.sub_left Start.slotR) (by decide) |>.symm
      rw [e, h.mem]
      exact Mem.readW_writeW_self64 _ _ _
    · rw [hg r hbx, wgpr r h1 h2 h4 h5]
      exact h.gpr r hbx h3
  obtain hrd' : x.rd = s₀.rd := hrd.trans (wrd.trans h.rd)
  obtain hwr' : x.wr = s₀.wr := hwr.trans (wwr.trans h.wr)
  cases dec with
  | false =>
    refine ⟨hdata, hctr, ?_, hframe, hgpr, hrd', hwr'⟩
    rw [hm, ← hy, hw.y, hhk, hy₀, hd, hb]
  | true =>
    refine ⟨hdata, hctr, ?_, hframe, hgpr, hrd', hwr'⟩
    rw [hm, ← hy, hw.y, hhk, hy₀, hsrc]

end

/-- Out of place, after the setup `su` (`setup`, `setupR`), for a key
context of kind `M`, of any number of blocks from 16 on: `rest nr`, which
encrypts (decrypts, `dec`) as the in-place proof says of the view
(`encRestI_ok`, `decRestI_ok`). -/
theorem toWith_ok (M : CtxMode) (dec : Bool) {su : List Instr} {rest : Nat → Prog isa}
    (hsu : ∀ t, SPreM M t → WP isa (.block su) t fun u => ∃ P : Nat → Block, Ready t P u ∧
      ∀ k < 8, x * φ (P k) = φ (hk t) ^ (8 - k))
    (hrest : ∀ {v s : State} {P : Nat → Block}, SPre v → SrcOk v true → ReadyC v P s →
      (∀ k < nb v, blockAt s.mem (srcBlk v true k) = blk v k) →
      (∀ k < 8, x * φ (P k) = φ (hk v) ^ (8 - k)) →
      WP isa (rest (nr v)) s fun w => Post v dec w ∧ w.mem.readW (pp v + 816) 64 = v.mem.readW (pp v + 816) 64)
    (s₀ : State) (hp : Stitch.SPreTo M s₀) :
    WP isa (Impl.Gcm.X86_64.StitchAvx8.toWith su rest) s₀ fun x =>
      if dec then DPostTo s₀ x else EPostTo s₀ x := by
  rw [Impl.Gcm.X86_64.StitchAvx8.toWith]
  refine WP.seq (WP.mono (toEntry_ok s₀ (in_sub hp.p_in (off := 816) (by decide)))
    fun s₁ ⟨m₁, b₁, r8₁, g₁, rd₁, wr₁⟩ => ?_)
  obtain st₁ : Start M s₀ s₁ := ⟨hp, b₁, r8₁, g₁, m₁, rd₁, wr₁⟩
  let Q : State → Prop := fun w => Post (view s₁) dec w ∧
    w.mem.readW (pp (view s₁) + 816) 64 = (view s₁).mem.readW (pp (view s₁) + 816) 64
  let R : State → Prop := fun u => ∃ P : Nat → Block, Ready s₁ P u ∧ ∀ k < 8, x * φ (P k) = φ (hk s₁) ^ (8 - k)
  obtain branch : ∀ n, ∀ u t, R u → RaxStep u t → nr s₁ = n → WP isa (rest n) t Q := by
    intro n u t ⟨P, hR, hP⟩ ht hn
    obtain hR' := hR.rax ht
    obtain e := hrest (v := view s₁) (s := t) (spre_view st₁.spre) st₁.srcOk
      (st₁.readyC hR') (st₁.src hR') (by rw [st₁.hk_view]; exact hP)
    have hnr : nr (view s₁) = n := hn
    rw [hnr] at e
    exact e
  refine WP.seq (WP.mono (dispatch_ok st₁.spre (hsu s₁ st₁.spreM) (fun s ⟨P, hR, _⟩ => ready_rounds hR)
    (branch 10) (branch 12) (branch 14)) fun w ⟨hw, hs⟩ => ?_)
  obtain hr11 : w.gpr .r11 = pp s₀ := by
    obtain hg : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .r9 → r ≠ .r10 → w.gpr r = (view s₁).gpr r := by
      cases dec with
      | false => exact hw.gpr
      | true => exact hw.gpr
    exact (hg _ (by decide) (by decide) (by decide) (by decide)).trans st₁.pp_eq
  obtain hrdwr : w.rd = (view s₁).rd ∧ w.wr = (view s₁).wr := by
    cases dec with
    | false => exact ⟨hw.rd, hw.wr⟩
    | true => exact ⟨hw.rd, hw.wr⟩
  refine WP.mono (toExit_ok w (by
    rw [hrdwr.1, hrdwr.2, view_rd, view_wr, st₁.rd, st₁.wr, hr11]
    exact in_rdwr (in_sub hp.p_in (off := 816) (by decide))))
    fun x ⟨hx, hg, hm, hrd, hwr⟩ => postTo_of_view st₁ hw hs hx hg hm hrd hwr

/-- The short prepared kernel, with identical ranges or two separate buffers. -/
theorem encShortBuffers_ok {np : Nat} {hn : 8 ≤ np ∧ np ≤ 24} {s₀ : State}
    (hp : Stitch.SPreTo (CtxMode.preparedN np hn) s₀ 1) (hlt : nb s₀ < 16) :
    WP isa Impl.Gcm.X86_64.StitchAvx8.encShortBuffers s₀ fun w => EPostTo s₀ w ∧ w.gpr .r8 = op s₀ := by
  refine WP.seq (WP.mono (shortEntry_ok s₀ (in_sub hp.p_in (off := 816) (by decide)))
    fun t ⟨m,b,d,g,rd,wr⟩ => ?_)
  let M := CtxMode.preparedN np hn
  have st : Start M s₀ t 1 true := ⟨hp,b,d,g,m,rd,wr⟩
  let v := view t true
  have prep : SPreM M v 1 := { st.spreM with
    base := spre_view st.spre
    ok := M.frame (view_frame' t (absolute := true)) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst r; exact st.spreM.d_k.symm) st.spreM.wrap_k st.spreM.ok }
  let Q := fun w : State => EPost v w ∧ w.mem.readW (pp v + 816) 64 = v.mem.readW (pp v + 816) 64
  have branch (n : Nat) : ∀ u z, (∃ P, Ready t P u ∧ ∀ k < 8, x * φ (P k) = φ (hk t) ^ (8-k)) →
      RaxStep u z → nr t = n → WP isa (Impl.Gcm.X86_64.StitchAvx8.small n false) z Q := by
    intro u z ⟨P,ready,powers⟩ rz hn'
    have h := ready.rax rz
    have hnV : nb v = nb s₀ := st.nb_eq
    have hr : z.gpr .rbx = sp s₀ := (h.env.other _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans b
    have e := smallBuffersCore_ok prep.toPrepared (smallLaw prep.toPrepared hn.1 (by rw [show hk v = hk t from st.hk_view]; exact powers))
      (st.readyC h) prep.base.nb16 (hnV ▸ hlt) hr
    rw [show nr v = n from hn'] at e
    apply e
    · intro j hj
      change InRegions (t.rd ++ t.wr) _ _
      rw [rd,wr]; exact in_sub hp.s_in (by omega_arith)
    · intro j hj i hi
      have hw := hp.wrap_s
      change Region.Disjoint _ ⟨t.gpr .r8,16*i⟩
      rw [st.r8]
      rcases hp.s_o with eq | disj
      · rw [← eq]; exact Offset.disjoint_base _ (by omega_arith) (by omega_arith)
      · exact (disj.sub_left (Offset.sub_base _ (by omega_arith))).sub_right (Region.sub_prefix (by omega_arith))
    · intro j hj
      change Region.Disjoint _ ⟨pp t,1024⟩
      rw [st.pp_eq]; exact hp.s_p.sub_left (Offset.sub_base _ (by omega_arith))
    · intro j hj
      rw [st.blk_view j (hnV ▸ hj)]
      have sep := hp.s_p.sub_left (Offset.sub_base (sp s₀) (d := 16*j) (n := 16) (k := 16*nb s₀) (by omega_arith))
      apply (blockAt_frame h.frame (fun r hr => by
        simp only [List.mem_singleton] at hr; subst r; rw [Stitch.pR,st.pp_eq]; exact sep)).trans
      exact blockAt_frame st.frame (fun r hr => by
        simp only [List.mem_singleton] at hr; subst r; exact sep.sub_right Start.slotR)
  refine WP.seq (WP.mono (dispatch_ok st.spre (setupR_ok st.spreM.toPrepared hn.1)
    (fun s ⟨P,hR,_⟩ => ready_rounds hR) (branch 10) (branch 12) (branch 14)) fun w ⟨hw,hs⟩ => ?_)
  have addr := (hw.gpr .r11 (by decide) (by decide) (by decide) (by decide)).trans st.pp_eq
  refine WP.mono (toExit_ok w (by
    rw [hw.rd,hw.wr,addr]; change InRegions (t.rd ++ t.wr) _ _; rw [rd,wr]; exact in_rdwr (in_sub hp.p_in (off := 816) (by decide))))
    fun z ⟨hx,hg,hm,hrd,hwr⟩ => ⟨postTo_of_view (dec := false) st hw hs hx hg hm hrd hwr,
      (hg _ (by decide)).trans ((hw.gpr _ (by decide) (by decide) (by decide) (by decide)).trans st.r8)⟩

/-- The same AES-NI bulk code reads a separate input or overwrites the input at the same address. -/
theorem encBuffersWith_ok (M : CtxMode) {su : List Instr}
    (hsu : ∀ t, SPreM M t → WP isa (.block su) t fun u => ∃ P : Nat → Block, Ready t P u ∧
      ∀ k < 8, x * φ (P k) = φ (hk t) ^ (8 - k)) :
    ∀ s₀, Stitch.SPreTo M s₀ → WP isa (encToWith su) s₀ (EPostTo s₀) := fun s₀ hp =>
  toWith_ok M false hsu (fun hv hS hR hsrc hP => encRestI_ok hv hS hR hsrc hP) s₀ hp

/-- The out-of-place encryption loop after the setup `su`. -/
theorem encToWith_ok (M : CtxMode) {su : List Instr}
    (hsu : ∀ t, SPreM M t → WP isa (.block su) t fun u => ∃ P : Nat → Block, Ready t P u ∧
      ∀ k < 8, x * φ (P k) = φ (hk t) ^ (8 - k)) :
    StitchToOkM M (encToWith su) 1 := fun s₀ hp _ =>
  encBuffersWith_ok M hsu s₀ hp

/-- Out of place, the setup computing the powers, for any key context. -/
theorem stitchTo_ok (M : CtxMode) : StitchToOkM M encTo 1 :=
  encToWith_ok M fun _ hp => setup_ok hp.base

/-- Out of place with a prepared key context. -/
theorem stitchToR_okN (np : Nat) (hn : 8 ≤ np ∧ np ≤ 24 := by decide) :
    StitchToOkM (CtxMode.preparedN np hn) encToR 1 :=
  encToWith_ok (CtxMode.preparedN np hn) fun _ hp => setupR_ok hp.toPrepared hn.1

theorem stitchToR_ok : StitchToOkM CtxMode.prepared encToR 1 := stitchToR_okN 24

/-- Decryption out of place with a prepared key context, of any number of
blocks from 16 on. -/
theorem decToR_okN (np : Nat) (hn : 8 ≤ np ∧ np ≤ 24 := by decide) :
    StitchToDecOkM (CtxMode.preparedN np hn) Impl.Gcm.X86_64.StitchAvx8.decToR 1 := fun s₀ hp _ =>
  toWith_ok (CtxMode.preparedN np hn) true (fun _ hp => setupR_ok hp.toPrepared hn.1)
    (fun hv hS hR hsrc hP => decRestI_ok (rem := true) hv hS (fun h => Bool.noConfusion h) hR hsrc hP) s₀ hp

open VG.Impl.Gcm.X86_64.StitchAvx8 (encRS decRS)
open VG.Proof.Gcm.X86_64.Stitch (StitchOkSmall)

/-- In-place entry passes the same cursor in both argument registers. -/
theorem encRS_ok {s : State} {lo np : Nat} (hp : SPrePrepared s lo np) (hn : 8 ≤ np ∧ np ≤ 24)
    (h1 : 1 ≤ nb s) (hlt : nb s < 16) : WP isa encRS s (EPost s) := by
  let t := s.setReg .r10 (s.gpr .r8)
  have enter : WP isa (.block [.mov .r10 (.reg .r8)]) s (· = t) := by
    apply WP.of_runBlock
    exact ⟨_,rfl,rfl⟩
  refine WP.seq (WP.mono enter fun z hz => ?_)
  subst z
  have h : Stitch.SPreTo (CtxMode.preparedN np hn) t 1 :=
    { rounds := hp.base.rounds, nb16 := h1, k_in := hp.k_in, c_in := hp.base.c_in, y_in := hp.base.y_in,
      s_in := in_rdwr hp.base.d_in, o_in := hp.base.d_in, p_in := hp.base.p_in,
      k_c := hp.c_k.symm, k_y := hp.y_k.symm, k_o := hp.d_k.symm, k_p := hp.p_k.symm,
      s_c := hp.base.d_c, s_y := hp.base.d_y, s_o := Or.inl rfl, s_p := hp.base.d_p,
      o_c := hp.base.d_c, o_y := hp.base.d_y, o_p := hp.base.d_p, p_c := hp.base.p_c, p_y := hp.base.p_y,
      c_y := hp.base.c_y, wrap_s := hp.base.wrap_d, wrap_o := hp.base.wrap_d, wrap_k := hp.wrap_k,
      wrap_p := hp.base.wrap_p, ok := hp.pow }
  refine WP.mono (encShortBuffers_ok h hlt) fun w ⟨post,r8⟩ =>
    ⟨post.data,post.ctr,post.y,post.frame,?_,post.rd,post.wr⟩
  intro r ha hd h9 h10
  by_cases h8 : r = .r8
  · subst r; exact r8
  · rw [post.gpr r ha hd h8 h9 h10]; simp [t,State.setReg,h10]

/-- `stitchR_okN`'s loops on 1 to 15 blocks. -/
theorem stitchRS_okN (np : Nat) (hn : 8 ≤ np ∧ np ≤ 24 := by decide) :
    StitchOkSmall (CtxMode.preparedN np hn) encRS decRS 1 1 :=
  ⟨fun _ hp h16 => encRS_ok hp.toPrepared hn hp.base.nb16 h16,
    fun _ hp h16 => decRS_ok hp.toPrepared hn.1 hp.base.nb16 h16⟩

theorem stitchRS_ok : StitchOkSmall CtxMode.prepared encRS decRS 1 1 := stitchRS_okN 24


theorem encBuffers_ok (np : Nat) (hn : 8 ≤ np ∧ np ≤ 24) {s : State}
    (hp : SPreTo (CtxMode.preparedN np hn) s 5) :
    WP isa Impl.Gcm.X86_64.StitchAvx8.encBuffers s (EPostTo s) := by
  refine WP.seq (WP.mono (cmpCount_ok 16 (Or.inr rfl) s) fun t ⟨cf,g,_,m,rd,wr⟩ => ?_)
  have pre {lo : Nat} (h : lo ≤ nb s) : SPreTo (CtxMode.preparedN np hn) t lo := by
    cases s; cases t; simp only at g m rd wr; subst g m rd wr; exact {hp with nb16 := h}
  have post {u : State} (hu : EPostTo t u) : EPostTo s u := by
    cases s; cases t; simp only at g m rd wr; subst g m rd wr; exact {hu with}
  refine WP.ite (decide (nb s < 16)) (by simp only [eval,cf]) (fun h => ?_) (fun h => ?_)
  · exact WP.mono (encShortBuffers_ok (pre (Nat.le_trans (by decide : 1 ≤ 5) hp.nb16))
      (by simpa [nb,g] using h)) fun _ w => post w.1
  · exact WP.mono (stitchToR_okN np hn t (pre (by simpa using h)) (Nat.mod_one _)) fun _ => post

end VG.Proof.Gcm.X86_64.StitchAvx8
