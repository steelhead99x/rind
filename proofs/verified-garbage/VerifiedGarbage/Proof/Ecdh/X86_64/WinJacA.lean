module

public import VerifiedGarbage.Proof.Ecdh.X86_64.WinJac
public import VerifiedGarbage.Proof.Ecdh.X86_64.MulJ4
public import VerifiedGarbage.Proof.Weierstrass.X86_64.WinJacA
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Ecdsa.X86_64.Fixed
import VerifiedGarbage.Proof.Ecdh.X86_64.Window
import VerifiedGarbage.Proof.Weierstrass.X86_64.TComb
import VerifiedGarbage.Proof.Ecdsa.X86_64.Stages

/-!
# ECDH on x86-64: `[d]P` by 5-bit windows with an affine table

`Cfg.mulQJA`: the Jacobian window method on `WinJac.lean`'s slots, with its table
made affine (`JacWinCfg.windowA`, `winJacA_ok`). Its inversion leaves `R.z^(p-2)`
in the selected entry's `X` (`E.x`, a slot of the grid). Written out
(`Cfg.invJA`, `invSpecJA`), it writes the temporary area and the working area
of `invWin`, over the third table of bits, below the window's table
of bits. A call of `vg_<curve>_inv_mod_p` (`Cfg.invJACall`, `invSpecJACall`,
for six words) writes `ACC`, `PT` and its working area, which covers part of
the window's table of bits: the call keeps those bytes and `PT` in the third table
of bits and puts them back. Either way, `mulQJA` writes what
the window method and the power may (`mulQJW`) and that table (`mulQJAW`).
-/

@[expose] public section

namespace VG.Proof.Ecdh.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ecdsa.X86_64
open VG.Impl.Ecdh.X86_64 (PX PY BP)

variable {c : Cfg}

/-! ## The table's inversion -/

theorem invJA_acc (c : Cfg) : (Impl.Ecdh.X86_64.Cfg.invJA c).acc = c.sl (WT + 80) := by
  show c.sl WT + 16 * (40 * c.n) = _
  simp (disch := sl_ne) only [sl_eq]; unfold WT; omega_arith

/-- The working area ends below the window's table of bits. -/
theorem invTbl_below (h4 : 4 ≤ c.n) : bitsAt c.n 2 + invTbl c.n ≤ c.sl WB := by
  rw [bitsAt_eq]; simp (disch := sl_ne) only [sl_eq]; simp only [invTbl]; unfold WB; omega_arith

/-- The inversion of the window method with an affine table: its slots and
working area. -/
theorem invLayJA (hc : CfgOk c) (h46 : c.n = 4 ∨ c.n = 6) :
    InvLay (Impl.Ecdh.X86_64.Cfg.invJA c) size := by
  have h7 := hc.n10
  obtain h4 : 4 ≤ c.n := by omega_arith
  obtain hT : bitsAt c.n 2 + invTbl c.n ≤ size := by
    have := invTbl_below h4; have := sl_le_jw c h46 (i := WB) (by decide); omega_arith
  obtain below : ∀ {i}, i < 45 → i ≠ TMP → c.sl i + 8 * c.n ≤ bitsAt c.n 2 := fun hi hT => by
    have := sl_below_bits c hi 2 0 (.inl hT); omega_arith
  obtain hacc := invJA_acc c
  obtain above : bitsAt c.n 2 + invTbl c.n ≤ c.sl (WT + 80) := by
    have := invTbl_below h4; have := sl_lt c (show WB < WT + 80 by decide); omega_arith
  refine ⟨h4, show c.n < 10 by omega_arith, ?_, sl_le c h7 (i := RZ) (by decide), hT,
    sl_le c h7 (i := MP) (by decide), sl_le c h7 (i := TMP) (by decide), ?_, ?_,
    Or.inl (below (by decide) (by decide)), ?_,
    (sl_apart_hi c (i := TMP) (by decide) (Nat.le_refl _) invW_below_tmp).symm, ?_,
    Or.inl (below (by decide) (by decide)),
    sl_apart c (by decide)⟩ <;> rw [hacc]
  · exact sl_le_jw c h46 (by decide)
  · exact sl_apart c (by decide)
  · exact Or.inr above
  · exact sl_apart c (by decide)
  · exact sl_apart c (by decide)

/-- The inversion as the window method takes it: `E.x = R.z^(p-2)`, writing
`E.x`, the temporary area and a working area apart from the window's slots and
table of bits. -/
theorem invSpecJA (hc : CfgOk c) (h46 : c.n = 4 ∨ c.n = 6) {base : Addr} :
    InvSpecJ (jwQ c) c.C base size (InvCfg.inv (Impl.Ecdh.X86_64.Cfg.invJA c))
      (invW (Impl.Ecdh.X86_64.Cfg.invJA c)) := by
  obtain ⟨h4, sp, ip⟩ := hc.inv (by omega_arith)
  have h7 := hc.n10
  obtain hJle := jwinJ_le hc
  refine ⟨fun t ht hM hz => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · exact WP.mono (sp (invLayJA hc h46) (by have := hc.p_ge; omega_arith) (unitMod_pow_two hc.p_odd (64 * c.n))
      ht hM hz ⟨ip.B1, ip.B16, ip.C, ip.Cpos, ip.Cn, ip.bound⟩ trivial) fun t' ⟨a, b, d, e⟩ => ⟨a, b, d, e⟩
  · simp only [invW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl rfl
    · refine Or.inr (Or.inr (Or.inl ⟨Or.inl (show c.sl MP + 8 * c.n ≤ bitsAt c.n 2 by
        have := sl_below_bits c (i := MP) (by decide) 2 0; omega_arith), fun x hx => ?_⟩))
      rw [jwSlots_eq] at hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      obtain key : ∀ i ∈ roJ ++ otherJ ++ gridJ, i < 45 ∨ WT ≤ i := by decide
      rcases key i hi with h | h
      · exact sl_apart_hi c h (Nat.le_refl _) invW_below_tmp
      · refine Or.inr ?_
        show bitsAt c.n 2 + invTbl c.n ≤ c.sl i
        have := invTbl_below h4
        have := sl_lt c (show WB < WT by decide)
        have : c.sl WT ≤ c.sl i := by
          simp (disch := sl_ne) only [sl_eq]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _
        omega_arith
    · exact Or.inr (Or.inl rfl)
  · simp only [invW, List.mem_cons, List.not_mem_nil, or_false] at hw
    have hb : (jwQ c).bits = c.sl WB := rfl
    have hJ : (jwQ c).J = Impl.Ecdh.X86_64.Cfg.jwinJ c := rfl
    rw [hb, hJ]
    rcases hw with rfl | rfl | rfl
    · refine Or.inl ?_
      show c.sl WB + 5 * Impl.Ecdh.X86_64.Cfg.jwinJ c ≤ (Impl.Ecdh.X86_64.Cfg.invJA c).acc
      rw [invJA_acc]; simp (disch := sl_ne) only [sl_eq]; unfold WB WT; omega_arith
    · exact Or.inr (invTbl_below h4)
    · by_cases h6 : c.n = 6
      · refine Or.inl ?_
        show c.sl WB + 5 * Impl.Ecdh.X86_64.Cfg.jwinJ c ≤ c.sl TMP
        rw [sl_tmp6 c h6]; simp (disch := sl_ne) only [sl_eq]; unfold WB
        rw [h6] at hJle ⊢; omega_arith
      · exact Or.inr (sl_lt c (show TMP < WB by decide) (.inr (.inr ⟨h6, by decide⟩)))

/-- What the window method with an affine table writes, inversion included. -/
theorem invJA_w :
    ∀ w ∈ jwW (jwQ c) ++ invW (Impl.Ecdh.X86_64.Cfg.invJA c),
      w ∈ winXJ c ++ slW c (otherJ ++ gridJ ++ [TMP]) := by
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · rw [jwW_eq] at hw; exact List.mem_append_right _ hw
  · simp only [invW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · refine List.mem_append_right _ (List.mem_map.mpr ⟨WT + 80, by decide, ?_⟩)
      rw [invJA_acc]; rfl
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨TMP, by decide, rfl⟩)

/-! ## The table's inversion by a call -/

/-- What the call writes, but for the bytes it keeps: `E.x`, the third
table of bits, the temporary area, `ACC`, and the function's working area
below the window's table of bits. -/
def invJACallW (c : Cfg) : List (Nat × Nat) :=
  [((jwQ c).E.x, 8 * c.n), (bitsAt c.n 2, invTbl c.n), (c.sl TMP, 8 * c.n), (c.sl ACC, 8 * c.n),
    (bitsAt c.n 3, c.sl WB - bitsAt c.n 3), (c.sl DX, 8 * c.n), (c.sl DY, 8 * c.n)]

/-- The places, for six words. -/
private theorem callLay (h6 : c.n = 6) :
    c.sl WB = 3568 ∧ bitsAt c.n 2 = 3008 ∧ bitsAt c.n 3 = 3400 ∧
    Impl.Ecdh.X86_64.Cfg.invJAWords c = 35 ∧ Impl.Ecdh.X86_64.Cfg.invJAPt c = 3288 ∧
    c.sl PT = 1504 ∧ c.sl ACC = 1456 ∧ c.sl RZ = 832 ∧ (jwQ c).E.x = 7936 ∧ c.sl TMP = 4048 ∧
    c.sl DX = 880 ∧ c.sl DY = 928 ∧ c.sl MP = 64 ∧ invTbl c.n = 448 ∧ (∀ i, i ≠ TMP → i ≠ 55 → i ≠ 83 → c.sl i = 64 + 48 * i) := by
  obtain hE : (jwQ c).E.x = c.sl (WT + 80) := invJA_acc c
  obtain hs : ∀ i, i ≠ TMP → i ≠ 55 → i ≠ 83 → c.sl i = 64 + 48 * i := fun i h1 h2 h3 => by
    rw [sl_eq c i ⟨h1, h2, h3⟩, h6]
  refine ⟨hs _ (by decide) (by decide) (by decide), by rw [bitsAt_eq, h6], by rw [bitsAt_eq, h6], ?_, ?_,
    hs _ (by decide) (by decide) (by decide), hs _ (by decide) (by decide) (by decide),
    hs _ (by decide) (by decide) (by decide), by rw [hE, hs _ (by decide) (by decide) (by decide)]; rfl,
    by rw [sl_tmp6 c h6, h6], hs _ (by decide) (by decide) (by decide),
    hs _ (by decide) (by decide) (by decide), hs _ (by decide) (by decide) (by decide), by simp only [invTbl, h6], hs⟩
  · unfold Impl.Ecdh.X86_64.Cfg.invJAWords
    rw [hs _ (by decide) (by decide) (by decide), bitsAt_eq, h6]; rfl
  · unfold Impl.Ecdh.X86_64.Cfg.invJAPt Impl.Ecdh.X86_64.Cfg.invJAWords
    rw [hs _ (by decide) (by decide) (by decide), bitsAt_eq, bitsAt_eq, h6]; rfl

/-- The inversion by a call, for six words: `E.x = R.z^(p-2)`, writing
`invJACallW`. -/
theorem invSpecJACall (hc : CfgOk c) (h6 : c.n = 6) (hi : c.inverse ≠ none) {base : Addr} :
    InvSpecJ (jwQ c) c.C base size (Impl.Ecdh.X86_64.Cfg.invJACall c) (invJACallW c) := by
  obtain ⟨eWB, eB2, eB3, eW, ePt, ePT, eACC, eRZ, eEx, eTMP, eDX, eDY, eMP, eT, hs⟩ := callLay h6
  obtain hJle := jwinJ_le hc
  have hb : (jwQ c).bits = c.sl WB := rfl
  have hJ : (jwQ c).J = Impl.Ecdh.X86_64.Cfg.jwinJ c := rfl
  have hsz : size = 8192 := rfl
  obtain hn6 : 8 * c.n = 48 := by rw [h6]
  have hMn : (jwQ c).M.n = c.n := rfl
  have hMmo : (jwQ c).M.mo = c.sl MP := rfl
  have hMtmp : (jwQ c).M.tmp = c.sl TMP := rfl
  -- The window's slots, numbered.
  obtain key : ∀ x ∈ jwSlots (jwQ c), ∃ i, x = 64 + 48 * i ∧ ((12 ≤ i ∧ i < 45 ∧ i ≠ ACC ∧ i ≠ PT) ∨
      i = PT ∨ (3 ≤ i ∧ i < 12) ∨ WT ≤ i) := by
    intro x hx
    rw [jwSlots_eq] at hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    obtain k : ∀ i ∈ roJ ++ otherJ ++ gridJ, i ≠ TMP ∧ i ≠ 55 ∧ i ≠ 83 ∧
        ((12 ≤ i ∧ i < 45 ∧ i ≠ ACC ∧ i ≠ PT) ∨ i = PT ∨ (3 ≤ i ∧ i < 12) ∨ WT ≤ i) := by decide
    obtain ⟨k1, k2, k3, k4⟩ := k i hi
    exact ⟨i, hs i k1 k2 k3, k4⟩
  refine ⟨fun t ht hM hz => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · have hn := ht.nowrap
    rw [hMn] at hz
    unfold Impl.Ecdh.X86_64.Cfg.invJACall Impl.Ecdh.X86_64.Cfg.invCallTo
    simp only [Code.inline]
    refine WP.seq ?_
    rw [WP.block_append_iff]
    refine WP.mono (copy_ok (Impl.Ecdh.X86_64.Cfg.invJAWords c) ht (o := bitsAt c.n 2) (a := c.sl WB)
      (by omega_arith) (by omega_arith) (by omega_arith)) fun t₁ ⟨e₁, k₁, O₁⟩ => ?_
    obtain ht₁ := ht.of_keepRegs k₁ (by decide)
    refine WP.mono (copy_ok c.n ht₁ (o := Impl.Ecdh.X86_64.Cfg.invJAPt c) (a := c.sl PT)
      (by omega_arith) (by omega_arith) (by omega_arith)) fun t₂ ⟨e₂, k₂, O₂⟩ => ?_
    obtain ht₂ := ht₁.of_keepRegs k₂ (by decide)
    obtain U₂ : Unch base [(bitsAt c.n 2, 8 * Impl.Ecdh.X86_64.Cfg.invJAWords c),
        (Impl.Ecdh.X86_64.Cfg.invJAPt c, 8 * c.n)] t.mem t₂.mem := O₁.unch.trans O₂.unch
    obtain hM₂ : ModOkW c.MP' size c.C.p t₂.mem base := hM.unch U₂ (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      show c.sl MP + 8 * c.n ≤ w.1 ∨ _
      rcases hw with rfl | rfl <;> dsimp only <;> omega_arith) hn
    obtain z₂ : wordsVal t₂.mem base (c.sl RZ) c.n = wordsVal t.mem base (c.sl RZ) c.n :=
      U₂.wordsVal (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> dsimp only <;> omega_arith) (by omega_arith)
    refine WP.seq (WP.mono (show WP isa c.pPow.inline t₂ fun s' => KeepRegs (invClob c.n) t₂ s' ∧
        Unch base (pwW c) t₂.mem s'.mem ∧ wordsVal s'.mem base (c.sl ACC) c.n < c.C.p ∧
        toM c.C.p (2 ^ (64 * c.n)) (wordsVal s'.mem base (c.sl ACC) c.n) =
          toM c.C.p (2 ^ (64 * c.n)) (wordsVal t₂.mem base (c.sl RZ) c.n) ^ (c.C.p - 2) from
      pPowFn_ok hc.toBaseCfgOk hi ht₂ hM₂ (by rw [z₂]; exact hz))
      fun t₃ ⟨K₃, U₃, lt₃, v₃⟩ => ?_)
    obtain ht₃ := ht₂.of_keepRegs K₃ (rdi_not_invClob _)
    obtain p₃ : ∀ x, (ofs base x < 1456 ∨ 1552 ≤ ofs base x) → (ofs base x < 3400 ∨ 3848 ≤ ofs base x) →
        (ofs base x < 4048 ∨ 4096 ≤ ofs base x) →
        (ofs base x < 880 ∨ 976 ≤ ofs base x) → t₃.mem x = t₂.mem x := fun x h1 h2 h3 h5 =>
      U₃ x fun w hw => by
        simp only [pwW, slW, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega_arith
    rw [WP.block_append_iff, WP.block_append_iff]
    refine WP.mono (copy_ok c.n ht₃ (o := (jwQ c).E.x) (a := c.sl ACC) (by omega_arith) (by omega_arith) (by omega_arith))
      fun t₄ ⟨e₄, k₄, O₄⟩ => ?_
    obtain ht₄ := ht₃.of_keepRegs k₄ (by decide)
    refine WP.mono (copy_ok c.n ht₄ (o := c.sl PT) (a := Impl.Ecdh.X86_64.Cfg.invJAPt c) (by omega_arith)
      (by omega_arith) (by omega_arith)) fun t₅ ⟨e₅, k₅, O₅⟩ => ?_
    obtain ht₅ := ht₄.of_keepRegs k₅ (by decide)
    refine WP.mono (copy_ok (Impl.Ecdh.X86_64.Cfg.invJAWords c) ht₅ (o := c.sl WB) (a := bitsAt c.n 2)
      (by omega_arith) (by omega_arith) (by omega_arith)) fun t₆ ⟨e₆, k₆, O₆⟩ => ?_
    obtain hrax : ∀ r ∈ [Reg.rax], r ∈ invClob c.n := fun r hr => by
      rw [List.mem_singleton.mp hr]; simp [invClob, powClob, clob]
    -- What the call and the copies after it keep.
    obtain far : ∀ x, (ofs base x < 1456 ∨ 1552 ≤ ofs base x) → (ofs base x < 3400 ∨ 3848 ≤ ofs base x) →
        (ofs base x < 4048 ∨ 4096 ≤ ofs base x) → (ofs base x < 7936 ∨ 7984 ≤ ofs base x) →
        (ofs base x < 880 ∨ 976 ≤ ofs base x) → t₄.mem x = t₂.mem x := fun x h1 h2 h3 h4 h5 => by
      rw [O₄ x (by omega_arith), p₃ x h1 h2 h3 h5]
    obtain U₄ : Unch base [(1456, 96), (3400, 448), (4048, 48), (7936, 48), (880, 96)] t₂.mem t₄.mem := fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx
      exact far x (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith)
    obtain W4 : ∀ {d k : Nat}, 3008 ≤ d → d + 8 * k ≤ 3400 →
        wordsVal t₄.mem base d k = wordsVal t₂.mem base d k := fun h1 h2 =>
      U₄.wordsVal (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega_arith) (by omega_arith)
    obtain B : wordsVal t₅.mem base (bitsAt c.n 2) 35 = wordsVal t.mem base (c.sl WB) 35 := by
      rw [O₅.wordsVal (by omega_arith) (by omega_arith), W4 (by omega_arith) (by omega_arith), O₂.wordsVal (by omega_arith) (by omega_arith),
        ← eW, e₁]
    obtain P : wordsVal t₄.mem base (Impl.Ecdh.X86_64.Cfg.invJAPt c) c.n = wordsVal t.mem base (c.sl PT) c.n := by
      rw [W4 (by omega_arith) (by omega_arith), e₂, O₁.wordsVal (by omega_arith) (by omega_arith)]
    obtain X : wordsVal t₆.mem base (jwQ c).E.x c.n = wordsVal t₃.mem base (c.sl ACC) c.n := by
      rw [O₆.wordsVal (by omega_arith) (by omega_arith), O₅.wordsVal (by omega_arith) (by omega_arith), e₄]
    refine ⟨((((k₁.mono hrax).trans (k₂.mono hrax)).trans K₃).trans ((k₄.mono hrax).trans
      ((k₅.mono hrax).trans (k₆.mono hrax)))), fun x hx => ?_, by rw [hMn, X]; exact lt₃, ?_⟩
    · simp only [invJACallW, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx
      rw [eEx, eB2, eT, eTMP, eACC, eB3, eWB, eDX, eDY, hn6] at hx
      by_cases hb' : 3568 ≤ ofs base x ∧ ofs base x < 3848
      · -- The window's bits, put back.
        refine byte_of_wordsVal (base := base) (d := c.sl WB) (k := 35) (x := x) ?_ (by omega_arith) (by omega_arith)
        rw [← B, ← eW, e₆]
      · by_cases hp : 1504 ≤ ofs base x ∧ ofs base x < 1552
        · -- `PT`, put back.
          rw [O₆ x (by omega_arith)]
          refine byte_of_wordsVal (base := base) (d := c.sl PT) (k := c.n) (x := x) ?_ (by omega_arith) (by omega_arith)
          rw [e₅, P]
        · rw [O₆ x (by omega_arith), O₅ x (by omega_arith), far x (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith)
            (by omega_arith),
            O₂ x (by omega_arith), O₁ x (by omega_arith)]
    · show toM _ _ _ = toM _ _ _ ^ _
      rw [hMn, X, v₃, z₂]; rfl
  · simp only [invJACallW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rw [hMn, hMmo, hMtmp]
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · refine Or.inr (Or.inr (Or.inl ⟨Or.inl (by dsimp only; omega_arith), fun x hx => ?_⟩))
      obtain ⟨i, rfl, hi⟩ := key x hx
      dsimp only; unfold WT ACC PT at hi; omega_arith
    · exact Or.inr (Or.inl rfl)
    · refine Or.inr (Or.inr (Or.inl ⟨Or.inl (by dsimp only; omega_arith), fun x hx => ?_⟩))
      obtain ⟨i, rfl, hi⟩ := key x hx
      dsimp only; unfold WT ACC PT at hi; omega_arith
    · refine Or.inr (Or.inr (Or.inl ⟨Or.inl (by dsimp only; omega_arith), fun x hx => ?_⟩))
      obtain ⟨i, rfl, hi⟩ := key x hx
      dsimp only; unfold WT ACC PT at hi; omega_arith
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · simp only [invJACallW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rw [hb, hJ]
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega_arith

/-- What the inversion of `mulQJA`'s table writes, a call or written out. -/
def invJAW (c : Cfg) : List (Nat × Nat) :=
  if c.n = 6 ∧ c.inverse.isSome then invJACallW c else invW (Impl.Ecdh.X86_64.Cfg.invJA c)

theorem invSpecJAP (hc : CfgOk c) (h46 : c.n = 4 ∨ c.n = 6) {base : Addr} :
    InvSpecJ (jwQ c) c.C base size (Impl.Ecdh.X86_64.Cfg.invJAProg c) (invJAW c) := by
  unfold Impl.Ecdh.X86_64.Cfg.invJAProg invJAW
  split
  · next h => exact invSpecJACall hc h.1 (fun e => by simp [e] at h)
  · exact invSpecJA hc h46

/-- What the window method with an affine table writes, inversion included,
within what the window method, its inversion and the power may write. -/
theorem invJAP_w (h46 : c.n = 4 ∨ c.n = 6) :
    ∀ w ∈ jwW (jwQ c) ++ invJAW c, ∃ w' ∈ winXJ c ++ slW c (otherJ ++ gridJ ++ [TMP]) ++ pwW c,
      w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2 := by
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · exact ⟨w, List.mem_append_left _ (invJA_w w (List.mem_append_left _ hw)), Nat.le_refl _, Nat.le_refl _⟩
  · unfold invJAW at hw
    split at hw
    · simp only [invJACallW, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨WT + 80, by decide, ?_⟩)),
          Nat.le_refl _, Nat.le_refl _⟩
        show (c.sl (WT + 80), 8 * c.n) = ((jwQ c).E.x, 8 * c.n)
        rw [← invJA_acc c]; rfl
      · exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_singleton_self _))), Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨TMP, by decide, rfl⟩)),
          Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨ACC, by decide, rfl⟩)),
          Nat.le_refl _, Nat.le_refl _⟩
      · refine ⟨_, List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _)),
          Nat.le_refl _, ?_⟩
        dsimp only
        rw [bitsAt_eq]; simp (disch := sl_ne) only [sl_eq]; unfold WB
        rcases h46 with h | h <;> rw [h] <;> omega_arith
      · exact ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨DX, by decide, rfl⟩)),
          Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨DY, by decide, rfl⟩)),
          Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨w, List.mem_append_left _ (invJA_w w (List.mem_append_right _ hw)), Nat.le_refl _, Nat.le_refl _⟩

/-! ## `[d]P` and `Z^(p-2)` -/

/-- What `mulQJA` and the power may write: what the window method and the power
may (`mulQJW`), and the inversion's working area (`winXJ`). -/
abbrev mulQJAW (c : Cfg) : List (Nat × Nat) := winXJ c ++ slW c mulJI ++ pwW c

theorem mulQJA_w (hc : CfgOk c) : MulW c (mulQJAW c) where
  fixed := (fixedOk_winXJ.append (fixedOk_slW mulJI_idx)).append fixedOk_pwW
  d := apart_append (apart_append (apart_winXJ (by decide)) (apart_slW (by decide))) (apart_pwW (by decide) (by decide))
  flag := fun w hw => by
    have := hc.n0
    rcases apart_append (apart_append (apart_winXJ (c := c) (i := FLAG) (by decide))
      (apart_slW (l := mulJI) (by decide))) (apart_pwW (by decide) (by decide)) w hw with h | h
    · exact Or.inl (by omega_arith)
    · exact Or.inr h

end VG.Proof.Ecdh.X86_64
