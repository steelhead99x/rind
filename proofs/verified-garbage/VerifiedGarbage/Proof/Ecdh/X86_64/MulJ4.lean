module

public import VerifiedGarbage.Proof.Ecdh.X86_64.MulOk
public import VerifiedGarbage.Proof.Weierstrass.PrimeOrder
public import VerifiedGarbage.Proof.Weierstrass.X86_64.WinJNorm
import VerifiedGarbage.Proof.Ecdsa.X86_64.Fixed
import VerifiedGarbage.Proof.Ecdh.X86_64.Window
import VerifiedGarbage.Proof.Weierstrass.X86_64.TComb
import VerifiedGarbage.Proof.Ecdsa.X86_64.Stages

/-!
# ECDH on x86-64: `[d]P` by 4-bit windows with a Jacobian accumulator

`Cfg.mulQJ4`, for a curve of prime order whose order `n` is above the
multiples of every iteration but the last (`winE_two_bound`): `winMulJ_ok`
recodes `d` and runs `WinCfg.windowJ` (`windowJ_ok`), as `winMul_ok` runs
the window method, and `mulQJ4_ok` is it with `d` reduced first and the
power after it, as `mulPow_ok`'s windows. Its table's inversion
(`Cfg.invWin`, `invSpecQ`) writes `E.x`, the temporary area and a
working area over the third table of bits, so it writes what `mulQ`
writes and that area (`mulQJ4W`, `winXJ`).
-/

@[expose] public section

namespace VG.Proof.Ecdh.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ecdsa.X86_64
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans Keeps.mono)
open VG.Impl.Ecdh.X86_64 (PX PY BP)

variable {c : Cfg}

/-! ## The table's inversion -/

/-- `winX`, and the working area of the inversion of the window method in
Jacobian coordinates (`invWin`, over the third table of bits). -/
def winXJ (c : Cfg) : List (Nat × Nat) := winX c ++ [(bitsAt c.n 2, invTbl c.n)]

theorem fixedOk_winXJ : FixedOk c (winXJ c) :=
  fixedOk_winX.append fun w hw => by
    rw [List.mem_singleton.mp hw]
    exact Or.inr (Nat.le_trans (Nat.le_add_right _ _) (sl_below_bits c (show 12 < 45 by decide) 2 0))

/-- For six words, the inversion's working area ends below the temporary area. -/
theorem invW_below_tmp (h6 : c.n = 6) : bitsAt c.n 2 + invTbl c.n ≤ c.sl TMP := by
  rw [sl_tmp6 c h6, bitsAt_eq, h6]; decide

theorem apart_winXJ {i : Nat} (hi : i < 45) :
    ∀ w ∈ winXJ c, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i :=
  apart_append (apart_winX hi) fun w hw => by
    rw [List.mem_singleton.mp hw]
    exact sl_apart_hi c hi (Nat.le_refl _) invW_below_tmp

/-- What `mulQJ4` and the power may write: what `mulQ` and the power may,
and the inversion's working area (`winXJ`). -/
abbrev mulQJ4W (c : Cfg) : List (Nat × Nat) := winXJ c ++ slW c mulI ++ pwW c

/-- `WinMulPost` for the window method in Jacobian coordinates, which also
runs an inversion (`invClob`, `winXJ`). -/
structure WinMulPostJ (c : Cfg) (base : Addr) (P : Point c.C) (k : Nat) (s s' : State) : Prop where
  scr : Scr s' base size
  keep : KeepRegs (invClob c.n) s s'
  unch : Unch base (winXJ c ++ slW c (otherI ++ tblI ++ [TMP]) ++ pwW c) s.mem s'.mem
  mod : ModOkW c.MP' size c.C.p s'.mem base
  lt : ∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base x c.n < c.C.p
  q : Rep c.C (tmv c.C c.n base s' (c.sl RX)) (tmv c.C c.n base s' (c.sl RY))
    (tmv c.C c.n base s' (c.sl RZ)) (mul k P)

/-- The inversion of the window method in Jacobian coordinates: its slots
and working area (over the third table of bits). -/
theorem invLayW (hc : CfgOk c) (h9 : c.n ≤ 9) (h4 : 4 ≤ c.n) :
    InvLay (Impl.Ecdh.X86_64.Cfg.invWin c) size := by
  have h7 := hc.n10
  have hT : bitsAt c.n 2 + invTbl c.n ≤ size := by
    simp only [bitsAt_eq, invTbl]; show _ ≤ 8192
    have : 8 * c.n * 45 ≤ 8 * 9 * 45 := Nat.mul_le_mul_right _ (by omega_arith)
    omega_arith
  have below : ∀ {i}, i < 45 → i ≠ TMP → c.sl i + 8 * c.n ≤ bitsAt c.n 2 := fun hi hT => by
    have := sl_below_bits c hi 2 0 (.inl hT); omega_arith
  exact ⟨h4, show c.n < 10 by omega_arith, sl_le c h7 (i := TX) (by decide), sl_le c h7 (i := RZ) (by decide), hT,
    sl_le c h7 (i := MP) (by decide), sl_le c h7 (i := TMP) (by decide), sl_apart c (by decide),
    Or.inl (below (by decide) (by decide)), Or.inl (below (by decide) (by decide)), sl_apart c (by decide),
    (sl_apart_hi c (i := TMP) (by decide) (Nat.le_refl _) invW_below_tmp).symm, sl_apart c (by decide),
    Or.inl (below (by decide) (by decide)),
    sl_apart c (by decide)⟩

/-- The inversion of the window method in Jacobian coordinates, as the
window method takes it: `E.x = R.z^(p-2)`, writing `E.x`, the temporary area
and a working area apart from the window's slots and table of bits. -/
theorem invSpecQ (hc : CfgOk c) (h9 : c.n ≤ 9) {base : Addr} :
    InvSpecW (winQ c) c.C base size (InvCfg.inv (Impl.Ecdh.X86_64.Cfg.invWin c))
      (invW (Impl.Ecdh.X86_64.Cfg.invWin c)) := by
  obtain ⟨h4, sp, ip⟩ := hc.inv h9
  have h7 := hc.n10
  refine ⟨fun t ht hM hz => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · exact WP.mono (sp (invLayW hc h9 h4) (by have := hc.p_ge; omega_arith) (unitMod_pow_two hc.p_odd (64 * c.n))
      ht hM.of_inl hz ⟨ip.B1, ip.B16, ip.C, ip.Cpos, ip.Cn, ip.bound⟩ trivial) fun t' ⟨a, b, d, e⟩ => ⟨a, b, d, e⟩
  · simp only [invW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl rfl
    · refine Or.inr (Or.inr (Or.inl ⟨Or.inl (show c.sl MP + 8 * c.n ≤ bitsAt c.n 2 by
        have := sl_below_bits c (i := MP) (by decide) 2 0; omega_arith), fun x hx => ?_⟩))
      rw [winSlots_eq] at hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have key : ∀ i ∈ roI ++ otherI ++ tblI, i < 45 ∨ 84 ≤ i := by decide
      rcases key i hi with h | h
      · exact sl_apart_hi c h (Nat.le_refl _) invW_below_tmp
      · refine Or.inr ?_
        show bitsAt c.n 2 + invTbl c.n ≤ c.sl i
        rw [bitsAt_eq]; simp (disch := sl_ne) only [sl_eq]; simp only [invTbl]
        have := Nat.mul_le_mul_left (8 * c.n) h
        omega_arith
    · exact Or.inr (Or.inl rfl)
  · simp only [invW, List.mem_cons, List.not_mem_nil, or_false] at hw
    have hb : (winQ c).bits = c.sl WB := rfl
    rw [hb]
    rcases hw with rfl | rfl | rfl
    · exact Or.inr (sl_lt c (show TX < WB by decide))
    · refine Or.inr ?_
      show bitsAt c.n 2 + invTbl c.n ≤ c.sl WB
      rw [bitsAt_eq]; simp (disch := sl_ne) only [sl_eq]; simp only [invTbl]; unfold WB
      omega_arith
    · by_cases h6 : c.n = 6
      · refine Or.inl ?_
        show c.sl WB + 4 * c.winJ ≤ c.sl TMP
        have hJle : c.winJ ≤ 16 * c.n + 1 := by
          unfold Cfg.winJ; have := hc.len_hi; have := hc.nbits_le; omega_arith
        rw [sl_tmp6 c h6]; simp (disch := sl_ne) only [sl_eq]; unfold WB
        omega_arith
      · exact Or.inr (sl_lt c (show TMP < WB by decide) (.inr (.inr ⟨h6, by decide⟩)))

/-! ## The table's inversion by a call -/

/-- Words that read the same, as numbers, are the same. -/
theorem word_eq_of_wordsVal {m m' : Mem} {base : Addr} : ∀ {d k : Nat},
    wordsVal m base d k = wordsVal m' base d k → ∀ j < k, word m base (d + 8 * j) = word m' base (d + 8 * j)
  | _, 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | d, k + 1, h, j, hj => by
    simp only [wordsVal] at h
    obtain ha := (word m base d).isLt
    obtain hb := (word m' base d).isLt
    obtain e1 : (word m base d).toNat = (word m' base d).toNat := by omega_arith
    obtain e2 : wordsVal m base (d + 8) k = wordsVal m' base (d + 8) k := by omega_arith
    rcases j with _ | j
    · exact BitVec.eq_of_toNat_eq e1
    · have := word_eq_of_wordsVal e2 j (by omega_arith)
      rwa [show d + 8 + 8 * j = d + 8 * (j + 1) by omega_arith] at this

/-- Bytes whose word reads the same are the same. -/
theorem byte_of_word {m m' : Mem} {base : Addr} {d : Nat} (h : word m base d = word m' base d)
    {j : Nat} (hj : j < 8) : m (off base d + BitVec.ofNat 64 j) = m' (off base d + BitVec.ofNat 64 j) := by
  obtain e := congrArg (fun v : BitVec 64 => v.extractLsb' (8 * j) 8) h
  change ((m.read (off base d) 8).setWidth 64).extractLsb' (8 * j) 8 =
    ((m'.read (off base d) 8).setWidth 64).extractLsb' (8 * j) 8 at e
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq, Mem.extractLsb'_read _ _ hj, Mem.extractLsb'_read _ _ hj] at e
  exact e

/-- The bytes of words that read the same, as a number, are the same. -/
theorem byte_of_wordsVal {m m' : Mem} {base : Addr} {d k : Nat}
    (h : wordsVal m base d k = wordsVal m' base d k) {x : Addr} (hx : d ≤ ofs base x)
    (hx' : ofs base x < d + 8 * k) : m x = m' x := by
  obtain ⟨j, hj, i, hi, rfl⟩ : ∃ j < k, ∃ i < 8, x = off base (d + 8 * j) + BitVec.ofNat 64 i := by
    refine ⟨(ofs base x - d) / 8, by omega_arith, (ofs base x - d) % 8, Nat.mod_lt _ (by decide), ?_⟩
    rw [off, Offset.add_add, show d + 8 * ((ofs base x - d) / 8) + (ofs base x - d) % 8 = ofs base x by omega_arith,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  exact byte_of_word (word_eq_of_wordsVal h j hj) hi

/-- What the call writes, but for the bytes it keeps: `TX`, the third
table of bits, the temporary area, `ACC`, and the function's working area
below the window's table of bits. -/
def invWinCallW (c : Cfg) : List (Nat × Nat) :=
  [(c.sl TX, 8 * c.n), (bitsAt c.n 2, invTbl c.n), (c.sl TMP, 8 * c.n), (c.sl ACC, 8 * c.n),
    (bitsAt c.n 3, c.sl WB - bitsAt c.n 3), (c.sl DX, 8 * c.n), (c.sl DY, 8 * c.n)]

/-- The places, for nine words. -/
theorem callLay9 (h9 : c.n = 9) :
    c.sl WB = 5320 ∧ bitsAt c.n 2 = 4472 ∧ bitsAt c.n 3 = 5056 ∧
    Impl.Ecdh.X86_64.Cfg.invJAWords c = 47 ∧ Impl.Ecdh.X86_64.Cfg.invJAPt c = 4848 ∧
    c.sl PT = 2224 ∧ c.sl ACC = 2152 ∧ c.sl RZ = 1216 ∧ c.sl TX = 1504 ∧ c.sl TMP = 4024 ∧
    c.sl DX = 1288 ∧ c.sl DY = 1360 ∧ c.sl MP = 64 ∧ invTbl c.n = 640 ∧ (∀ i, i ≠ TMP → i ≠ 55 → i ≠ 83 → c.sl i = 64 + 72 * i) := by
  obtain hs : ∀ i, i ≠ TMP → i ≠ 55 → i ≠ 83 → c.sl i = 64 + 72 * i := fun i h1 h2 h3 => by
    rw [sl_eq c i ⟨h1, h2, h3⟩, h9]
  refine ⟨hs _ (by decide) (by decide) (by decide), by rw [bitsAt_eq, h9], by rw [bitsAt_eq, h9], ?_, ?_,
    hs _ (by decide) (by decide) (by decide), hs _ (by decide) (by decide) (by decide),
    hs _ (by decide) (by decide) (by decide), hs _ (by decide) (by decide) (by decide),
    by rw [sl_eq', ix, ite_eq_left_of_eq_true _ _ (eq_true h9), h9]; rfl, hs _ (by decide) (by decide) (by decide),
    hs _ (by decide) (by decide) (by decide), hs _ (by decide) (by decide) (by decide),
    by simp only [invTbl, h9], hs⟩
  · unfold Impl.Ecdh.X86_64.Cfg.invJAWords
    rw [hs _ (by decide) (by decide) (by decide), bitsAt_eq, h9]; rfl
  · unfold Impl.Ecdh.X86_64.Cfg.invJAPt Impl.Ecdh.X86_64.Cfg.invJAWords
    rw [hs _ (by decide) (by decide) (by decide), bitsAt_eq, bitsAt_eq, h9]; rfl

/-- The inversion by a call, for nine words: `TX = R.z^(p-2)`, writing
`invWinCallW`. -/
theorem invSpecQCall (hc : CfgOk c) (h9 : c.n = 9) (hi : c.inverse ≠ none) {base : Addr} :
    InvSpecW (winQ c) c.C base size (Impl.Ecdh.X86_64.Cfg.invCallTo c (c.sl TX)) (invWinCallW c) := by
  obtain ⟨eWB, eB2, eB3, eW, ePt, ePT, eACC, eRZ, eTX, eTMP, eDX, eDY, eMP, eT, hs⟩ := callLay9 h9
  have hb : (winQ c).bits = c.sl WB := rfl
  have hJ : (winQ c).J = c.winJ := rfl
  obtain hJle : c.winJ ≤ 16 * c.n + 1 := by
    unfold Cfg.winJ; have := hc.len_hi; have := hc.nbits_le; omega_arith
  have hsz : size = 8192 := rfl
  obtain hn9 : 8 * c.n = 72 := by rw [h9]
  have hMn : (winQ c).M.n = c.n := rfl
  have hMmo : (winQ c).M.mo = c.sl MP := rfl
  have hMtmp : (winQ c).M.tmp = c.sl TMP := rfl
  have hEx : (winQ c).E.x = c.sl TX := rfl
  have hRz : (winQ c).R.z = c.sl RZ := rfl
  -- The window's slots, numbered.
  obtain key : ∀ x ∈ winSlots (winQ c), ∃ i, x = 64 + 72 * i ∧ ((i < 45 ∧ i ≠ ACC) ∨ WT ≤ i) := by
    intro x hx
    rw [winSlots_eq] at hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    obtain k : ∀ i ∈ roI ++ otherI ++ tblI, i ≠ TMP ∧ i ≠ 55 ∧ i ≠ 83 ∧ ((i < 45 ∧ i ≠ ACC) ∨ WT ≤ i) := by
      decide
    obtain ⟨k1, k2, k3, k4⟩ := k i hi
    exact ⟨i, hs i k1 k2 k3, k4⟩
  refine ⟨fun t ht hM hz => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · have hn := ht.nowrap
    rw [hMn, hRz] at hz
    rw [hEx, hRz, hMn]
    unfold Impl.Ecdh.X86_64.Cfg.invCallTo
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
    obtain hM₂ : ModOkW c.MP' size c.C.p t₂.mem base := (hM.of_inl).unch U₂ (fun w hw => by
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
    obtain p₃ : ∀ x, (ofs base x < 2152 ∨ 2296 ≤ ofs base x) → (ofs base x < 5056 ∨ 5696 ≤ ofs base x) →
        (ofs base x < 4024 ∨ 4096 ≤ ofs base x) →
        (ofs base x < 1288 ∨ 1432 ≤ ofs base x) → t₃.mem x = t₂.mem x := fun x h1 h2 h3 h5 =>
      U₃ x fun w hw => by
        simp only [pwW, slW, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega_arith
    rw [WP.block_append_iff, WP.block_append_iff]
    refine WP.mono (copy_ok c.n ht₃ (o := c.sl TX) (a := c.sl ACC) (by omega_arith) (by omega_arith) (by omega_arith))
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
    obtain far : ∀ x, (ofs base x < 2152 ∨ 2296 ≤ ofs base x) → (ofs base x < 5056 ∨ 5696 ≤ ofs base x) →
        (ofs base x < 4024 ∨ 4096 ≤ ofs base x) → (ofs base x < 1504 ∨ 1576 ≤ ofs base x) →
        (ofs base x < 1288 ∨ 1432 ≤ ofs base x) → t₄.mem x = t₂.mem x := fun x h1 h2 h3 h4 h5 => by
      rw [O₄ x (by omega_arith), p₃ x h1 h2 h3 h5]
    obtain U₄ : Unch base [(2152, 144), (5056, 640), (4024, 72), (1504, 72), (1288, 144)] t₂.mem t₄.mem := fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx
      exact far x (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith)
    obtain W4 : ∀ {d k : Nat}, 4472 ≤ d → d + 8 * k ≤ 5056 →
        wordsVal t₄.mem base d k = wordsVal t₂.mem base d k := fun h1 h2 =>
      U₄.wordsVal (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega_arith) (by omega_arith)
    obtain B : wordsVal t₅.mem base (bitsAt c.n 2) 47 = wordsVal t.mem base (c.sl WB) 47 := by
      rw [O₅.wordsVal (by omega_arith) (by omega_arith), W4 (by omega_arith) (by omega_arith),
        O₂.wordsVal (by omega_arith) (by omega_arith), ← eW, e₁]
    obtain P : wordsVal t₄.mem base (Impl.Ecdh.X86_64.Cfg.invJAPt c) c.n = wordsVal t.mem base (c.sl PT) c.n := by
      rw [W4 (by omega_arith) (by omega_arith), e₂, O₁.wordsVal (by omega_arith) (by omega_arith)]
    obtain X : wordsVal t₆.mem base (c.sl TX) c.n = wordsVal t₃.mem base (c.sl ACC) c.n := by
      rw [O₆.wordsVal (by omega_arith) (by omega_arith), O₅.wordsVal (by omega_arith) (by omega_arith), e₄]
    refine ⟨((((k₁.mono hrax).trans (k₂.mono hrax)).trans K₃).trans ((k₄.mono hrax).trans
      ((k₅.mono hrax).trans (k₆.mono hrax)))), fun x hx => ?_, by rw [X]; exact lt₃, ?_⟩
    · simp only [invWinCallW, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx
      rw [eTX, eB2, eT, eTMP, eACC, eB3, eWB, eDX, eDY, hn9] at hx
      by_cases hb' : 5320 ≤ ofs base x ∧ ofs base x < 5696
      · -- The window's bits, put back.
        refine byte_of_wordsVal (base := base) (d := c.sl WB) (k := 47) (x := x) ?_ (by omega_arith) (by omega_arith)
        rw [← B, ← eW, e₆]
      · by_cases hp : 2224 ≤ ofs base x ∧ ofs base x < 2296
        · -- `PT`, put back.
          rw [O₆ x (by omega_arith)]
          refine byte_of_wordsVal (base := base) (d := c.sl PT) (k := c.n) (x := x) ?_ (by omega_arith) (by omega_arith)
          rw [e₅, P]
        · rw [O₆ x (by omega_arith), O₅ x (by omega_arith), far x (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith)
            (by omega_arith),
            O₂ x (by omega_arith), O₁ x (by omega_arith)]
    · show toM _ _ _ = toM _ _ _ ^ _
      rw [X, v₃, z₂]
  · simp only [invWinCallW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rw [hMn, hMmo, hMtmp, hEx]
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · refine Or.inr (Or.inr (Or.inl ⟨Or.inl (by dsimp only; omega_arith), fun x hx => ?_⟩))
      obtain ⟨i, rfl, hi⟩ := key x hx
      dsimp only; unfold WT ACC at hi; omega_arith
    · exact Or.inr (Or.inl rfl)
    · refine Or.inr (Or.inr (Or.inl ⟨Or.inl (by dsimp only; omega_arith), fun x hx => ?_⟩))
      obtain ⟨i, rfl, hi⟩ := key x hx
      dsimp only; unfold WT ACC at hi; omega_arith
    · refine Or.inr (Or.inr (Or.inl ⟨Or.inl (by dsimp only; omega_arith), fun x hx => ?_⟩))
      obtain ⟨i, rfl, hi⟩ := key x hx
      dsimp only; unfold WT ACC at hi; omega_arith
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · simp only [invWinCallW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rw [hb, hJ]
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega_arith

/-- What the inversion of `mulQJ4`'s table writes, a call or written out. -/
def invWinW (c : Cfg) : List (Nat × Nat) :=
  if c.n = 9 ∧ c.inverse.isSome then invWinCallW c else invW (Impl.Ecdh.X86_64.Cfg.invWin c)

/-- The inversion of `mulQJ4`'s table, a call or written out (`invWinProg`). -/
theorem invSpecQP (hc : CfgOk c) (h9 : c.n ≤ 9) {base : Addr} :
    InvSpecW (winQ c) c.C base size (Impl.Ecdh.X86_64.Cfg.invWinProg c) (invWinW c) := by
  unfold Impl.Ecdh.X86_64.Cfg.invWinProg invWinW
  by_cases h : c.n = 9 ∧ c.inverse.isSome
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
    exact invSpecQCall hc h.1 fun e => by have := h.2; rw [e] at this; exact absurd this (by decide)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h)]
    exact invSpecQ hc h9

/-- What the inversion writes is within what the window method in Jacobian
coordinates, and the power after it, may write: `winXJ`, slots and `pwW`. -/
theorem invWinW_cover :
    ∀ w ∈ invWinW c, ∃ w' ∈ winXJ c ++ slW c (otherI ++ tblI ++ [TMP]) ++ pwW c,
      w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2 := by
  intro w hw
  obtain self : ∀ {w : Nat × Nat} {l : List (Nat × Nat)}, w ∈ l → ∃ w' ∈ l, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2 :=
    fun h => ⟨_, h, Nat.le_refl _, Nat.le_refl _⟩
  obtain hX : (c.sl TX, 8 * c.n) ∈ winXJ c ++ slW c (otherI ++ tblI ++ [TMP]) ++ pwW c :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨TX, by decide, rfl⟩))
  obtain hB : (bitsAt c.n 2, invTbl c.n) ∈ winXJ c ++ slW c (otherI ++ tblI ++ [TMP]) ++ pwW c :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
  obtain hT : (c.sl TMP, 8 * c.n) ∈ winXJ c ++ slW c (otherI ++ tblI ++ [TMP]) ++ pwW c :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨TMP, by decide, rfl⟩))
  unfold invWinW at hw
  split at hw
  · simp only [invWinCallW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact self hX
    · exact self hB
    · exact self hT
    · exact self (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨ACC, by decide, rfl⟩)))
    · refine ⟨(bitsAt c.n 3, 64 * c.n + 64), List.mem_append_right _ (List.mem_append_right _
        (List.mem_singleton_self _)), Nat.le_refl _, ?_⟩
      dsimp only
      rw [bitsAt_eq]; simp (disch := sl_ne) only [sl_eq]; unfold WB; omega_arith
    · exact self (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨DX, by decide, rfl⟩)))
    · exact self (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨DY, by decide, rfl⟩)))
  · simp only [invW, Impl.Ecdh.X86_64.Cfg.invWin, InvCfg.ofMod, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact self hX
    · exact self hB
    · exact self hT

/-! ## The window method -/

theorem mulQJ4_w (hc : CfgOk c) : MulW c (mulQJ4W c) where
  fixed := (fixedOk_winXJ.append (fixedOk_slW mulI_idx)).append fixedOk_pwW
  d := apart_append (apart_append (apart_winXJ (by decide)) (apart_slW (by decide))) (apart_pwW (by decide) (by decide))
  flag := fun w hw => by
    have := hc.n0
    rcases apart_append (apart_append (apart_winXJ (c := c) (i := FLAG) (by decide)) (apart_slW (by decide)))
      (apart_pwW (by decide) (by decide)) w hw with h | h
    · exact Or.inl (by omega_arith)
    · exact Or.inr h

end VG.Proof.Ecdh.X86_64
