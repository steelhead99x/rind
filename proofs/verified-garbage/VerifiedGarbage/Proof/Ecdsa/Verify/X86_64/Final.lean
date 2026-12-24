module

import Batteries.Logic
import VerifiedGarbage.Proof.Ecdsa.X86_64.Scalar
import VerifiedGarbage.Proof.Ecdh.X86_64.Peer
import VerifiedGarbage.Proof.Ecdsa.X86_64.SharedSlots
import VerifiedGarbage.Proof.Weierstrass.X86_64.Unch
import VerifiedGarbage.Proof.Mont.X86_64.Ops
import VerifiedGarbage.Proof.Framework.X86_64.Exec
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Scalars
public import VerifiedGarbage.Proof.Ecdh.X86_64.Window
import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
import VerifiedGarbage.Proof.Ecdsa.X86_64.Fixed
import VerifiedGarbage.Proof.Ecdsa.X86_64.CombLays
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Weierstrass.JacMadd

/-! ### `Ecdsa.Verify.X86_64.Points`, which this module and modules that import it used -/

section

/-!
# ECDSA verification on x86-64: `[u]G + [v]Q`

`points_ok`: from what `mid_ok` leaves, the table of `u`'s bits, the
signature's `[u]G` (its comb, or its ladder: `gMul_ok'`), `save` (`[u]G` to
`U`, and `R = O`), `[v]Q` (`mulV_ok`: ECDH's window method for up to six
words, after `b R mod p` is set again in its slot, else the table of `v`'s
bits and ECDH's ladder, with the invariant of the group law) and `sum` (the
complete addition of `U` and `R`, into `R`): `R` holds `rcbAdd` of
representatives of `[u]G` and `[v]Q`. For a curve with `vg_<curve>_mul`,
`[u]G` and `[v]Q` are its calls instead (`pointsM_ok`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdh.X86_64
open VG.Impl.Ecdh.X86_64 (PX PY BP)
open VG.Impl.Ecdsa.Verify.X86_64 (SM' EM' RM' UM VM U V UX UY UZ)

variable {c : Cfg}

/-- `[o] = [a]`, on numbered slots. -/
theorem copySl_ok (hc : BaseCfgOk c) {s : State} {base : Addr} (hs : Scr s base size) {o a : Nat}
    (ho : o < 45) (ha : a < 45) (hoa : o ≠ a) :
    WP isa (.block (copy c.n (c.sl o) (c.sl a))) s fun s' =>
      sv c base s' o = sv c base s a ∧ KeepRegs [.rax] s s' ∧
      Outside base (c.sl o) (8 * c.n) s.mem s'.mem := by
  have := sl_apart c hoa
  exact copy_ok c.n hs (sl_le c hc.n10 ho) (sl_le c hc.n10 ha) (by omega_arith)

/-- `[o] = x`, on numbered slots. -/
theorem setSl_ok (hc : BaseCfgOk c) {s : State} {base : Addr} (hs : Scr s base size) {o x : Nat}
    (ho : o < 45) (hx : x < 2 ^ (64 * c.n)) :
    WP isa (.block (setConst c.n (c.sl o) x)) s fun s' =>
      sv c base s' o = x ∧ KeepRegs [.rax] s s' ∧ Outside base (c.sl o) (8 * c.n) s.mem s'.mem :=
  setConst_ok hs (sl_le c hc.n10 ho) hx

/-- The slots `save` writes. -/
abbrev saveW : List Nat := [UX, UY, UZ, RX, RY, RZ]

theorem save_eq (c : Cfg) : Impl.Ecdsa.Verify.X86_64.Cfg.save c =
    copy c.n (c.sl UX) (c.sl RX) ++ (copy c.n (c.sl UY) (c.sl RY) ++ (copy c.n (c.sl UZ) (c.sl RZ) ++
    (setConst c.n (c.sl RX) 0 ++ (setConst c.n (c.sl RY) (c.mont 1) ++ setConst c.n (c.sl RZ) 0)))) := by
  simp only [Impl.Ecdsa.Verify.X86_64.Cfg.save, List.append_assoc]

/-- `U = R`, and `R = O`. -/
theorem save_ok (hc : BaseCfgOk c) {s : State} {base : Addr} (hs : Scr s base size) :
    WP isa (.block (Impl.Ecdsa.Verify.X86_64.Cfg.save c)) s fun s' =>
      Scr s' base size ∧ KeepRegs [.rax] s s' ∧ Unch base (slW c saveW) s.mem s'.mem ∧
      sv c base s' UX = sv c base s RX ∧ sv c base s' UY = sv c base s RY ∧
      sv c base s' UZ = sv c base s RZ ∧ sv c base s' RX = 0 ∧ sv c base s' RY = c.mont 1 ∧
      sv c base s' RZ = 0 := by
  have h7 := hc.n10
  have hn := hs.nowrap
  have hp := hc.p_lt
  have hp3 := hc.p_ge
  obtain hm1 : c.mont 1 < 2 ^ (64 * c.n) := by
    have : c.mont 1 < c.C.p := Nat.mod_lt _ (by omega_arith)
    omega_arith
  rw [save_eq]
  rw [WP.block_append_iff]
  refine WP.mono (copySl_ok hc hs (o := UX) (a := RX) (by decide) (by decide) (by decide))
    fun s₁ ⟨e₁, k₁, O₁⟩ => ?_
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (copySl_ok hc hs₁ (o := UY) (a := RY) (by decide) (by decide) (by decide))
    fun s₂ ⟨e₂, k₂, O₂⟩ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (copySl_ok hc hs₂ (o := UZ) (a := RZ) (by decide) (by decide) (by decide))
    fun s₃ ⟨e₃, k₃, O₃⟩ => ?_
  obtain hs₃ := hs₂.of_keepRegs k₃ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (setSl_ok hc hs₃ (o := RX) (x := 0) (by decide) (Nat.two_pow_pos _))
    fun s₄ ⟨e₄, k₄, O₄⟩ => ?_
  obtain hs₄ := hs₃.of_keepRegs k₄ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (setSl_ok hc hs₄ (o := RY) (by decide) hm1) fun s₅ ⟨e₅, k₅, O₅⟩ => ?_
  obtain hs₅ := hs₄.of_keepRegs k₅ (by decide)
  refine WP.mono (setSl_ok hc hs₅ (o := RZ) (x := 0) (by decide) (Nat.two_pow_pos _))
    fun s₆ ⟨e₆, k₆, O₆⟩ => ?_
  obtain o : ∀ {s s' : State} {j i : Nat}, Outside base (c.sl j) (8 * c.n) s.mem s'.mem → i < 45 → i ≠ j →
      sv c base s' i = sv c base s i := fun O hi hij => sv_out O h7 hn hi hij
  refine ⟨hs₅.of_keepRegs k₆ (by decide),
    (k₁.trans (k₂.trans (k₃.trans (k₄.trans (k₅.trans k₆))))).mono (by intro r hr; simpa using hr), ?_,
    ?_, ?_, ?_, ?_, ?_, e₆⟩
  · have := O₁.unch.trans (O₂.unch.trans (O₃.unch.trans (O₄.unch.trans (O₅.unch.trans O₆.unch))))
    exact this.mono fun w hw => by simpa [saveW] using hw
  · rw [o O₆ (by decide) (by decide), o O₅ (by decide) (by decide), o O₄ (by decide) (by decide),
      o O₃ (by decide) (by decide), o O₂ (by decide) (by decide), e₁]
  · rw [o O₆ (by decide) (by decide), o O₅ (by decide) (by decide), o O₄ (by decide) (by decide),
      o O₃ (by decide) (by decide), e₂, o O₁ (by decide) (by decide)]
  · rw [o O₆ (by decide) (by decide), o O₅ (by decide) (by decide), o O₄ (by decide) (by decide), e₃,
      o O₂ (by decide) (by decide), o O₁ (by decide) (by decide)]
  · rw [o O₆ (by decide) (by decide), o O₅ (by decide) (by decide), e₄]
  · rw [o O₆ (by decide) (by decide), e₅]

/-- The slots `sum` writes. -/
abbrev sumW : List Nat := [T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP, RX, RY, RZ]

/-- The slots of the addition. -/
abbrev sumSl : List Nat := [AP, B3P, T0, T1, T2, T3, T4, T5, DX, DY, DZ, UX, UY, UZ, RX, RY, RZ]

/-- The slots it reads. -/
abbrev sumR : List Nat := [AP, B3P, UX, UY, UZ, RX, RY, RZ]

theorem sum_eq (c : Cfg) : Impl.Ecdsa.Verify.X86_64.Cfg.sum c =
    .seq (fprogB c.MP' (rcb c.rcbSlots (c.pt UX UY UZ) (c.pt RX RY RZ) (c.pt DX DY DZ)))
      (.block (copy c.n (c.sl RX) (c.sl DX) ++ (copy c.n (c.sl RY) (c.sl DY) ++
        copy c.n (c.sl RZ) (c.sl DZ)))) := by
  simp only [Impl.Ecdsa.Verify.X86_64.Cfg.sum, List.append_assoc]

/-- `R = U + R`, by the complete addition. -/
theorem sum_ok (hc : BaseCfgOk c) {s : State} {base : Addr} (hs : Scr s base size)
    (hM : ModOkW c.MP' size c.C.p s.mem base) (hlt : ∀ i ∈ sumR, sv c base s i < c.C.p) :
    WP isa (Impl.Ecdsa.Verify.X86_64.Cfg.sum c).inline s fun s' =>
      Scr s' base size ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ Unch base (slW c sumW) s.mem s'.mem ∧
      ModOkW c.MP' size c.C.p s'.mem base ∧
      sv c base s' RX < c.C.p ∧ sv c base s' RZ < c.C.p ∧
      (tmv c.C c.n base s' (c.sl RX), tmv c.C c.n base s' (c.sl RY), tmv c.C c.n base s' (c.sl RZ)) =
        rcbAdd (tmv c.C c.n base s (c.sl AP)) (tmv c.C c.n base s (c.sl B3P))
          (tmv c.C c.n base s (c.sl UX)) (tmv c.C c.n base s (c.sl UY)) (tmv c.C c.n base s (c.sl UZ))
          (tmv c.C c.n base s (c.sl RX)) (tmv c.C c.n base s (c.sl RY)) (tmv c.C c.n base s (c.sl RZ)) := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hs.nowrap
  obtain hpR := unitMod_pow_two hc.p_odd (64 * c.n)
  obtain hL : Lay c.MP' size (· ∈ sumSl.map c.sl) := lay_map hc rfl rfl rfl (by decide)
  obtain hA : RcbApart c.rcbSlots (c.pt UX UY UZ) (c.pt RX RY RZ) (c.pt DX DY DZ) :=
    rcbApart_of h0 (lw := [T0, T1, T2, T3, T4, T5, DX, DY, DZ]) (lr := sumR) rfl rfl (by decide)
      (by decide)
  obtain hI : Inv c.MP' base size c.C.p (· ∈ sumSl.map c.sl) (sumR.map c.sl)
      (fun x => toM c.C.p (2 ^ (64 * c.n)) (wordsVal s.mem base x c.n)) s := by
    refine ⟨hs, hM, fun x hx => ?_, fun x hx => ?_, fun _ _ => rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      obtain sub : ∀ i ∈ sumR, i ∈ sumSl := by decide
      exact List.mem_map_of_mem (sub i hi)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact hlt i hi
  rw [sum_eq]
  simp only [Code.inline]
  refine WP.seq ((WP.mono (rcb_ok hL hpR hA (fun x hx => ?_) hI (fun x hx => hx))
    fun s₁ ⟨k₁, I₁, t₁, _⟩ => ?_))
  · rw [show rcbW c.rcbSlots (c.pt DX DY DZ) ++ rcbR c.rcbSlots (c.pt UX UY UZ) (c.pt RX RY RZ) =
      ([T0, T1, T2, T3, T4, T5, DX, DY, DZ] ++ sumR).map c.sl from rfl] at hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    obtain sub : ∀ i ∈ [T0, T1, T2, T3, T4, T5, DX, DY, DZ] ++ sumR, i ∈ sumSl := by decide
    exact List.mem_map_of_mem (sub i hi)
  obtain hs₁ := k₁.scr hs
  obtain hD : ∀ i ∈ [DX, DY, DZ], c.sl i ∈ rcbW c.rcbSlots (c.pt DX DY DZ) ++ sumR.map c.sl := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> simp [rcbW, Cfg.pt]
  rw [WP.block_append_iff]
  refine WP.mono (copySl_ok hc hs₁ (o := RX) (a := DX) (by decide) (by decide) (by decide))
    fun s₂ ⟨e₂, k₂, O₂⟩ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (copySl_ok hc hs₂ (o := RY) (a := DY) (by decide) (by decide) (by decide))
    fun s₃ ⟨e₃, k₃, O₃⟩ => ?_
  obtain hs₃ := hs₂.of_keepRegs k₃ (by decide)
  refine WP.mono (copySl_ok hc hs₃ (o := RZ) (a := DZ) (by decide) (by decide) (by decide))
    fun s₄ ⟨e₄, k₄, O₄⟩ => ?_
  obtain o : ∀ {s s' : State} {j i : Nat}, Outside base (c.sl j) (8 * c.n) s.mem s'.mem → i < 45 → i ≠ j →
      sv c base s' i = sv c base s i := fun O hi hij => sv_out O h7 hn hi hij
  obtain x₄ : sv c base s₄ RX = sv c base s₁ DX := by
    rw [o O₄ (by decide) (by decide), o O₃ (by decide) (by decide), e₂]
  obtain y₄ : sv c base s₄ RY = sv c base s₁ DY := by
    rw [o O₄ (by decide) (by decide), e₃, o O₂ (by decide) (by decide)]
  obtain z₄ : sv c base s₄ RZ = sv c base s₁ DZ := by
    rw [e₄, o O₃ (by decide) (by decide), o O₂ (by decide) (by decide)]
  obtain U₄ : Unch base (slW c sumW) s.mem s₄.mem := by
    have := (k₁.unch.trans (O₂.unch.trans (O₃.unch.trans O₄.unch)))
    refine this.mono fun w hw => ?_
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hw
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rcases hw with (⟨y, hy, rfl⟩ | hw) | hw | hw | hw
    · simp only [rcbW, Cfg.rcbSlots, Cfg.pt, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [MP'_n]
    all_goals (subst hw; simp [MP'_n, MP'_tmp])
  refine ⟨hs₃.of_keepRegs k₄ (by decide), by rw [k₄.rd, k₃.rd, k₂.rd, k₁.rd],
    by rw [k₄.wr, k₃.wr, k₂.wr, k₁.wr], U₄, ?_, ?_, ?_, ?_⟩
  · refine ⟨hM.n0, hM.mo, hM.tmp, hM.sep, ?_, hM.inv, hM.red⟩
    rw [U₄.wordsVal (fun w hw => ?_) (by have := hM.mo; omega_arith)]
    · exact hM.val
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      obtain ne : ∀ i ∈ sumW, MP ≠ i := by decide
      exact sl_apart c (ne i hi)
  · rw [x₄]; exact I₁.lt _ (hD DX (by simp))
  · rw [z₄]; exact I₁.lt _ (hD DZ (by simp))
  · have vx := I₁.val _ (hD DX (by simp))
    obtain vy := I₁.val _ (hD DY (by simp))
    obtain vz := I₁.val _ (hD DZ (by simp))
    show (toM _ _ (sv c base s₄ RX), toM _ _ (sv c base s₄ RY), toM _ _ (sv c base s₄ RZ)) = _
    rw [x₄, y₄, z₄]
    simpa only [MP'_n, tmv, sv, Impl.Ecdsa.X86_64.Cfg.rcbSlots, Impl.Ecdsa.X86_64.Cfg.pt] using
      (congr (congrArg Prod.mk vx) (congr (congrArg Prod.mk vy) vz)).trans t₁

/-! ## `[v]Q` -/

/-- The slots `mulV` may write, in either case. -/
abbrev vI : List Nat := BP :: (otherI ++ tblI ++ [TMP])

/-- What `mulV` writes: for up to nine words, `BP` and the window method's
areas and slots; for more, the table of bits and the ladder's slots. -/
def vW (c : Cfg) : List (Nat × Nat) :=
  if c.n ≤ 9 ∧ c.windows = true then winX c ++ slW c vI
  else [(bitsAt c.n 0, 64 * c.n)] ++ slW c [RX, RY, RZ, T0, T1, T2, T3, T4, T5, DX, DY, DZ, T0, T1, T2,
    T3, T4, T5, TX, TY, TZ, TMP]

theorem fixedOk_vW : FixedOk c (vW c) := by
  unfold vW; split
  · exact fixedOk_winX.append (fixedOk_slW (by decide))
  · exact (fixedOk_tbl 0).append (fixedOk_slW (by decide))

/-- A numbered slot below the tables not in `vI` is apart from what `mulV`
writes. -/
theorem apart_vW {i : Nat} (hi : i < 45) (hl : i ∉ vI) :
    ∀ w ∈ vW c, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := by
  unfold vW; split
  · exact apart_append (apart_winX hi) (apart_slW hl)
  · have sub : ∀ j ∈ [RX, RY, RZ, T0, T1, T2, T3, T4, T5, DX, DY, DZ, T0, T1, T2, T3, T4, T5, TX, TY, TZ,
        TMP], j ∈ vI := by decide
    exact apart_append (apart_tbl hi 0 (.inl fun h => hl (h ▸ by decide))) (apart_slW fun h => hl (sub _ h))

/-- What `mulV` writes is in the working space. -/
theorem vW_le (h7 : c.n < 10) : ∀ w ∈ vW c, w.1 + w.2 ≤ size := by
  unfold vW; split
  · rename_i h9
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · simp only [winX, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · show c.sl WK + 16 * c.n ≤ size
        have := sl_le_win c h9.1 (i := WK + 1) (by decide)
        simp (disch := sl_ne) only [sl_eq] at this ⊢; rw [Nat.mul_add] at this; omega_arith
      · show c.sl WB + 80 * c.n ≤ size
        have := sl_le_win c h9.1 (i := WB + 9) (by decide)
        simp (disch := sl_ne) only [sl_eq] at this ⊢; rw [Nat.mul_add] at this; omega_arith
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      obtain lt : ∀ i ∈ vI, i < 108 := by decide
      exact sl_le_win c h9.1 (lt i hi)
  · intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · rw [List.mem_singleton.mp hw]; have := bitsAt_le c h7 (j := 0) (by decide); exact this
    · exact slW_le84 h7 (by decide) w hw

/-- What `mulV` leaves: `R` represents `[k]P`. -/
structure VMulPost (c : Cfg) (base : Addr) (P : Point c.C) (k : Nat) (s s' : State) : Prop where
  scr : Scr s' base size
  keep : KeepRegs (powClob c.n) s s'
  unch : Unch base (vW c) s.mem s'.mem
  mod : ModOkW c.MP' size c.C.p s'.mem base
  lt : ∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base x c.n < c.C.p
  q : Rep c.C (tmv c.C c.n base s' (c.sl RX)) (tmv c.C c.n base s' (c.sl RY))
    (tmv c.C c.n base s' (c.sl RZ)) (mul k P)

/-- After `[u]G + [v]P`: `R` holds the complete addition of representatives
of `[u]G` and `[v]P`. -/
structure Pts (c : Cfg) (s₀ : State) (base : Addr) (g : Reg → BitVec 64) (u v : Nat) (P : Point c.C)
    (s : State) : Prop where
  scr : Scr s base size
  wr : s.wr = s₀.wr
  rd : s.rd = s₀.rd
  fixed : Fixed c base g s.mem
  k : sv c base s K = sigR c s₀
  flag : word s.mem base (c.sl FLAG) =
    mask (KeyOk c s₀ ∧ (0 < sigR c s₀ ∧ sigR c s₀ < c.C.n) ∧ (0 < sigS c s₀ ∧ sigS c s₀ < c.C.n))
  rm_lt : sv c base s RM' < c.C.n
  rm : toM c.C.n (2 ^ (64 * c.n)) (sv c base s RM') = Fin.ofNat c.C.n (sigR c s₀)
  rx_lt : sv c base s RX < c.C.p
  rz_lt : sv c base s RZ < c.C.p
  pt : ∃ X1 Y1 Z1 X2 Y2 Z2 : Fe c.C, Rep c.C X1 Y1 Z1 (mul u (G c.C)) ∧ Rep c.C X2 Y2 Z2 (mul v P) ∧
    (tmv c.C c.n base s (c.sl RX), tmv c.C c.n base s (c.sl RY), tmv c.C c.n base s (c.sl RZ)) =
      rcbAdd (Fin.ofNat c.C.p c.C.a) (Fin.ofNat c.C.p (3 * c.C.b)) X1 Y1 Z1 X2 Y2 Z2
  unch : Unch base [(0, size)] s₀.mem s.mem

theorem points_eq (hm : c.mul = none) : Impl.Ecdsa.Verify.X86_64.Cfg.points c =
    .seq (bits (c.sl U) (bitsAt c.n 0) (8 * c.n)) (.seq (c.gMul c.pubVerify)
      (.seq (.block (Impl.Ecdsa.Verify.X86_64.Cfg.save c)) (.seq (Impl.Ecdsa.Verify.X86_64.Cfg.mulV c)
        (Impl.Ecdsa.Verify.X86_64.Cfg.sum c)))) := by
  unfold Impl.Ecdsa.Verify.X86_64.Cfg.points; rw [hm]

/-- The slots `[u]G`, `save` and the sum write (`vW` has `mulV`'s). -/
abbrev ptsW : List Nat :=
  [RX, RY, RZ, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TX, TY, TZ, PT, TMP, UX, UY, UZ, EM]

/-- The complete addition is symmetric in its two points. -/
theorem rcbAdd_comm {F : Type _} [Lean.Grind.CommRing F] (a b3 X1 Y1 Z1 X2 Y2 Z2 : F) :
    rcbAdd a b3 X1 Y1 Z1 X2 Y2 Z2 = rcbAdd a b3 X2 Y2 Z2 X1 Y1 Z1 := by
  simp only [rcbAdd, Prod.mk.injEq]
  exact ⟨by grind, by grind, by grind⟩

/-- The slots `sumC` writes. -/
abbrev sumCW : List Nat := [TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP, RX, RY, RZ]

/-- The slots of its addition. -/
abbrev sumCSl : List Nat := [AP, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, RX, RY, RZ, TX, TY, TZ]

/-- The slots the addition reads. -/
abbrev sumCR : List Nat := [AP, PT, RX, RY, RZ, TX, TY, TZ]

/-- `R = U + R`, by `sumC`: `U` to `T`, `3 b R mod p` to `PT`, the complete
addition `D = R + T` (`rcb_ok`), whose sum is that of `U` and `R`
(`rcbAdd_comm`), and `D` to `R`. -/
theorem sumC_ok (hc : BaseCfgOk c) {s : State} {base : Addr} {g : Reg → BitVec 64} (hs : Scr s base size)
    (F : Fixed c base g s.mem) (hnc : Mont.callOf c.MP' = none)
    (hlt : ∀ i ∈ [UX, UY, UZ, RX, RY, RZ], sv c base s i < c.C.p) :
    WP isa (Impl.Ecdsa.Verify.X86_64.Cfg.sumC c).inline s fun s' =>
      Scr s' base size ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ Unch base (slW c sumCW) s.mem s'.mem ∧
      sv c base s' RX < c.C.p ∧ sv c base s' RZ < c.C.p ∧
      (tmv c.C c.n base s' (c.sl RX), tmv c.C c.n base s' (c.sl RY), tmv c.C c.n base s' (c.sl RZ)) =
        rcbAdd (Fin.ofNat c.C.p c.C.a) (Fin.ofNat c.C.p (3 * c.C.b))
          (tmv c.C c.n base s (c.sl UX)) (tmv c.C c.n base s (c.sl UY)) (tmv c.C c.n base s (c.sl UZ))
          (tmv c.C c.n base s (c.sl RX)) (tmv c.C c.n base s (c.sl RY)) (tmv c.C c.n base s (c.sl RZ)) := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hs.nowrap
  obtain hpR := unitMod_pow_two hc.p_odd (64 * c.n)
  have hp3 := hc.p_ge
  have hp := hc.p_lt
  obtain hmont : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ (by omega_arith)
  obtain o : ∀ {s s' : State} {j i : Nat}, Outside base (c.sl j) (8 * c.n) s.mem s'.mem → i < 45 → i ≠ j →
      sv c base s' i = sv c base s i := fun O hi hij => sv_out O h7 hn hi hij
  simp only [Impl.Ecdsa.Verify.X86_64.Cfg.sumC, Code.inline, List.append_assoc]
  -- `T = U`, `PT = 3 b R mod p`.
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (copySl_ok hc hs (o := TX) (a := UX) (by decide) (by decide) (by decide))
    fun s₁ ⟨e₁, k₁, O₁⟩ => ?_
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (copySl_ok hc hs₁ (o := TY) (a := UY) (by decide) (by decide) (by decide))
    fun s₂ ⟨e₂, k₂, O₂⟩ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (copySl_ok hc hs₂ (o := TZ) (a := UZ) (by decide) (by decide) (by decide))
    fun s₃ ⟨e₃, k₃, O₃⟩ => ?_
  obtain hs₃ := hs₂.of_keepRegs k₃ (by decide)
  refine WP.mono (setSl_ok hc hs₃ (o := PT) (x := c.mont (3 * c.C.b)) (by decide)
    (by have := hmont (3 * c.C.b); omega_arith)) fun s₄ ⟨e₄, k₄, O₄⟩ => ?_
  obtain hs₄ := hs₃.of_keepRegs k₄ (by decide)
  obtain U₄ : Unch base (slW c [TX, TY, TZ, PT]) s.mem s₄.mem := by
    have := O₁.unch.trans (O₂.unch.trans (O₃.unch.trans O₄.unch))
    exact this.mono fun w hw => by simpa using hw
  obtain F₄ := F.unch h7 hn (fixedOk_slW (by decide)) U₄
  obtain w₄ : ∀ {i}, i < 45 → i ∉ [TX, TY, TZ, PT] → sv c base s₄ i = sv c base s i := fun hi hl =>
    sv_unch U₄ h7 hn hi (apart_slW hl)
  obtain tx₄ : sv c base s₄ TX = sv c base s UX := by
    rw [o O₄ (by decide) (by decide), o O₃ (by decide) (by decide), o O₂ (by decide) (by decide), e₁]
  obtain ty₄ : sv c base s₄ TY = sv c base s UY := by
    rw [o O₄ (by decide) (by decide), o O₃ (by decide) (by decide), e₂, o O₁ (by decide) (by decide)]
  obtain tz₄ : sv c base s₄ TZ = sv c base s UZ := by
    rw [o O₄ (by decide) (by decide), e₃, o O₂ (by decide) (by decide), o O₁ (by decide) (by decide)]
  -- The addition, `D = R + T`.
  refine WP.seq ?_
  unfold Impl.Ecdsa.X86_64.Cfg.addComplete
  rw [addMod_eq hc.mp_fn, ← Code.inline_of_noCalls (fprogB_noCalls hc.mp_fn hnc _)]
  obtain hL : Lay c.MP' size (· ∈ sumCSl.map c.sl) := lay_map hc rfl rfl rfl (by decide)
  obtain hA : RcbApart { c.rcbSlots with b3 := c.sl PT } (c.pt RX RY RZ) (c.pt TX TY TZ) (c.pt DX DY DZ) :=
    rcbApart_of h0 (lw := [T0, T1, T2, T3, T4, T5, DX, DY, DZ]) (lr := sumCR) rfl rfl (by decide)
      (by decide)
  obtain hI : Inv c.MP' base size c.C.p (· ∈ sumCSl.map c.sl) (sumCR.map c.sl)
      (fun x => toM c.C.p (2 ^ (64 * c.n)) (wordsVal s₄.mem base x c.n)) s₄ := by
    refine ⟨hs₄, modP_of hc F₄.mp, fun x hx => ?_, fun x hx => ?_, fun _ _ => rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      obtain sub : ∀ i ∈ sumCR, i ∈ sumCSl := by decide
      exact List.mem_map_of_mem (sub i hi)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      show sv c base s₄ i < c.C.p
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact lt_of_eq_of_lt F₄.ap (hmont _)
      · rw [e₄]; exact hmont _
      · rw [w₄ (by decide) (by decide)]; exact hlt _ (by simp)
      · rw [w₄ (by decide) (by decide)]; exact hlt _ (by simp)
      · rw [w₄ (by decide) (by decide)]; exact hlt _ (by simp)
      · rw [tx₄]; exact hlt _ (by simp)
      · rw [ty₄]; exact hlt _ (by simp)
      · rw [tz₄]; exact hlt _ (by simp)
  refine WP.mono (rcb_ok hL hpR hA (fun x hx => ?_) hI (fun x hx => hx)) fun s₅ ⟨k₅, I₅, t₅, _⟩ => ?_
  · rw [show rcbW { c.rcbSlots with b3 := c.sl PT } (c.pt DX DY DZ) ++
        rcbR { c.rcbSlots with b3 := c.sl PT } (c.pt RX RY RZ) (c.pt TX TY TZ) =
      ([T0, T1, T2, T3, T4, T5, DX, DY, DZ] ++ sumCR).map c.sl from rfl] at hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    obtain sub : ∀ i ∈ [T0, T1, T2, T3, T4, T5, DX, DY, DZ] ++ sumCR, i ∈ sumCSl := by decide
    exact List.mem_map_of_mem (sub i hi)
  obtain hs₅ := k₅.scr hs₄
  obtain hD : ∀ i ∈ [DX, DY, DZ], c.sl i ∈ rcbW { c.rcbSlots with b3 := c.sl PT } (c.pt DX DY DZ) ++
      sumCR.map c.sl := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> simp [rcbW, Cfg.pt]
  -- `R = D`.
  rw [WP.block_append_iff]
  refine WP.mono (copySl_ok hc hs₅ (o := RX) (a := DX) (by decide) (by decide) (by decide))
    fun s₆ ⟨e₆, k₆, O₆⟩ => ?_
  obtain hs₆ := hs₅.of_keepRegs k₆ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (copySl_ok hc hs₆ (o := RY) (a := DY) (by decide) (by decide) (by decide))
    fun s₇ ⟨e₇, k₇, O₇⟩ => ?_
  obtain hs₇ := hs₆.of_keepRegs k₇ (by decide)
  refine WP.mono (copySl_ok hc hs₇ (o := RZ) (a := DZ) (by decide) (by decide) (by decide))
    fun s₈ ⟨e₈, k₈, O₈⟩ => ?_
  obtain x₈ : sv c base s₈ RX = sv c base s₅ DX := by
    rw [o O₈ (by decide) (by decide), o O₇ (by decide) (by decide), e₆]
  obtain y₈ : sv c base s₈ RY = sv c base s₅ DY := by
    rw [o O₈ (by decide) (by decide), e₇, o O₆ (by decide) (by decide)]
  obtain z₈ : sv c base s₈ RZ = sv c base s₅ DZ := by
    rw [e₈, o O₇ (by decide) (by decide), o O₆ (by decide) (by decide)]
  obtain U₈ : Unch base (slW c sumCW) s.mem s₈.mem := by
    have := U₄.trans (k₅.unch.trans (O₆.unch.trans (O₇.unch.trans O₈.unch)))
    refine this.mono fun w hw => ?_
    simp only [slW, rcbW, Impl.Ecdsa.X86_64.Cfg.rcbSlots, Impl.Ecdsa.X86_64.Cfg.pt, Impl.Ecdsa.X86_64.Cfg.MP',
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hw ⊢
    rcases hw with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]
  obtain tv : ∀ {i j}, sv c base s₄ i = sv c base s j →
      toM c.C.p (2 ^ (64 * c.n)) (wordsVal s₄.mem base (c.sl i) c.n) = tmv c.C c.n base s (c.sl j) :=
    fun e => by show toM _ _ (sv c base s₄ _) = toM _ _ (sv c base s _); rw [e]
  refine ⟨hs₇.of_keepRegs k₈ (by decide), by rw [k₈.rd, k₇.rd, k₆.rd, k₅.rd, k₄.rd, k₃.rd, k₂.rd, k₁.rd],
    by rw [k₈.wr, k₇.wr, k₆.wr, k₅.wr, k₄.wr, k₃.wr, k₂.wr, k₁.wr], U₈, ?_, ?_, ?_⟩
  · rw [x₈]; exact I₅.lt _ (hD DX (by simp))
  · rw [z₈]; exact I₅.lt _ (hD DZ (by simp))
  · have vx := I₅.val _ (hD DX (by simp))
    obtain vy := I₅.val _ (hD DY (by simp))
    obtain vz := I₅.val _ (hD DZ (by simp))
    show (toM _ _ (sv c base s₈ RX), toM _ _ (sv c base s₈ RY), toM _ _ (sv c base s₈ RZ)) = _
    rw [x₈, y₈, z₈]
    refine ((congr (congrArg Prod.mk vx) (congr (congrArg Prod.mk vy) vz)).trans t₅).trans ?_
    rw [rcbAdd_comm]
    simp only [Impl.Ecdsa.X86_64.Cfg.rcbSlots, Impl.Ecdsa.X86_64.Cfg.pt]
    rw [show toM c.C.p (2 ^ (64 * c.n)) (wordsVal s₄.mem base (c.sl AP) c.n) = Fin.ofNat c.C.p c.C.a by
        rw [F₄.ap]; exact toM_cmont hc _,
      show toM c.C.p (2 ^ (64 * c.n)) (wordsVal s₄.mem base (c.sl PT) c.n) = Fin.ofNat c.C.p (3 * c.C.b) by
        rw [show wordsVal s₄.mem base (c.sl PT) c.n = c.mont (3 * c.C.b) from e₄]; exact toM_cmont hc _,
      tv tx₄, tv ty₄, tv tz₄, tv (w₄ (i := RX) (by decide) (by decide)),
      tv (w₄ (i := RY) (by decide) (by decide)), tv (w₄ (i := RZ) (by decide) (by decide))]

/-! ## By `vg_<curve>_mul`, a call or its code -/

/-- The slots the calls of `vg_<curve>_mul` and what is around them write. -/
abbrev ptsMW : List Nat :=
  [D, K, RX, RY, RZ, ACC, PT, EM, TX, TY, TZ, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP, UX, UY, UZ]

/-- Those slots and the table of bits. -/
abbrev ptsMWr (c : Cfg) : List (Nat × Nat) := slW c ptsMW ++ [(bitsAt c.n 0, 64 * c.n + 8)]

/-- `R = U + R`, by `sumM`. -/
theorem sumM_ok (hc : BaseCfgOk c) {s : State} {base : Addr} {g : Reg → BitVec 64} (hs : Scr s base size)
    (F : Fixed c base g s.mem) (hM : ModOkW c.MP' size c.C.p s.mem base)
    (hnca : c.mulAdd = true → Mont.callOf c.MP' = none)
    (hlt : ∀ i ∈ sumR, sv c base s i < c.C.p) :
    WP isa (Impl.Ecdsa.Verify.X86_64.Cfg.sumM c).inline s fun s' =>
      Scr s' base size ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ Unch base (slW c sumCW) s.mem s'.mem ∧
      True ∧
      sv c base s' RX < c.C.p ∧ sv c base s' RZ < c.C.p ∧
      (tmv c.C c.n base s' (c.sl RX), tmv c.C c.n base s' (c.sl RY), tmv c.C c.n base s' (c.sl RZ)) =
        rcbAdd (tmv c.C c.n base s (c.sl AP)) (tmv c.C c.n base s (c.sl B3P))
          (tmv c.C c.n base s (c.sl UX)) (tmv c.C c.n base s (c.sl UY)) (tmv c.C c.n base s (c.sl UZ))
          (tmv c.C c.n base s (c.sl RX)) (tmv c.C c.n base s (c.sl RY)) (tmv c.C c.n base s (c.sl RZ)) := by
  unfold Impl.Ecdsa.Verify.X86_64.Cfg.sumM
  cases hma : c.mulAdd
  · refine WP.mono (sum_ok hc hs hM hlt) fun s' ⟨a, b, d, U, _, e⟩ =>
      ⟨a, b, d, U.mono fun w hw => List.map_subset _ (by decide) hw, trivial, e⟩
  · refine WP.mono (sumC_ok hc hs F (hnca hma) fun i hi => hlt i (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
      rcases hi with h | h | h | h | h | h <;> simp [h])) fun s' ⟨a, b, d, U, e₁, e₂, e₃⟩ =>
      ⟨a, b, d, U, trivial, e₁, e₂, e₃.trans ?_⟩
    rw [show tmv c.C c.n base s (c.sl AP) = Fin.ofNat c.C.p c.C.a by
        show toM _ _ (wordsVal s.mem base (c.sl AP) c.n) = _; rw [F.ap]; exact toM_cmont hc _,
      show tmv c.C c.n base s (c.sl B3P) = Fin.ofNat c.C.p (3 * c.C.b) by
        show toM _ _ (wordsVal s.mem base (c.sl B3P) c.n) = _; rw [F.b3p]; exact toM_cmont hc _]

theorem points_eqM {C : Impl.Weierstrass.Mul.Curve} (hm : c.mul = some C) :
    Impl.Ecdsa.Verify.X86_64.Cfg.points c =
    .seq (.block (copy c.n (c.sl D) (c.sl K) ++ copy c.n (c.sl K) (c.sl U) ++
      copy c.n (c.sl RX) (c.sl GX) ++ copy c.n (c.sl RY) (c.sl GY)))
    (.seq (c.mulRun C) (.seq (.block (Impl.Ecdsa.Verify.X86_64.Cfg.save c))
    (.seq (.block (copy c.n (c.sl K) (c.sl V) ++ copy c.n (c.sl RX) (c.sl PX) ++
      copy c.n (c.sl RY) (c.sl PY)))
    (.seq (c.mulRun C) (.seq (Impl.Ecdsa.Verify.X86_64.Cfg.sumM c)
      (.block (copy c.n (c.sl K) (c.sl D)))))))) := by
  unfold Impl.Ecdsa.Verify.X86_64.Cfg.points; rw [hm]

/-- `[u]G + [v]Q`, into `R`, by calls of `vg_<curve>_mul`: `r` is kept in
`D` while `K` holds `u`, then `v`. -/
theorem pointsM_ok {C : Impl.Weierstrass.Mul.Curve} (hm : c.mul = some C) (h4 : c.n = 4 ∨ c.n = 6 ∨ c.n = 8 ∨ c.n = 5)
    (hnc : c.mulAdd = false → c.mulFn.noCalls = true)
    (hnca : c.mulAdd = true → Mont.callOf c.MP' = none) (hc : BaseCfgOk c) (hC : Law c.C) {s₀ : State} {base : Addr}
    {g : Reg → BitVec 64} {s : State} (hM : Mid c s₀ base g s)
    {P : Point c.C} (hP : onCurve c.C P = true)
    (hrep : Rep c.C (tmv c.C c.n base s (c.sl PX)) (tmv c.C c.n base s (c.sl PY))
      (tmv c.C c.n base s (c.sl ONEP)) P) {rest : Prog isa} {Q : State → Prop}
    (h : ∀ s', Pts c s₀ base g (sv c base s U) (sv c base s V) P s' → WP isa rest s' Q) :
    WP isa (.seq (Impl.Ecdsa.Verify.X86_64.Cfg.points c).inline rest) s Q := by
  have h7 := hc.n10
  have hn := hM.scr.nowrap
  have hp3 := hc.p_ge
  have F := hM.fixed
  obtain hmont : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ (by omega_arith)
  obtain o : ∀ {s s' : State} {j i : Nat}, Outside base (c.sl j) (8 * c.n) s.mem s'.mem → i < 45 → i ≠ j →
      sv c base s' i = sv c base s i := fun O hi hij => sv_out O h7 hn hi hij
  -- Everything written, as one list.
  obtain cl : ∀ {l : List Nat}, (∀ i ∈ l, i ∈ ptsMW) → ∀ {m m' : Mem}, Unch base (slW c l) m m' →
      Unch base (ptsMWr c) m m' := fun hl _ _ U => U.cover fun w hw =>
    ⟨w, List.mem_append_left _ (List.map_subset _ (fun i hi => hl i hi) hw), Nat.le_refl _, Nat.le_refl _⟩
  obtain c1 : ∀ {j : Nat}, j ∈ ptsMW → ∀ {m m' : Mem}, Outside base (c.sl j) (8 * c.n) m m' →
      Unch base (ptsMWr c) m m' := fun {j} hj _ _ O => cl (l := [j]) (by simpa using hj) O.unch
  obtain cm : ∀ {m m' : Mem}, Unch base (mulWA c) m m' → Unch base (ptsMWr c) m m' := fun U => U.cover fun w hw => by
    refine ⟨w, ?_, Nat.le_refl _, Nat.le_refl _⟩
    rcases List.mem_append.mp hw with hw | hw
    · exact List.mem_append_left _ (List.map_subset _ (by decide) hw)
    · exact List.mem_append_right _ hw
  obtain tr : ∀ {m₁ m₂ m₃ : Mem}, Unch base (ptsMWr c) m₁ m₂ → Unch base (ptsMWr c) m₂ m₃ →
      Unch base (ptsMWr c) m₁ m₃ :=
    fun U₁ U₂ => (U₁.trans U₂).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw <;> exact hw
  obtain apW : ∀ {i}, i < 45 → i ∉ ptsMW → ∀ w ∈ ptsMWr c, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i :=
    fun hi hl => apart_append (apart_slW hl) fun w hw => by
      rw [List.mem_singleton.mp hw]
      exact Or.inl (sl_below_bits c hi 0 0 (.inl fun h => hl (by subst h; decide)))
  obtain fW : FixedOk c (ptsMWr c) := (fixedOk_slW (by decide)).append fun w hw => by
    rw [List.mem_singleton.mp hw]
    exact Or.inr (Nat.le_trans (Nat.le_add_right _ _) (sl_below_bits c (i := 12) (by decide) 0 0))
  obtain vW' : ∀ {m'}, Unch base (ptsMWr c) s.mem m' → ∀ {i}, i < 45 → i ∉ ptsMW →
      wordsVal m' base (c.sl i) c.n = sv c base s i := fun {_} U {_} hi hl => sv_unch U h7 hn hi (apW hi hl)
  obtain apM : ∀ {i}, i < 45 →
      i ∉ [RX, RY, RZ, ACC, PT, EM, TX, TY, TZ, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] →
      ∀ w ∈ mulWA c, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := fun hi hl w hw => by
    rcases List.mem_append.mp hw with hw | hw
    · exact apart_slW hl w hw
    · exact apart_bits_slW hi (l := []) (by simp) w (List.mem_append_left _ hw)
  rw [points_eqM hm]
  show WP isa (.seq (.seq (.block (copy c.n (c.sl D) (c.sl K) ++ copy c.n (c.sl K) (c.sl U) ++
      copy c.n (c.sl RX) (c.sl GX) ++ copy c.n (c.sl RY) (c.sl GY)))
    (.seq (c.mulRun C).inline (.seq (.block (Impl.Ecdsa.Verify.X86_64.Cfg.save c))
    (.seq (.block (copy c.n (c.sl K) (c.sl V) ++ copy c.n (c.sl RX) (c.sl PX) ++
      copy c.n (c.sl RY) (c.sl PY)))
    (.seq (c.mulRun C).inline (.seq (Impl.Ecdsa.Verify.X86_64.Cfg.sumM c).inline
      (.block (copy c.n (c.sl K) (c.sl D))))))))) rest) s Q
  refine WP.seq (WP.seq ?_)
  -- `r` to `D`, `u` to `K`, `G` to `R`.
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (copySl_ok hc hM.scr (o := D) (a := K) (by decide) (by decide) (by decide))
    fun s₁ ⟨e₁, k₁, O₁⟩ => ?_
  obtain hs₁ := hM.scr.of_keepRegs k₁ (by decide)
  refine WP.mono (copySl_ok hc hs₁ (o := K) (a := U) (by decide) (by decide) (by decide))
    fun s₂ ⟨e₂, k₂, O₂⟩ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  refine WP.mono (copySl_ok hc hs₂ (o := RX) (a := GX) (by decide) (by decide) (by decide))
    fun s₃ ⟨e₃, k₃, O₃⟩ => ?_
  obtain hs₃ := hs₂.of_keepRegs k₃ (by decide)
  refine WP.mono (copySl_ok hc hs₃ (o := RY) (a := GY) (by decide) (by decide) (by decide))
    fun s₄ ⟨e₄, k₄, O₄⟩ => ?_
  obtain hs₄ := hs₃.of_keepRegs k₄ (by decide)
  obtain U₂ : Unch base (ptsMWr c) s.mem s₂.mem := tr (c1 (by decide) O₁) (c1 (by decide) O₂)
  obtain U₃ := tr U₂ (c1 (by decide) O₃)
  obtain U₄ := tr U₃ (c1 (by decide) O₄)
  obtain F₄ := F.unch h7 hn fW U₄
  obtain rx₄ : sv c base s₄ RX = c.mont c.C.gx := by
    rw [o O₄ (by decide) (by decide), e₃]; exact (vW' U₂ (by decide) (by decide)).trans F.gx
  obtain ry₄ : sv c base s₄ RY = c.mont c.C.gy := e₄.trans ((vW' U₃ (by decide) (by decide)).trans F.gy)
  obtain ku₄ : sv c base s₄ K = sv c base s U := by
    rw [o O₄ (by decide) (by decide), o O₃ (by decide) (by decide), e₂, o O₁ (by decide) (by decide)]
  obtain kd₄ : sv c base s₄ D = sv c base s K := by
    rw [o O₄ (by decide) (by decide), o O₃ (by decide) (by decide), o O₂ (by decide) (by decide), e₁]
  obtain eG : ptQ c base s₄ = G c.C := by
    show Point.affine (toM _ _ (sv c base s₄ RX)) (toM _ _ (sv c base s₄ RY)) = Point.affine _ _
    rw [rx₄, ry₄, toM_cmont hc, toM_cmont hc]
  -- `[u]G`.
  refine WP.seq (WP.mono (mulRun_ok C hc h4 hnc hnca hC hs₄ F₄.mp F₄.zero F₄.onep F₄.ap F₄.b3p
    (lt_of_eq_of_lt rx₄ (hmont _)) (lt_of_eq_of_lt ry₄ (hmont _)) (by rw [eG]; exact hc.onG))
    fun s₅ ⟨K₅, U₅', M₅, L₅, R₅⟩ => ?_)
  rw [eG, ku₄] at R₅
  obtain hs₅ := hs₄.of_keepRegs K₅ (rdi_not_powClob _)
  obtain U₅ := tr U₄ (cm U₅')
  -- `U = [u]G`, `R = O`.
  refine WP.seq (WP.mono (save_ok hc hs₅) fun s₆ ⟨hs₆, k₆, U₆', ux₆, uy₆, uz₆, _⟩ => ?_)
  obtain U₆ := tr U₅ (cl (by decide) U₆')
  -- `v` to `K`, `P` to `R`.
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (copySl_ok hc hs₆ (o := K) (a := V) (by decide) (by decide) (by decide))
    fun s₇ ⟨e₇, k₇, O₇⟩ => ?_
  obtain hs₇ := hs₆.of_keepRegs k₇ (by decide)
  refine WP.mono (copySl_ok hc hs₇ (o := RX) (a := PX) (by decide) (by decide) (by decide))
    fun s₈ ⟨e₈, k₈, O₈⟩ => ?_
  obtain hs₈ := hs₇.of_keepRegs k₈ (by decide)
  refine WP.mono (copySl_ok hc hs₈ (o := RY) (a := PY) (by decide) (by decide) (by decide))
    fun s₉ ⟨e₉, k₉, O₉⟩ => ?_
  obtain hs₉ := hs₈.of_keepRegs k₉ (by decide)
  obtain U₇ := tr U₆ (c1 (by decide) O₇)
  obtain U₈ := tr U₇ (c1 (by decide) O₈)
  obtain U₉ := tr U₈ (c1 (by decide) O₉)
  obtain F₉ := F.unch h7 hn fW U₉
  obtain rx₉ : sv c base s₉ RX = sv c base s PX := by
    rw [o O₉ (by decide) (by decide), e₈]; exact vW' U₇ (by decide) (by decide)
  obtain ry₉ : sv c base s₉ RY = sv c base s PY := e₉.trans (vW' U₈ (by decide) (by decide))
  obtain kv₉ : sv c base s₉ K = sv c base s V := by
    rw [o O₉ (by decide) (by decide), o O₈ (by decide) (by decide), e₇]
    exact vW' U₆ (by decide) (by decide)
  obtain hz : tmv c.C c.n base s (c.sl ONEP) = 1 := by
    change toM _ _ (wordsVal s.mem base (c.sl ONEP) c.n) = 1
    rw [F.onep]; exact toM_one (unitMod_pow_two hc.p_odd _)
  obtain eP : ptQ c base s₉ = P := by
    obtain hrep₁ : Rep c.C (tmv c.C c.n base s (c.sl PX)) (tmv c.C c.n base s (c.sl PY)) 1 P := by
      rw [← hz]; exact hrep
    show Point.affine (toM _ _ (sv c base s₉ RX)) (toM _ _ (sv c base s₉ RY)) = _
    rw [rx₉, ry₉]; exact (Rep.eq_affine hC hrep₁).symm
  -- `[v]P`.
  refine WP.seq (WP.mono (mulRun_ok C hc h4 hnc hnca hC hs₉ F₉.mp F₉.zero F₉.onep F₉.ap F₉.b3p
    (by rw [rx₉]; exact hM.px_lt) (by rw [ry₉]; exact hM.py_lt) (by rw [eP]; exact hP))
    fun s₁₀ ⟨K₁₀, U₁₀', M₁₀, L₁₀, R₁₀⟩ => ?_)
  rw [eP, kv₉] at R₁₀
  obtain hs₁₀ := hs₉.of_keepRegs K₁₀ (rdi_not_powClob _)
  obtain U₁₀ := tr U₉ (cm U₁₀')
  obtain F₁₀ := F.unch h7 hn fW U₁₀
  obtain V₁₀ : Unch base (slW c [K, RX, RY] ++ mulWA c) s₆.mem s₁₀.mem := by
    have : Unch base (slW c [K, RX, RY]) s₆.mem s₉.mem := O₇.unch.trans (O₈.unch.trans O₉.unch)
    exact this.trans U₁₀'
  obtain u₁₀ : ∀ {i}, i ∈ [UX, UY, UZ] → sv c base s₁₀ i = sv c base s₆ i := fun {i} hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
      exact sv_unch V₁₀ h7 hn (by decide) (apart_append (apart_slW (by decide)) (apM (by decide) (by decide)))
  -- The sum.
  refine WP.seq (WP.mono (sumM_ok hc hs₁₀ F₁₀ M₁₀ hnca (fun i hi => ?_))
    fun s₁₁ ⟨hs₁₁, rd₁₁, wr₁₁, U₁₁', _, rx₁₁, rz₁₁, t₁₁⟩ => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lt_of_eq_of_lt F₁₀.ap (hmont _)
    · exact lt_of_eq_of_lt F₁₀.b3p (hmont _)
    · rw [u₁₀ (by decide), ux₆]; exact L₅ _ (List.mem_cons_self ..)
    · rw [u₁₀ (by decide), uy₆]; exact L₅ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · rw [u₁₀ (by decide), uz₆]
      exact L₅ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
    · exact L₁₀ _ (List.mem_cons_self ..)
    · exact L₁₀ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · exact L₁₀ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  obtain kd₁₁ : sv c base s₁₁ D = sv c base s K := by
    rw [← kd₄]
    refine (sv_unch U₁₁' h7 hn (by decide) (apart_slW (by decide))).trans ?_
    refine (sv_unch V₁₀ h7 hn (by decide)
      (apart_append (apart_slW (by decide)) (apM (by decide) (by decide)))).trans ?_
    refine (sv_unch U₆' h7 hn (by decide) (apart_slW (by decide))).trans ?_
    exact sv_unch U₅' h7 hn (by decide) (apM (by decide) (by decide))
  -- `r` back to `K`.
  refine WP.mono (copySl_ok hc hs₁₁ (o := K) (a := D) (by decide) (by decide) (by decide))
    fun s₁₂ ⟨e₁₂, k₁₂, O₁₂⟩ => h s₁₂ ?_
  obtain U₁₂ : Unch base (ptsMWr c) s.mem s₁₂.mem := tr (tr U₁₀ (cl (by decide) U₁₁')) (c1 (by decide) O₁₂)
  obtain tt : ∀ {i}, i < 45 → i ≠ K → tmv c.C c.n base s₁₂ (c.sl i) = tmv c.C c.n base s₁₁ (c.sl i) :=
    fun hi hik => by
      show toM _ _ (sv c base s₁₂ _) = toM _ _ (sv c base s₁₁ _)
      rw [o O₁₂ hi hik]
  obtain tu : ∀ {i j}, i ∈ [UX, UY, UZ] → sv c base s₆ i = sv c base s₅ j →
      tmv c.C c.n base s₁₀ (c.sl i) = tmv c.C c.n base s₅ (c.sl j) := fun hi e => by
    show toM _ _ (sv c base s₁₀ _) = toM _ _ (sv c base s₅ _)
    rw [u₁₀ hi, e]
  obtain ta : tmv c.C c.n base s₁₀ (c.sl AP) = Fin.ofNat c.C.p c.C.a := by
    show toM _ _ (wordsVal s₁₀.mem base (c.sl AP) c.n) = _
    rw [F₁₀.ap]; exact toM_cmont hc _
  obtain tb : tmv c.C c.n base s₁₀ (c.sl B3P) = Fin.ofNat c.C.p (3 * c.C.b) := by
    show toM _ _ (wordsVal s₁₀.mem base (c.sl B3P) c.n) = _
    rw [F₁₀.b3p]; exact toM_cmont hc _
  obtain rm₁₂ : sv c base s₁₂ RM' = sv c base s RM' := vW' U₁₂ (by decide) (by decide)
  refine ⟨hs₁₁.of_keepRegs k₁₂ (by decide),
    by rw [k₁₂.wr, wr₁₁, K₁₀.wr, k₉.wr, k₈.wr, k₇.wr, k₆.wr, K₅.wr, k₄.wr, k₃.wr, k₂.wr, k₁.wr, hM.wr],
    by rw [k₁₂.rd, rd₁₁, K₁₀.rd, k₉.rd, k₈.rd, k₇.rd, k₆.rd, K₅.rd, k₄.rd, k₃.rd, k₂.rd, k₁.rd, hM.rd],
    F.unch h7 hn fW U₁₂, by rw [e₁₂, kd₁₁, hM.k], ?_,
    by rw [rm₁₂]; exact hM.rm_lt, by rw [rm₁₂]; exact hM.rm,
    by rw [o O₁₂ (by decide) (by decide)]; exact rx₁₁, by rw [o O₁₂ (by decide) (by decide)]; exact rz₁₁,
    ⟨_, _, _, _, _, _, R₅, R₁₀, by
      rw [tt (by decide) (by decide), tt (by decide) (by decide), tt (by decide) (by decide), t₁₁, ta, tb,
        tu (by decide) ux₆, tu (by decide) uy₆, tu (by decide) uz₆]⟩, ?_⟩
  · rw [U₁₂.word (fun w hw => ?_) (by have := sl_le c h7 (i := FLAG) (by decide); omega_arith)]
    · exact hM.flag
    · exact (apW (i := FLAG) (by decide) (by decide)) w hw |>.elim
        (fun h => Or.inl (by omega_arith)) (fun h => Or.inr h)
  · refine unch_whole (hM.unch.trans U₁₂) fun w hw => ?_
    rcases List.mem_append.mp hw with hw | hw
    · rw [List.mem_singleton.mp hw]; exact Nat.le_of_eq (Nat.zero_add _)
    · rcases List.mem_append.mp hw with hw | hw
      · exact slW_le84 h7 (by decide) w hw
      · rw [List.mem_singleton.mp hw]; have := bitsAt_le_pad c h7 (j := 0) (by decide); dsimp only; omega_arith

end VG.Proof.Ecdsa.Verify.X86_64

end

end

/-!
# ECDSA verification on x86-64: `x` and the result

`tail_ok`: from what `points_ok` leaves, the signature's power gives
`Z^(p-2)`, and `final` computes `x = X Z^(p-2)` out of Montgomery's form,
`x R mod n` and `x R - r R mod n`, ands the masks of `Z ≠ 0` and of that
difference being zero (`x ≡ r` modulo `n`) into the flag, returns its low
bit and restores the callee-saved registers (`vfinish_ok`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdh.X86_64
open VG.Proof.X25519.X86_64 (Keeps)
open VG.Impl.Ecdsa.Verify.X86_64 (RM' XN W)

variable {c : Cfg}

theorem raxFlag_ok {s : State} {base : Addr} (hs : Scr s base size) {d : Nat} (hd : d + 8 ≤ size) :
    WP isa (.block [.mov .rax (.mem (sc d)), .alu .and .rax (.imm 1)]) s fun s' =>
      s'.gpr .rax = word s.mem base d &&& 1 ∧ Keeps [.rax] s s' := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, Option.map_some,
    Option.bind_some, State.load64, ea_sc, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, ite_true,
    hs.rdi, ld_sc hs hd, Option.some.injEq, exists_eq_left']
  refine ⟨by rfl, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ite_false]

theorem vfinish_eq (c : Cfg) : Impl.Ecdsa.Verify.X86_64.Cfg.finish c =
    ([.mov .rax (.mem (sc (c.sl FLAG))), .alu .and .rax (.imm 1)] : List Instr) ++
      Spill.restoreCode .rdi Cfg.saved := rfl

/-- The return value and the callee-saved registers. -/
theorem vfinish_ok (hc : BaseCfgOk c) {base : Addr} {s : State} (hs : Scr s base size)
    {g : Reg → BitVec 64} (hsv : Spill.Saved s.mem base g Cfg.saved) (b : Bool)
    (hf : word s.mem base (c.sl FLAG) = if b then BitVec.allOnes 64 else 0) :
    WP isa (.block (Impl.Ecdsa.Verify.X86_64.Cfg.finish c)) s fun s' =>
      (s'.gpr .rax).setWidth 32 = (if b then 1 else 0) ∧
      (∀ r ∈ Cfg.saved.map Prod.fst, s'.gpr r = g r) := by
  obtain hF := sl_le c hc.n10 (i := FLAG) (by decide)
  rw [vfinish_eq, WP.block_append_iff]
  refine WP.mono (raxFlag_ok hs (d := c.sl FLAG) (by have := hc.n0; omega_arith)) fun s₁ ⟨e₁, k₁⟩ => ?_
  obtain hs₁ := hs.of_keeps k₁ (by decide)
  refine WP.mono (Spill.restore_ok .rdi Cfg.saved g s₁ (by decide) (fun p hp => ?_)
    (by rw [hs₁.rdi, k₁.2.1]; exact hsv)) fun s₂ ⟨g₂, r₂, _, _, _⟩ => ⟨?_, g₂⟩
  · have := saved_lt p hp
    rw [hs₁.rdi]
    exact ⟨_, List.mem_append_right _ hs₁.wr, hs₁.contains (by have : size = 8192 := rfl; omega_arith) (by decide)⟩
  · have hra : Reg.rax ∉ Cfg.saved.map Prod.fst := by decide
    rw [r₂ _ hra, e₁, hf, mask_bit]

/-- `[o] = ([a] - [b]) mod m`, on slots. -/
theorem slSub_ok {M : Mod} {m : Nat} (hMn : M.n = c.n) (hMt : M.tmp = c.sl TMP) {jm : Nat}
    (hMo : M.mo = c.sl jm) (h7 : c.n < 10) {base : Addr} {s : State}
    (hs : Scr s base size) (hM : ModOkW M size m s.mem base) {o a b : Nat} (ho : o < 45)
    (ha : a < 45) (hb : b < 45) (hS : SlotsOk o a b jm) (hA : sv c base s a < m) (hB : sv c base s b < m) :
    WP isa (.block (Impl.Mont.X86_64.sub M (c.sl o) (c.sl a) (c.sl b))) s fun s' =>
      OpKeep M base (c.sl o) s s' ∧ sv c base s' o = (sv c base s a + m - sv c base s b) % m := by
  obtain hA' := slots_apart hMn hMt hMo hS
  have := sub_ok hs hM (o := c.sl o) (a := c.sl a) (b := c.sl b) (by rw [hMn]; exact sl_le c h7 ho)
    (by rw [hMn]; exact sl_le c h7 ha) (by rw [hMn]; exact sl_le c h7 hb) hA'.1 hA'.2.1 hA'.2.2.1 hA'.2.2.2
    (by rw [hMn]; exact hA) (by rw [hMn]; exact hB)
  rw [hMn] at this
  exact this

theorem mulPS_eq (hc : BaseCfgOk c) (o a b : Nat) : c.mulPS o a b = .block (Impl.Mont.X86_64.mul c.MP' o a b) :=
  opProgI_eq hc.mp_fn _

theorem final_eq (c : Cfg) : (Impl.Ecdsa.Verify.X86_64.Cfg.final c).inline =
    .seq ((c.mulPS (c.sl XM) (c.sl RX) (c.sl ACC)).inline)
    (.seq ((c.mulPS (c.sl X) (c.sl XM) (c.sl ONE)).inline)
    (.seq (mulNS c XN X R2N)
    (.seq (.block (Impl.Mont.X86_64.sub c.MN' (c.sl W) (c.sl XN) (c.sl RM')))
      (.block (c.checkNonzero (c.sl RZ) ++ Impl.Ecdh.X86_64.Cfg.checkZero c (c.sl W) ++
        Impl.Ecdsa.Verify.X86_64.Cfg.finish c))))) := rfl

/-- `Z^(p-2)`, `x`, the last checks and the result. -/
theorem tail_ok (hc : BaseCfgOk c) {s₀ : State} {base : Addr} {g : Reg → BitVec 64}
    {u v : Nat} {P : Point c.C} {s : State} (hP : Pts c s₀ base g u v P s) :
    WP isa (.seq c.pPow.inline (Impl.Ecdsa.Verify.X86_64.Cfg.final c).inline) s fun s' =>
      (∀ r ∈ Cfg.saved.map Prod.fst, s'.gpr r = g r) ∧ ∃ xo, xo < c.C.p ∧
        Fin.ofNat c.C.p xo = tmv c.C c.n base s (c.sl RX) * tmv c.C c.n base s (c.sl RZ) ^ (c.C.p - 2) ∧
        (s'.gpr .rax).setWidth 32 = if (KeyOk c s₀ ∧ (0 < sigR c s₀ ∧ sigR c s₀ < c.C.n) ∧
          (0 < sigS c s₀ ∧ sigS c s₀ < c.C.n)) ∧ sv c base s RZ ≠ 0 ∧
          Fin.ofNat c.C.n xo = Fin.ofNat c.C.n (sigR c s₀) then 1 else 0 := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hP.scr.nowrap
  obtain hpR := unitMod_pow_two hc.p_odd (64 * c.n)
  obtain hnR := unitMod_pow_two hc.n_odd (64 * c.n)
  have hp3 := hc.p_ge
  have hn3 := hc.n_ge
  have F := hP.fixed
  obtain hf : c.sl FLAG + 8 ≤ size := by have := sl_le c h7 (i := FLAG) (by decide); omega_arith
  -- `Z^(p-2)`.
  refine WP.seq (WP.mono (pPow_ok hc hP.scr (modP_of hc F.mp) hP.rz_lt)
    fun s₁ ⟨K₁, U₁, lt₁, v₁⟩ => ?_)
  obtain hs₁ := hP.scr.of_keepRegs K₁ (rdi_not_invClob _)
  obtain F₁ := F.unch h7 hn fixedOk_pwW U₁
  obtain e₁ : ∀ {i}, i < 45 → i ∉ [ACC, PT, TMP, DX, DY] → sv c base s₁ i = sv c base s i := fun hi hl =>
    sv_unch U₁ h7 hn hi (apart_pwW hi hl)
  rw [final_eq, mulPS_eq hc, mulPS_eq hc, List.append_assoc]
  -- `XM = X · ACC`.
  obtain hM₁ := modP_of hc F₁.mp
  refine WP.seq (WP.mono (slMul_ok (MP'_n c) (MP'_tmp c) (MP'_mo c) h7 hs₁ hM₁ (o := XM) (a := RX) (b := ACC) (by decide)
    (by decide) (by decide) (by decide) lt₁) fun s₂ ⟨k₂, _, e₂⟩ => ?_)
  obtain hs₂ := k₂.scr hs₁
  obtain M₂ := hM₁.keep (j := MP) (by decide) rfl rfl rfl rfl h7 hn k₂ (by decide) (by decide)
  obtain v₂ : ∀ {i}, i < 45 → i ≠ XM → i ≠ TMP → sv c base s₂ i = sv c base s₁ i := fun hi h₁ h₂ =>
    sv_keep (MP'_n c) rfl h7 hn k₂ hi h₁ h₂
  -- `X = XM · 1`.
  obtain one₂ : sv c base s₂ ONE = 1 := (v₂ (by decide) (by decide) (by decide)).trans F₁.one
  refine WP.seq (WP.mono (slMul_ok (MP'_n c) (MP'_tmp c) (MP'_mo c) h7 hs₂ M₂ (o := X) (a := XM) (b := ONE) (by decide)
    (by decide) (by decide) (by decide) (by rw [one₂]; omega_arith)) fun s₃ ⟨k₃, lt₃, e₃⟩ => ?_)
  obtain hs₃ := k₃.scr hs₂
  obtain v₃ : ∀ {i}, i < 45 → i ≠ X → i ≠ TMP → sv c base s₃ i = sv c base s₂ i := fun hi h₁ h₂ =>
    sv_keep (MP'_n c) rfl h7 hn k₃ hi h₁ h₂
  obtain x₃ : Fin.ofNat c.C.p (sv c base s₃ X) =
      tmv c.C c.n base s (c.sl RX) * tmv c.C c.n base s (c.sl RZ) ^ (c.C.p - 2) := by
    have acc₁ : toM c.C.p (2 ^ (64 * c.n)) (sv c base s₁ ACC) =
        toM c.C.p (2 ^ (64 * c.n)) (sv c base s RZ) ^ (c.C.p - 2) := v₁
    rw [toM_one_mul hpR (by rw [e₃, one₂]), toM_mul hpR e₂, acc₁]
    show toM _ _ (sv c base s₁ RX) * _ = toM _ _ (sv c base s RX) * toM _ _ (sv c base s RZ) ^ _
    rw [e₁ (by decide) (by decide)]
  -- `XN = x R mod n`, `W = XN - r R mod n`.
  obtain hMN₃ := modN_of hc (show wordsVal s₃.mem base (c.sl MN) c.n = c.C.n from
    (v₃ (by decide) (by decide) (by decide)).trans ((v₂ (by decide) (by decide) (by decide)).trans
      ((e₁ (by decide) (by decide)).trans F.mn)))
  obtain r2₃ : sv c base s₃ R2N = 2 ^ (64 * c.n) * 2 ^ (64 * c.n) % c.C.n :=
    (v₃ (by decide) (by decide) (by decide)).trans ((v₂ (by decide) (by decide) (by decide)).trans
      ((e₁ (by decide) (by decide)).trans F.r2n))
  refine WP.seq (WP.mono (mulNS_ok hc hs₃ hMN₃ (o := XN) (a := X) (b := R2N) (by decide)
    (by decide) (by decide) (by decide) (by rw [r2₃]; exact Nat.mod_lt _ (by omega_arith)) (by decide))
    fun s₄ ⟨hs₄, M₄, _, _, _, U₄, v₄, lt₄, e₄⟩ => ?_)
  obtain rm₄ : sv c base s₄ RM' = sv c base s RM' := by
    rw [v₄ (by decide) (by decide) (by decide), v₃ (by decide) (by decide) (by decide),
      v₂ (by decide) (by decide) (by decide), e₁ (by decide) (by decide)]
  refine WP.seq (WP.mono (slSub_ok (MN'_n c) (MN'_tmp c) (MN'_mo c) h7 hs₄ M₄ (o := W) (a := XN) (b := RM') (by decide)
    (by decide) (by decide) (by decide) lt₄ (by rw [rm₄]; exact hP.rm_lt)) fun s₅ ⟨k₅, e₅⟩ => ?_)
  obtain hs₅ := k₅.scr hs₄
  obtain v₅ : ∀ {i}, i < 45 → i ≠ W → i ≠ TMP → sv c base s₅ i = sv c base s₄ i := fun hi h₁ h₂ =>
    sv_keep (MN'_n c) rfl h7 hn k₅ hi h₁ h₂
  obtain w₅ : sv c base s₅ W = 0 ↔ Fin.ofNat c.C.n (sv c base s₃ X) = Fin.ofNat c.C.n (sigR c s₀) := by
    obtain hlt : sv c base s₅ W < c.C.n := by rw [e₅]; exact Nat.mod_lt _ (by omega_arith)
    rw [← toM_eq_zero_iff hnR hlt, e₅, toM_sub (by rw [rm₄]; have := hP.rm_lt; omega_arith), rm₄, hP.rm,
      toM_r2 hnR (by rw [e₄, r2₃])]
    constructor <;> intro h <;> grind
  -- The checks and the result.
  rw [WP.block_append_iff]
  refine WP.mono (checkNonzero_ok c hs₅ h0 (sl_le c h7 (i := RZ) (by decide)) hf) fun s₆ ⟨f₆, k₆, O₆⟩ => ?_
  obtain hs₆ := hs₅.of_keepRegs k₆ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (checkZero_ok c hs₆ h0 (sl_le c h7 (i := W) (by decide)) hf) fun s₇ ⟨f₇, k₇, O₇⟩ => ?_
  obtain hs₇ := hs₆.of_keepRegs k₇ (by decide)
  obtain U : Unch base (slW c [ACC, PT, TMP, DX, DY, XM, X, XN, W] ++ ([(c.sl FLAG, 8)] ++
      [(bitsAt c.n 3, 64 * c.n + 64)])) s.mem s₇.mem := by
    refine (U₁.trans ((unch_slots (MP'_n c) rfl k₂.unch (l := [XM, TMP]) (by simp) (by simp)).trans
      ((unch_slots (MP'_n c) rfl k₃.unch (l := [X, TMP]) (by simp) (by simp)).trans
      (U₄.trans
      ((unch_slots (MN'_n c) rfl k₅.unch (l := [W, TMP]) (by simp) (by simp)).trans
      (O₆.unch.trans O₇.unch)))))).mono fun w hw => ?_
    obtain sl : ∀ {l : List Nat}, (∀ i ∈ l, i ∈ [ACC, PT, TMP, DX, DY, XM, X, XN, W]) → w ∈ slW c l →
        w ∈ slW c [ACC, PT, TMP, DX, DY, XM, X, XN, W] ++ ([(c.sl FLAG, 8)] ++ [(bitsAt c.n 3, 64 * c.n + 64)]) :=
      fun hl hw => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
        exact List.mem_append_left _ (List.mem_map_of_mem (hl i hi))
    simp only [List.mem_append] at hw
    rcases hw with (hw | hw) | hw | hw | hw | hw | hw | hw
    · exact sl (by decide) hw
    · exact List.mem_append_right _ (List.mem_append_right _ hw)
    · exact sl (by decide) hw
    · exact sl (by decide) hw
    · exact sl (by decide) hw
    · exact sl (by decide) hw
    · exact List.mem_append_right _ (List.mem_append_left _ hw)
    · exact List.mem_append_right _ (List.mem_append_left _ hw)
  obtain hsv : Spill.Saved s₇.mem base g Cfg.saved :=
    Saved.unch F.saved (fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
        show 48 ≤ c.sl i
        rw [sl_eq']; omega_arith
      · rcases List.mem_append.mp hw with hw | hw
        · rw [List.mem_singleton.mp hw]
          show 48 ≤ c.sl FLAG
          simp (disch := sl_ne) only [sl_eq]; omega_arith
        · rw [List.mem_singleton.mp hw]
          show 48 ≤ bitsAt c.n 3
          rw [bitsAt_eq]; omega_arith)
      U
  obtain z₆ : sv c base s₅ RZ = sv c base s RZ := by
    rw [v₅ (by decide) (by decide) (by decide), v₄ (by decide) (by decide) (by decide),
      v₃ (by decide) (by decide) (by decide), v₂ (by decide) (by decide) (by decide),
      e₁ (by decide) (by decide)]
  obtain hflag : word s₇.mem base (c.sl FLAG) = if decide ((KeyOk c s₀ ∧ (0 < sigR c s₀ ∧ sigR c s₀ < c.C.n) ∧
      (0 < sigS c s₀ ∧ sigS c s₀ < c.C.n)) ∧ sv c base s RZ ≠ 0 ∧
      Fin.ofNat c.C.n (sv c base s₃ X) = Fin.ofNat c.C.n (sigR c s₀)) then BitVec.allOnes 64 else 0 := by
    obtain hW₆ : wordsVal s₆.mem base (c.sl W) c.n = sv c base s₅ W :=
      sv_flag O₆ h0 h7 hn (by decide) (by decide)
    obtain U₅ : Unch base (slW c [ACC, PT, TMP, DX, DY, XM, X, XN, W] ++ [(bitsAt c.n 3, 64 * c.n + 64)]) s.mem s₅.mem := by
      refine (U₁.trans ((unch_slots (MP'_n c) rfl k₂.unch (l := [XM, TMP]) (by simp) (by simp)).trans
        ((unch_slots (MP'_n c) rfl k₃.unch (l := [X, TMP]) (by simp) (by simp)).trans
        (U₄.trans
        (unch_slots (MN'_n c) rfl k₅.unch (l := [W, TMP]) (by simp) (by simp)))))).mono fun w hw => ?_
      obtain sl : ∀ {l : List Nat}, (∀ i ∈ l, i ∈ [ACC, PT, TMP, DX, DY, XM, X, XN, W]) → w ∈ slW c l →
          w ∈ slW c [ACC, PT, TMP, DX, DY, XM, X, XN, W] ++ [(bitsAt c.n 3, 64 * c.n + 64)] := fun hl hw => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
        exact List.mem_append_left _ (List.mem_map_of_mem (hl i hi))
      simp only [List.mem_append] at hw
      rcases hw with (hw | hw) | hw | hw | hw | hw
      · exact sl (by decide) hw
      · exact List.mem_append_right _ hw
      · exact sl (by decide) hw
      · exact sl (by decide) hw
      · exact sl (by decide) hw
      · exact sl (by decide) hw
    have z₆' : wordsVal s₅.mem base (c.sl RZ) c.n = sv c base s RZ := z₆
    rw [f₇, f₆, hW₆, flag_unch_of U₅ h7 h0 hn (apart_append (apart_slW (by decide)) (apart_pwA (by decide))),
      hP.flag, z₆', mask_and, mask_and]
    simp only [mask, w₅, decide_eq_true_eq, and_assoc]
  refine WP.mono (vfinish_ok hc hs₇ hsv _ hflag) fun s' ⟨rax, saved⟩ => ⟨saved, _, lt₃, x₃, ?_⟩
  rw [rax]
  simp only [decide_eq_true_eq]

end VG.Proof.Ecdsa.Verify.X86_64
