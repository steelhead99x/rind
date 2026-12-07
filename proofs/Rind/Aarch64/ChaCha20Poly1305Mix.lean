module
public import Rind.Aarch64.ChaCha20Poly1305Load
@[expose] public section

open VG VG.AArch64 rind.aarch64.asm rind.spec.poly1305 Rind.AArch64.ChaCha20Poly1305 rind.spec
open VG.Spec.Poly1305 (bytesAt)

set_option linter.unusedSimpArgs false

/-!
# Rounds with the hash between them

The main loops run five blocks' double rounds (`roundA`, `roundB`) with a
Poly1305 block of the buffer between them (`polyBlock`), counting rounds on
`x6` and `x7` (`inner_ok`, `sealNest_ok`). `RS` is their state: the five
blocks after `d` double rounds (`Five`), and the buffer hashed up to `h`,
from memory that holds it (`Src`).
-/

namespace rind.aarch64.chacha20poly1305asm

local notation "W" => ofVWords

/-- Memory holds `y`'s bytes from `buf` on, readable, from byte `lo` up to `hi`. -/
def Src (y : List (BitVec 8)) (buf : Addr) (lo hi : Nat) (g : VG.AArch64.State) : Prop :=
  hi ≤ y.length ∧ ∀ h, lo ≤ h → h + 16 ≤ hi →
    bytesAt g.mem (buf + BitVec.ofNat 64 h) 16 = (y.drop h).take 16 ∧
      InRegions (g.rd ++ g.wr) (buf + BitVec.ofNat 64 h) 16

theorem Src.frame {y : List (BitVec 8)} {buf : Addr} {lo hi : Nat} {g g' : VG.AArch64.State}
    (h : Src y buf lo hi g) (hm : g'.mem = g.mem) (hrd : g'.rd = g.rd) (hwr : g'.wr = g.wr) :
    Src y buf lo hi g' :=
  ⟨h.1, fun k a b => by rw [hm, hrd, hwr]; exact h.2 k a b⟩

/-- Five blocks from counter `n` on after `d` double rounds: four in vertical lanes, the fifth in rows. -/
def Five (s : S) (x : List chacha20.Word) (n d : Nat) : Prop :=
  Vert s (chacha20.innerBlock^[d] (bump x n)) (chacha20.innerBlock^[d] (bump x (n + 1)))
      (chacha20.innerBlock^[d] (bump x (n + 2))) (chacha20.innerBlock^[d] (bump x (n + 3))) ∧
    Rows s .v4 .v9 .v14 .v19 (chacha20.innerBlock^[d] (bump x (n + 4))) ∧ s.vg.v .v26 = rot8Tbl

theorem Five.congr {s s' : S} {x : List chacha20.Word} {n d : Nat} (h : Five s x n d)
    (hv : s'.vg.v = s.vg.v) : Five s' x n d := by
  simpa only [Five, Vert, Rows, hv] using h

/-- The vector registers the rounds change. -/
abbrev roundV : List VReg :=
  [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18,
   .v19, .v20]

/-- The rounds' state: five blocks after `d` double rounds, and `y` hashed up to `h`. -/
structure RS (c : Tc) (y : List (BitVec 8)) (lo hi : Nat) (x : List chacha20.Word) (n d h : Nat) (s : S) :
    Prop where
  five : Five s x n d
  hashed : Hashed c y h s
  x3 : s.vg.gpr .x3 = c.buf + BitVec.ofNat 64 h
  d16 : h % 16 = 0
  le : lo ≤ h
  src : Src y c.buf lo hi s.vg
  keys : Keys c s

theorem RS.keep {c : Tc} {y : List (BitVec 8)} {lo hi : Nat} {x : List chacha20.Word} {n d h : Nat} {s s' : S}
    (inv : RS c y lo hi x n d h s) {vs gs} (f : Frame s s' vs gs) (hv : s'.vg.v = s.vg.v)
    (hm : s'.vg.mem = s.vg.mem) (h3 : Reg.x3 ∉ gs) (h8 : Reg.x8 ∉ gs) (h9 : Reg.x9 ∉ gs) (h10 : Reg.x10 ∉ gs)
    (h15 : Reg.x15 ∉ gs) (h16 : Reg.x16 ∉ gs) (h17 : Reg.x17 ∉ gs) : RS c y lo hi x n d h s' :=
  ⟨inv.five.congr hv, inv.hashed.frame f h8 h9 h10, by rw [f.gpr _ h3]; exact inv.x3, inv.d16, inv.le,
    inv.src.frame hm f.rd f.wr, inv.keys.frame f h15 h16 h17⟩

theorem bl (x : List chacha20.Word) (hx : x.length = 16) (j d : Nat) :
    (chacha20.innerBlock^[d] (bump x j)).length = 16 := by
  rw [iterate_length, bump_length, hx]

theorem cl (x : List chacha20.Word) (hx : x.length = 16) (j d : Nat) :
    (colRound (chacha20.innerBlock^[d] (bump x j))).length = 16 := by
  rw [colRound_length, bl x hx]

/-- One hash. -/
theorem poly_rs (c : Tc) (s0 : S) (ok : c.Ok s0) (y : List (BitVec 8)) (lo hi : Nat) (x : List chacha20.Word)
    (n d h : Nat) (s : S) (inv : RS c y lo hi x n d h s) (hh : h + 16 ≤ hi) :
    ∃ t s', execBlock I polyBlock s = some (s', t) ∧ RS c y lo hi x n d (h + 16) s' ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' [] (.x3 :: polyRegs) := by
  obtain ⟨hf, hhs, h3, hd, hlo, hsrc, kk⟩ := inv
  obtain ⟨hb, hr⟩ := hsrc.2 h hlo hh
  obtain ⟨t, s', x', hh', a3, m', f'⟩ := polyBlock_step c s0 s ok kk y h hd (by have := hsrc.1; omega) hhs
    (c.buf + BitVec.ofNat 64 h) h3 hb hr
  exact ⟨t, s', x', ⟨hf.congr (funext fun r => f'.v r (by simp)), hh', by rw [a3, add_ofNat], by omega,
    by omega, hsrc.frame m' f'.rd f'.wr, kk.frame f' (by decide) (by decide) (by decide)⟩, m', f'⟩

/-- `roundA`, a hash, and `roundB`: a double round and 16 bytes hashed. -/
theorem mix_rs (c : Tc) (s0 : S) (ok : c.Ok s0) (y : List (BitVec 8)) (lo hi : Nat) (x : List chacha20.Word)
    (hx : x.length = 16) (n d h : Nat) (s : S) (inv : RS c y lo hi x n d h s) (hh : h + 16 ≤ hi) :
    ∃ t s', execBlock I (roundA ++ polyBlock ++ roundB) s = some (s', t) ∧
      RS c y lo hi x n (d + 1) (h + 16) s' ∧ s'.vg.mem = s.vg.mem ∧ Frame s s' roundV (.x3 :: polyRegs) := by
  obtain ⟨⟨hv, he, h26⟩, hhs, h3, hd, hlo, hsrc, kk⟩ := inv
  obtain ⟨s₁, x₁, hv₁, he₁, m₁, f₁⟩ := roundA_ok s _ _ _ _ _ (bl x hx _ _) (bl x hx _ _) (bl x hx _ _)
    (bl x hx _ _) (bl x hx _ _) hv he h26
  obtain ⟨hb, hr⟩ := hsrc.2 h hlo hh
  obtain ⟨t₂, s₂, x₂, hh₂, a3, m₂, f₂⟩ := polyBlock_step c s0 s₁ ok (kk.frame f₁ (by simp) (by simp) (by simp))
    y h hd (by have := hsrc.1; omega) (hhs.frame f₁ (by simp) (by simp) (by simp)) (c.buf + BitVec.ofNat 64 h)
    (by rw [f₁.gpr _ (by simp), h3]) (by rw [m₁]; exact hb) (by rw [f₁.rd, f₁.wr]; exact hr)
  have v₂ : s₂.vg.v = s₁.vg.v := funext fun r => f₂.v r (by simp)
  obtain ⟨s₃, x₃, hv₃, he₃, m₃, f₃⟩ := roundB_ok s₂ _ _ _ _ _ (cl x hx _ _) (cl x hx _ _) (cl x hx _ _)
    (cl x hx _ _) (cl x hx _ _) (by simpa only [Vert, v₂] using hv₁) (by simpa only [Diag, v₂] using he₁)
    (by rw [v₂, f₁.v _ (by decide), h26])
  have fr : Frame s s₃ roundV (.x3 :: polyRegs) :=
    ((f₁.mono (by decide) (by decide)).trans (f₂.mono (by decide) (by decide))).trans
      (f₃.mono (by decide) (by decide))
  refine ⟨[] ++ t₂ ++ [], s₃, execBlock_append_of (execBlock_append_of x₁ x₂) x₃, ⟨⟨?_, ?_, ?_⟩,
    hh₂.frame f₃ (by simp) (by simp) (by simp), by rw [f₃.gpr _ (by simp), a3, add_ofNat], by omega, by omega,
    hsrc.frame (by rw [m₃, m₂, m₁]) (by rw [fr.rd]) (by rw [fr.wr]),
    kk.frame fr (by decide) (by decide) (by decide)⟩, by rw [m₃, m₂, m₁], fr⟩
  · simp only [Function.iterate_succ_apply', innerBlock_eq]; exact hv₃
  · simp only [Function.iterate_succ_apply', innerBlock_eq]; exact he₃
  · rw [f₃.v _ (by decide), v₂, f₁.v _ (by decide), h26]

/-- The inner loops: `roundA`, a hash, `roundB`, and `subs x6, x6, #1`, while
`x6 ≥ 0`, from `x6 = z`: `z + 1` times if `z ≥ 0`, else once. -/
theorem inner_ok (c : Tc) (s0 : S) (ok : c.Ok s0) (y : List (BitVec 8)) (lo hi : Nat) (x : List chacha20.Word)
    (hx : x.length = 16) (n : Nat) (z : Int) (hz : -2 ^ 61 < z) (hz' : z < 12) (nn : Nat)
    (hnn : nn = if 0 ≤ z then z.toNat + 1 else 1) (d h : Nat) (s : S) (inv : RS c y lo hi x n d h s)
    (h6 : (s.vg.gpr .x6).toInt = z) (hroom : h + 16 * nn ≤ hi) :
    ∃ t s', Exec I (.loop (.block (roundA ++ polyBlock ++ roundB ++ [.subsImm .x6 .x6 1])) (.flags .ge)) s t s' ∧
      RS c y lo hi x n (d + nn) (h + 16 * nn) s' ∧ (s'.vg.gpr .x6).toInt = z - nn ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' roundV (.x3 :: .x6 :: polyRegs) := by
  have hn1 : 1 ≤ nn := by split_ifs at hnn <;> omega
  have hn2 : (nn : Int) ≤ 13 := by split_ifs at hnn <;> omega
  refine loop_until (body := .block (roundA ++ polyBlock ++ roundB ++ [.subsImm .x6 .x6 1])) (c := .flags .ge)
    (fun k s' => RS c y lo hi x n (d + k) (h + 16 * k) s' ∧ (s'.vg.gpr .x6).toInt = z - k ∧ k < nn ∧
      s'.vg.mem = s.vg.mem ∧ Frame s s' roundV (.x3 :: .x6 :: polyRegs))
    (fun s' => RS c y lo hi x n (d + nn) (h + 16 * nn) s' ∧ (s'.vg.gpr .x6).toInt = z - nn ∧
      s'.vg.mem = s.vg.mem ∧ Frame s s' roundV (.x3 :: .x6 :: polyRegs)) nn ?_ 0 s
    ⟨by simpa using inv, by simpa using h6, by omega, rfl, Frame.refl _ _ _⟩
  intro k s₁ ⟨inv₁, h6₁, hk, m₁, f₁⟩
  obtain ⟨t₂, s₂, x₂, inv₂, m₂, f₂⟩ := mix_rs c s0 ok y lo hi x hx n (d + k) (h + 16 * k) s₁ inv₁ (by omega)
  have e6 : s₂.vg.gpr .x6 = s₁.vg.gpr .x6 := f₂.gpr _ (by decide)
  obtain ⟨s₃, x₃, i₃, fl₃, m₃, v₃, f₃⟩ := subsImm_ok s₂ .x6 .x6 1 (by norm_num)
    (by rw [e6, h6₁]; constructor <;> omega)
  rw [e6, h6₁] at i₃ fl₃
  have inv₃ : RS c y lo hi x n (d + (k + 1)) (h + 16 * (k + 1)) s₃ := by
    rw [show d + (k + 1) = d + k + 1 by ring, show h + 16 * (k + 1) = h + 16 * k + 16 by ring]
    exact inv₂.keep f₃ v₃ m₃ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have fr : Frame s s₃ roundV (.x3 :: .x6 :: polyRegs) :=
    f₁.trans ((f₂.mono (by decide) (by decide)).trans (f₃.mono (by decide) (by decide)))
  have hc : I.eval (.flags .ge) s₃ = some (decide (0 ≤ z - k - 1)) := by
    show some (CondCode.holds s₃.vg .ge) = _
    simp only [fl₃.ge, Nat.cast_one]
  refine ⟨_, s₃, Exec.block (execBlock_append_of x₂ x₃), ?_⟩
  by_cases hg : 0 ≤ z - k - 1
  · left
    refine ⟨by rw [hc, decide_eq_true hg], by split_ifs at hnn <;> omega, inv₃, by rw [i₃]; omega,
      by split_ifs at hnn <;> omega, by rw [m₃, m₂, m₁], fr⟩
  · right
    have e : k + 1 = nn := by split_ifs at hnn with hz0 <;> omega
    refine ⟨by rw [hc, decide_eq_false hg], ?_, ?_, by rw [m₃, m₂, m₁], fr⟩
    · rw [← e]; exact inv₃
    · rw [i₃, ← e]; omega

/-- Seal's main loop's rounds, from `x6 = a` and `x7 = b`: `a + b` double rounds and `a + 2 b` hashes. -/
theorem sealNest_ok (c : Tc) (s0 : S) (ok : c.Ok s0) (y : List (BitVec 8)) (lo hi : Nat) (x : List chacha20.Word)
    (hx : x.length = 16) (n : Nat) (a b : Nat) (ha : a < 10) (hb : 1 ≤ b) (hb' : b ≤ 10) (h : Nat) (s : S)
    (inv : RS c y lo hi x n 0 h s) (h6 : s.vg.gpr .x6 = BitVec.ofNat 64 a)
    (h7 : s.vg.gpr .x7 = BitVec.ofNat 64 b) (hroom : h + 16 * (a + 2 * b) ≤ hi) :
    ∃ t s', Exec I (.loop (seqs [.loop (.block (roundA ++ polyBlock ++ roundB ++ [.subsImm .x6 .x6 1]))
        (.flags .ge), .block (polyBlock ++ [.subsImm .x7 .x7 1])]) (.flags .gt)) s t s' ∧
      RS c y lo hi x n (a + b) (h + 16 * (a + 2 * b)) s' ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' roundV (.x3 :: .x6 :: .x7 :: polyRegs) := by
  -- one iteration from `x6 = z` (`nn` inner rounds) and `x7 = w`
  have iter : ∀ (z : Int) (nn : Nat) (w : Int) (d h' : Nat) (s₁ : S), -2 ^ 61 < z → z < 12 →
      nn = (if 0 ≤ z then z.toNat + 1 else 1) → 0 < w → w ≤ 10 → RS c y lo hi x n d h' s₁ →
      (s₁.vg.gpr .x6).toInt = z → (s₁.vg.gpr .x7).toInt = w → h' + 16 * (nn + 1) ≤ hi →
      ∃ t s₂, Exec I (seqs [.loop (.block (roundA ++ polyBlock ++ roundB ++ [.subsImm .x6 .x6 1])) (.flags .ge),
          .block (polyBlock ++ [.subsImm .x7 .x7 1])]) s₁ t s₂ ∧
        RS c y lo hi x n (d + nn) (h' + 16 * (nn + 1)) s₂ ∧ (s₂.vg.gpr .x6).toInt = z - nn ∧
        (s₂.vg.gpr .x7).toInt = w - 1 ∧ I.eval (.flags .gt) s₂ = some (decide (0 < w - 1)) ∧
        s₂.vg.mem = s₁.vg.mem ∧ Frame s₁ s₂ roundV (.x3 :: .x6 :: .x7 :: polyRegs) := by
    intro z nn w d h' s₁ hz hz' hnn hw hw' inv₁ h6₁ h7₁ hr
    obtain ⟨t₂, s₂, x₂, inv₂, h6₂, m₂, f₂⟩ := inner_ok c s0 ok y lo hi x hx n z hz hz' nn hnn d h' s₁ inv₁ h6₁
      (by omega)
    obtain ⟨t₃, s₃, x₃, inv₃, m₃, f₃⟩ := poly_rs c s0 ok y lo hi x n _ _ s₂ inv₂ (by omega)
    have e7 : s₃.vg.gpr .x7 = s₁.vg.gpr .x7 := by rw [f₃.gpr _ (by decide), f₂.gpr _ (by decide)]
    obtain ⟨s₄, x₄, i₄, fl₄, m₄, v₄, f₄⟩ := subsImm_ok s₃ .x7 .x7 1 (by norm_num)
      (by rw [e7, h7₁]; constructor <;> omega)
    rw [e7, h7₁] at i₄ fl₄
    refine ⟨_, s₄, Exec.seq x₂ (Exec.block (execBlock_append_of x₃ x₄)), ?_, ?_, by rw [i₄]; omega,
      ?_, by rw [m₄, m₃, m₂], ?_⟩
    · rw [show h' + 16 * (nn + 1) = h' + 16 * nn + 16 by ring]
      exact inv₃.keep f₄ v₄ m₄ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [f₄.gpr _ (by decide), f₃.gpr _ (by decide), h6₂]
    · show some (CondCode.holds s₄.vg .gt) = _
      simp only [fl₄.gt, Nat.cast_one]
    · exact (f₂.mono (by decide) (by decide)).trans ((f₃.mono (by decide) (by decide)).trans
        (f₄.mono (by decide) (by decide)))
  -- the iterations after the first: `x6 = -i`, `x7 = b - i`
  let OI : Nat → S → Prop := fun i s' => RS c y lo hi x n (a + i) (h + 16 * (a + 2 * i)) s' ∧
    (s'.vg.gpr .x6).toInt = -(i : Int) ∧ (s'.vg.gpr .x7).toInt = (b : Int) - i ∧ 1 ≤ i ∧ i < b ∧
    s'.vg.mem = s.vg.mem ∧ Frame s s' roundV (.x3 :: .x6 :: .x7 :: polyRegs)
  let Q : S → Prop := fun s' => RS c y lo hi x n (a + b) (h + 16 * (a + 2 * b)) s' ∧ s'.vg.mem = s.vg.mem ∧
    Frame s s' roundV (.x3 :: .x6 :: .x7 :: polyRegs)
  have rest : ∀ k s', OI k s' → ∃ t s'', Exec I (.loop (seqs [.loop (.block (roundA ++ polyBlock ++ roundB ++
      [.subsImm .x6 .x6 1])) (.flags .ge), .block (polyBlock ++ [.subsImm .x7 .x7 1])]) (.flags .gt)) s' t s'' ∧
      Q s'' := by
    refine loop_until OI Q b ?_
    intro i s₁ ⟨inv₁, h6₁, h7₁, hi1, hib, m₁, f₁⟩
    obtain ⟨t₂, s₂, x₂, inv₂, h6₂, h7₂, hc, m₂, f₂⟩ := iter (-(i : Int)) 1 ((b : Int) - i) _ _ s₁ (by omega)
      (by omega) (by rw [if_neg (show ¬ (0 : Int) ≤ -(i : Int) by omega)]) (by omega) (by omega) inv₁ h6₁ h7₁
      (by omega)
    refine ⟨_, s₂, x₂, ?_⟩
    by_cases hg : 0 < (b : Int) - i - 1
    · left
      refine ⟨by rw [hc, decide_eq_true hg], hib, ?_, by rw [h6₂]; omega, by rw [h7₂]; omega,
        by omega, by omega, by rw [m₂, m₁], f₁.trans f₂⟩
      rw [show a + (i + 1) = a + i + 1 by ring, show h + 16 * (a + 2 * (i + 1)) = h + 16 * (a + 2 * i) + 16 * (1 + 1)
        by ring]
      exact inv₂
    · right
      refine ⟨by rw [hc, decide_eq_false hg], ?_, by rw [m₂, m₁], f₁.trans f₂⟩
      have e : b = i + 1 := by omega
      rw [e, show a + (i + 1) = a + i + 1 by ring, show h + 16 * (a + 2 * (i + 1)) = h + 16 * (a + 2 * i) + 16 *
        (1 + 1) by ring]
      exact inv₂
  -- the first iteration: `x6 = a`, `x7 = b`
  obtain ⟨t₁, s₁, x₁, inv₁, h6₁, h7₁, hc₁, m₁, f₁⟩ := iter a (a + 1) b 0 h s (by omega) (by omega)
    (by rw [if_pos (show (0 : Int) ≤ (a : Int) by omega)]; omega) (by omega) (by omega) inv
    (by rw [h6, toInt_ofNat_small _ (by omega)])
    (by rw [h7, toInt_ofNat_small _ (by omega)]) (by omega)
  by_cases hg : 0 < (b : Int) - 1
  · obtain ⟨t₂, s₂, x₂, inv₂, m₂, f₂⟩ := rest 1 s₁ ⟨by
        rw [show a + 1 = 0 + (a + 1) by ring, show h + 16 * (a + 2 * 1) = h + 16 * (a + 1 + 1) by ring]; exact inv₁,
      by rw [h6₁]; omega, by rw [h7₁]; omega, le_rfl, by omega, m₁, f₁⟩
    exact ⟨_, s₂, Exec.loopNext x₁ (by rw [hc₁, decide_eq_true hg]) x₂, inv₂, m₂, f₂⟩
  · have e : b = 1 := by omega
    refine ⟨_, s₁, Exec.loopExit x₁ (by rw [hc₁, decide_eq_false hg]), ?_, m₁, f₁⟩
    rw [e, show a + 1 = 0 + (a + 1) by ring, show h + 16 * (a + 2 * 1) = h + 16 * (a + 1 + 1) by ring]
    exact inv₁

end rind.aarch64.chacha20poly1305asm
