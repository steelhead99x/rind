module
public import Rind.Aarch64.ChaCha20Poly1305OpenBlocks
public import Rind.Aarch64.ChaCha20Poly1305SealLoop
@[expose] public section

open VG VG.AArch64 rind.aarch64.asm rind.spec.poly1305 Rind.AArch64.ChaCha20Poly1305 rind.spec
open VG.Spec.Poly1305 (bytesAt)

set_option linter.unusedSimpArgs false

/-!
# Open's main loop's tails

Open hashes its input before it overwrites it. An iteration of its main loop
with fewer than 192 bytes left computes one, two, or three blocks of the key
stream while it hashes the rest's whole blocks, stores all but the last
(`tail64_ok`, `tail128_ok`, `tail192_ok`), and leaves the loop with the
tail's `OInv` (`oinv_of`); `Rind.Aarch64.ChaCha20Poly1305OpenMain` runs the
other iterations and the loop.

The tails' rounds and hashes run in loops whose blocks `TS` states
generically: `P d` of the blocks after `d` double rounds, and the input
hashed up to `h`.
-/

namespace rind.aarch64.chacha20poly1305asm

local notation "W" => ofVWords

/-! ## Loops that run a known number of times -/

/-- A loop whose body runs `n ≥ 1` times, its condition holding after each but the last. -/
theorem count_loop {body : Prog I} {c : Rind.AArch64.Cond} (Inv : Nat → S → Prop) {Q : S → Prop} (n : Nat)
    (hn : 1 ≤ n) (hstep : ∀ k s, Inv k s → k < n → ∃ t s', Exec I body s t s' ∧
      I.eval c s' = some (decide (k + 1 < n)) ∧ Inv (k + 1) s') (s : S) (h0 : Inv 0 s)
    (hQ : ∀ s, Inv n s → Q s) :
    ∃ t s', Exec I (.loop body c) s t s' ∧ Q s' := by
  obtain ⟨t, s', e, hI⟩ : ∃ t s', Exec I (.loop body c) s t s' ∧ Inv n s' := by
    refine loop_until (fun k s => Inv k s ∧ k < n) (Inv n) n (fun k s hI => ?_) 0 s ⟨h0, hn⟩
    obtain ⟨t, s', x, hc, hI'⟩ := hstep k s hI.1 hI.2
    by_cases h : k + 1 < n
    · exact ⟨t, s', x, Or.inl ⟨by rw [hc, decide_eq_true h], hI.2, hI', h⟩⟩
    · exact ⟨t, s', x, Or.inr ⟨by rw [hc, decide_eq_false h], by rwa [show n = k + 1 by omega]⟩⟩
  exact ⟨t, s', e, hQ s' hI⟩

/-! ## Rounds and hashes on any blocks -/

/-- `P d` of a state holds of any with its vector registers. -/
def VStable (P : Nat → S → Prop) : Prop := ∀ d s s', s'.vg.v = s.vg.v → P d s → P d s'

/-- `b` is a double round on the blocks `P` states, changing only `vs`. -/
def Round (b : List Ins) (P : Nat → S → Prop) (vs : List VReg) : Prop :=
  ∀ d s, P d s → ∃ s', execBlock I b s = some (s', []) ∧ P (d + 1) s' ∧ s'.vg.mem = s.vg.mem ∧ Frame s s' vs []

/-- The blocks `P` states after `d` double rounds, and `y` hashed up to `h`, from memory that holds it. -/
structure TS (c : Tc) (y : List (BitVec 8)) (lo hi : Nat) (P : Nat → S → Prop) (d h : Nat) (s : S) : Prop where
  blocks : P d s
  hashed : Hashed c y h s
  x3 : s.vg.gpr .x3 = c.buf + BitVec.ofNat 64 h
  d16 : h % 16 = 0
  le : lo ≤ h
  src : Src y c.buf lo hi s.vg
  keys : Keys c s

theorem TS.keep {c : Tc} {y : List (BitVec 8)} {lo hi : Nat} {P : Nat → S → Prop} {d h : Nat} {s s' : S}
    (hP : VStable P) (inv : TS c y lo hi P d h s) {vs gs} (f : Frame s s' vs gs) (hv : s'.vg.v = s.vg.v)
    (hm : s'.vg.mem = s.vg.mem) (h3 : Reg.x3 ∉ gs) (h8 : Reg.x8 ∉ gs) (h9 : Reg.x9 ∉ gs) (h10 : Reg.x10 ∉ gs)
    (h15 : Reg.x15 ∉ gs) (h16 : Reg.x16 ∉ gs) (h17 : Reg.x17 ∉ gs) : TS c y lo hi P d h s' :=
  ⟨hP _ _ _ hv inv.blocks, inv.hashed.frame f h8 h9 h10, by rw [f.gpr _ h3]; exact inv.x3, inv.d16, inv.le,
    inv.src.frame hm f.rd f.wr, inv.keys.frame f h15 h16 h17⟩

/-- One hash. -/
theorem ts_poly {c : Tc} {s0 : S} (ok : c.Ok s0) {y : List (BitVec 8)} {lo hi : Nat} {P : Nat → S → Prop}
    {d h : Nat} {s : S} (hP : VStable P) (inv : TS c y lo hi P d h s) (hh : h + 16 ≤ hi) :
    ∃ t s', execBlock I polyBlock s = some (s', t) ∧ TS c y lo hi P d (h + 16) s' ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' [] (.x3 :: polyRegs) := by
  obtain ⟨hb, hhs, h3, hd, hlo, hsrc, kk⟩ := inv
  obtain ⟨hm, hr⟩ := hsrc.2 h hlo hh
  obtain ⟨t, s', x', hh', a3, m', f'⟩ := polyBlock_step c s0 s ok kk y h hd (by have := hsrc.1; omega) hhs
    (c.buf + BitVec.ofNat 64 h) h3 hm hr
  exact ⟨t, s', x', ⟨hP _ _ _ (funext fun r => f'.v r (by simp)) hb, hh', by rw [a3, add_ofNat], by omega,
    by omega, hsrc.frame m' f'.rd f'.wr, kk.frame f' (by decide) (by decide) (by decide)⟩, m', f'⟩

/-- One double round. -/
theorem ts_round {c : Tc} {y : List (BitVec 8)} {lo hi : Nat} {P : Nat → S → Prop} {b : List Ins}
    {vs : List VReg} {d h : Nat} {s : S} (hb : Round b P vs) (inv : TS c y lo hi P d h s) :
    ∃ s', execBlock I b s = some (s', []) ∧ TS c y lo hi P (d + 1) h s' ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' vs [] := by
  obtain ⟨s', x', hp, m', f'⟩ := hb d s inv.blocks
  exact ⟨s', x', ⟨hp, inv.hashed.frame f' (by simp) (by simp) (by simp), by rw [f'.gpr _ (by simp)]; exact inv.x3,
    inv.d16, inv.le, inv.src.frame m' f'.rd f'.wr, inv.keys.frame f' (by simp) (by simp) (by simp)⟩, m', f'⟩

/-- `a` double rounds, counted down on `x6` while `x6 > 0`. -/
theorem roundsGt_ok {c : Tc} {y : List (BitVec 8)} {lo hi : Nat} {P : Nat → S → Prop} {b : List Ins}
    {vs : List VReg} (hP : VStable P) (hb : Round b P vs) (a : Nat) (ha : 1 ≤ a) (ha' : a < 2 ^ 61)
    (d h : Nat) (s : S) (inv : TS c y lo hi P d h s) (h6 : (s.vg.gpr .x6).toInt = a) :
    ∃ t s', Exec I (.loop (.block (b ++ [.subsImm .x6 .x6 1])) (.flags .gt)) s t s' ∧
      TS c y lo hi P (d + a) h s' ∧ s'.vg.mem = s.vg.mem ∧ Frame s s' vs [.x6] := by
  refine count_loop (fun k s' => TS c y lo hi P (d + k) h s' ∧ (s'.vg.gpr .x6).toInt = a - k ∧
    s'.vg.mem = s.vg.mem ∧ Frame s s' vs [.x6]) a ha ?_ s ⟨inv, by rw [h6]; simp, rfl, Frame.refl _ _ _⟩
    (fun _ ⟨i, _, m, f⟩ => ⟨i, m, f⟩)
  intro k s₁ ⟨inv₁, h6₁, m₁, f₁⟩ hk
  obtain ⟨s₂, x₂, inv₂, m₂, f₂⟩ := ts_round hb inv₁
  have e6 : s₂.vg.gpr .x6 = s₁.vg.gpr .x6 := f₂.gpr _ (by simp)
  obtain ⟨s₃, x₃, i₃, fl₃, m₃, v₃, f₃⟩ := subsImm_ok s₂ .x6 .x6 1 (by norm_num)
    (by rw [e6, h6₁]; constructor <;> omega)
  rw [e6, h6₁] at i₃ fl₃
  refine ⟨_, s₃, Exec.block (execBlock_append_of x₂ x₃), ?_, ?_, ?_, by rw [m₃, m₂, m₁], ?_⟩
  · show some (CondCode.holds s₃.vg .gt) = _
    rw [fl₃.gt]
    by_cases hg : k + 1 < a <;> simp [hg] <;> omega
  · rw [← Nat.add_assoc]
    exact inv₂.keep hP f₃ v₃ m₃ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [i₃]; push_cast; ring
  · exact f₁.trans ((f₂.mono (fun _ h => h) (by simp)).trans (f₃.mono (by simp) (fun _ h => h)))

/-- `z + 1` double rounds, counted down on `x6` while `x6 ≥ 0`. -/
theorem roundsGe_ok {c : Tc} {y : List (BitVec 8)} {lo hi : Nat} {P : Nat → S → Prop} {b : List Ins}
    {vs : List VReg} (hP : VStable P) (hb : Round b P vs) (z : Nat) (hz : z < 2 ^ 61)
    (d h : Nat) (s : S) (inv : TS c y lo hi P d h s) (h6 : (s.vg.gpr .x6).toInt = z) :
    ∃ t s', Exec I (.loop (.block (b ++ [.subsImm .x6 .x6 1])) (.flags .ge)) s t s' ∧
      TS c y lo hi P (d + (z + 1)) h s' ∧ s'.vg.mem = s.vg.mem ∧ Frame s s' vs [.x6] := by
  refine count_loop (fun k s' => TS c y lo hi P (d + k) h s' ∧ (s'.vg.gpr .x6).toInt = z - k ∧
    s'.vg.mem = s.vg.mem ∧ Frame s s' vs [.x6]) (z + 1) (by omega) ?_ s
    ⟨inv, by rw [h6]; simp, rfl, Frame.refl _ _ _⟩ (fun _ ⟨i, _, m, f⟩ => ⟨i, m, f⟩)
  intro k s₁ ⟨inv₁, h6₁, m₁, f₁⟩ hk
  obtain ⟨s₂, x₂, inv₂, m₂, f₂⟩ := ts_round hb inv₁
  have e6 : s₂.vg.gpr .x6 = s₁.vg.gpr .x6 := f₂.gpr _ (by simp)
  obtain ⟨s₃, x₃, i₃, fl₃, m₃, v₃, f₃⟩ := subsImm_ok s₂ .x6 .x6 1 (by norm_num)
    (by rw [e6, h6₁]; constructor <;> omega)
  rw [e6, h6₁] at i₃ fl₃
  refine ⟨_, s₃, Exec.block (execBlock_append_of x₂ x₃), ?_, ?_, ?_, by rw [m₃, m₂, m₁], ?_⟩
  · show some (CondCode.holds s₃.vg .ge) = _
    rw [fl₃.ge]
    by_cases hg : k + 1 < z + 1 <;> simp [hg] <;> omega
  · rw [← Nat.add_assoc]
    exact inv₂.keep hP f₃ v₃ m₃ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [i₃]; push_cast; ring
  · exact f₁.trans ((f₂.mono (fun _ h => h) (by simp)).trans (f₃.mono (by simp) (fun _ h => h)))

/-- `n` hashes, each with a double round, counted down on `x4` while `x4 ≠ 0`. -/
theorem hashRounds_ok {c : Tc} {s0 : S} (ok : c.Ok s0) {y : List (BitVec 8)} {lo hi : Nat}
    {P : Nat → S → Prop} {b : List Ins} {vs : List VReg} (hP : VStable P) (hb : Round b P vs) (n : Nat)
    (hn : 1 ≤ n) (hn' : n < 2 ^ 61) (d h : Nat) (s : S) (inv : TS c y lo hi P d h s)
    (h4 : s.vg.gpr .x4 = BitVec.ofNat 64 n) (hroom : h + 16 * n ≤ hi) :
    ∃ t s', Exec I (.loop (.block ([.vg (.subImm .x .x4 .x4 1)] ++ polyBlock ++ b)) (.vg (.nonzero .x .x4))) s t s' ∧
      TS c y lo hi P (d + n) (h + 16 * n) s' ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' vs (.x3 :: .x4 :: polyRegs) := by
  refine count_loop (fun k s' => TS c y lo hi P (d + k) (h + 16 * k) s' ∧
    s'.vg.gpr .x4 = BitVec.ofNat 64 (n - k) ∧ s'.vg.mem = s.vg.mem ∧ Frame s s' vs (.x3 :: .x4 :: polyRegs)) n hn
    ?_ s ⟨inv, by rw [h4, Nat.sub_zero], rfl, Frame.refl _ _ _⟩ (fun _ ⟨i, _, m, f⟩ => ⟨i, m, f⟩)
  intro k s₁ ⟨inv₁, h4₁, m₁, f₁⟩ hk
  obtain ⟨s₂, x₂, h4₂, m₂, v₂, f₂⟩ := dec4_ok s₁ (n - k) (by omega) (by omega) h4₁
  have inv₂ := inv₁.keep hP f₂ v₂ m₂ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  obtain ⟨t₃, s₃, x₃, inv₃, m₃, f₃⟩ := ts_poly ok hP inv₂ (by omega)
  obtain ⟨s₄, x₄, inv₄, m₄, f₄⟩ := ts_round hb inv₃
  have e4 : s₄.vg.gpr .x4 = BitVec.ofNat 64 (n - (k + 1)) := by
    rw [f₄.gpr _ (by simp), f₃.gpr _ (by decide), h4₂, Nat.sub_sub]
  rw [List.append_assoc]
  refine ⟨_, s₄, Exec.block (execBlock_append_of x₂ (execBlock_append_of x₃ x₄)), ?_, ?_, e4,
    by rw [m₄, m₃, m₂, m₁], ?_⟩
  · rw [nonzero4 s₄ (n - (k + 1)) (by omega) e4]
    by_cases hg : k + 1 < n <;> simp [hg] <;> omega
  · rw [show d + (k + 1) = d + k + 1 by ring, show h + 16 * (k + 1) = h + 16 * k + 16 by ring]
    exact inv₄
  · exact f₁.trans ((f₂.mono (by simp) (by decide)).trans ((f₃.mono (by simp) (by decide)).trans
      (f₄.mono (fun _ h => h) (by simp))))

/-- `n` hashes, each with a double round before it, counted down on `x7` while `x7 > 0`. -/
theorem polyRoundsGt_ok {c : Tc} {s0 : S} (ok : c.Ok s0) {y : List (BitVec 8)} {lo hi : Nat}
    {P : Nat → S → Prop} {b : List Ins} {vs : List VReg} (hP : VStable P) (hb : Round b P vs) (n : Nat)
    (hn : 1 ≤ n) (hn' : n < 2 ^ 61) (d h : Nat) (s : S) (inv : TS c y lo hi P d h s)
    (h7 : (s.vg.gpr .x7).toInt = n) (hroom : h + 16 * n ≤ hi) :
    ∃ t s', Exec I (.loop (.block (polyBlock ++ b ++ [.subsImm .x7 .x7 1])) (.flags .gt)) s t s' ∧
      TS c y lo hi P (d + n) (h + 16 * n) s' ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' vs (.x3 :: .x7 :: polyRegs) := by
  refine count_loop (fun k s' => TS c y lo hi P (d + k) (h + 16 * k) s' ∧
    (s'.vg.gpr .x7).toInt = n - k ∧ s'.vg.mem = s.vg.mem ∧ Frame s s' vs (.x3 :: .x7 :: polyRegs)) n hn
    ?_ s ⟨inv, by rw [h7]; simp, rfl, Frame.refl _ _ _⟩ (fun _ ⟨i, _, m, f⟩ => ⟨i, m, f⟩)
  intro k s₁ ⟨inv₁, h7₁, m₁, f₁⟩ hk
  obtain ⟨t₂, s₂, x₂, inv₂, m₂, f₂⟩ := ts_poly ok hP inv₁ (by omega)
  obtain ⟨s₃, x₃, inv₃, m₃, f₃⟩ := ts_round hb inv₂
  have e7 : s₃.vg.gpr .x7 = s₁.vg.gpr .x7 := by rw [f₃.gpr _ (by simp), f₂.gpr _ (by decide)]
  obtain ⟨s₄, x₄, i₄, fl₄, m₄, v₄, f₄⟩ := subsImm_ok s₃ .x7 .x7 1 (by norm_num)
    (by rw [e7, h7₁]; constructor <;> omega)
  rw [e7, h7₁] at i₄ fl₄
  rw [List.append_assoc]
  refine ⟨_, s₄, Exec.block (execBlock_append_of x₂ (execBlock_append_of x₃ x₄)), ?_, ?_, ?_,
    by rw [m₄, m₃, m₂, m₁], ?_⟩
  · show some (CondCode.holds s₄.vg .gt) = _
    rw [fl₄.gt]
    by_cases hg : k + 1 < n <;> simp [hg] <;> omega
  · rw [show d + (k + 1) = d + k + 1 by ring, show h + 16 * (k + 1) = h + 16 * k + 16 by ring]
    exact inv₃.keep hP f₄ v₄ m₄ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [i₄]; push_cast; ring
  · exact f₁.trans ((f₂.mono (by simp) (by decide)).trans ((f₃.mono (fun _ h => h) (by simp)).trans
      (f₄.mono (by simp) (by decide))))

/-- `n` hashes, counted down on `x4` while `x4 ≠ 0`. -/
theorem hashLoop_ok {c : Tc} {s0 : S} (ok : c.Ok s0) {y : List (BitVec 8)} {lo hi : Nat}
    {P : Nat → S → Prop} (hP : VStable P) (n : Nat) (hn : 1 ≤ n) (hn' : n < 2 ^ 61) (d h : Nat) (s : S)
    (inv : TS c y lo hi P d h s) (h4 : s.vg.gpr .x4 = BitVec.ofNat 64 n) (hroom : h + 16 * n ≤ hi) :
    ∃ t s', Exec I (.loop (.block (polyBlock ++ [.vg (.subImm .x .x4 .x4 1)])) (.vg (.nonzero .x .x4))) s t s' ∧
      TS c y lo hi P d (h + 16 * n) s' ∧ s'.vg.mem = s.vg.mem ∧ Frame s s' [] (.x3 :: .x4 :: polyRegs) := by
  refine count_loop (fun k s' => TS c y lo hi P d (h + 16 * k) s' ∧
    s'.vg.gpr .x4 = BitVec.ofNat 64 (n - k) ∧ s'.vg.mem = s.vg.mem ∧ Frame s s' [] (.x3 :: .x4 :: polyRegs)) n hn
    ?_ s ⟨inv, by rw [h4, Nat.sub_zero], rfl, Frame.refl _ _ _⟩ (fun _ ⟨i, _, m, f⟩ => ⟨i, m, f⟩)
  intro k s₁ ⟨inv₁, h4₁, m₁, f₁⟩ hk
  obtain ⟨t₂, s₂, x₂, inv₂, m₂, f₂⟩ := ts_poly ok hP inv₁ (by omega)
  obtain ⟨s₃, x₃, h4₃, m₃, v₃, f₃⟩ := dec4_ok s₂ (n - k) (by omega) (by omega)
    (by rw [f₂.gpr _ (by decide), h4₁])
  have e4 : s₃.vg.gpr .x4 = BitVec.ofNat 64 (n - (k + 1)) := by rw [h4₃, Nat.sub_sub]
  refine ⟨_, s₃, Exec.block (execBlock_append_of x₂ x₃), ?_, ?_, e4, by rw [m₃, m₂, m₁], ?_⟩
  · rw [nonzero4 s₃ (n - (k + 1)) (by omega) e4]
    by_cases hg : k + 1 < n <;> simp [hg] <;> omega
  · rw [show h + 16 * (k + 1) = h + 16 * k + 16 by ring]
    exact inv₂.keep hP f₃ v₃ m₃ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact f₁.trans ((f₂.mono (by simp) (by decide)).trans (f₃.mono (by simp) (by decide)))

/-- The main loop's first rounds: `n` iterations of a hash, `roundA`, a hash, and `roundB`, counted down on
`x7` while `x7 > 0`. -/
theorem openNest_ok (c : Tc) (s0 : S) (ok : c.Ok s0) (y : List (BitVec 8)) (lo hi : Nat) (x : List chacha20.Word)
    (hx : x.length = 16) (m : Nat) (n : Nat) (hn : 1 ≤ n) (hn' : n ≤ 10) (d h : Nat) (s : S)
    (inv : RS c y lo hi x m d h s) (h7 : (s.vg.gpr .x7).toInt = n) (hroom : h + 32 * n ≤ hi) :
    ∃ t s', Exec I (.loop (.block (polyBlock ++ roundA ++ polyBlock ++ roundB ++ [.subsImm .x7 .x7 1]))
        (.flags .gt)) s t s' ∧
      RS c y lo hi x m (d + n) (h + 32 * n) s' ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' roundV (.x3 :: .x7 :: polyRegs) := by
  refine count_loop (fun k s' => RS c y lo hi x m (d + k) (h + 32 * k) s' ∧
    (s'.vg.gpr .x7).toInt = n - k ∧ s'.vg.mem = s.vg.mem ∧ Frame s s' roundV (.x3 :: .x7 :: polyRegs)) n hn
    ?_ s ⟨inv, by rw [h7]; simp, rfl, Frame.refl _ _ _⟩ (fun _ ⟨i, _, m, f⟩ => ⟨i, m, f⟩)
  intro k s₁ ⟨inv₁, h7₁, m₁, f₁⟩ hk
  obtain ⟨t₂, s₂, x₂, inv₂, m₂, f₂⟩ := poly_rs c s0 ok y lo hi x m _ _ s₁ inv₁ (by omega)
  obtain ⟨t₃, s₃, x₃, inv₃, m₃, f₃⟩ := mix_rs c s0 ok y lo hi x hx m _ _ s₂ inv₂ (by omega)
  have e7 : s₃.vg.gpr .x7 = s₁.vg.gpr .x7 := by rw [f₃.gpr _ (by decide), f₂.gpr _ (by decide)]
  obtain ⟨s₄, x₄, i₄, fl₄, m₄, v₄, f₄⟩ := subsImm_ok s₃ .x7 .x7 1 (by norm_num)
    (by rw [e7, h7₁]; constructor <;> omega)
  rw [e7, h7₁] at i₄ fl₄
  have e := execBlock_append_of x₂ (execBlock_append_of x₃ x₄)
  simp only [List.append_assoc] at e
  refine ⟨_, s₄, Exec.block e, ?_, ?_, ?_, by rw [m₄, m₃, m₂, m₁], ?_⟩
  · show some (CondCode.holds s₄.vg .gt) = _
    rw [fl₄.gt]
    by_cases hg : k + 1 < n <;> simp [hg] <;> omega
  · rw [show d + (k + 1) = d + k + 1 by ring, show h + 32 * (k + 1) = h + 32 * k + 16 + 16 by ring]
    exact inv₃.keep f₄ v₄ m₄ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [i₄]; push_cast; ring
  · exact f₁.trans ((f₂.mono (by simp) (by decide)).trans ((f₃.mono (fun _ h => h) (by decide)).trans
      (f₄.mono (by simp) (by decide))))

/-! ## The input in memory -/

/-- The input from byte `j` on, which the output has not reached. -/
theorem src_of (c : Tc) (s0 : S) (ok : c.Ok s0) (g : VG.AArch64.State) (j : Nat) (hj : j ≤ c.len)
    (hm : MemOut g.mem c.Mb c.buf (c.out.take j)) (hw : g.wr = s0.vg.wr) : Src c.msg c.buf j c.len g := by
  have hl := ok.len
  refine ⟨by rw [bytesAt_length], fun h hlo hhi => ⟨?_, ?_⟩⟩
  · rw [bytesAt_agree (hm.agree _ 16 fun k hk => ?_), Tc.msg, bytesAt_drop _ _ (by omega),
      bytesAt_take _ _ (by omega)]
    rw [List.length_take, add_ofNat, add_sub_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · exact inRegions_rw (by rw [hw]; exact ok.region h 16 (by omega) (by norm_num))

theorem OInv.self {c : Tc} {s0 s : S} {j : Nat} (inv : OInv c s0 j s) : OInv c s j s :=
  ⟨inv.x0, inv.x1, inv.x2, inv.le, inv.room, inv.d16, inv.mem, inv.ks, Frame.refl _ _ _, inv.hashed⟩

/-! ## The tails -/

/-- A tail's start, `64 b` bytes in: `x0`, `x1`, and `x3` there, `x2` the bytes left and `x4` their whole
blocks, the output stored and the input hashed up to there, the state's rows, and the counters from
block `b + 1`. -/
structure TIn (l : LCtx) (sR : S) (b : Nat) (s : S) : Prop where
  x0 : s.vg.gpr .x0 = l.c.buf + BitVec.ofNat 64 (64 * b)
  x1 : s.vg.gpr .x1 = l.c.buf + BitVec.ofNat 64 (64 * b)
  x2 : s.vg.gpr .x2 = BitVec.ofNat 64 (l.c.len - 64 * b)
  x3 : s.vg.gpr .x3 = l.c.buf + BitVec.ofNat 64 (64 * b)
  x4 : s.vg.gpr .x4 = BitVec.ofNat 64 ((l.c.len - 64 * b) / 16)
  lt : 64 * b < l.c.len
  hashed : Hashed l.c l.c.msg (64 * b) s
  mem : MemOut s.vg.mem l.c.Mb l.c.buf (l.c.out.take (64 * b))
  rows : Rows s .v24 .v28 .v29 .v30 l.x
  v25 : s.vg.v .v25 = ctrs (b + 1)
  v26 : s.vg.v .v26 = rot8Tbl
  keys : Keys l.c s
  wr : s.vg.wr = sR.vg.wr

/-- What a tail leaves: the tail's start, with `c`'s keys and `x5`, from `s`. -/
def TOut (l : LCtx) (s s' : S) : Prop :=
  ∃ j, OInv l.c s' j s' ∧ Keys l.c s' ∧ s'.vg.gpr .x5 = s.vg.gpr .x5 ∧ Frame s s' loopV loopG

/-- The tail's start from `j` bytes in, with the key stream from there in the first block's rows. -/
theorem oinv_of (l : LCtx) (sR : S) (ok : l.Ok sR) (s : S) (b : Nat) (nb : Nat) (hnb : nb ≤ 5)
    (hx0 : s.vg.gpr .x0 = l.c.buf + BitVec.ofNat 64 (64 * b))
    (hx1 : s.vg.gpr .x1 = l.c.buf + BitVec.ofNat 64 (64 * b))
    (hx2 : s.vg.gpr .x2 = BitVec.ofNat 64 (l.c.len - 64 * b)) (hle : 64 * b ≤ l.c.len)
    (hroom : l.c.len ≤ 64 * b + 64) (hlen : l.c.len ≤ 64 * (b + nb))
    (hm : MemOut s.vg.mem l.c.Mb l.c.buf (l.c.out.take (64 * b)))
    (hr : ∀ i < nb, RowsAt s i (keyBlock (bump l.x (b + i + 1))))
    (hh : Hashed l.c l.c.msg (16 * (l.c.len / 16)) s) : OInv l.c s (64 * b) s := by
  have hN := ok.N
  refine ⟨hx0, hx1, hx2, hle, hroom, by omega, hm, ?_, Frame.refl _ _ _, hh⟩
  rw [ok.ks]
  exact KS_rows l.x ok.hx s l.N b nb l.c.len (by omega) hnb hlen hr

/-- The 64-byte tail: one block, ten double rounds, with the input's last whole blocks hashed between the
last of them. -/
def tail64 : Prog I :=
  seqs [.block t64Init, .loop (.block (doubleRound1 ++ [.subsImm .x6 .x6 1])) (.flags .gt),
    .ite (.vg (.zero .x .x4)) (.block [])
      (.loop (.block ([.vg (.subImm .x .x4 .x4 1)] ++ polyBlock ++ doubleRound1)) (.vg (.nonzero .x .x4))),
    .block t64Fin]

set_option maxHeartbeats 1000000 in
theorem tail64_ok (l : LCtx) (sR : S) (ok : l.Ok sR) (b : Nat) (s : S) (ti : TIn l sR b s)
    (hr : l.c.len ≤ 64 * b + 64) :
    ∃ t s', Exec I tail64 s t s' ∧ TOut l s s' := by
  have hx := ok.hx
  have hl := ok.tc.len
  have hN := ok.N
  have hlt := ti.lt
  set q := (l.c.len - 64 * b) / 16 with hq
  have hq4 : q ≤ 4 := by omega
  obtain ⟨s₁, x₁, A₁, v23₁, x6₁, m₁, f₁⟩ := t64Init_ok s l.x hx ti.rows (b + 1) ti.v25
  have h6 : (s₁.vg.gpr .x6).toInt = ((10 - q : Nat) : Int) := by
    rw [x6₁, ti.x4, show (10#64 : BitVec 64) = BitVec.ofNat 64 10 from rfl, ofNat_sub _ _ (by omega) (by norm_num),
      toInt_ofNat_small _ (by omega)]
  let P : Nat → S → Prop := fun d s =>
    Rows s .v0 .v5 .v10 .v15 (chacha20.innerBlock^[d] (bump l.x (b + 1))) ∧ s.vg.v .v26 = rot8Tbl
  have hP : VStable P := fun d s s' hv h => by simpa only [P, Rows, hv] using h
  have hR : Round doubleRound1 P [.v0, .v5, .v10, .v15, .v20] := fun d s ⟨h1, h26⟩ => by
    obtain ⟨s', x', h1', hm, f⟩ := doubleRound1_ok s _ (by rw [iterate_length, bump_length, hx]) h1 h26
    simp only [← Function.iterate_succ_apply' chacha20.innerBlock] at h1'
    exact ⟨s', x', ⟨h1', by rw [f.v _ (by decide), h26]⟩, hm, f⟩
  have ts₁ : TS l.c l.c.msg (64 * b) l.c.len P 0 (64 * b) s₁ :=
    ⟨⟨A₁, by rw [f₁.v _ (by decide), ti.v26]⟩, ti.hashed.frame f₁ (by decide) (by decide) (by decide),
      by rw [f₁.gpr _ (by decide), ti.x3], by omega, le_rfl,
      src_of l.c sR ok.tc s₁.vg _ (by omega) (by rw [m₁]; exact ti.mem) (by rw [f₁.wr, ti.wr]),
      ti.keys.frame f₁ (by decide) (by decide) (by decide)⟩
  obtain ⟨t₂, s₂, x₂, ts₂, m₂, f₂⟩ := roundsGt_ok hP hR (10 - q) (by omega) (by omega) 0 (64 * b) s₁ ts₁ h6
  have e4 : s₂.vg.gpr .x4 = BitVec.ofNat 64 q := by rw [f₂.gpr _ (by decide), f₁.gpr _ (by decide), ti.x4]
  -- the hashes, with the last double rounds
  obtain ⟨t₃, s₃, x₃, ts₃, m₃, f₃⟩ : ∃ t s₃, Exec I (.ite (.vg (.zero .x .x4)) (.block [])
      (.loop (.block ([.vg (.subImm .x .x4 .x4 1)] ++ polyBlock ++ doubleRound1)) (.vg (.nonzero .x .x4)))) s₂ t s₃ ∧
      TS l.c l.c.msg (64 * b) l.c.len P 10 (64 * b + 16 * q) s₃ ∧ s₃.vg.mem = s₂.vg.mem ∧
      Frame s₂ s₃ [.v0, .v5, .v10, .v15, .v20] (.x3 :: .x4 :: polyRegs) := by
    by_cases hq0 : q = 0
    · refine ⟨_, s₂, Exec.iteT (by rw [zero4 s₂ q (by omega) e4, decide_eq_true hq0]) (Exec.block rfl), ?_, rfl,
        Frame.refl _ _ _⟩
      have e : 0 + (10 - q) = 10 := by omega
      rw [e] at ts₂
      rw [hq0, Nat.mul_zero, Nat.add_zero]; exact ts₂
    · obtain ⟨t, s₃, x, ts, m, f⟩ := hashRounds_ok ok.tc hP hR q (by omega) (by omega) _ _ s₂ ts₂ e4 (by omega)
      refine ⟨_, s₃, Exec.iteF (by rw [zero4 s₂ q (by omega) e4, decide_eq_false hq0]) x, ?_, m, f⟩
      rw [show 0 + (10 - q) + q = 10 by omega] at ts; exact ts
  have v23₃ : s₃.vg.v .v23 = W (BitVec.ofNat 32 (b + 1)) 0 0 0 := by
    rw [f₃.v _ (by decide), f₂.v _ (by decide), v23₁]
  have rows₃ : Rows s₃ .v24 .v28 .v29 .v30 l.x :=
    ((ti.rows.frame f₁ (by decide) (by decide) (by decide) (by decide)).frame f₂ (by decide) (by decide)
      (by decide) (by decide)).frame f₃ (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s₄, x₄, A₄, m₄, f₄⟩ := t64Fin_ok s₃ l.x hx rows₃ (b + 1) ts₃.blocks.1 v23₃
  have F : Frame s s₄ loopV loopG :=
    (f₁.mono (by decide) (by decide)).trans ((f₂.mono (by decide) (by decide)).trans
      ((f₃.mono (by decide) (by decide)).trans (f₄.mono (by decide) (by decide))))
  have g : ∀ r ∈ [Reg.x0, .x1, .x2, .x5], s₄.vg.gpr r = s.vg.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      rw [f₄.gpr _ (by decide), f₃.gpr _ (by decide), f₂.gpr _ (by decide), f₁.gpr _ (by decide)]
  refine ⟨_, s₄, Exec.seq (Exec.block x₁) (Exec.seq x₂ (Exec.seq x₃ (Exec.block x₄))), 64 * b,
    oinv_of l sR ok s₄ b 1 (by norm_num) (by rw [g _ (by simp), ti.x0]) (by rw [g _ (by simp), ti.x1])
      (by rw [g _ (by simp), ti.x2]) (by omega) hr (by omega) (by rw [m₄, m₃, m₂, m₁]; exact ti.mem)
      (fun i hi => by interval_cases i; exact A₄) ?_,
    (ts₃.keys.frame f₄ (by decide) (by decide) (by decide)), g _ (by simp), F⟩
  rw [show 16 * (l.c.len / 16) = 64 * b + 16 * q by omega]
  exact ts₃.hashed.frame f₄ (by decide) (by decide) (by decide)

/-- The 128-byte tail: two blocks, ten double rounds with the input's last whole blocks hashed between
the last of them, and the first block's 64 bytes stored. -/
def tail128 : Prog I :=
  seqs [.block t128Init, .loop (.block (doubleRound2 ++ [.subsImm .x6 .x6 1])) (.flags .gt),
    .loop (.block ([.vg (.subImm .x .x4 .x4 1)] ++ polyBlock ++ doubleRound2)) (.vg (.nonzero .x .x4)),
    .block (t128Add ++ (xs64 (vr 1) (vr 6) (vr 11) (vr 16) ++ [.vg (.subImm .x .x2 .x2 64)]))]

set_option maxHeartbeats 1000000 in
theorem tail128_ok (l : LCtx) (sR : S) (ok : l.Ok sR) (b : Nat) (s : S) (ti : TIn l sR b s)
    (hr : 64 * b + 64 < l.c.len) (hr' : l.c.len ≤ 64 * b + 128) :
    ∃ t s', Exec I tail128 s t s' ∧ TOut l s s' := by
  have hx := ok.hx
  have hl := ok.tc.len
  have hN := ok.N
  have hkl := ok.tc.ks
  have hlt := ti.lt
  set q := (l.c.len - 64 * b) / 16 with hq
  have hq4 : 4 ≤ q ∧ q ≤ 8 := by omega
  obtain ⟨s₁, x₁, A₁, B₁, v22₁, v23₁, x6₁, m₁, f₁⟩ := t128Init_ok s l.x hx ti.rows (b + 1) ti.v25 ti.keys.x15
  have h6 : (s₁.vg.gpr .x6).toInt = ((10 - q : Nat) : Int) := by
    rw [x6₁, ti.x4, show (10#64 : BitVec 64) = BitVec.ofNat 64 10 from rfl, ofNat_sub _ _ (by omega) (by norm_num),
      toInt_ofNat_small _ (by omega)]
  let P : Nat → S → Prop := fun d s =>
    Rows s .v0 .v5 .v10 .v15 (chacha20.innerBlock^[d] (bump l.x (b + 1 + 1))) ∧
      Rows s .v1 .v6 .v11 .v16 (chacha20.innerBlock^[d] (bump l.x (b + 1))) ∧ s.vg.v .v26 = rot8Tbl
  have hP : VStable P := fun d s s' hv h => by simpa only [P, Rows, hv] using h
  have hR : Round doubleRound2 P [.v0, .v1, .v5, .v6, .v10, .v11, .v15, .v16, .v20] := fun d s ⟨h1, h2, h26⟩ => by
    obtain ⟨s', x', h1', h2', hm, f⟩ := doubleRound2_ok s _ _ (by rw [iterate_length, bump_length, hx])
      (by rw [iterate_length, bump_length, hx]) h1 h2 h26
    simp only [← Function.iterate_succ_apply' chacha20.innerBlock] at h1' h2'
    exact ⟨s', x', ⟨h1', h2', by rw [f.v _ (by decide), h26]⟩, hm, f⟩
  have ts₁ : TS l.c l.c.msg (64 * b) l.c.len P 0 (64 * b) s₁ :=
    ⟨⟨A₁, B₁, by rw [f₁.v _ (by decide), ti.v26]⟩, ti.hashed.frame f₁ (by decide) (by decide) (by decide),
      by rw [f₁.gpr _ (by decide), ti.x3], by omega, le_rfl,
      src_of l.c sR ok.tc s₁.vg _ (by omega) (by rw [m₁]; exact ti.mem) (by rw [f₁.wr, ti.wr]),
      ti.keys.frame f₁ (by decide) (by decide) (by decide)⟩
  obtain ⟨t₂, s₂, x₂, ts₂, m₂, f₂⟩ := roundsGt_ok hP hR (10 - q) (by omega) (by omega) 0 (64 * b) s₁ ts₁ h6
  have e4 : s₂.vg.gpr .x4 = BitVec.ofNat 64 q := by rw [f₂.gpr _ (by decide), f₁.gpr _ (by decide), ti.x4]
  obtain ⟨t₃, s₃, x₃, ts₃, m₃, f₃⟩ := hashRounds_ok ok.tc hP hR q (by omega) (by omega) _ _ s₂ ts₂ e4 (by omega)
  rw [show 0 + (10 - q) + q = 10 by omega] at ts₃
  have v₃ : ∀ r ∈ [VReg.v22, .v23], s₃.vg.v r = s₁.vg.v r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> rw [f₃.v _ (by decide), f₂.v _ (by decide)]
  have rows₃ : Rows s₃ .v24 .v28 .v29 .v30 l.x :=
    ((ti.rows.frame f₁ (by decide) (by decide) (by decide) (by decide)).frame f₂ (by decide) (by decide)
      (by decide) (by decide)).frame f₃ (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s₄, x₄, A₄, B₄, m₄, f₄⟩ := t128Add_ok s₃ l.x hx rows₃ (b + 1) ts₃.blocks.1 ts₃.blocks.2.1
    (by rw [v₃ _ (by simp), v22₁]) (by rw [v₃ _ (by simp), v23₁])
  have F₄ : Frame s s₄ loopV loopG :=
    (f₁.mono (by decide) (by decide)).trans ((f₂.mono (by decide) (by decide)).trans
      ((f₃.mono (by decide) (by decide)).trans (f₄.mono (by decide) (by decide))))
  have g₄ : ∀ r ∈ [Reg.x0, .x1, .x2, .x5], s₄.vg.gpr r = s.vg.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      rw [f₄.gpr _ (by decide), f₃.gpr _ (by decide), f₂.gpr _ (by decide), f₁.gpr _ (by decide)]
  -- the first block's 64 bytes
  obtain ⟨s₅, t₅, x₅, m₅, a0₅, a1₅, -, f₅⟩ := xs64_ok l.c l.x hx l.N ok.ks hkl hl s₄ 1 b (by norm_num)
    (by omega) (by omega) (by rw [g₄ _ (by simp), ti.x0]) (by rw [g₄ _ (by simp), ti.x1])
    (by rw [F₄.wr, ti.wr]; exact ok.tc.buf (by omega)) (by rw [m₄, m₃, m₂, m₁]; exact ti.mem) B₄
  obtain ⟨s₆, x₆, a2₆, -, m₆, f₆⟩ := subX2_ok s₅ 64 (by norm_num)
  have hA : RowsAt s₆ 0 (keyBlock (bump l.x (b + 1 + 0 + 1))) :=
    (A₄.frame f₅ (by decide) (by decide) (by decide) (by decide)).frame f₆ (by decide) (by decide) (by decide)
      (by decide)
  refine ⟨_, s₆, Exec.seq (Exec.block x₁) (Exec.seq x₂ (Exec.seq x₃ (Exec.block
      (execBlock_append_of x₄ (execBlock_append_of x₅ x₆))))), 64 * (b + 1),
    oinv_of l sR ok s₆ (b + 1) 1 (by norm_num) ?_ ?_ ?_ (by omega) (by omega) (by omega)
      (by rw [m₆, show 64 * (b + 1) = 64 * b + 64 by ring]; exact m₅) (fun i hi => by interval_cases i; exact hA) ?_,
    ((ts₃.keys.frame f₄ (by decide) (by decide) (by decide)).frame f₅ (by decide) (by decide) (by decide)).frame f₆
      (by decide) (by decide) (by decide),
    by rw [f₆.gpr _ (by decide), f₅.gpr _ (by decide), g₄ _ (by simp)],
    F₄.trans ((f₅.mono (by decide) (by decide)).trans (f₆.mono (by decide) (by decide)))⟩
  · rw [f₆.gpr _ (by decide), a0₅, show 64 * (b + 1) = 64 * b + 64 by ring]
  · rw [f₆.gpr _ (by decide), a1₅, show 64 * (b + 1) = 64 * b + 64 by ring]
  · rw [a2₆, f₅.gpr _ (by decide), g₄ _ (by simp), ti.x2, ofNat_sub _ _ (by omega) (by omega)]
    congr 1
  · rw [show 16 * (l.c.len / 16) = 64 * b + 16 * q by omega]
    exact ((ts₃.hashed.frame f₄ (by decide) (by decide) (by decide)).frame f₅ (by decide) (by decide)
      (by decide)).frame f₆ (by decide) (by decide) (by decide)

/-- The 192-byte tail: three blocks, ten double rounds with all but at most one of the input's last whole
blocks hashed between them, the rest hashed after, and the first two blocks' 128 bytes stored. -/
def tail192 : Prog I :=
  seqs [.block (t192V ++ (minCount ++ [.vg (.sub .x .x4 .x4 .x7)])),
    .loop (.block (polyBlock ++ doubleRound3 ++ [.subsImm .x7 .x7 1])) (.flags .gt),
    .block [.subsImm .x6 .x6 1],
    .ite (.flags .lt) (.block []) (.loop (.block (doubleRound3 ++ [.subsImm .x6 .x6 1])) (.flags .ge)),
    .ite (.vg (.zero .x .x4)) (.block [])
      (.loop (.block (polyBlock ++ [.vg (.subImm .x .x4 .x4 1)])) (.vg (.nonzero .x .x4))),
    .block (t192Add ++ (xs64 (vr 1) (vr 6) (vr 11) (vr 16) ++ (xs64 (vr 2) (vr 7) (vr 12) (vr 17) ++
      [.vg (.subImm .x .x2 .x2 128)])))]

theorem sub47_ok (s : S) (a b : Nat) (hb : b ≤ a) (ha : a < 2 ^ 64) (h4 : s.vg.gpr .x4 = BitVec.ofNat 64 a)
    (h7 : s.vg.gpr .x7 = BitVec.ofNat 64 b) :
    ∃ s', execBlock I [.vg (.sub .x .x4 .x4 .x7)] s = some (s', []) ∧ s'.vg.gpr .x4 = BitVec.ofNat 64 (a - b) ∧
      s'.vg.mem = s.vg.mem ∧ s'.vg.v = s.vg.v ∧ Frame s s' [] [.x4] := by
  apply ex_of_eq
  · rw [execBlock_acc]; a64_run [and_self]; rfl
  · rfl
  · refine ⟨?_, ?_⟩
    · a64_read; rw [h4, h7, ofNat_sub _ _ hb ha]
    · a64_out'

set_option maxHeartbeats 2000000 in
theorem tail192_ok (l : LCtx) (sR : S) (ok : l.Ok sR) (b : Nat) (s : S) (ti : TIn l sR b s)
    (hr : 64 * b + 128 < l.c.len) (hr' : l.c.len < 64 * b + 192) :
    ∃ t s', Exec I tail192 s t s' ∧ TOut l s s' := by
  have hx := ok.hx
  have hl := ok.tc.len
  have hN := ok.N
  have hkl := ok.tc.ks
  have hlt := ti.lt
  set q := (l.c.len - 64 * b) / 16 with hq
  have hq8 : 8 ≤ q ∧ q ≤ 11 := by omega
  -- the blocks, and the counts
  obtain ⟨s₁, x₁, A₁, B₁, C₁, v21₁, v22₁, v23₁, m₁, f₁⟩ := t192V_ok s l.x hx ti.rows (b + 1) ti.v25 ti.keys.x15
  obtain ⟨s₂, x₂, a6₂, a7₂, m₂, v₂, f₂⟩ := minCount_ok s₁ q (by omega) (by rw [f₁.gpr _ (by decide), ti.x4])
  obtain ⟨s₃, x₃, a4₃, m₃, v₃, f₃⟩ := sub47_ok s₂ q (min 10 q) (by omega) (by omega)
    (by rw [f₂.gpr _ (by decide), f₁.gpr _ (by decide), ti.x4]) a7₂
  have v₁₃ : s₃.vg.v = s₁.vg.v := by rw [v₃, v₂]
  let P : Nat → S → Prop := fun d s =>
    Rows s .v0 .v5 .v10 .v15 (chacha20.innerBlock^[d] (bump l.x (b + 1 + 2))) ∧
      Rows s .v1 .v6 .v11 .v16 (chacha20.innerBlock^[d] (bump l.x (b + 1))) ∧
      Rows s .v2 .v7 .v12 .v17 (chacha20.innerBlock^[d] (bump l.x (b + 1 + 1))) ∧ s.vg.v .v26 = rot8Tbl
  have hP : VStable P := fun d s s' hv h => by simpa only [P, Rows, hv] using h
  have hR : Round doubleRound3 P [.v0, .v1, .v2, .v5, .v6, .v7, .v10, .v11, .v12, .v15, .v16, .v17, .v20] :=
    fun d s ⟨h1, h2, h3, h26⟩ => by
      obtain ⟨s', x', h1', h2', h3', hm, f⟩ := doubleRound3_ok s _ _ _ (by rw [iterate_length, bump_length, hx])
        (by rw [iterate_length, bump_length, hx]) (by rw [iterate_length, bump_length, hx]) h1 h2 h3 h26
      simp only [← Function.iterate_succ_apply' chacha20.innerBlock] at h1' h2' h3'
      exact ⟨s', x', ⟨h1', h2', h3', by rw [f.v _ (by decide), h26]⟩, hm, f⟩
  have F₃ : Frame s s₃ [.v0, .v1, .v2, .v5, .v6, .v7, .v10, .v11, .v12, .v15, .v16, .v17, .v21, .v22, .v23]
      [.x4, .x6, .x7] :=
    (f₁.mono (fun _ h => h) (by simp)).trans ((f₂.mono (by simp) (by decide)).trans (f₃.mono (by simp) (by decide)))
  have ts₃ : TS l.c l.c.msg (64 * b) l.c.len P 0 (64 * b) s₃ :=
    ⟨⟨by simpa only [Rows, v₁₃, Function.iterate_zero_apply] using A₁,
      by simpa only [Rows, v₁₃, Function.iterate_zero_apply] using B₁,
      by simpa only [Rows, v₁₃, Function.iterate_zero_apply] using C₁,
      by rw [F₃.v _ (by decide), ti.v26]⟩, ti.hashed.frame F₃ (by decide) (by decide) (by decide),
      by rw [F₃.gpr _ (by decide), ti.x3], by omega, le_rfl,
      src_of l.c sR ok.tc s₃.vg _ (by omega) (by rw [m₃, m₂, m₁]; exact ti.mem) (by rw [F₃.wr, ti.wr]),
      ti.keys.frame F₃ (by decide) (by decide) (by decide)⟩
  -- the rounds with a hash before each
  obtain ⟨t₄, s₄, x₄, ts₄, m₄, f₄⟩ := polyRoundsGt_ok ok.tc hP hR (min 10 q) (by omega) (by omega) 0 (64 * b) s₃
    ts₃ (by rw [f₃.gpr _ (by decide), a7₂, toInt_ofNat_small _ (by omega)]) (by omega)
  have e6 : (s₄.vg.gpr .x6).toInt = 10 - q := by rw [f₄.gpr _ (by decide), f₃.gpr _ (by decide), a6₂]
  obtain ⟨s₅, x₅, i₅, fl₅, m₅, v₅, f₅⟩ := subsImm_ok s₄ .x6 .x6 1 (by norm_num) (by rw [e6]; constructor <;> omega)
  rw [e6] at i₅ fl₅
  have ts₅ := ts₄.keep hP f₅ v₅ m₅ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  -- the rounds left
  obtain ⟨t₆, s₆, x₆, ts₆, m₆, f₆⟩ : ∃ t s₆, Exec I (.ite (.flags .lt) (.block [])
      (.loop (.block (doubleRound3 ++ [.subsImm .x6 .x6 1])) (.flags .ge))) s₅ t s₆ ∧
      TS l.c l.c.msg (64 * b) l.c.len P 10 (64 * b + 16 * min 10 q) s₆ ∧ s₆.vg.mem = s₅.vg.mem ∧
      Frame s₅ s₆ [.v0, .v1, .v2, .v5, .v6, .v7, .v10, .v11, .v12, .v15, .v16, .v17, .v20] [.x6] := by
    have hlt : I.eval (.flags .lt) s₅ = some (decide ((10 : Int) - q - 1 < 0)) := by
      show some (CondCode.holds s₅.vg .lt) = _; rw [fl₅.lt]; simp
    by_cases h10 : 10 ≤ q
    · refine ⟨_, s₅, Exec.iteT (by rw [hlt, decide_eq_true (by omega)]) (Exec.block rfl), ?_, rfl,
        Frame.refl _ _ _⟩
      have e : 0 + min 10 q = 10 := by omega
      rw [e] at ts₅; exact ts₅
    · obtain ⟨t, s₆, x, ts, m, f⟩ := roundsGe_ok hP hR (9 - q) (by omega) _ _ s₅ ts₅
        (by rw [i₅]; push_cast; omega)
      refine ⟨_, s₆, Exec.iteF (by rw [hlt, decide_eq_false (by omega)]) x, ?_, m, f⟩
      rw [show 0 + min 10 q + (9 - q + 1) = 10 by omega] at ts; exact ts
  -- the hash left
  have e4 : s₆.vg.gpr .x4 = BitVec.ofNat 64 (q - min 10 q) := by
    rw [f₆.gpr _ (by decide), f₅.gpr _ (by decide), f₄.gpr _ (by decide), a4₃]
  obtain ⟨t₇, s₇, x₇, ts₇, m₇, f₇⟩ : ∃ t s₇, Exec I (.ite (.vg (.zero .x .x4)) (.block [])
      (.loop (.block (polyBlock ++ [.vg (.subImm .x .x4 .x4 1)])) (.vg (.nonzero .x .x4)))) s₆ t s₇ ∧
      TS l.c l.c.msg (64 * b) l.c.len P 10 (64 * b + 16 * q) s₇ ∧ s₇.vg.mem = s₆.vg.mem ∧
      Frame s₆ s₇ [] (.x3 :: .x4 :: polyRegs) := by
    by_cases h0 : q - min 10 q = 0
    · refine ⟨_, s₆, Exec.iteT (by rw [zero4 s₆ _ (by omega) e4, decide_eq_true h0]) (Exec.block rfl), ?_, rfl,
        Frame.refl _ _ _⟩
      have e : 64 * b + 16 * min 10 q = 64 * b + 16 * q := by omega
      rw [e] at ts₆; exact ts₆
    · obtain ⟨t, s₇, x, ts, m, f⟩ := hashLoop_ok ok.tc hP (q - min 10 q) (by omega) (by omega) _ _ s₆ ts₆ e4
        (by omega)
      refine ⟨_, s₇, Exec.iteF (by rw [zero4 s₆ _ (by omega) e4, decide_eq_false h0]) x, ?_, m, f⟩
      rw [show 64 * b + 16 * min 10 q + 16 * (q - min 10 q) = 64 * b + 16 * q by omega] at ts; exact ts
  have F₇ : Frame s s₇ loopV loopG :=
    (F₃.mono (by decide) (by decide)).trans ((f₄.mono (by decide) (by decide)).trans
      ((f₅.mono (by decide) (by decide)).trans ((f₆.mono (by decide) (by decide)).trans
        (f₇.mono (by decide) (by decide)))))
  have v₇ : ∀ r ∈ [VReg.v21, .v22, .v23], s₇.vg.v r = s₁.vg.v r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      rw [f₇.v _ (by decide), f₆.v _ (by decide), f₅.v _ (by decide), f₄.v _ (by decide), v₁₃]
  have rows₇ : Rows s₇ .v24 .v28 .v29 .v30 l.x :=
    (ti.rows.frame F₃ (by decide) (by decide) (by decide) (by decide)).frame
      ((f₄.mono (by decide) (by decide)).trans ((f₅.mono (by decide) (by decide)).trans
        ((f₆.mono (by decide) (by decide)).trans (f₇.mono (by decide) (by decide)))) : Frame s₃ s₇ loopV loopG)
      (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s₈, x₈, A₈, B₈, C₈, m₈, f₈⟩ := t192Add_ok s₇ l.x hx rows₇ (b + 1) ts₇.blocks.1 ts₇.blocks.2.1
    ts₇.blocks.2.2.1 (by rw [v₇ _ (by simp), v21₁]) (by rw [v₇ _ (by simp), v22₁]) (by rw [v₇ _ (by simp), v23₁])
  have F₈ : Frame s s₈ loopV loopG := F₇.trans (f₈.mono (by decide) (by decide))
  have g₈ : ∀ r ∈ [Reg.x0, .x1, .x2, .x5], s₈.vg.gpr r = s.vg.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      rw [f₈.gpr _ (by decide), f₇.gpr _ (by decide), f₆.gpr _ (by decide), f₅.gpr _ (by decide),
        f₄.gpr _ (by decide), F₃.gpr _ (by decide)]
  -- the first two blocks' 128 bytes
  obtain ⟨s₉, t₉, x₉, m₉, a0₉, a1₉, -, f₉⟩ := xs64_ok l.c l.x hx l.N ok.ks hkl hl s₈ 1 b (by norm_num)
    (by omega) (by omega) (by rw [g₈ _ (by simp), ti.x0]) (by rw [g₈ _ (by simp), ti.x1])
    (by rw [F₈.wr, ti.wr]; exact ok.tc.buf (by omega)) (by rw [m₈, m₇, m₆, m₅, m₄, m₃, m₂, m₁]; exact ti.mem) B₈
  obtain ⟨s₁₀, t₁₀, x₁₀, m₁₀, a0₁₀, a1₁₀, -, f₁₀⟩ := xs64_ok l.c l.x hx l.N ok.ks hkl hl s₉ 2 (b + 1)
    (by norm_num) (by omega) (by omega) (by rw [a0₉, show 64 * (b + 1) = 64 * b + 64 by ring])
    (by rw [a1₉, show 64 * (b + 1) = 64 * b + 64 by ring])
    (by rw [f₉.wr, F₈.wr, ti.wr]; exact ok.tc.buf (by omega)) (by rw [show 64 * (b + 1) = 64 * b + 64 by ring]; exact m₉)
    (C₈.frame f₉ (by decide) (by decide) (by decide) (by decide))
  obtain ⟨s₁₁, x₁₁, a2₁₁, -, m₁₁, f₁₁⟩ := subX2_ok s₁₀ 128 (by norm_num)
  have hA : RowsAt s₁₁ 0 (keyBlock (bump l.x (b + 2 + 0 + 1))) :=
    ((A₈.frame f₉ (by decide) (by decide) (by decide) (by decide)).frame f₁₀ (by decide) (by decide) (by decide)
      (by decide)).frame f₁₁ (by decide) (by decide) (by decide) (by decide)
  have e := execBlock_append_of x₈ (execBlock_append_of x₉ (execBlock_append_of x₁₀ x₁₁))
  refine ⟨_, s₁₁, Exec.seq (Exec.block (execBlock_append_of x₁ (execBlock_append_of x₂ x₃))) (Exec.seq x₄
      (Exec.seq (Exec.block x₅) (Exec.seq x₆ (Exec.seq x₇ (Exec.block e))))), 64 * (b + 2),
    oinv_of l sR ok s₁₁ (b + 2) 1 (by norm_num) ?_ ?_ ?_ (by omega) (by omega) (by omega)
      (by rw [m₁₁, show 64 * (b + 2) = 64 * (b + 1) + 64 by ring]; exact m₁₀)
      (fun i hi => by interval_cases i; exact hA) ?_,
    (((ts₇.keys.frame f₈ (by decide) (by decide) (by decide)).frame f₉ (by decide) (by decide) (by decide)).frame
      f₁₀ (by decide) (by decide) (by decide)).frame f₁₁ (by decide) (by decide) (by decide),
    by rw [f₁₁.gpr _ (by decide), f₁₀.gpr _ (by decide), f₉.gpr _ (by decide), g₈ _ (by simp)],
    F₈.trans ((f₉.mono (by decide) (by decide)).trans ((f₁₀.mono (by decide) (by decide)).trans
      (f₁₁.mono (by decide) (by decide))))⟩
  · rw [f₁₁.gpr _ (by decide), a0₁₀, show 64 * (b + 2) = 64 * (b + 1) + 64 by ring]
  · rw [f₁₁.gpr _ (by decide), a1₁₀, show 64 * (b + 2) = 64 * (b + 1) + 64 by ring]
  · rw [a2₁₁, f₁₀.gpr _ (by decide), f₉.gpr _ (by decide), g₈ _ (by simp), ti.x2, ofNat_sub _ _ (by omega) (by omega)]
    congr 1
  · rw [show 16 * (l.c.len / 16) = 64 * b + 16 * q by omega]
    exact (((ts₇.hashed.frame f₈ (by decide) (by decide) (by decide)).frame f₉ (by decide) (by decide)
      (by decide)).frame f₁₀ (by decide) (by decide) (by decide)).frame f₁₁ (by decide) (by decide) (by decide)

end rind.aarch64.chacha20poly1305asm
