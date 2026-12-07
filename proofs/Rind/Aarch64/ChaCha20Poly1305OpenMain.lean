module
public import Rind.Aarch64.ChaCha20Poly1305OpenLoop
@[expose] public section

open VG VG.AArch64 rind.aarch64.asm rind.spec.poly1305 Rind.AArch64.ChaCha20Poly1305 rind.spec
open VG.Spec.Poly1305 (bytesAt)

set_option linter.unusedSimpArgs false

/-!
# Open's main loop's iterations

Each iteration of open's main loop (`openBody`) with at least 192 bytes
left computes five blocks of the key stream while it hashes the whole
blocks among the next 320 bytes (`openRounds_ok`), then stores three, four,
or five blocks' worth (`openMain_ok`); `openTails_ok` runs the iteration
that takes the last 191 bytes or fewer, and `openLoop_ok` the loop. `OM` is
the loop's invariant, and `OQ` what it leaves, the tail's `OInv`.
-/

namespace rind.aarch64.chacha20poly1305asm

local notation "W" => ofVWords

/-- Open's main loop at iteration `k`'s start, `320 k` bytes stored and hashed. -/
structure OM (l : LCtx) (sR : S) (k : Nat) (s : S) : Prop where
  x0 : s.vg.gpr .x0 = l.c.buf + BitVec.ofNat 64 (320 * k)
  x1 : s.vg.gpr .x1 = l.c.buf + BitVec.ofNat 64 (320 * k)
  x2 : s.vg.gpr .x2 = BitVec.ofNat 64 (l.c.len - 320 * k)
  x3 : s.vg.gpr .x3 = l.c.buf + BitVec.ofNat 64 (320 * k)
  le : 320 * k ≤ l.c.len
  x5 : s.vg.gpr .x5 = l.A
  hashed : Hashed l.c l.c.msg (320 * k) s
  mem : MemOut s.vg.mem l.c.Mb l.c.buf (l.c.out.take (320 * k))
  rows : Rows s .v24 .v28 .v29 .v30 l.x
  v25 : s.vg.v .v25 = ctrs (5 * k + 1)
  v26 : s.vg.v .v26 = rot8Tbl
  keys : Keys l.c s
  frame : Frame sR s loopV loopG

theorem OM.keep {l : LCtx} {sR : S} {k : Nat} {s s' : S} (inv : OM l sR k s) (m : s'.vg.mem = s.vg.mem)
    (f : Frame s s' [] []) : OM l sR k s' := by
  obtain ⟨hx0, hx1, hx2, hx3, hle, hx5, hh, hm, hrows, h25, h26, kk, fr⟩ := inv
  exact ⟨by rw [f.gpr _ (by simp), hx0], by rw [f.gpr _ (by simp), hx1], by rw [f.gpr _ (by simp), hx2],
    by rw [f.gpr _ (by simp), hx3], hle, by rw [f.gpr _ (by simp), hx5], hh.frame f (by simp) (by simp) (by simp),
    by rw [m]; exact hm, hrows.frame f (by simp) (by simp) (by simp) (by simp), by rw [f.v _ (by simp), h25],
    by rw [f.v _ (by simp), h26], kk.frame f (by simp) (by simp) (by simp), fr.trans (f.mono (by simp) (by simp))⟩

/-- What open's main loop leaves: the tail's start, with `c`'s keys and the data block's address. -/
def OQ (l : LCtx) (sR : S) (s : S) : Prop :=
  ∃ j, OInv l.c s j s ∧ Keys l.c s ∧ s.vg.gpr .x5 = l.A ∧ Frame sR s loopV loopG

theorem align_ok (s : S) (k : Nat) : execBlock I [.vg (.align k)] s = some (s, []) := by
  rw [execBlock_acc]
  a64_run [and_self]

/-- The main loop's head: the five blocks' states, and the counts of their rounds. -/
def openHead : List Ins := openHeadA ++ (blocksLeft ++ (minCount ++ [.vg (.align 5)]))

/-- The vector registers the main loop's head and rounds change. -/
abbrev headV : List VReg :=
  [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18,
   .v19, .v20, .v21]

/-- The general registers the main loop's head and rounds change. -/
abbrev roundG : List Reg := [.x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14]

set_option maxHeartbeats 1000000 in
/-- The main loop's rounds: the five blocks' double rounds, with the whole blocks among the next 320
bytes hashed between them. -/
theorem openRounds_ok (l : LCtx) (sR : S) (ok : l.Ok sR) (k : Nat) (s : S) (inv : OM l sR k s)
    (hr : 320 * k + 192 ≤ l.c.len) :
    ∃ t₁ s₁ t₂ s₂ t₃ s₃ t₄ s₄, Exec I (.block openHead) s t₁ s₁ ∧
      Exec I (.loop (.block (polyBlock ++ roundA ++ polyBlock ++ roundB ++ [.subsImm .x7 .x7 1])) (.flags .gt))
        s₁ t₂ s₂ ∧
      Exec I (.block [.subsImm .x6 .x6 1]) s₂ t₃ s₃ ∧
      Exec I (.ite (.flags .lt) (.block [])
        (.loop (.block (roundA ++ polyBlock ++ roundB ++ [.subsImm .x6 .x6 1])) (.flags .ge))) s₃ t₄ s₄ ∧
      RS l.c l.c.msg (320 * k) l.c.len l.x (5 * k + 1) 10
        (320 * k + 16 * min ((l.c.len - 320 * k) / 16) 20) s₄ ∧
      s₄.vg.mem = s.vg.mem ∧ s₄.vg.gpr .x5 = s.vg.gpr .x5 ∧ Frame s s₄ headV roundG := by
  obtain ⟨hx0, hx1, hx2, hx3, hle, hx5, hh, hm, hrows, h25, h26, kk, fr⟩ := inv
  have hx := ok.hx
  have hl := ok.tc.len
  set j := 320 * k with hj
  set q := (l.c.len - j) / 16 with hq
  have hq12 : 12 ≤ q := by omega
  have tn : (s.vg.gpr .x2).toNat = l.c.len - j := by rw [hx2, BitVec.toNat_ofNat]; omega
  -- the head
  have hsy : s.vg.syms constsName = l.K := by rw [fr.syms]; exact ok.syms
  obtain ⟨s₁, t₁, x₁, hv₁, he₁, e5₁, m₁, f₁⟩ := openHeadA_ok s l.x hx (5 * k + 1)
    (by rw [hsy, hx5]; exact ok.words s.vg.mem _ hm (by rw [List.length_take]; omega))
    (by rw [hsy, hx5]; exact ok.hr.move fr.rd fr.wr) hrows h25
  obtain ⟨s₂, x₂, a4₂, m₂, v₂, f₂⟩ := blocksLeft_ok s₁ (by rw [f₁.gpr _ (by decide), tn]; omega)
  rw [f₁.gpr _ (by decide), tn] at a4₂
  obtain ⟨s₃, x₃, a6₃, a7₃, m₃, v₃, f₃⟩ := minCount_ok s₂ (q - 10) (by omega) a4₂
  have F₃ : Frame s s₃ headV [.x4, .x5, .x6, .x7, .x11] :=
    (f₁.mono (fun _ h => h) (by decide)).trans ((f₂.mono (by simp) (by decide)).trans
      (f₃.mono (by simp) (by decide)))
  have five₁ : Five s₁ l.x (5 * k + 1) 0 := by
    simp only [Five, Function.iterate_zero_apply]
    exact ⟨hv₁, he₁, by rw [f₁.v _ (by decide), h26]⟩
  have inv₃ : RS l.c l.c.msg j l.c.len l.x (5 * k + 1) 0 j s₃ :=
    ⟨five₁.congr (by rw [v₃, v₂]),
      hh.frame F₃ (by decide) (by decide) (by decide), by rw [F₃.gpr _ (by decide), hx3], by omega, le_rfl,
      src_of l.c sR ok.tc s₃.vg j (by omega) (by rw [m₃, m₂, m₁]; exact hm) (by rw [F₃.wr, fr.wr]),
      kk.frame F₃ (by decide) (by decide) (by decide)⟩
  -- the rounds with two hashes each
  set b7 := min 10 (q - 10) with hb7
  obtain ⟨t₄, s₄, x₄, inv₄, m₄, f₄⟩ := openNest_ok l.c sR ok.tc l.c.msg j l.c.len l.x hx (5 * k + 1) b7
    (by omega) (by omega) 0 j s₃ inv₃ (by rw [a7₃, toInt_ofNat_small _ (by omega)]) (by omega)
  have e6 : (s₄.vg.gpr .x6).toInt = 10 - ((q - 10 : Nat) : Int) := by rw [f₄.gpr _ (by decide), a6₃]
  obtain ⟨s₅, x₅, i₅, fl₅, m₅, v₅, f₅⟩ := subsImm_ok s₄ .x6 .x6 1 (by norm_num)
    (by rw [e6]; constructor <;> omega)
  rw [e6] at i₅ fl₅
  have inv₅ := inv₄.keep f₅ v₅ m₅ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  -- the rounds with one hash each, if fewer than 20 blocks are left
  obtain ⟨t₆, s₆, x₆, inv₆, m₆, f₆⟩ : ∃ t s₆, Exec I (.ite (.flags .lt) (.block [])
      (.loop (.block (roundA ++ polyBlock ++ roundB ++ [.subsImm .x6 .x6 1])) (.flags .ge))) s₅ t s₆ ∧
      RS l.c l.c.msg j l.c.len l.x (5 * k + 1) 10 (j + 16 * min q 20) s₆ ∧ s₆.vg.mem = s₅.vg.mem ∧
      Frame s₅ s₆ roundV (.x3 :: .x6 :: polyRegs) := by
    have hlt : I.eval (.flags .lt) s₅ = some (decide ((10 : Int) - ((q - 10 : Nat) : Int) - 1 < 0)) := by
      show some (CondCode.holds s₅.vg .lt) = _; rw [fl₅.lt]; simp
    by_cases h20 : 20 ≤ q
    · refine ⟨_, s₅, Exec.iteT (by rw [hlt, decide_eq_true (by omega)]) (Exec.block rfl), ?_, rfl,
        Frame.refl _ _ _⟩
      have e1 : 0 + b7 = 10 := by omega
      have e2 : j + 32 * b7 = j + 16 * min q 20 := by omega
      rw [e1, e2] at inv₅; exact inv₅
    · obtain ⟨t, s₆, x, inv, -, m, f⟩ := inner_ok l.c sR ok.tc l.c.msg j l.c.len l.x hx (5 * k + 1)
        ((19 : Int) - q) (by omega) (by omega) (20 - q) (by rw [if_pos (by omega)]; omega) _ _ s₅ inv₅
        (by rw [i₅]; push_cast; omega) (by omega)
      refine ⟨_, s₆, Exec.iteF (by rw [hlt, decide_eq_false (by omega)]) x, ?_, m, f⟩
      have e1 : 0 + b7 + (20 - q) = 10 := by omega
      have e2 : j + 32 * b7 + 16 * (20 - q) = j + 16 * min q 20 := by omega
      rw [e1, e2] at inv; exact inv
  have F : Frame s s₆ headV roundG :=
    (F₃.mono (fun _ h => h) (by decide)).trans ((f₄.mono (by decide) (by decide)).trans
      ((f₅.mono (by simp) (by decide)).trans (f₆.mono (by decide) (by decide))))
  refine ⟨_, s₃, _, s₄, _, s₅, _, s₆,
    Exec.block (execBlock_append_of x₁ (execBlock_append_of x₂ (execBlock_append_of x₃ (align_ok s₃ 5)))),
    x₄, Exec.block x₅, x₆, inv₆, by rw [m₆, m₅, m₄, m₃, m₂, m₁], ?_, F⟩
  rw [f₆.gpr _ (by decide), f₅.gpr _ (by decide), f₄.gpr _ (by decide), f₃.gpr _ (by decide),
    f₂.gpr _ (by decide), e5₁]

/-- The stores after the five blocks: three blocks, `x2` counted down, the fourth block's rows to the
first's, and `x2` compared with 64. -/
def openFinal : List Ins :=
  finalCore ++ (xs64 (vr 0) (vr 5) (vr 10) (vr 15) ++ (xs64 (vr 1) (vr 6) (vr 11) (vr 16) ++
    (xs64 (vr 2) (vr 7) (vr 12) (vr 17) ++ post192)))

/-- An iteration with at least 192 bytes left. -/
def openMainBody : Prog I :=
  seqs [.block openHead,
    .loop (.block (polyBlock ++ roundA ++ polyBlock ++ roundB ++ [.subsImm .x7 .x7 1])) (.flags .gt),
    .block [.subsImm .x6 .x6 1],
    .ite (.flags .lt) (.block [])
      (.loop (.block (roundA ++ polyBlock ++ roundB ++ [.subsImm .x6 .x6 1])) (.flags .ge)),
    .block openFinal,
    .ite (.flags .lt) (.block [])
      (seqs [.block (xs64 (vr 3) (vr 8) (vr 13) (vr 18) ++ post256),
        .ite (.flags .lt) (.block []) (.block (xs64 (vr 4) (vr 9) (vr 14) (vr 19) ++ [.vg (.subImm .x .x2 .x2 64)]))])]

set_option maxHeartbeats 4000000 in
/-- An iteration with at least 192 bytes left: the next iteration, or the tail's start. -/
theorem openMain_ok (l : LCtx) (sR : S) (ok : l.Ok sR) (k : Nat) (s : S) (inv : OM l sR k s)
    (hr : 320 * k + 192 ≤ l.c.len) :
    ∃ t s', Exec I openMainBody s t s' ∧
      ((I.eval (.flags .ge) s' = some true ∧ OM l sR (k + 1) s') ∨
       (I.eval (.flags .ge) s' = some false ∧ OQ l sR s')) := by
  obtain ⟨t₁, s₁, t₂, s₂, t₃, s₃, t₄, s₄, x₁, x₂, x₃, x₄, inv₄, m₄, e5₄, F₄⟩ := openRounds_ok l sR ok k s inv hr
  obtain ⟨⟨hv₄, he₄, h26₄⟩, hh₄, h3₄, -, -, -, kk₄⟩ := inv₄
  obtain ⟨hx0, hx1, hx2, -, -, hx5, -, hm, hrows, h25, -, -, fr⟩ := inv
  have hx := ok.hx
  have hl := ok.tc.len
  have hkl := ok.tc.ks
  have hN := ok.N
  have hks := ok.ks
  set j := 320 * k with hj
  set q := (l.c.len - j) / 16 with hq
  have e0 : s₄.vg.gpr .x0 = l.c.buf + BitVec.ofNat 64 j := by rw [F₄.gpr _ (by decide), hx0]
  have e1 : s₄.vg.gpr .x1 = l.c.buf + BitVec.ofNat 64 j := by rw [F₄.gpr _ (by decide), hx1]
  have e2 : s₄.vg.gpr .x2 = BitVec.ofNat 64 (l.c.len - j) := by rw [F₄.gpr _ (by decide), hx2]
  have rows₄ : Rows s₄ .v24 .v28 .v29 .v30 l.x := hrows.frame F₄ (by decide) (by decide) (by decide) (by decide)
  have h25₄ : s₄.vg.v .v25 = ctrs (5 * k + 1) := by rw [F₄.v _ (by decide), h25]
  have hw : InRegions s₄.vg.wr l.c.buf l.c.len := by rw [F₄.wr, fr.wr]; exact ok.tc.buf (by omega)
  -- the five blocks' key streams
  obtain ⟨s₅, x₅, r0₅, r1₅, r2₅, r3₅, r4₅, h25₅, m₅, f₅⟩ := finalCore_ok s₄ l.x hx (5 * k + 1) rows₄ h25₄ hv₄ he₄
  have r2' : Rows s₅ .v2 .v7 .v12 .v17 (keyBlock (bump l.x (5 * k + 2 + 1))) := by
    rw [show 5 * k + 2 + 1 = 5 * k + 1 + 2 by ring]; exact r2₅
  have r3' : Rows s₅ .v3 .v8 .v13 .v18 (keyBlock (bump l.x (5 * k + 3 + 1))) := by
    rw [show 5 * k + 3 + 1 = 5 * k + 1 + 3 by ring]; exact r3₅
  have r4' : Rows s₅ .v4 .v9 .v14 .v19 (keyBlock (bump l.x (5 * k + 4 + 1))) := by
    rw [show 5 * k + 4 + 1 = 5 * k + 1 + 4 by ring]; exact r4₅
  -- the first three blocks stored
  obtain ⟨s₆, t₆, x₆, m₆, a0₆, a1₆, sf₆, f₆⟩ := xs64_ok l.c l.x hx l.N hks hkl hl s₅ 0 (5 * k) (by norm_num)
    (by omega) (by omega) (by rw [f₅.gpr _ (by decide), e0, show 64 * (5 * k) = j by omega])
    (by rw [f₅.gpr _ (by decide), e1, show 64 * (5 * k) = j by omega]) (by rw [f₅.wr]; exact hw)
    (by rw [show 64 * (5 * k) = j by omega, m₅, m₄]; exact hm) r0₅
  obtain ⟨s₇, t₇, x₇, m₇, a0₇, a1₇, sf₇, f₇⟩ := xs64_ok l.c l.x hx l.N hks hkl hl s₆ 1 (5 * k + 1) (by norm_num)
    (by omega) (by omega) (by rw [a0₆, show 64 * (5 * k + 1) = 64 * (5 * k) + 64 by ring])
    (by rw [a1₆, show 64 * (5 * k + 1) = 64 * (5 * k) + 64 by ring]) (by rw [f₆.wr, f₅.wr]; exact hw)
    (by rw [show 64 * (5 * k + 1) = 64 * (5 * k) + 64 by ring]; exact m₆)
    (r1₅.frame f₆ (by decide) (by decide) (by decide) (by decide))
  obtain ⟨s₈, t₈, x₈, m₈, a0₈, a1₈, sf₈, f₈⟩ := xs64_ok l.c l.x hx l.N hks hkl hl s₇ 2 (5 * k + 2) (by norm_num)
    (by omega) (by omega) (by rw [a0₇, show 64 * (5 * k + 2) = 64 * (5 * k + 1) + 64 by ring])
    (by rw [a1₇, show 64 * (5 * k + 2) = 64 * (5 * k + 1) + 64 by ring]) (by rw [f₇.wr, f₆.wr, f₅.wr]; exact hw)
    (by rw [show 64 * (5 * k + 2) = 64 * (5 * k + 1) + 64 by ring]; exact m₇)
    ((r2'.frame f₆ (by decide) (by decide) (by decide) (by decide)).frame f₇ (by decide) (by decide) (by decide)
      (by decide))
  have e2₈ : s₈.vg.gpr .x2 = BitVec.ofNat 64 (l.c.len - j) := by
    rw [f₈.gpr _ (by decide), f₇.gpr _ (by decide), f₆.gpr _ (by decide), f₅.gpr _ (by decide), e2]
  have sub192 : BitVec.ofNat 64 (l.c.len - j) - 192#64 = BitVec.ofNat 64 (l.c.len - (64 * (5 * k + 2) + 64)) := by
    rw [ofNat_sub _ _ (by omega) (by omega)]
    congr 1; omega
  obtain ⟨s₉, x₉, a2₉, fl₉, p0, p5, p10, p15, m₉, f₉⟩ := post192_ok s₈
    (by rw [e2₈, sub192, BitVec.toNat_ofNat]; omega)
  rw [e2₈, sub192] at a2₉ fl₉
  -- the fourth block's rows, in the first's
  have r3₈ : Rows s₈ .v3 .v8 .v13 .v18 (keyBlock (bump l.x (5 * k + 3 + 1))) :=
    ((r3'.frame f₆ (by decide) (by decide) (by decide) (by decide)).frame f₇ (by decide) (by decide) (by decide)
      (by decide)).frame f₈ (by decide) (by decide) (by decide) (by decide)
  have r4₉ : Rows s₉ .v4 .v9 .v14 .v19 (keyBlock (bump l.x (5 * k + 4 + 1))) :=
    (((r4'.frame f₆ (by decide) (by decide) (by decide) (by decide)).frame f₇ (by decide) (by decide) (by decide)
      (by decide)).frame f₈ (by decide) (by decide) (by decide) (by decide)).frame f₉ (by decide) (by decide)
      (by decide) (by decide)
  have A₉ : Rows s₉ .v0 .v5 .v10 .v15 (keyBlock (bump l.x (5 * k + 3 + 1))) :=
    ⟨by rw [p0, r3₈.1], by rw [p5, r3₈.2.1], by rw [p10, r3₈.2.2.1], by rw [p15, r3₈.2.2.2]⟩
  have hlt₉ : I.eval (.flags .lt) s₉ = some (decide (l.c.len - (64 * (5 * k + 2) + 64) < 64)) := by
    show some (CondCode.holds s₉.vg .lt) = _
    rw [fl₉.lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have G₉ : Frame s₄ s₉ loopV [.x0, .x1, .x2, .x11] :=
    (f₅.mono (by decide) (by decide)).trans ((f₆.mono (by decide) (by decide)).trans
      ((f₇.mono (by decide) (by decide)).trans ((f₈.mono (by decide) (by decide)).trans
        (f₉.mono (by decide) (by decide)))))
  have hh₉ : Hashed l.c l.c.msg (j + 16 * min q 20) s₉ := hh₄.frame G₉ (by decide) (by decide) (by decide)
  have kk₉ : Keys l.c s₉ := kk₄.frame G₉ (by decide) (by decide) (by decide)
  have e5₉ : s₉.vg.gpr .x5 = l.A := by rw [G₉.gpr _ (by decide), e5₄, hx5]
  have FR₉ : Frame sR s₉ loopV loopG :=
    fr.trans ((F₄.mono (by decide) (by decide)).trans (G₉.mono (fun _ h => h) (by decide)))
  have eF : execBlock I openFinal s₄ = some (s₉, [] ++ (t₆ ++ (t₇ ++ (t₈ ++ [])))) :=
    execBlock_append_of x₅ (execBlock_append_of x₆ (execBlock_append_of x₇ (execBlock_append_of x₈ x₉)))
  by_cases c4 : l.c.len - (64 * (5 * k + 2) + 64) < 64
  · -- the tail takes the fourth block's 64 bytes or fewer
    refine ⟨_, s₉, Exec.seq x₁ (Exec.seq x₂ (Exec.seq x₃ (Exec.seq x₄ (Exec.seq (Exec.block eF)
      (Exec.iteT (by rw [hlt₉, decide_eq_true c4]) (Exec.block rfl)))))), Or.inr ⟨?_, 64 * (5 * k + 3),
      oinv_of l sR ok s₉ (5 * k + 3) 1 (by norm_num) ?_ ?_ ?_ (by omega) (by omega) (by omega) ?_
        (fun i hi => by interval_cases i; exact A₉) ?_, kk₉, e5₉, FR₉⟩⟩
    · show some (CondCode.holds s₉.vg .ge) = _
      rw [fl₉.ge, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), decide_eq_false (by omega)]
    · rw [f₉.gpr _ (by decide), a0₈, show 64 * (5 * k + 3) = 64 * (5 * k + 2) + 64 by ring]
    · rw [f₉.gpr _ (by decide), a1₈, show 64 * (5 * k + 3) = 64 * (5 * k + 2) + 64 by ring]
    · rw [a2₉, show 64 * (5 * k + 3) = 64 * (5 * k + 2) + 64 by ring]
    · rw [m₉, show 64 * (5 * k + 3) = 64 * (5 * k + 2) + 64 by ring]; exact m₈
    · rw [show 16 * (l.c.len / 16) = j + 16 * min q 20 by omega]; exact hh₉
  -- the fourth block stored
  obtain ⟨s₁₀, t₁₀, x₁₀, m₁₀, a0₁₀, a1₁₀, sf₁₀, f₁₀⟩ := xs64_ok l.c l.x hx l.N hks hkl hl s₉ 3 (5 * k + 3)
    (by norm_num) (by omega) (by omega)
    (by rw [f₉.gpr _ (by decide), a0₈, show 64 * (5 * k + 3) = 64 * (5 * k + 2) + 64 by ring])
    (by rw [f₉.gpr _ (by decide), a1₈, show 64 * (5 * k + 3) = 64 * (5 * k + 2) + 64 by ring])
    (by rw [f₉.wr, f₈.wr, f₇.wr, f₆.wr, f₅.wr]; exact hw)
    (by rw [m₉, show 64 * (5 * k + 3) = 64 * (5 * k + 2) + 64 by ring]; exact m₈)
    (r3₈.frame f₉ (by decide) (by decide) (by decide) (by decide))
  have sub256 : BitVec.ofNat 64 (l.c.len - (64 * (5 * k + 2) + 64)) - 64#64 =
      BitVec.ofNat 64 (l.c.len - (64 * (5 * k + 3) + 64)) := by
    rw [ofNat_sub _ _ (by omega) (by omega)]
    congr 1
  obtain ⟨s₁₁, x₁₁, a2₁₁, fl₁₁, q0, q5, q10, q15, m₁₁, f₁₁⟩ := post256_ok s₁₀
    (by rw [f₁₀.gpr _ (by decide), a2₉, sub256, BitVec.toNat_ofNat]; omega)
  rw [f₁₀.gpr _ (by decide), a2₉, sub256] at a2₁₁ fl₁₁
  have r4₁₀ : Rows s₁₀ .v4 .v9 .v14 .v19 (keyBlock (bump l.x (5 * k + 4 + 1))) :=
    r4₉.frame f₁₀ (by decide) (by decide) (by decide) (by decide)
  have A₁₁ : Rows s₁₁ .v0 .v5 .v10 .v15 (keyBlock (bump l.x (5 * k + 4 + 1))) :=
    ⟨by rw [q0, r4₁₀.1], by rw [q5, r4₁₀.2.1], by rw [q10, r4₁₀.2.2.1], by rw [q15, r4₁₀.2.2.2]⟩
  have hlt₁₁ : I.eval (.flags .lt) s₁₁ = some (decide (l.c.len - (64 * (5 * k + 3) + 64) < 64)) := by
    show some (CondCode.holds s₁₁.vg .lt) = _
    rw [fl₁₁.lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have G₁₁ : Frame s₉ s₁₁ loopV [.x0, .x1, .x2, .x11] :=
    (f₁₀.mono (by decide) (by decide)).trans (f₁₁.mono (by decide) (by decide))
  have e4 : execBlock I (xs64 (vr 3) (vr 8) (vr 13) (vr 18) ++ post256) s₉ = some (s₁₁, t₁₀ ++ []) :=
    execBlock_append_of x₁₀ x₁₁
  by_cases c5 : l.c.len - (64 * (5 * k + 3) + 64) < 64
  · -- the tail takes the fifth block's 64 bytes or fewer
    refine ⟨_, s₁₁, Exec.seq x₁ (Exec.seq x₂ (Exec.seq x₃ (Exec.seq x₄ (Exec.seq (Exec.block eF)
      (Exec.iteF (by rw [hlt₉, decide_eq_false c4]) (Exec.seq (Exec.block e4)
        (Exec.iteT (by rw [hlt₁₁, decide_eq_true c5]) (Exec.block rfl)))))))), Or.inr ⟨?_, 64 * (5 * k + 4),
      oinv_of l sR ok s₁₁ (5 * k + 4) 1 (by norm_num) ?_ ?_ ?_ (by omega) (by omega) (by omega) ?_
        (fun i hi => by interval_cases i; exact A₁₁) ?_, kk₉.frame G₁₁ (by decide) (by decide) (by decide),
      by rw [G₁₁.gpr _ (by decide), e5₉], FR₉.trans (G₁₁.mono (fun _ h => h) (by decide))⟩⟩
    · show some (CondCode.holds s₁₁.vg .ge) = _
      rw [fl₁₁.ge, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), decide_eq_false (by omega)]
    · rw [f₁₁.gpr _ (by decide), a0₁₀, show 64 * (5 * k + 4) = 64 * (5 * k + 3) + 64 by ring]
    · rw [f₁₁.gpr _ (by decide), a1₁₀, show 64 * (5 * k + 4) = 64 * (5 * k + 3) + 64 by ring]
    · rw [a2₁₁, show 64 * (5 * k + 4) = 64 * (5 * k + 3) + 64 by ring]
    · rw [m₁₁, show 64 * (5 * k + 4) = 64 * (5 * k + 3) + 64 by ring]; exact m₁₀
    · rw [show 16 * (l.c.len / 16) = j + 16 * min q 20 by omega]
      exact hh₉.frame G₁₁ (by decide) (by decide) (by decide)
  -- the fifth block stored, and the next iteration
  obtain ⟨s₁₂, t₁₂, x₁₂, m₁₂, a0₁₂, a1₁₂, sf₁₂, f₁₂⟩ := xs64_ok l.c l.x hx l.N hks hkl hl s₁₁ 4 (5 * k + 4)
    (by norm_num) (by omega) (by omega)
    (by rw [f₁₁.gpr _ (by decide), a0₁₀, show 64 * (5 * k + 4) = 64 * (5 * k + 3) + 64 by ring])
    (by rw [f₁₁.gpr _ (by decide), a1₁₀, show 64 * (5 * k + 4) = 64 * (5 * k + 3) + 64 by ring])
    (by rw [f₁₁.wr, f₁₀.wr, f₉.wr, f₈.wr, f₇.wr, f₆.wr, f₅.wr]; exact hw)
    (by rw [m₁₁, show 64 * (5 * k + 4) = 64 * (5 * k + 3) + 64 by ring]; exact m₁₀)
    (r4₁₀.frame f₁₁ (by decide) (by decide) (by decide) (by decide))
  obtain ⟨s₁₃, x₁₃, a2₁₃, sf₁₃, m₁₃, f₁₃⟩ := subX2_ok s₁₂ 64 (by norm_num)
  have G₁₃ : Frame s₁₁ s₁₃ loopV [.x0, .x1, .x2, .x11] :=
    (f₁₂.mono (by decide) (by decide)).trans (f₁₃.mono (by decide) (by decide))
  have e5 : execBlock I (xs64 (vr 4) (vr 9) (vr 14) (vr 19) ++ [.vg (.subImm .x .x2 .x2 64)]) s₁₁ =
      some (s₁₃, t₁₂ ++ []) := execBlock_append_of x₁₂ x₁₃
  have hq20 : min q 20 = 20 := by omega
  refine ⟨_, s₁₃, Exec.seq x₁ (Exec.seq x₂ (Exec.seq x₃ (Exec.seq x₄ (Exec.seq (Exec.block eF)
    (Exec.iteF (by rw [hlt₉, decide_eq_false c4]) (Exec.seq (Exec.block e4)
      (Exec.iteF (by rw [hlt₁₁, decide_eq_false c5]) (Exec.block e5)))))))), Or.inl ⟨?_, ?_, ?_, ?_, ?_, by omega,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · show some (CondCode.holds s₁₃.vg .ge) = _
    have fl := fl₁₁.move (sf₁₂.trans sf₁₃)
    have h64 : 64 ≤ (BitVec.ofNat 64 (l.c.len - (64 * (5 * k + 3) + 64))).toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    rw [fl.ge, decide_eq_true h64]
  · rw [f₁₃.gpr _ (by decide), a0₁₂, show 320 * (k + 1) = 64 * (5 * k + 4) + 64 by ring]
  · rw [f₁₃.gpr _ (by decide), a1₁₂, show 320 * (k + 1) = 64 * (5 * k + 4) + 64 by ring]
  · rw [a2₁₃, f₁₂.gpr _ (by decide), a2₁₁, ofNat_sub _ _ (by omega) (by omega)]
    exact congrArg (BitVec.ofNat 64) (by omega)
  · rw [G₁₃.gpr _ (by decide), G₁₁.gpr _ (by decide), G₉.gpr _ (by decide), h3₄, hq20]
    congr 2
  · rw [G₁₃.gpr _ (by decide), G₁₁.gpr _ (by decide), e5₉]
  · rw [show 320 * (k + 1) = j + 16 * min q 20 by omega]
    exact (hh₉.frame G₁₁ (by decide) (by decide) (by decide)).frame G₁₃ (by decide) (by decide) (by decide)
  · rw [m₁₃, show 320 * (k + 1) = 64 * (5 * k + 4) + 64 by ring]; exact m₁₂
  · exact ((rows₄.frame G₉ (by decide) (by decide) (by decide) (by decide)).frame G₁₁ (by decide) (by decide)
      (by decide) (by decide)).frame G₁₃ (by decide) (by decide) (by decide) (by decide)
  · rw [f₁₃.v _ (by decide), f₁₂.v _ (by decide), f₁₁.v _ (by decide), f₁₀.v _ (by decide), f₉.v _ (by decide),
      f₈.v _ (by decide), f₇.v _ (by decide), f₆.v _ (by decide), h25₅,
      show 5 * k + 1 + 5 = 5 * (k + 1) + 1 by ring]
  · rw [G₁₃.v _ (by decide), G₁₁.v _ (by decide), G₉.v _ (by decide), h26₄]
  · exact (kk₉.frame G₁₁ (by decide) (by decide) (by decide)).frame G₁₃ (by decide) (by decide) (by decide)
  · exact FR₉.trans ((G₁₁.mono (fun _ h => h) (by decide)).trans (G₁₃.mono (fun _ h => h) (by decide)))

/-- The last iteration, with fewer than 192 bytes left. -/
def openTails : Prog I :=
  .ite (.vg (.zero .x .x2)) (.block [])
    (seqs [.block [.vg (.lsr .x .x4 .x2 4), .cmpImm .x2 64],
      .ite (.flags .le) tail64 (seqs [.block [.cmpImm .x2 128], .ite (.flags .le) tail128 tail192]),
      .block [.cmpImm .x2 192]])

theorem zero2 (s : S) (n : Nat) (hn : n < 2 ^ 64) (h2 : s.vg.gpr .x2 = BitVec.ofNat 64 n) :
    I.eval (.vg (.zero .x .x2)) s = some (decide (n = 0)) := by
  show some (s.vg.read .x .x2 == 0) = _
  rw [read_x, h2, ofNat_eq_zero _ hn]

set_option maxHeartbeats 1000000 in
theorem openTails_ok (l : LCtx) (sR : S) (ok : l.Ok sR) (k : Nat) (s : S) (inv : OM l sR k s)
    (hr : l.c.len < 320 * k + 192) (hfl : SubFlags s.vg (s.vg.gpr .x2) 192) :
    ∃ t s', Exec I openTails s t s' ∧ I.eval (.flags .ge) s' = some false ∧ OQ l sR s' := by
  have hl := ok.tc.len
  have hle := inv.le
  have tn : (s.vg.gpr .x2).toNat = l.c.len - 320 * k := by rw [inv.x2, BitVec.toNat_ofNat]; omega
  by_cases h0 : l.c.len - 320 * k = 0
  · -- nothing left
    refine ⟨_, s, Exec.iteT (by rw [zero2 s _ (by omega) inv.x2, decide_eq_true h0]) (Exec.block rfl), ?_,
      320 * k, ⟨inv.x0, inv.x1, inv.x2, inv.le, by omega, by omega, inv.mem, fun q hq => absurd hq (by omega),
        Frame.refl _ _ _, by rw [show 16 * (l.c.len / 16) = 320 * k by omega]; exact inv.hashed⟩, inv.keys,
      inv.x5, inv.frame⟩
    show some (CondCode.holds s.vg .ge) = _
    rw [hfl.ge, tn, decide_eq_false (by omega)]
  obtain ⟨s₁, x₁, a4₁, fl₁, m₁, v₁, f₁⟩ := lsrCmp_ok s (by rw [tn]; omega)
  rw [tn] at a4₁
  have ti : TIn l sR (5 * k) s₁ :=
    ⟨by rw [f₁.gpr _ (by decide), inv.x0, show 64 * (5 * k) = 320 * k by ring],
     by rw [f₁.gpr _ (by decide), inv.x1, show 64 * (5 * k) = 320 * k by ring],
     by rw [f₁.gpr _ (by decide), inv.x2, show 64 * (5 * k) = 320 * k by ring],
     by rw [f₁.gpr _ (by decide), inv.x3, show 64 * (5 * k) = 320 * k by ring],
     by rw [a4₁, show 64 * (5 * k) = 320 * k by ring], by omega,
     by rw [show 64 * (5 * k) = 320 * k by ring]; exact inv.hashed.frame f₁ (by decide) (by decide) (by decide),
     by rw [m₁, show 64 * (5 * k) = 320 * k by ring]; exact inv.mem,
     inv.rows.frame f₁ (by simp) (by simp) (by simp) (by simp), by rw [v₁, inv.v25],
     by rw [v₁, inv.v26], inv.keys.frame f₁ (by decide) (by decide) (by decide),
     by rw [f₁.wr, inv.frame.wr]⟩
  have hle₁ : I.eval (.flags .le) s₁ = some (decide (l.c.len - 320 * k ≤ 64)) := by
    show some (CondCode.holds s₁.vg .le) = _
    rw [fl₁.le, tn]
  -- the tails
  obtain ⟨t₂, s₂, x₂, j, inv₂, kk₂, e5₂, f₂⟩ : ∃ t s₂, Exec I (.ite (.flags .le) tail64
      (seqs [.block [.cmpImm .x2 128], .ite (.flags .le) tail128 tail192])) s₁ t s₂ ∧ TOut l s₁ s₂ := by
    by_cases c64 : l.c.len - 320 * k ≤ 64
    · obtain ⟨t, s₂, x, out⟩ := tail64_ok l sR ok (5 * k) s₁ ti (by omega)
      exact ⟨_, s₂, Exec.iteT (by rw [hle₁, decide_eq_true c64]) x, out⟩
    · obtain ⟨s₂, x₂, fl₂, m₂, f₂⟩ := cmpX2_ok s₁ 128 (by norm_num) (by rw [f₁.gpr _ (by decide), tn]; omega)
      have ti₂ : TIn l sR (5 * k) s₂ :=
        ⟨by rw [f₂.gpr _ (by simp), ti.x0], by rw [f₂.gpr _ (by simp), ti.x1], by rw [f₂.gpr _ (by simp), ti.x2],
         by rw [f₂.gpr _ (by simp), ti.x3], by rw [f₂.gpr _ (by simp), ti.x4], ti.lt,
         ti.hashed.frame f₂ (by simp) (by simp) (by simp), by rw [m₂]; exact ti.mem,
         ti.rows.frame f₂ (by simp) (by simp) (by simp) (by simp), by rw [f₂.v _ (by simp), ti.v25],
         by rw [f₂.v _ (by simp), ti.v26], ti.keys.frame f₂ (by simp) (by simp) (by simp), by rw [f₂.wr, ti.wr]⟩
      have hle₂ : I.eval (.flags .le) s₂ = some (decide (l.c.len - 320 * k ≤ 128)) := by
        show some (CondCode.holds s₂.vg .le) = _
        rw [fl₂.le, f₁.gpr _ (by decide), tn]
      have wrap : ∀ s₃ t, TOut l s₂ s₃ → Exec I (.ite (.flags .le) tail128 tail192) s₂ t s₃ →
          ∃ t s₃, Exec I (.ite (.flags .le) tail64 (seqs [.block [.cmpImm .x2 128],
            .ite (.flags .le) tail128 tail192])) s₁ t s₃ ∧ TOut l s₁ s₃ := by
        intro s₃ t hout x
        obtain ⟨j, inv₃, kk₃, e5₃, f₃⟩ := hout
        exact ⟨_, s₃, Exec.iteF (by rw [hle₁, decide_eq_false c64]) (Exec.seq (Exec.block x₂) x),
          j, inv₃, kk₃, by rw [e5₃, f₂.gpr _ (by simp)], (f₂.mono (by simp) (by simp)).trans f₃⟩
      by_cases c128 : l.c.len - 320 * k ≤ 128
      · obtain ⟨t, s₃, x, out⟩ := tail128_ok l sR ok (5 * k) s₂ ti₂ (by omega) (by omega)
        exact wrap s₃ _ out (Exec.iteT (by rw [hle₂, decide_eq_true c128]) x)
      · obtain ⟨t, s₃, x, out⟩ := tail192_ok l sR ok (5 * k) s₂ ti₂ (by omega) (by omega)
        exact wrap s₃ _ out (Exec.iteF (by rw [hle₂, decide_eq_false c128]) x)
  -- `x2` against 192
  have hx2 : (s₂.vg.gpr .x2).toNat < 192 := by
    rw [inv₂.x2, BitVec.toNat_ofNat]; have := inv₂.room; have := inv₂.le; omega
  obtain ⟨s₃, x₃, fl₃, m₃, f₃⟩ := cmpX2_ok s₂ 192 (by norm_num) (by omega)
  refine ⟨_, s₃, Exec.iteF (by rw [zero2 s _ (by omega) inv.x2, decide_eq_false h0])
      (Exec.seq (Exec.block x₁) (Exec.seq x₂ (Exec.block x₃))), ?_, j, (inv₂.keep m₃ f₃).self,
    kk₂.frame f₃ (by simp) (by simp) (by simp), by rw [f₃.gpr _ (by simp), e5₂, f₁.gpr _ (by decide), inv.x5],
    inv.frame.trans ((f₁.mono (by simp) (by decide)).trans (f₂.trans (f₃.mono (by simp) (by simp))))⟩
  show some (CondCode.holds s₃.vg .ge) = _
  rw [fl₃.ge, decide_eq_false (by omega)]

/-- An iteration of open's main loop. -/
def openBody : Prog I := seqs [.block [.cmpImm .x2 192], .ite (.flags .ge) openMainBody openTails]

theorem openIter_ok (l : LCtx) (sR : S) (ok : l.Ok sR) (k : Nat) (s : S) (inv : OM l sR k s) :
    ∃ t s', Exec I openBody s t s' ∧
      ((I.eval (.flags .ge) s' = some true ∧ k < l.c.len ∧ OM l sR (k + 1) s') ∨
       (I.eval (.flags .ge) s' = some false ∧ OQ l sR s')) := by
  have hl := ok.tc.len
  have tn : (s.vg.gpr .x2).toNat = l.c.len - 320 * k := by rw [inv.x2, BitVec.toNat_ofNat]; omega
  obtain ⟨s₁, x₁, fl₁, m₁, f₁⟩ := cmpX2_ok s 192 (by norm_num) (by rw [tn]; omega)
  have inv₁ := inv.keep m₁ f₁
  have hge : I.eval (.flags .ge) s₁ = some (decide (192 ≤ l.c.len - 320 * k)) := by
    show some (CondCode.holds s₁.vg .ge) = _
    rw [fl₁.ge, tn]
  by_cases c : 192 ≤ l.c.len - 320 * k
  · obtain ⟨t, s', x, h⟩ := openMain_ok l sR ok k s₁ inv₁ (by omega)
    refine ⟨_, s', Exec.seq (Exec.block x₁) (Exec.iteT (by rw [hge, decide_eq_true c]) x), ?_⟩
    rcases h with ⟨hc, h⟩ | h
    · exact Or.inl ⟨hc, by have := h.le; omega, h⟩
    · exact Or.inr h
  · obtain ⟨t, s', x, hc, h⟩ := openTails_ok l sR ok k s₁ inv₁ (by omega) (by rw [f₁.gpr _ (by simp)]; exact fl₁)
    exact ⟨_, s', Exec.seq (Exec.block x₁) (Exec.iteF (by rw [hge, decide_eq_false c]) x), Or.inr ⟨hc, h⟩⟩

/-- Open's main loop, from its first iteration to the tail's start. -/
theorem openLoop_ok (l : LCtx) (sR : S) (ok : l.Ok sR) (s : S) (inv : OM l sR 0 s) :
    ∃ t s', Exec I (.loop openBody (.flags .ge)) s t s' ∧ OQ l sR s' :=
  loop_until (OM l sR) (OQ l sR) l.c.len (fun k s inv => openIter_ok l sR ok k s inv) 0 s inv

end rind.aarch64.chacha20poly1305asm

/-- info: 'rind.aarch64.chacha20poly1305asm.openLoop_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.chacha20poly1305asm.openLoop_ok
