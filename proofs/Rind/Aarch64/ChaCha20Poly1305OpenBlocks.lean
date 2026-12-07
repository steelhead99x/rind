module
public import Rind.Aarch64.ChaCha20Poly1305Load
@[expose] public section

open VG VG.AArch64 rind.aarch64.asm rind.spec.poly1305 Rind.AArch64.ChaCha20Poly1305 rind.spec
open VG.Spec.Poly1305 (bytesAt)

set_option linter.unusedSimpArgs false

/-!
# Open's straight-line blocks

The blocks open runs that seal does not: its long path's one block for the
one-time key (`openInit`, `openKey`); its main loop's head (`openHeadA`,
then the counts of blocks left, `blocksLeft` and `minCount`); the five
blocks' final additions without seal's compare (`finalCore`) and the moves
after its stores (`post192`, `post256`); the 64-, 128-, and 192-byte tails'
blocks from the counter in `v25` (`t64Init`, `t128Init`, `t192V`) and their
final additions; and the 128-byte path's load and store of 64 bytes, hashed
between (`load4`, `eorStore`).
-/

namespace rind.aarch64.chacha20poly1305asm

local notation "W" => ofVWords

/-! ## Lanes -/

theorem lane0_W (a b c d : BitVec 32) : (W a b c d).extractLsb' 0 32 = a := vword_W0 a b c d

theorem ins1_W : setLane (W 0 0 0 0) 64 0 1#64 = W 1 0 0 0 := by decide

theorem ctr_add1 (n : Nat) : BitVec.ofNat 32 n + 1 = BitVec.ofNat 32 (n + 1) := by bv_omega

theorem ctr_1add (n : Nat) : 1 + BitVec.ofNat 32 n = BitVec.ofNat 32 (n + 1) := by bv_omega

theorem zero_add32 (x : BitVec 32) : (0 : BitVec 32) + x = x := BitVec.zero_add x

/-! ## Counts -/

/-- `subs xd, xn, xm` on small signed numbers: the difference, and its flags. -/
theorem subsReg_ok (s : S) (d n m : Reg) (hn : Small (s.vg.gpr n).toInt) (hm : Small (s.vg.gpr m).toInt) :
    ∃ s', execBlock I [.vg (.subs .x d n m)] s = some (s', []) ∧
      (s'.vg.gpr d).toInt = (s.vg.gpr n).toInt - (s.vg.gpr m).toInt ∧
      SFlags s'.vg ((s.vg.gpr n).toInt - (s.vg.gpr m).toInt) ∧ s'.vg.mem = s.vg.mem ∧ s'.vg.v = s.vg.v ∧
      Frame s s' [] [d] := by
  refine ⟨⟨s.vg.addWithCarry .x d (s.vg.gpr n) (~~~(s.vg.gpr m)) true, s.x29⟩, ?_, ?_, ?_, rfl, rfl,
    ⟨fun r hr => ?_, fun _ _ => rfl, rfl, rfl, rfl⟩⟩
  · rw [execBlock_acc]; a64_run [and_self]
  · show ((s.vg.addWithCarry .x d (s.vg.gpr n) (~~~(s.vg.gpr m)) true).gpr d).toInt = _
    rw [gpr_addWithCarry, if_pos rfl, (sub_signed _ _ hn hm).1]
  · exact sflags_addWithCarry _ _ _ _ hn hm
  · simp at hr; simp [hr]

/-- `x7` the smaller of ten and `x4`, and `x6` ten less `x4`. -/
def minCount : List Ins :=
  [.vg (.movz .x .x7 10 0), .vg (.subs .x .x6 .x7 .x4), .vg (.cselc .x .x7 .x7 .x4 .le)]

theorem minCount_ok (s : S) (a : Nat) (ha : a < 2 ^ 61) (h4 : s.vg.gpr .x4 = BitVec.ofNat 64 a) :
    ∃ s', execBlock I minCount s = some (s', []) ∧ (s'.vg.gpr .x6).toInt = 10 - a ∧
      s'.vg.gpr .x7 = BitVec.ofNat 64 (min 10 a) ∧ s'.vg.mem = s.vg.mem ∧ s'.vg.v = s.vg.v ∧
      Frame s s' [] [.x6, .x7] := by
  obtain ⟨s₁, x₁, a7, m₁, v₁, f₁⟩ : ∃ s₁, execBlock I [.vg (.movz .x .x7 10 0)] s = some (s₁, []) ∧
      s₁.vg.gpr .x7 = BitVec.ofNat 64 10 ∧ s₁.vg.mem = s.vg.mem ∧ s₁.vg.v = s.vg.v ∧ Frame s s₁ [] [.x7] := by
    apply ex_of_eq
    · rw [execBlock_acc]; a64_run [and_self]; rfl
    · rfl
    · a64_out'
  have e4 : s₁.vg.gpr .x4 = BitVec.ofNat 64 a := by rw [f₁.gpr _ (by decide), h4]
  obtain ⟨s₂, x₂, a6, fl, m₂, v₂, f₂⟩ := subsReg_ok s₁ .x6 .x7 .x4
    (by rw [a7, toInt_ofNat_small _ (by norm_num)]; constructor <;> norm_num)
    (by rw [e4, toInt_ofNat_small _ (by omega)]; constructor <;> omega)
  rw [a7, e4, toInt_ofNat_small _ (by norm_num), toInt_ofNat_small _ (by omega)] at a6 fl
  have e7 : s₂.vg.gpr .x7 = BitVec.ofNat 64 10 := by rw [f₂.gpr _ (by decide), a7]
  have e4' : s₂.vg.gpr .x4 = BitVec.ofNat 64 a := by rw [f₂.gpr _ (by decide), e4]
  have x₃ : execBlock I [.vg (.cselc .x .x7 .x7 .x4 .le)] s₂ =
      some (⟨s₂.vg.write .x .x7 (if CondCode.holds s₂.vg .le then s₂.vg.gpr .x7 else s₂.vg.gpr .x4), s₂.x29⟩,
        []) := by
    rw [execBlock_acc]; a64_run [and_self]
  have hle : CondCode.holds s₂.vg .le = decide (((10 : Nat) : Int) - a ≤ 0) := fl.le
  refine ⟨_, execBlock_append_of x₁ (execBlock_append_of x₂ x₃), ?_, ?_, ?_, ?_, ?_⟩
  · show ((s₂.vg.write .x .x7 _).gpr .x6).toInt = _
    rw [gpr_write, if_neg (by decide), a6]; push_cast; ring
  · show (s₂.vg.write .x .x7 _).gpr .x7 = _
    rw [gpr_write, if_pos rfl, hle, e7, e4']
    by_cases h : 10 ≤ a
    · rw [decide_eq_true (by omega), if_pos rfl, min_eq_left h]
    · rw [decide_eq_false (by omega), if_neg (by decide), min_eq_right (by omega)]
  · show (s₂.vg.write .x .x7 _).mem = _; rw [mem_write, m₂, m₁]
  · show (s₂.vg.write .x .x7 _).v = _; rw [v_write, v₂, v₁]
  · exact (f₁.mono (by simp) (by decide)).trans ((f₂.mono (by simp) (by decide)).trans
      ⟨fun r hr => by
        show (s₂.vg.write .x .x7 _).gpr r = _
        rw [gpr_write, if_neg (by simp at hr; exact hr.2)], fun _ _ => rfl, rfl, rfl, rfl⟩)

/-- `x4`, the whole blocks left in `x2` less ten. -/
def blocksLeft : List Ins := [.vg (.lsr .x .x4 .x2 4), .vg (.subImm .x .x4 .x4 10)]

theorem blocksLeft_ok (s : S) (h : 160 ≤ (s.vg.gpr .x2).toNat) :
    ∃ s', execBlock I blocksLeft s = some (s', []) ∧
      s'.vg.gpr .x4 = BitVec.ofNat 64 ((s.vg.gpr .x2).toNat / 16 - 10) ∧ s'.vg.mem = s.vg.mem ∧
      s'.vg.v = s.vg.v ∧ Frame s s' [] [.x4] := by
  apply ex_of_eq
  · rw [execBlock_acc]; simp only [blocksLeft]; a64_run [and_self]; rfl
  · rfl
  · refine ⟨?_, ?_⟩
    · a64_read
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
      have := (s.vg.gpr .x2).isLt
      omega
    · a64_out'

/-- `x4`, the whole blocks left in `x2`, and `x3` at `x1`. -/
theorem lsrMov_ok (s : S) :
    ∃ s', execBlock I [.vg (.lsr .x .x4 .x2 4), .movReg .x3 .x1] s = some (s', []) ∧
      s'.vg.gpr .x4 = BitVec.ofNat 64 ((s.vg.gpr .x2).toNat / 16) ∧ s'.vg.gpr .x3 = s.vg.gpr .x1 ∧
      s'.vg.mem = s.vg.mem ∧ s'.vg.v = s.vg.v ∧ Frame s s' [] [.x3, .x4] := by
  apply ex_of_eq
  · rw [execBlock_acc]; a64_run [and_self]; rfl
  · rfl
  · refine ⟨?_, ?_⟩
    · a64_read
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
      have := (s.vg.gpr .x2).isLt
      omega
    · a64_out'

/-- `x4`, the whole blocks left in `x2`, and the flags of `x2` against 64. -/
theorem lsrCmp_ok (s : S) (h : (s.vg.gpr .x2).toNat < 2 ^ 63) :
    ∃ s', execBlock I [.vg (.lsr .x .x4 .x2 4), .cmpImm .x2 64] s = some (s', []) ∧
      s'.vg.gpr .x4 = BitVec.ofNat 64 ((s.vg.gpr .x2).toNat / 16) ∧ SubFlags s'.vg (s.vg.gpr .x2) 64 ∧
      s'.vg.mem = s.vg.mem ∧ s'.vg.v = s.vg.v ∧ Frame s s' [] [.x4] := by
  apply ex_of_eq
  · rw [execBlock_acc]; a64_run [and_self]; rfl
  · rfl
  · refine ⟨?_, subFlags_flagsAdd _ _ _ (by norm_num) h, ?_⟩
    · a64_read
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
      have := (s.vg.gpr .x2).isLt
      omega
    · a64_out'

/-- `x4` counted down. -/
theorem dec4_ok (s : S) (n : Nat) (hn : 1 ≤ n) (hn' : n < 2 ^ 62) (h4 : s.vg.gpr .x4 = BitVec.ofNat 64 n) :
    ∃ s', execBlock I [.vg (.subImm .x .x4 .x4 1)] s = some (s', []) ∧
      s'.vg.gpr .x4 = BitVec.ofNat 64 (n - 1) ∧ s'.vg.mem = s.vg.mem ∧ s'.vg.v = s.vg.v ∧
      Frame s s' [] [.x4] := by
  apply ex_of_eq
  · rw [execBlock_acc]; a64_run [and_self]; rfl
  · rfl
  · refine ⟨?_, ?_⟩
    · a64_read
      rw [h4, show (BitVec.ofNat 64 1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ofNat_sub _ _ hn (by omega)]
    · a64_out'

theorem nonzero4 (s : S) (n : Nat) (hn : n < 2 ^ 64) (h4 : s.vg.gpr .x4 = BitVec.ofNat 64 n) :
    I.eval (.vg (.nonzero .x .x4)) s = some (decide (n ≠ 0)) := by
  show some (s.vg.read .x .x4 != 0) = _
  rw [read_x, h4, bne, ofNat_eq_zero _ hn]
  by_cases h : n = 0 <;> simp [h]

theorem zero4 (s : S) (n : Nat) (hn : n < 2 ^ 64) (h4 : s.vg.gpr .x4 = BitVec.ofNat 64 n) :
    I.eval (.vg (.zero .x .x4)) s = some (decide (n = 0)) := by
  show some (s.vg.read .x .x4 == 0) = _
  rw [read_x, h4, ofNat_eq_zero _ hn]

/-! ## The long path's one-time key -/

/-- Open's long path's first block's state, from the state's rows. -/
def openInit : List Ins :=
  [vop (.mov .v0 .v24), vop (.mov .v5 .v28), vop (.mov .v10 .v29), vop (.mov .v15 .v30),
   .vg (.movz .x .x6 10 0), .vg (.align 5)]

theorem openInit_ok (s : S) (x : List chacha20.Word) (h : Rows s .v24 .v28 .v29 .v30 x) :
    ∃ s', execBlock I openInit s = some (s', []) ∧ Rows s' .v0 .v5 .v10 .v15 x ∧ s'.vg.gpr .x6 = 10#64 ∧
      s'.vg.mem = s.vg.mem ∧ Frame s s' [.v0, .v5, .v10, .v15] [.x6] := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  apply ex_of_eq
  · rw [execBlock_acc]
    simp only [openInit]
    a64_run [vop, h0, h1, h2, h3]
    apply congrArg some; exact Prod.ext rfl rfl
  · exact rfl
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    all_goals try a64_read
    all_goals a64_out'

/-- The one-time key from the first block: Poly1305's `r`, clamped, in `x16` and `x17`, and its `s` in `v27`. -/
def openKey : List Ins :=
  [vop (.add .s4 .v0 .v0 .v24), vop (.add .s4 .v5 .v5 .v28), vop (.logic .and .v0 .v0 .v27),
   .vg (.umov .x .x16 .v0 0), .vg (.umov .x .x17 .v0 1), vop (.mov .v27 .v5), .cmpImm .x4 16]

set_option maxRecDepth 8000 in
theorem openKey_ok (s : S) (x : List chacha20.Word) (hx : x.length = 16) (h : Rows s .v24 .v28 .v29 .v30 x)
    (h27 : s.vg.v .v27 = clampW) (hA : Rows s .v0 .v5 .v10 .v15 (chacha20.innerBlock^[10] x))
    (h4 : (s.vg.gpr .x4).toNat < 2 ^ 63) :
    ∃ s', execBlock I openKey s = some (s', []) ∧
      s'.vg.gpr .x16 = (row (keyBlock x) 0 &&& clampW).extractLsb' 0 64 ∧
      s'.vg.gpr .x17 = (row (keyBlock x) 0 &&& clampW).extractLsb' 64 64 ∧
      s'.vg.v .v27 = row (keyBlock x) 1 ∧ SubFlags s'.vg (s.vg.gpr .x4) 16 ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' [.v0, .v5, .v27] [.x16, .x17] := by
  obtain ⟨h0, h1, -, -⟩ := h
  obtain ⟨a0, a1, -, -⟩ := hA
  simp only [row, Nat.reduceMul, Nat.reduceAdd] at h0 h1 a0 a1
  simp (disch := decide) only [row, Nat.reduceMul, Nat.reduceAdd, keyBlock_get _ hx]
  apply ex_of_eq
  · rw [execBlock_acc]
    simp only [openKey]
    a64_run [vop, h0, h1, a0, a1, h27, clampW, add_W, and_W]
    apply congrArg some; exact Prod.ext rfl rfl
  · exact rfl
  · refine ⟨?_, ?_, ?_, subFlags_flagsAdd _ _ _ (by norm_num) h4, ?_, ?_⟩
    all_goals try a64_read
    all_goals try (simp only [clampW, and_W]; done)
    all_goals a64_out'

/-! ## The main loop's head -/

/-- The main loop's five blocks' states, from the counters in `v25` on, as `mainHead` makes them. -/
def openHeadA : List Ins :=
  [.vg (.adrSym .x11 constsName),
   .ld4r .v0 .x11 false,
   vop (.mov .v4 .v24),
   .ld4r .v5 .x5 true,
   vop (.mov .v9 .v28),
   .ld4r .v10 .x5 true,
   vop (.mov .v14 .v29),
   .ld4r .v15 .x5 false,
   .vg (.subImm .x .x5 .x5 32),
   vop (.add .s4 .v15 .v15 .v25),
   vop (.mov .v19 .v30),
   vop (.logic .eor .v20 .v20 .v20),
   vop (.not .v21 .v20),
   vop (.sub .s4 .v21 .v25 .v21),
   vop (.ext .v20 .v21 .v20 12),
   vop (.add .s4 .v19 .v19 .v20)]

set_option maxRecDepth 8000 in
theorem openHeadA_ok (s : S) (x : List chacha20.Word) (hxl : x.length = 16) (n : Nat)
    (hw : Words s.vg.mem (s.vg.syms constsName) (s.vg.gpr .x5) x)
    (hr : HeadRegions s.vg (s.vg.syms constsName) (s.vg.gpr .x5))
    (h : Rows s .v24 .v28 .v29 .v30 x) (h25 : s.vg.v .v25 = ctrs n) :
    ∃ s' t, execBlock I openHeadA s = some (s', t) ∧
      Vert s' (bump x n) (bump x (n + 1)) (bump x (n + 2)) (bump x (n + 3)) ∧
      Rows s' .v4 .v9 .v14 .v19 (bump x (n + 4)) ∧ s'.vg.gpr .x5 = s.vg.gpr .x5 ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
        .v17, .v18, .v19, .v20, .v21] [.x5, .x11] := by
  obtain ⟨c0, c1, c2, c3, d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11⟩ := hw
  obtain ⟨g0, g1, g2, g3, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := hr
  obtain ⟨h0, h1, h2, h3⟩ := h
  simp only [ctrs] at h25
  simp only [Vert, Rows, lanes]
  simp (disch := decide) only [row, Nat.reduceMul, Nat.reduceAdd, bump_get x hxl, Nat.reduceEqDiff, ↓reduceIte]
  simp only [row, Nat.reduceMul, Nat.reduceAdd] at h0 h1 h2 h3
  apply ex2_of_eq
  · rw [execBlock_acc]
    simp only [openHeadA]
    a64_run [vop, ldReps4, rep, VReg.succ, h0, h1, h2, h3, h25, add_W, sub_W, not_W, BitVec.xor_self, zero_W',
      ext12g_W, c0, c1, c2, c3, d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, g0, g1, g2, g3, e0, e1, e2, e3,
      e4, e5, e6, e7, e8, e9, e10, e11]
    rfl
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    all_goals try a64_read
    all_goals try (simp only [counter5, add_zero32]; done)
    all_goals try bv_omega
    all_goals a64_out'

/-! ## The five blocks' final additions, and the moves after the stores -/

/-- `finalMain` without its compare. -/
def finalCore : List Ins := finalMain.dropLast

theorem finalMain_eq : finalMain = finalCore ++ [.cmpImm .x2 320] := rfl

set_option maxRecDepth 8000 in
theorem finalCore_ok (s : S) (x : List chacha20.Word) (hx : x.length = 16) (n : Nat)
    (h : Rows s .v24 .v28 .v29 .v30 x) (h25 : s.vg.v .v25 = ctrs n)
    (hv : Vert s (chacha20.innerBlock^[10] (bump x n)) (chacha20.innerBlock^[10] (bump x (n + 1)))
      (chacha20.innerBlock^[10] (bump x (n + 2))) (chacha20.innerBlock^[10] (bump x (n + 3))))
    (he : Rows s .v4 .v9 .v14 .v19 (chacha20.innerBlock^[10] (bump x (n + 4)))) :
    ∃ s', execBlock I finalCore s = some (s', []) ∧ Rows s' .v0 .v5 .v10 .v15 (keyBlock (bump x n)) ∧
      Rows s' .v1 .v6 .v11 .v16 (keyBlock (bump x (n + 1))) ∧
      Rows s' .v2 .v7 .v12 .v17 (keyBlock (bump x (n + 2))) ∧
      Rows s' .v3 .v8 .v13 .v18 (keyBlock (bump x (n + 3))) ∧
      Rows s' .v4 .v9 .v14 .v19 (keyBlock (bump x (n + 4))) ∧ s'.vg.v .v25 = ctrs (n + 5) ∧
      s'.vg.mem = s.vg.mem ∧
      Frame s s' [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
        .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v25] [.x11] := by
  have l0 : (bump x n).length = 16 := by rw [bump_length, hx]
  have l1 : (bump x (n + 1)).length = 16 := by rw [bump_length, hx]
  have l2 : (bump x (n + 2)).length = 16 := by rw [bump_length, hx]
  have l3 : (bump x (n + 3)).length = 16 := by rw [bump_length, hx]
  have l4 : (bump x (n + 4)).length = 16 := by rw [bump_length, hx]
  obtain ⟨h0, h1, h2', h3⟩ := h
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩ := hv
  obtain ⟨e0, e1, e2, e3⟩ := he
  simp only [row, Nat.reduceMul, Nat.reduceAdd] at h0 h1 h2' h3 e0 e1 e2 e3
  simp only [lanes] at v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  simp only [ctrs] at h25 ⊢
  simp only [Rows]
  simp (disch := decide) only [row, Nat.reduceMul, Nat.reduceAdd, keyBlock_get _ l0, keyBlock_get _ l1,
    keyBlock_get _ l2, keyBlock_get _ l3, keyBlock_get _ l4, bump_get x hx, Nat.reduceEqDiff, ↓reduceIte]
  apply ex_of_eq
  · rw [execBlock_acc]
    simp only [finalCore, finalMain, List.dropLast]
    a64_run [vop, h0, h1, h2', h3, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, e0, e1,
      e2, e3, h25, add_W, sub_W, not_W, BitVec.xor_self, zero_W', ext12g_W, zip1s_W, zip2s_W, zip1d_W, zip2d_W,
      dup5]
    apply congrArg some; exact Prod.ext rfl rfl
  · exact rfl
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_,
      ?_⟩
    all_goals try a64_read
    all_goals try (simp only [final_init_counter, counter5, add5, add_zero32]; done)
    all_goals a64_out'

/-- After the first three blocks' stores: `x2` counted down, the fourth block's rows moved to the first's,
and `x2` compared with 64. -/
def post192 : List Ins :=
  [.vg (.subImm .x .x2 .x2 192), vop (.mov .v0 .v3), vop (.mov .v5 .v8), vop (.mov .v10 .v13),
   vop (.mov .v15 .v18), .cmpImm .x2 64]

theorem post192_ok (s : S) (h : (s.vg.gpr .x2 - 192#64).toNat < 2 ^ 63) :
    ∃ s', execBlock I post192 s = some (s', []) ∧ s'.vg.gpr .x2 = s.vg.gpr .x2 - 192#64 ∧
      SubFlags s'.vg (s.vg.gpr .x2 - 192#64) 64 ∧ s'.vg.v .v0 = s.vg.v .v3 ∧ s'.vg.v .v5 = s.vg.v .v8 ∧
      s'.vg.v .v10 = s.vg.v .v13 ∧ s'.vg.v .v15 = s.vg.v .v18 ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' [.v0, .v5, .v10, .v15] [.x2] := by
  apply ex_of_eq
  · rw [execBlock_acc]; simp only [post192]; a64_run [vop]; rfl
  · rfl
  · refine ⟨?_, subFlags_flagsAdd _ _ _ (by norm_num) h, ?_⟩
    all_goals a64_out'

/-- After the fourth block's store: `x2` counted down, the fifth block's rows moved to the first's, and `x2`
compared with 64. -/
def post256 : List Ins :=
  [.vg (.subImm .x .x2 .x2 64), vop (.mov .v0 .v4), vop (.mov .v5 .v9), vop (.mov .v10 .v14),
   vop (.mov .v15 .v19), .cmpImm .x2 64]

theorem post256_ok (s : S) (h : (s.vg.gpr .x2 - 64#64).toNat < 2 ^ 63) :
    ∃ s', execBlock I post256 s = some (s', []) ∧ s'.vg.gpr .x2 = s.vg.gpr .x2 - 64#64 ∧
      SubFlags s'.vg (s.vg.gpr .x2 - 64#64) 64 ∧ s'.vg.v .v0 = s.vg.v .v4 ∧ s'.vg.v .v5 = s.vg.v .v9 ∧
      s'.vg.v .v10 = s.vg.v .v14 ∧ s'.vg.v .v15 = s.vg.v .v19 ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' [.v0, .v5, .v10, .v15] [.x2] := by
  apply ex_of_eq
  · rw [execBlock_acc]; simp only [post256]; a64_run [vop]; rfl
  · rfl
  · refine ⟨?_, subFlags_flagsAdd _ _ _ (by norm_num) h, ?_⟩
    all_goals a64_out'

/-- `x2` counted down by `k`, the flags as they were. -/
theorem subX2_ok (s : S) (k : Nat) (hk : k < 4096) :
    ∃ s', execBlock I [.vg (.subImm .x .x2 .x2 k)] s = some (s', []) ∧
      s'.vg.gpr .x2 = s.vg.gpr .x2 - BitVec.ofNat 64 k ∧ SameFlags s.vg s'.vg ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' [] [.x2] := by
  apply ex_of_eq
  · rw [execBlock_acc]; a64_run [hk]; rfl
  · rfl
  · refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals a64_out'

/-! ## The tails' blocks -/

/-- The 64-byte tail's block, its counter `v25`'s first lane, and `x6` ten less the blocks to hash. -/
def t64Init : List Ins :=
  [vop (.mov .v0 .v24), vop (.mov .v5 .v28), vop (.mov .v10 .v29), vop (.mov .v15 .v30),
   vop (.logic .eor .v23 .v23 .v23), vop (.insE .s4 .v23 0 .v25 0), vop (.add .s4 .v15 .v15 .v23),
   .vg (.movz .x .x6 10 0), .vg (.sub .x .x6 .x6 .x4)]

theorem t64Init_ok (s : S) (x : List chacha20.Word) (hx : x.length = 16) (h : Rows s .v24 .v28 .v29 .v30 x)
    (n : Nat) (h25 : s.vg.v .v25 = ctrs n) :
    ∃ s', execBlock I t64Init s = some (s', []) ∧ Rows s' .v0 .v5 .v10 .v15 (bump x n) ∧
      s'.vg.v .v23 = W (BitVec.ofNat 32 n) 0 0 0 ∧ s'.vg.gpr .x6 = 10#64 - s.vg.gpr .x4 ∧
      s'.vg.mem = s.vg.mem ∧ Frame s s' [.v0, .v5, .v10, .v15, .v23] [.x6] := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  obtain ⟨b0, b1, b2, b3⟩ := rows_bump x hx n
  simp only [Rows, b0, b1, b2, b3]
  simp only [row, Nat.reduceMul, Nat.reduceAdd] at h0 h1 h2 h3 ⊢
  simp only [ctrs] at h25
  apply ex_of_eq
  · rw [execBlock_acc]
    simp only [t64Init]
    a64_run [vop, h0, h1, h2, h3, h25, BitVec.xor_self, zero_W', VArr.esize, lane0_W, setLane0_W, add_W]
    apply congrArg some; exact Prod.ext rfl rfl
  · exact rfl
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    all_goals try a64_read
    all_goals try (simp only [add_zero32]; done)
    all_goals a64_out'

/-- The 64-byte tail's block with its state added back. -/
def t64Fin : List Ins :=
  [vop (.add .s4 .v0 .v0 .v24), vop (.add .s4 .v5 .v5 .v28), vop (.add .s4 .v10 .v10 .v29),
   vop (.add .s4 .v15 .v15 .v30), vop (.add .s4 .v15 .v15 .v23)]

set_option maxRecDepth 8000 in
theorem t64Fin_ok (s : S) (x : List chacha20.Word) (hx : x.length = 16) (h : Rows s .v24 .v28 .v29 .v30 x)
    (n : Nat) (hA : Rows s .v0 .v5 .v10 .v15 (chacha20.innerBlock^[10] (bump x n)))
    (h23 : s.vg.v .v23 = W (BitVec.ofNat 32 n) 0 0 0) :
    ∃ s', execBlock I t64Fin s = some (s', []) ∧ Rows s' .v0 .v5 .v10 .v15 (keyBlock (bump x n)) ∧
      s'.vg.mem = s.vg.mem ∧ Frame s s' [.v0, .v5, .v10, .v15] [] := by
  have l0 : (bump x n).length = 16 := by rw [bump_length, hx]
  obtain ⟨h0, h1, h2, h3⟩ := h
  obtain ⟨a0, a1, a2, a3⟩ := hA
  simp only [row, Nat.reduceMul, Nat.reduceAdd] at h0 h1 h2 h3 a0 a1 a2 a3
  simp only [Rows]
  simp (disch := decide) only [row, Nat.reduceMul, Nat.reduceAdd, keyBlock_get _ l0, bump_get x hx,
    Nat.reduceEqDiff, ↓reduceIte]
  apply ex_of_eq
  · rw [execBlock_acc]
    simp only [t64Fin]
    a64_run [vop, h0, h1, h2, h3, a0, a1, a2, a3, h23, add_W]
    apply congrArg some; exact Prod.ext rfl rfl
  · exact rfl
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    all_goals try a64_read
    all_goals try (simp only [BitVec.add_assoc, add_zero32]; done)
    all_goals a64_out'

/-- The 128-byte tail's two blocks, the second's counter `v25`'s first lane and the first's one more,
and `x6` ten less the blocks to hash. -/
def t128Init : List Ins :=
  [vop (.mov .v0 .v24), vop (.mov .v1 .v24), vop (.mov .v5 .v28), vop (.mov .v6 .v28),
   vop (.mov .v10 .v29), vop (.mov .v11 .v29), vop (.mov .v15 .v30), vop (.mov .v16 .v30),
   vop (.logic .eor .v23 .v23 .v23), vop (.logic .eor .v22 .v22 .v22), vop (.insE .s4 .v23 0 .v25 0),
   vop (.ins .d2 .v22 0 .x15), vop (.add .s4 .v22 .v22 .v23), vop (.add .s4 .v15 .v15 .v22),
   vop (.add .s4 .v16 .v16 .v23), .vg (.movz .x .x6 10 0), .vg (.sub .x .x6 .x6 .x4)]

theorem t128Init_ok (s : S) (x : List chacha20.Word) (hx : x.length = 16) (h : Rows s .v24 .v28 .v29 .v30 x)
    (n : Nat) (h25 : s.vg.v .v25 = ctrs n) (h15 : s.vg.gpr .x15 = 1#64) :
    ∃ s', execBlock I t128Init s = some (s', []) ∧ Rows s' .v0 .v5 .v10 .v15 (bump x (n + 1)) ∧
      Rows s' .v1 .v6 .v11 .v16 (bump x n) ∧ s'.vg.v .v22 = W (BitVec.ofNat 32 (n + 1)) 0 0 0 ∧
      s'.vg.v .v23 = W (BitVec.ofNat 32 n) 0 0 0 ∧ s'.vg.gpr .x6 = 10#64 - s.vg.gpr .x4 ∧
      s'.vg.mem = s.vg.mem ∧ Frame s s' [.v0, .v1, .v5, .v6, .v10, .v11, .v15, .v16, .v22, .v23] [.x6] := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  obtain ⟨b0, b1, b2, b3⟩ := rows_bump x hx n
  obtain ⟨c0, c1, c2, c3⟩ := rows_bump x hx (n + 1)
  simp only [Rows, b0, b1, b2, b3, c0, c1, c2, c3]
  simp only [row, Nat.reduceMul, Nat.reduceAdd] at h0 h1 h2 h3 ⊢
  simp only [ctrs] at h25
  apply ex_of_eq
  · rw [execBlock_acc]
    simp only [t128Init]
    a64_run [vop, h0, h1, h2, h3, h25, h15, BitVec.xor_self, zero_W', VArr.esize, lane0_W, setLane0_W, ins1_W,
      add_W]
    apply congrArg some; exact Prod.ext rfl rfl
  · exact rfl
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try a64_read
    all_goals try (simp only [add_zero32, zero_add32, ctr_1add]; done)
    all_goals a64_out'

/-- The 128-byte tail's blocks with their states added back. -/
def t128Add : List Ins :=
  [vop (.add .s4 .v0 .v0 .v24), vop (.add .s4 .v1 .v1 .v24), vop (.add .s4 .v5 .v5 .v28),
   vop (.add .s4 .v6 .v6 .v28), vop (.add .s4 .v10 .v10 .v29), vop (.add .s4 .v11 .v11 .v29),
   vop (.add .s4 .v15 .v15 .v30), vop (.add .s4 .v16 .v16 .v30), vop (.add .s4 .v15 .v15 .v22),
   vop (.add .s4 .v16 .v16 .v23)]

set_option maxRecDepth 8000 in
theorem t128Add_ok (s : S) (x : List chacha20.Word) (hx : x.length = 16) (h : Rows s .v24 .v28 .v29 .v30 x)
    (n : Nat) (hA : Rows s .v0 .v5 .v10 .v15 (chacha20.innerBlock^[10] (bump x (n + 1))))
    (hB : Rows s .v1 .v6 .v11 .v16 (chacha20.innerBlock^[10] (bump x n)))
    (h22 : s.vg.v .v22 = W (BitVec.ofNat 32 (n + 1)) 0 0 0) (h23 : s.vg.v .v23 = W (BitVec.ofNat 32 n) 0 0 0) :
    ∃ s', execBlock I t128Add s = some (s', []) ∧ Rows s' .v0 .v5 .v10 .v15 (keyBlock (bump x (n + 1))) ∧
      Rows s' .v1 .v6 .v11 .v16 (keyBlock (bump x n)) ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' [.v0, .v1, .v5, .v6, .v10, .v11, .v15, .v16] [] := by
  have l0 : (bump x (n + 1)).length = 16 := by rw [bump_length, hx]
  have l1 : (bump x n).length = 16 := by rw [bump_length, hx]
  obtain ⟨h0, h1, h2, h3⟩ := h
  obtain ⟨a0, a1, a2, a3⟩ := hA
  obtain ⟨b0, b1, b2, b3⟩ := hB
  simp only [row, Nat.reduceMul, Nat.reduceAdd] at h0 h1 h2 h3 a0 a1 a2 a3 b0 b1 b2 b3
  simp only [Rows]
  simp (disch := decide) only [row, Nat.reduceMul, Nat.reduceAdd, keyBlock_get _ l0, keyBlock_get _ l1,
    bump_get x hx, Nat.reduceEqDiff, ↓reduceIte]
  apply ex_of_eq
  · rw [execBlock_acc]
    simp only [t128Add]
    a64_run [vop, h0, h1, h2, h3, a0, a1, a2, a3, b0, b1, b2, b3, h22, h23, add_W]
    apply congrArg some; exact Prod.ext rfl rfl
  · exact rfl
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    all_goals try a64_read
    all_goals try (simp only [BitVec.add_assoc, add_zero32]; done)
    all_goals a64_out'

/-- The 192-byte tail's three blocks: the second's counter `v25`'s first lane, the third's one more, and
the first's two more. -/
def t192V : List Ins :=
  [vop (.mov .v0 .v24), vop (.mov .v1 .v24), vop (.mov .v2 .v24), vop (.mov .v5 .v28), vop (.mov .v6 .v28),
   vop (.mov .v7 .v28), vop (.mov .v10 .v29), vop (.mov .v11 .v29), vop (.mov .v12 .v29), vop (.mov .v15 .v30),
   vop (.mov .v16 .v30), vop (.mov .v17 .v30), vop (.logic .eor .v23 .v23 .v23),
   vop (.logic .eor .v21 .v21 .v21), vop (.insE .s4 .v23 0 .v25 0), vop (.ins .d2 .v21 0 .x15),
   vop (.add .s4 .v22 .v23 .v21), vop (.add .s4 .v21 .v22 .v21), vop (.add .s4 .v15 .v15 .v21),
   vop (.add .s4 .v16 .v16 .v23), vop (.add .s4 .v17 .v17 .v22)]

theorem t192V_ok (s : S) (x : List chacha20.Word) (hx : x.length = 16) (h : Rows s .v24 .v28 .v29 .v30 x)
    (n : Nat) (h25 : s.vg.v .v25 = ctrs n) (h15 : s.vg.gpr .x15 = 1#64) :
    ∃ s', execBlock I t192V s = some (s', []) ∧ Rows s' .v0 .v5 .v10 .v15 (bump x (n + 2)) ∧
      Rows s' .v1 .v6 .v11 .v16 (bump x n) ∧ Rows s' .v2 .v7 .v12 .v17 (bump x (n + 1)) ∧
      s'.vg.v .v21 = W (BitVec.ofNat 32 (n + 2)) 0 0 0 ∧ s'.vg.v .v22 = W (BitVec.ofNat 32 (n + 1)) 0 0 0 ∧
      s'.vg.v .v23 = W (BitVec.ofNat 32 n) 0 0 0 ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' [.v0, .v1, .v2, .v5, .v6, .v7, .v10, .v11, .v12, .v15, .v16, .v17, .v21, .v22, .v23] [] := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  obtain ⟨b0, b1, b2, b3⟩ := rows_bump x hx n
  obtain ⟨c0, c1, c2, c3⟩ := rows_bump x hx (n + 1)
  obtain ⟨d0, d1, d2, d3⟩ := rows_bump x hx (n + 2)
  simp only [Rows, b0, b1, b2, b3, c0, c1, c2, c3, d0, d1, d2, d3]
  simp only [row, Nat.reduceMul, Nat.reduceAdd] at h0 h1 h2 h3 ⊢
  simp only [ctrs] at h25
  apply ex_of_eq
  · rw [execBlock_acc]
    simp only [t192V]
    a64_run [vop, h0, h1, h2, h3, h25, h15, BitVec.xor_self, zero_W', VArr.esize, lane0_W, setLane0_W, ins1_W,
      add_W]
    apply congrArg some; exact Prod.ext rfl rfl
  · exact rfl
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try a64_read
    all_goals try (simp only [add_zero32, zero_add32, ctr_add1, Nat.add_assoc, Nat.reduceAdd]; done)
    all_goals a64_out'

/-- The 192-byte tail's blocks with their states added back. -/
def t192Add : List Ins :=
  [vop (.add .s4 .v0 .v0 .v24), vop (.add .s4 .v1 .v1 .v24), vop (.add .s4 .v2 .v2 .v24),
   vop (.add .s4 .v5 .v5 .v28), vop (.add .s4 .v6 .v6 .v28), vop (.add .s4 .v7 .v7 .v28),
   vop (.add .s4 .v10 .v10 .v29), vop (.add .s4 .v11 .v11 .v29), vop (.add .s4 .v12 .v12 .v29),
   vop (.add .s4 .v15 .v15 .v30), vop (.add .s4 .v16 .v16 .v30), vop (.add .s4 .v17 .v17 .v30),
   vop (.add .s4 .v15 .v15 .v21), vop (.add .s4 .v16 .v16 .v23), vop (.add .s4 .v17 .v17 .v22)]

set_option maxRecDepth 8000 in
theorem t192Add_ok (s : S) (x : List chacha20.Word) (hx : x.length = 16) (h : Rows s .v24 .v28 .v29 .v30 x)
    (n : Nat) (hA : Rows s .v0 .v5 .v10 .v15 (chacha20.innerBlock^[10] (bump x (n + 2))))
    (hB : Rows s .v1 .v6 .v11 .v16 (chacha20.innerBlock^[10] (bump x n)))
    (hC : Rows s .v2 .v7 .v12 .v17 (chacha20.innerBlock^[10] (bump x (n + 1))))
    (h21 : s.vg.v .v21 = W (BitVec.ofNat 32 (n + 2)) 0 0 0) (h22 : s.vg.v .v22 = W (BitVec.ofNat 32 (n + 1)) 0 0 0)
    (h23 : s.vg.v .v23 = W (BitVec.ofNat 32 n) 0 0 0) :
    ∃ s', execBlock I t192Add s = some (s', []) ∧ Rows s' .v0 .v5 .v10 .v15 (keyBlock (bump x (n + 2))) ∧
      Rows s' .v1 .v6 .v11 .v16 (keyBlock (bump x n)) ∧ Rows s' .v2 .v7 .v12 .v17 (keyBlock (bump x (n + 1))) ∧
      s'.vg.mem = s.vg.mem ∧ Frame s s' [.v0, .v1, .v2, .v5, .v6, .v7, .v10, .v11, .v12, .v15, .v16, .v17] [] := by
  have l0 : (bump x (n + 2)).length = 16 := by rw [bump_length, hx]
  have l1 : (bump x n).length = 16 := by rw [bump_length, hx]
  have l2 : (bump x (n + 1)).length = 16 := by rw [bump_length, hx]
  obtain ⟨h0, h1, h2, h3⟩ := h
  obtain ⟨a0, a1, a2, a3⟩ := hA
  obtain ⟨b0, b1, b2, b3⟩ := hB
  obtain ⟨c0, c1, c2, c3⟩ := hC
  simp only [row, Nat.reduceMul, Nat.reduceAdd] at h0 h1 h2 h3 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3
  simp only [Rows]
  simp (disch := decide) only [row, Nat.reduceMul, Nat.reduceAdd, keyBlock_get _ l0, keyBlock_get _ l1,
    keyBlock_get _ l2, bump_get x hx, Nat.reduceEqDiff, ↓reduceIte]
  apply ex_of_eq
  · rw [execBlock_acc]
    simp only [t192Add]
    a64_run [vop, h0, h1, h2, h3, a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3, h21, h22, h23, add_W]
    apply congrArg some; exact Prod.ext rfl rfl
  · exact rfl
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    all_goals try a64_read
    all_goals try (simp only [BitVec.add_assoc, add_zero32]; done)
    all_goals a64_out'

/-! ## The 128-byte path's 64 bytes -/

/-- 64 bytes loaded from `x1`. -/
def load4 : List Ins := [.ld1 4 .b16 .v20 .x1 true]

theorem load4_ok (s : S)
    (h0 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x1) 16)
    (h1 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x1 + 16) 16)
    (h2 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x1 + 16 + 16) 16)
    (h3 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x1 + 16 + 16 + 16) 16) :
    ∃ s' t, execBlock I load4 s = some (s', t) ∧
      s'.vg.v .v20 = s.vg.mem.read (s.vg.gpr .x1) 16 ∧
      s'.vg.v .v21 = s.vg.mem.read (s.vg.gpr .x1 + 16) 16 ∧
      s'.vg.v .v22 = s.vg.mem.read (s.vg.gpr .x1 + 16 + 16) 16 ∧
      s'.vg.v .v23 = s.vg.mem.read (s.vg.gpr .x1 + 16 + 16 + 16) 16 ∧
      s'.vg.gpr .x1 = s.vg.gpr .x1 + 64#64 ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' [.v20, .v21, .v22, .v23] [.x1] := by
  apply ex2_of_eq
  · rw [execBlock_acc]
    a64_run [load4, Rind.AArch64.ldVecs, Rind.AArch64.advance, VReg.succ, Nat.reduceLeDiff, eq_self_iff_true,
      ite_true]
    rfl
  · a64_out

/-- The 64 bytes loaded XORed with the first block's rows and stored at `x0`, `x2` counted down, and the
second block's rows moved to the first's. -/
def eorStore : List Ins :=
  [vop (.logic .eor .v20 .v20 .v0), vop (.logic .eor .v21 .v21 .v5), vop (.logic .eor .v22 .v22 .v10),
   vop (.logic .eor .v23 .v23 .v15), .st1 4 .b16 .v20 .x0 true, .vg (.subImm .x .x2 .x2 64),
   vop (.mov .v0 .v1), vop (.mov .v5 .v6), vop (.mov .v10 .v11), vop (.mov .v15 .v16)]

theorem eorStore_ok (s : S)
    (h0 : InRegions s.vg.wr (s.vg.gpr .x0) 16) (h1 : InRegions s.vg.wr (s.vg.gpr .x0 + 16) 16)
    (h2 : InRegions s.vg.wr (s.vg.gpr .x0 + 16 + 16) 16)
    (h3 : InRegions s.vg.wr (s.vg.gpr .x0 + 16 + 16 + 16) 16) :
    ∃ s' t, execBlock I eorStore s = some (s', t) ∧
      s'.vg.mem = (((s.vg.mem.write (s.vg.gpr .x0) 16 (s.vg.v .v20 ^^^ s.vg.v .v0)).write
        (s.vg.gpr .x0 + 16) 16 (s.vg.v .v21 ^^^ s.vg.v .v5)).write (s.vg.gpr .x0 + 16 + 16) 16
          (s.vg.v .v22 ^^^ s.vg.v .v10)).write (s.vg.gpr .x0 + 16 + 16 + 16) 16 (s.vg.v .v23 ^^^ s.vg.v .v15) ∧
      s'.vg.gpr .x0 = s.vg.gpr .x0 + 64#64 ∧ s'.vg.gpr .x2 = s.vg.gpr .x2 - 64#64 ∧
      s'.vg.v .v0 = s.vg.v .v1 ∧ s'.vg.v .v5 = s.vg.v .v6 ∧ s'.vg.v .v10 = s.vg.v .v11 ∧
      s'.vg.v .v15 = s.vg.v .v16 ∧
      Frame s s' [.v0, .v5, .v10, .v15, .v20, .v21, .v22, .v23] [.x0, .x2] := by
  apply ex2_of_eq
  · rw [execBlock_acc]
    a64_run [eorStore, vop, Rind.AArch64.stVecs, Rind.AArch64.advance, VReg.succ, Nat.reduceLeDiff,
      eq_self_iff_true, ite_true]
    rfl
  · a64_out

end rind.aarch64.chacha20poly1305asm
