module
public import Rind.Aarch64.ChaCha20Poly1305Block
public import Rind.Bytes
@[expose] public section

open VG VG.AArch64 rind.aarch64.asm rind.spec.poly1305 Rind.AArch64.ChaCha20Poly1305

set_option linter.unusedSimpArgs false

namespace rind.aarch64.chacha20poly1305asm

/-! ## The final reduction and `s`, as numbers -/

theorem carry_le' (c : Bool) : c.toNat ≤ 1 := Bool.toNat_le c

/-- `finish`'s reduction modulo `p` and its addition of `s`: from an
accumulator `h` below `5 · 2^128`, `h - p` if the carry out of `h + 5 - 2^130`
says `h ≥ p`, else `h`, then `s` added modulo `2^128`. -/
theorem freeze_nat (h0 h1 h2 s0 s1 f0 f1 : BitVec 64) (hlt : limbs h0 h1 h2 < 5 * 2 ^ 128)
    (hf : if carry h2 (~~~3#64) (carry h1 0#64 (carry h0 5#64 false)) then
        f0 = adcV h0 5#64 false ∧ f1 = adcV h1 0#64 (carry h0 5#64 false) else f0 = h0 ∧ f1 = h1) :
    (adcV f0 s0 false).toNat + 2 ^ 64 * (adcV f1 s1 (carry f0 s0 false)).toNat =
      (limbs h0 h1 h2 % p + (s0.toNat + 2 ^ 64 * s1.toNat)) % 2 ^ 128 := by
  have e1 := adc_carry h0 5#64 false
  have e2 := adc_carry h1 0#64 (carry h0 5#64 false)
  have e3 := adc_carry h2 (~~~3#64) (carry h1 0#64 (carry h0 5#64 false))
  have e4 := adc_carry f0 s0 false
  have e5 := adc_carry f1 s1 (carry f0 s0 false)
  have n3 : (~~~3#64).toNat = 2 ^ 64 - 4 := by decide
  have n5 : (5#64).toNat = 5 := rfl
  have n0 : (0#64).toNat = 0 := rfl
  have := (adcV h0 5#64 false).isLt
  have := (adcV h1 0#64 (carry h0 5#64 false)).isLt
  have := (adcV h2 (~~~3#64) (carry h1 0#64 (carry h0 5#64 false))).isLt
  have := (adcV f0 s0 false).isLt; have := (adcV f1 s1 (carry f0 s0 false)).isLt
  have := h0.isLt; have := h1.isLt; have := h2.isLt; have := s0.isLt; have := s1.isLt
  have := carry_le h0 5#64 false; have := carry_le h1 0#64 (carry h0 5#64 false)
  have := carry_le f0 s0 false; have := carry_le f1 s1 (carry f0 s0 false)
  have hL : limbs h0 h1 h2 = h0.toNat + 2 ^ 64 * h1.toNat + 2 ^ 128 * h2.toNat := rfl
  have hp : p = 2 ^ 130 - 5 := rfl
  rw [n3] at e3
  rw [n5] at e1
  rw [n0] at e2
  simp only [Bool.toNat_false, Nat.add_zero] at e1 e4
  generalize carry f0 s0 false = d1 at *
  generalize carry f1 s1 d1 = d2 at *
  generalize adcV f0 s0 false = t0 at *
  generalize adcV f1 s1 d1 = t1 at *
  generalize carry h0 5#64 false = c1 at *
  generalize carry h1 0#64 c1 = c2 at *
  generalize carry h2 (~~~3#64) c2 = c3 at *
  generalize adcV h2 (~~~3#64) c2 = x13 at *
  generalize adcV h1 0#64 c1 = x12 at *
  generalize adcV h0 5#64 false = x11 at *
  have := carry_le' c2
  cases c3
  · obtain ⟨rfl, rfl⟩ := hf
    simp only [Bool.toNat_false] at e3
    have hlp : limbs f0 f1 h2 < p := by rw [hL, hp]; omega
    rw [Nat.mod_eq_of_lt hlp]
    have e : limbs f0 f1 h2 + (s0.toNat + 2 ^ 64 * s1.toNat) =
        (t0.toNat + 2 ^ 64 * t1.toNat) + 2 ^ 128 * (d2.toNat + h2.toNat) := by rw [hL]; omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · obtain ⟨rfl, rfl⟩ := hf
    simp only [Bool.toNat_true] at e3
    have hle : p ≤ limbs h0 h1 h2 := by rw [hL, hp]; omega
    have hsub : limbs h0 h1 h2 - p = f0.toNat + 2 ^ 64 * f1.toNat + 2 ^ 128 * x13.toNat := by
      rw [hL, hp]; omega
    rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (a := limbs h0 h1 h2 - p) (b := p) (by rw [hsub, hp]; omega)]
    have e : limbs h0 h1 h2 - p + (s0.toNat + 2 ^ 64 * s1.toNat) =
        (t0.toNat + 2 ^ 64 * t1.toNat) + 2 ^ 128 * (d2.toNat + x13.toNat) := by rw [hsub]; omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-! ## Memory -/

/-- Two 8-byte stores, one after the other, are one 16-byte store. -/
theorem write_pair (m : Mem) (a : Addr) (lo hi : BitVec 64) :
    (m.write a 8 lo).write (a + 8) 8 hi = m.write a 16 (hi ++ lo) := by
  funext x
  have hx := (x - a).isLt
  have e : (x - (a + 8)).toNat = ((x - a).toNat + (2 ^ 64 - 8)) % 2 ^ 64 := by
    have : x - (a + 8) = x - a + BitVec.ofNat 64 (2 ^ 64 - 8) := by bv_omega
    rw [this, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  simp only [Mem.write, e]
  by_cases h8 : (x - a).toNat < 8
  · rw [ite_eq_right (by omega), ite_eq_left h8, ite_eq_left (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro i hk
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hk, decide_true, Bool.true_and]
    rw [ite_eq_left (by omega)]
  · by_cases h16 : (x - a).toNat < 16
    · rw [ite_eq_left (by omega), ite_eq_left h16]
      apply BitVec.eq_of_getLsbD_eq; intro i hk
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hk, decide_true, Bool.true_and]
      rw [ite_eq_right (by omega)]
      congr 1
      omega
    · rw [ite_eq_right (by omega), ite_eq_right h8, ite_eq_right h16]

/-- A read that misses a store reads what was there. -/
theorem read_write_far (m : Mem) (a b : Addr) (n k : Nat) (v : BitVec (8 * n))
    (h : ∀ i < k, n ≤ (b + BitVec.ofNat 64 i - a).toNat) : (m.write a n v).read b k = m.read b k :=
  read_congr _ _ _ _ fun i hi => write_other _ _ _ _ _ (h i hi)

/-- A doubleword of the frame, `8 j` bytes above `sp`, which a 16-byte store at `x5` misses. -/
theorem frame_read (m : Mem) (x5 sp b : Addr) (v : BitVec (8 * 16)) (j : Nat) (hj : j < 8)
    (hb : b = sp + BitVec.ofNat 64 (8 * j)) (hd : ∀ k < 64, 16 ≤ (sp + BitVec.ofNat 64 k - x5).toNat) :
    (m.write x5 16 v).read b 8 = m.read (sp + BitVec.ofNat 64 (8 * j)) 8 := by
  subst hb
  exact read_write_far _ _ _ _ _ _ fun i hi => by rw [add_ofNat]; exact hd _ (by omega)

/-! ## The block -/

/-- `finish` after Poly1305's last block: the reduction, `s`, the tag's
store, and the frame's loads. -/
def tagBlock : List Ins :=
  [.neg .x12 .x15,
   .vg (.movz .x .x13 3 0),
   .addsImm .x11 .x8 5,
   .vg (.sbcs .x .x12 .x9 .x12),
   .vg (.sbcs .x .x13 .x10 .x13),
   .vg (.csel .x .x8 .x11 .x8),
   .vg (.csel .x .x9 .x12 .x9),
   .vg (.csel .x .x10 .x13 .x10),
   .vg (.umov .x .x11 .v27 0),
   .vg (.umov .x .x12 .v27 1),
   .vg (.adds .x .x8 .x8 .x11),
   .vg (.adcs .x .x9 .x9 .x12),
   .vg (.adc .x .x10 .x10 .x15),
   .vg (.stp .x8 .x9 .x5 0),
   .ldpD .v10 .v11 16,
   .ldpD .v12 .v13 32,
   .ldpD .v14 .v15 48,
   .ldpDPost .v8 .v9 64]

/-- The lengths block's two words to `(x11, x12)`. -/
def lensMov : List Ins := [.vg (.umov .x .x11 .v31 0), .vg (.umov .x .x12 .v31 1)]

theorem finish_eq : finish = lensMov ++ (polyAdd ++ polyMul) ++ tagBlock := rfl

theorem not_neg_one : ~~~(0 - 1#64 : BitVec 64) = 0#64 := by decide

theorem ex2_of_eq {α : Type} {o : Option (α × List Leak)} {x : α} {t : List Leak} {P : α → Prop}
    (h : o = some (x, t)) (hp : P x) : ∃ s' t', o = some (s', t') ∧ P s' :=
  ⟨x, t, h, hp⟩

/-- `d8` to `d15`, which the programs save below the stack pointer and `finish` loads back. -/
abbrev frameRegs : List VReg := [.v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15]

/-- `d<8 + j>` is the doubleword `8 j` bytes above `sp` in `m`, zero-extended. -/
def Restored (m : Mem) (sp : Addr) (g : VG.AArch64.State) : Prop :=
  ∀ j < 8, g.v frameRegs[j]! = (m.read (sp + BitVec.ofNat 64 (8 * j)) 8).setWidth 128

set_option maxRecDepth 8000 in
theorem tagBlock_ok (s : S) (h15 : s.vg.gpr .x15 = 1#64)
    (hlt : limbs (s.vg.gpr .x8) (s.vg.gpr .x9) (s.vg.gpr .x10) < 5 * 2 ^ 128)
    (hsp : s.vg.sp.toNat % 16 = 0) (htag : InRegions s.vg.wr (s.vg.gpr .x5) 16)
    (hfr : InRegions (s.vg.rd ++ s.vg.wr) s.vg.sp 64)
    (hd : ∀ k < 64, 16 ≤ (s.vg.sp + BitVec.ofNat 64 k - s.vg.gpr .x5).toNat) :
    ∃ s' t, execBlock I tagBlock s = some (s', t) ∧
      s'.vg.mem = s.vg.mem.write (s.vg.gpr .x5) 16
        (BitVec.ofNat 128 (limbs (s.vg.gpr .x8) (s.vg.gpr .x9) (s.vg.gpr .x10) % p + (s.vg.v .v27).toNat)) ∧
      Restored s.vg.mem s.vg.sp s'.vg ∧ s'.vg.sp = s.vg.sp + 64#64 ∧
      (∀ r, r ∉ [.x8, .x9, .x10, .x11, .x12, .x13] → s'.vg.gpr r = s.vg.gpr r) ∧
      (∀ r, r ∉ frameRegs → s'.vg.v r = s.vg.v r) ∧ others s'.vg = others s.vg ∧ s'.x29 = s.x29 := by
  have hw0 : InRegions s.vg.wr (s.vg.gpr .x5) 8 := by simpa using InRegions.sub htag 0 8 (by norm_num)
  have hw1 : InRegions s.vg.wr (s.vg.gpr .x5 + 8) 8 := InRegions.sub htag 8 8 (by norm_num)
  have fr : ∀ j < 8, ∀ b : Addr, b = s.vg.sp + BitVec.ofNat 64 (8 * j) →
      InRegions (s.vg.rd ++ s.vg.wr) b 8 := by
    intro j hj b hb; rw [hb]; exact InRegions.sub hfr _ 8 (by omega)
  have hf0 : InRegions (s.vg.rd ++ s.vg.wr) s.vg.sp 8 := fr 0 (by omega) _ (by simp)
  have hf1 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.sp + 8) 8 := fr 1 (by omega) _ rfl
  have hf2 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.sp + 16#64) 8 := fr 2 (by omega) _ rfl
  have hf3 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.sp + 16#64 + 8) 8 := fr 3 (by omega) _ (by bv_omega)
  have hf4 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.sp + 32#64) 8 := fr 4 (by omega) _ rfl
  have hf5 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.sp + 32#64 + 8) 8 := fr 5 (by omega) _ (by bv_omega)
  have hf6 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.sp + 48#64) 8 := fr 6 (by omega) _ rfl
  have hf7 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.sp + 48#64 + 8) 8 := fr 7 (by omega) _ (by bv_omega)
  have hS := halves_toNat (s.vg.v .v27)
  apply ex2_of_eq
  · rw [execBlock_acc]
    simp only [tagBlock]
    a64_run [vop, h15, BitVec.add_zero, Rind.AArch64.ldD, BitVec.reduceSetWidth, BitVec.reduceHShiftLeft,
      BitVec.shiftLeft_zero, Nat.reduceLeDiff, not_neg_one, BitVec.setWidth_eq, hsp]
    rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · a64_read
      simp only [mem_setMem, write_pair]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_append, BitVec.toNat_ofNat, ← hS]
      rw [show ∀ x y : BitVec 64, x.toNat <<< 64 ||| y.toNat = y.toNat + 2 ^ 64 * x.toNat from fun x y => by
        rw [← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]; ring]
      refine (freeze_nat _ _ _ _ _ _ _ hlt ?_).trans ?_
      · split <;> simp_all
      · rfl
    · intro j hj
      interval_cases j
      all_goals
        a64_read
        simp only [List.getElem!_cons_succ, List.getElem!_cons_zero, v_setV, reduceCtorEq, ↓reduceIte,
          mem_setMem, write_pair]
      · exact congrArg (BitVec.setWidth 128) (frame_read _ _ _ _ _ 0 (by omega) (by simp) hd)
      · exact congrArg (BitVec.setWidth 128) (frame_read _ _ _ _ _ 1 (by omega) rfl hd)
      · exact congrArg (BitVec.setWidth 128) (frame_read _ _ _ _ _ 2 (by omega) rfl hd)
      · exact congrArg (BitVec.setWidth 128) (frame_read _ _ _ _ _ 3 (by omega) (by bv_omega) hd)
      · exact congrArg (BitVec.setWidth 128) (frame_read _ _ _ _ _ 4 (by omega) rfl hd)
      · exact congrArg (BitVec.setWidth 128) (frame_read _ _ _ _ _ 5 (by omega) (by bv_omega) hd)
      · exact congrArg (BitVec.setWidth 128) (frame_read _ _ _ _ _ 6 (by omega) rfl hd)
      · exact congrArg (BitVec.setWidth 128) (frame_read _ _ _ _ _ 7 (by omega) (by bv_omega) hd)
    · rfl
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      a64_read
      simp only [gpr_setMem, hr, ↓reduceIte, gpr_write, gpr_addWithCarry, gpr_setV]
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      a64_read
      simp only [v_setMem, v_setV, hr, ↓reduceIte, v_write, v_addWithCarry]
    · rfl
    · rfl

/-- `polyAdd` then `polyMul` with `r` in `(x16, x17)`, from an accumulator
below `5 · 2^128` that is `a` modulo `p`, hash the block `m` in `(x11, x12)`. -/
theorem step_ok (s : S) (r0 r1 : BitVec 64) (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60)
    (h15 : s.vg.gpr .x15 = 1#64) (h16 : s.vg.gpr .x16 = r0) (h17 : s.vg.gpr .x17 = r1) (a m : Nat)
    (hlt : limbs (s.vg.gpr .x8) (s.vg.gpr .x9) (s.vg.gpr .x10) < 5 * 2 ^ 128)
    (ha : limbs (s.vg.gpr .x8) (s.vg.gpr .x9) (s.vg.gpr .x10) % p = a % p)
    (hm : (s.vg.gpr .x11).toNat + 2 ^ 64 * (s.vg.gpr .x12).toNat = m) :
    ∃ s', execBlock I (polyAdd ++ polyMul) s = some (s', []) ∧
      limbs (s'.vg.gpr .x8) (s'.vg.gpr .x9) (s'.vg.gpr .x10) < 5 * 2 ^ 128 ∧
      limbs (s'.vg.gpr .x8) (s'.vg.gpr .x9) (s'.vg.gpr .x10) % p =
        (a + m + 2 ^ 128) * (r0.toNat + 2 ^ 64 * r1.toNat) % p ∧
      s'.vg.mem = s.vg.mem ∧ Frame s s' [] [.x8, .x9, .x10, .x11, .x12, .x13, .x14] := by
  obtain ⟨s₁, x₁, b8, b9, b10, m₁, f₁⟩ := polyAdd_ok s
  obtain ⟨s₂, x₂, c8, c9, c10, m₂, f₂⟩ := polyMul_ok s₁
  have e16 : s₁.vg.gpr .x16 = r0 := (f₁.gpr _ (by decide)).trans h16
  have e17 : s₁.vg.gpr .x17 = r1 := (f₁.gpr _ (by decide)).trans h17
  rw [h15] at b8 b9 b10
  rw [e16, e17, b8, b9, b10] at c8 c9 c10
  obtain ⟨lt', acc'⟩ := acc_step _ _ _ _ _ r0 r1 a m hr0 hr1 hlt ha hm
  rw [← c8, ← c9, ← c10] at lt' acc'
  exact ⟨s₂, by simpa using execBlock_append_of x₁ x₂, lt', acc', by rw [m₂, m₁],
    f₁.mono (by simp) (by decide) |>.trans (f₂.mono (by simp) (by decide))⟩

theorem lensMov_ok (s : S) :
    ∃ s', execBlock I lensMov s = some (s', []) ∧ s'.vg.gpr .x11 = (s.vg.v .v31).extractLsb' 0 64 ∧
      s'.vg.gpr .x12 = (s.vg.v .v31).extractLsb' 64 64 ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' [] [.x11, .x12] := by
  apply ex_of_eq
  · rw [execBlock_acc]
    a64_run [lensMov]
    rfl
  · rfl
  · a64_out

/-- `finish`, from an accumulator below `5 · 2^128` that is `a` modulo `p`, `r`
in `(x16, x17)`, 1 in `x15`, the lengths block in `v31`, and `s` in `v27`:
the tag, Poly1305's accumulator over the lengths block, modulo `p`, plus `s`,
modulo `2^128`, in the 16 bytes at `x5`, `d8` to `d15` loaded from the 64
bytes at the stack pointer, which the tag misses, and the stack pointer 64
bytes up. -/
theorem finish_ok (s : S) (r0 r1 : BitVec 64) (a : Nat) (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60)
    (h15 : s.vg.gpr .x15 = 1#64) (h16 : s.vg.gpr .x16 = r0) (h17 : s.vg.gpr .x17 = r1)
    (hlt : limbs (s.vg.gpr .x8) (s.vg.gpr .x9) (s.vg.gpr .x10) < 5 * 2 ^ 128)
    (ha : limbs (s.vg.gpr .x8) (s.vg.gpr .x9) (s.vg.gpr .x10) % p = a % p)
    (hsp : s.vg.sp.toNat % 16 = 0) (htag : InRegions s.vg.wr (s.vg.gpr .x5) 16)
    (hfr : InRegions (s.vg.rd ++ s.vg.wr) s.vg.sp 64)
    (hd : ∀ k < 64, 16 ≤ (s.vg.sp + BitVec.ofNat 64 k - s.vg.gpr .x5).toNat) :
    ∃ s' t, execBlock I finish s = some (s', t) ∧
      s'.vg.mem = s.vg.mem.write (s.vg.gpr .x5) 16
        (BitVec.ofNat 128 ((a + (s.vg.v .v31).toNat + 2 ^ 128) * (r0.toNat + 2 ^ 64 * r1.toNat) % p +
          (s.vg.v .v27).toNat)) ∧
      Restored s.vg.mem s.vg.sp s'.vg ∧ s'.vg.sp = s.vg.sp + 64#64 ∧
      (∀ r, r ∉ [.x8, .x9, .x10, .x11, .x12, .x13, .x14] → s'.vg.gpr r = s.vg.gpr r) ∧
      (∀ r, r ∉ frameRegs → s'.vg.v r = s.vg.v r) ∧ others s'.vg = others s.vg ∧ s'.x29 = s.x29 := by
  obtain ⟨s₁, x₁, a11, a12, m₁, f₁⟩ := lensMov_ok s
  have g : ∀ r ∈ [Reg.x8, .x9, .x10], s₁.vg.gpr r = s.vg.gpr r := by
    intro r hr; exact f₁.gpr r (by simp at hr; rcases hr with rfl | rfl | rfl <;> decide)
  obtain ⟨s₂, x₂, lt₂, acc₂, m₂, f₂⟩ := step_ok s₁ r0 r1 hr0 hr1 ((f₁.gpr _ (by decide)).trans h15)
    ((f₁.gpr _ (by decide)).trans h16) ((f₁.gpr _ (by decide)).trans h17) a (s.vg.v .v31).toNat
    (by rw [g _ (by simp), g _ (by simp), g _ (by simp)]; exact hlt)
    (by rw [g _ (by simp), g _ (by simp), g _ (by simp)]; exact ha)
    (by rw [a11, a12]; exact halves_toNat _)
  have f₁₂ : Frame s s₂ [] [.x8, .x9, .x10, .x11, .x12, .x13, .x14] :=
    (f₁.mono (by simp) (by decide)).trans f₂
  have e15 : s₂.vg.gpr .x15 = 1#64 := (f₁₂.gpr _ (by decide)).trans h15
  have e5 : s₂.vg.gpr .x5 = s.vg.gpr .x5 := f₁₂.gpr _ (by decide)
  have esp : s₂.vg.sp = s.vg.sp := f₁₂.sp
  have erd := f₁₂.rd
  have ewr := f₁₂.wr
  have em : s₂.vg.mem = s.vg.mem := by rw [m₂, m₁]
  have e27 : s₂.vg.v .v27 = s.vg.v .v27 := f₁₂.v _ (by simp)
  obtain ⟨s₃, t₃, x₃, m₃, r₃, sp₃, g₃, v₃, o₃, z₃⟩ := tagBlock_ok s₂ e15 lt₂ (by rw [esp]; exact hsp)
    (by rw [e5, ewr]; exact htag) (by rw [esp, erd, ewr]; exact hfr) (by rw [esp, e5]; exact hd)
  refine ⟨s₃, [] ++ [] ++ t₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [finish_eq]; exact execBlock_append_of (execBlock_append_of x₁ x₂) x₃
  · rw [m₃, em, e5, e27, acc₂]
  · rw [← em, ← esp]; exact r₃
  · rw [sp₃, esp]
  · intro r hr
    have hr' : r ∉ [Reg.x8, .x9, .x10, .x11, .x12, .x13] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr ⊢
      exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1⟩
    rw [g₃ r hr', f₁₂.gpr r hr]
  · intro r hr
    rw [v₃ r hr, f₁₂.v r (by simp)]
  · rw [o₃, f₁₂.others]
  · rw [z₃, f₁₂.x29]

/-! ## RFC 8439's tag -/

theorem ofDigits_zeros (k : Nat) : Nat.ofDigits 256 (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, Nat.ofDigits_cons, ih]

/-- Zero bytes above a number leave it as it was. -/
theorem leNum_zeros (l : List (BitVec 8)) (k : Nat) : leNum (l ++ List.replicate k 0) = leNum l := by
  rw [leNum_append]
  simp [leNum, ofDigits_zeros]

/-- RFC 8439's padding of `x` to whole blocks is what `padBlocks` does to its partial block. -/
theorem padBlocks_pad16 (r a : Nat) (x y : List (BitVec 8)) :
    padBlocks r a (x ++ rind.spec.chacha20poly1305.pad16 x ++ y) = padBlocks r (padBlocks r a x) y := by
  obtain ⟨w, d, rfl, hw, hd⟩ : ∃ w d, x = w ++ d ∧ w.length = 16 * (x.length / 16) ∧ d.length = x.length % 16 :=
    ⟨_, _, (List.take_append_drop (16 * (x.length / 16)) x).symm, by simp; omega, by simp; omega⟩
  have hl : (w ++ d).length = w.length + d.length := List.length_append
  have hd' : d.length < 16 := by omega
  simp only [List.append_assoc]
  rw [padBlocks_append r ((w ++ d).length / 16) _ _ _ hw, padBlocks_append r ((w ++ d).length / 16) _ _ _ hw]
  by_cases h0 : d = []
  · subst h0
    have hp : rind.spec.chacha20poly1305.pad16 (w ++ []) = [] := by
      simp only [rind.spec.chacha20poly1305.pad16, List.replicate_eq_nil_iff]; simp at hl ⊢; omega
    rw [hp]; simp
  · have hpos : 0 < d.length := List.length_pos_of_ne_nil h0
    have hp : (rind.spec.chacha20poly1305.pad16 (w ++ d)).length = 16 - d.length := by
      simp only [rind.spec.chacha20poly1305.pad16, List.length_replicate]; omega
    rw [← List.append_assoc, padBlocks_append r 1 _ _ _ (by simp [hp]; omega),
      padBlocks_block r (padBlocks r a w) (x := d ++ rind.spec.chacha20poly1305.pad16 (w ++ d)) (by simp [h0])
        (by simp [hp]; omega), padBlocks_block r (padBlocks r a w) h0 (by omega)]
    simp only [rind.spec.chacha20poly1305.pad16, leNum_zeros]

/-- Poly1305's accumulator over whole blocks is `padBlocks`'. -/
theorem fold_padBlocks (r : Nat) (msg : List (BitVec 8)) (n : Nat) (hn : msg.length = 16 * n) :
    ∀ i ≤ n, (List.range i).foldl (fun a i =>
      (a + leNum ((msg.drop (16 * i)).take 16) + 2 ^ (8 * ((msg.drop (16 * i)).take 16).length)) * r % p) 0 =
      padBlocks r 0 (msg.take (16 * i))
  | 0, _ => by simp
  | i + 1, hi => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, fold_padBlocks r msg n hn i (by omega),
      padBlocks_take_succ _ _ _ _ (by omega)]
    simp only [List.length_take, List.length_drop]
    rw [show min 16 (msg.length - 16 * i) = 16 by omega]

/-- The bytes of a 64-bit length. -/
theorem leNum_len (n : Nat) (h : n < 2 ^ 64) : leNum (BitVec.ofNat 64 n).toLEBytes = n := by
  show Nat.ofDigits 256 ((BitVec.ofNat 64 n).toLEBytes.map BitVec.toNat) = n
  rw [rind.spec.ofDigits_toLEBytes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- RFC 8439's tag over `macData`: `padBlocks` over the AAD, then the
ciphertext, then the lengths block, plus `s`. -/
theorem mac_macData (key aad ct : List (BitVec 8)) (haad : aad.length < 2 ^ 64) (hct : ct.length < 2 ^ 64) :
    rind.spec.poly1305.mac key (rind.spec.chacha20poly1305.macData aad ct) =
      (BitVec.ofNat 128 ((padBlocks (clamp (leNum (key.take 16))) (padBlocks (clamp (leNum (key.take 16))) 0 aad) ct +
        (aad.length + 2 ^ 64 * ct.length) + 2 ^ 128) * clamp (leNum (key.take 16)) % p +
          leNum (key.drop 16))).toLEBytes := by
  set r := clamp (leNum (key.take 16))
  have l8 : ∀ n, (BitVec.ofNat 64 n).toLEBytes.length = 8 := fun n => by simp
  have pa : (aad ++ rind.spec.chacha20poly1305.pad16 aad).length % 16 = 0 := by
    simp [rind.spec.chacha20poly1305.pad16]; omega
  have pc : (ct ++ rind.spec.chacha20poly1305.pad16 ct).length % 16 = 0 := by
    simp [rind.spec.chacha20poly1305.pad16]; omega
  have e : rind.spec.chacha20poly1305.macData aad ct = aad ++ rind.spec.chacha20poly1305.pad16 aad ++
      (ct ++ rind.spec.chacha20poly1305.pad16 ct ++
        ((BitVec.ofNat 64 aad.length).toLEBytes ++ (BitVec.ofNat 64 ct.length).toLEBytes)) := by
    simp [rind.spec.chacha20poly1305.macData]
  have hlen : (rind.spec.chacha20poly1305.macData aad ct).length =
      16 * ((rind.spec.chacha20poly1305.macData aad ct).length / 16) := by
    rw [e]; simp only [List.length_append, l8] at pa pc ⊢; omega
  unfold rind.spec.poly1305.mac
  simp only []
  rw [show ((rind.spec.chacha20poly1305.macData aad ct).length + 15) / 16 =
      (rind.spec.chacha20poly1305.macData aad ct).length / 16 by omega,
    fold_padBlocks r _ _ hlen _ le_rfl, ← hlen, List.take_length, e, padBlocks_pad16, padBlocks_pad16,
    padBlocks_block _ _ (by simp [← List.length_pos_iff, l8]) (by simp [l8]), leNum_append, l8,
    leNum_len _ haad, leNum_len _ hct]
  norm_num

end rind.aarch64.chacha20poly1305asm
