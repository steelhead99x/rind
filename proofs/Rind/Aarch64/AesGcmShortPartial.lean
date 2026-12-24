module
public import Rind.Aarch64.AesGcmShortBlocks
@[expose] public section

/-! # The partial blocks of rind's one-pass AES-GCM -/

open VG VG.AArch64 rind.aarch64.asm rind.vale rind.simd rind.s2n rind.aarch64.aesBlock
open Rind.AArch64.AesGcmShort hiding swap eor reduce loadBytes storeBytes

namespace rind.aarch64.gcmShort

/-! ## A block from two words -/

theorem lane_low (w : BitVec 64) : setLane 0 64 0 w = w.setWidth 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [setLane]

theorem lane_high (a b : BitVec 64) : setLane (a.setWidth 128) 64 1 b = b ++ a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [setLane, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
    Nat.mul_one]
  by_cases h : i < 64
  · simp [h]
  · simp [h, show i - 64 < 64 by omega, show i - 64 < 128 by omega]

theorem loadWord_low (m : Mem) (p : Addr) {t : Nat} (ht : t < 8) :
    (loadWord m p t).setWidth 128 = (m.read p t).setWidth 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [loadWord, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h : i < 64
  · simp [h]
  · rw [BitVec.getLsbD_of_ge _ i (by omega), Bool.and_false]

theorem loadWord_high (m : Mem) (p : Addr) {t : Nat} (ht : 8 ≤ t) :
    loadWord m (p + BitVec.ofNat 64 8) (t - 8) ++ loadWord m p 8 = (m.read p t).setWidth 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [loadWord, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, getLsbD_read, hi, decide_true, Bool.true_and]
  by_cases h : i < 64
  · simp [h, show i < 8 * t by omega]
  · rw [add_ofNat, show 8 + (i - 64) / 8 = i / 8 by omega, show (i - 64) % 8 = i % 8 by omega]
    by_cases h' : i < 8 * t
    · simp [h, h', show i - 64 < 64 by omega, show i - 64 < 8 * (t - 8) by omega]
    · simp [h, h', show ¬ i - 64 < 8 * (t - 8) by omega]

/-! ## The branches of a partial block -/

/-- `partialBlock` of `t` bytes, from what its parts do. -/
theorem partialBlock_run {w : Reg} {first : List Ins} {low high : Prog I} {t : Nat} (h0 : 0 < t) (ht : t < 16)
    {s u₁ u₂ u₃ : S} (x13 : s.vg.gpr .x13 = BitVec.ofNat 64 t)
    (r₁ : Runs (first ++ [vop (.movi0 .v0), .cmpImm .x13 8]) s u₁)
    (c : u₁.vg.c = carry (BitVec.ofNat 64 t) (~~~(BitVec.ofNat 64 8)) true)
    (r₂ : Run (if 8 ≤ t then .seq high (.block [vop (.ins .d2 .v0 1 w)])
      else .seq low (.block [vop (.ins .d2 .v0 0 w)])) u₁ u₂)
    (r₃ : Run (Rind.AArch64.AesGcmShort.hash .v0) u₂ u₃) : Run (partialBlock w first low high) s u₃ :=
  .ite _ (cbz_ofNat x13 (by omega)) (by
    rw [decide_eq_false (by omega)]
    exact (Runs.run r₁).seq (.seq (.ite _ (eval_hs c (by omega) (by omega) (by omega))
      (by simpa only [decide_eq_true_eq] using r₂)) r₃))

theorem partialBlock_none {w : Reg} {first : List Ins} {low high : Prog I} {s : S} (x13 : s.vg.gpr .x13 = 0) :
    Run (partialBlock w first low high) s s :=
  .ite true (by change some (s.vg.gpr .x13 == 0) = _; rw [x13]; rfl) (Run.nil s)

theorem ins_ok (s : S) (r : Reg) (e : Nat) (he : e < 2) : ∃ u, Runs [vop (.ins .d2 .v0 e r)] s u ∧
    u.vg.v .v0 = setLane (s.vg.v .v0) 64 e (s.vg.gpr r) ∧ Keeps s u [.v0] [] := by
  apply runOf
  · rw [execBlock_acc]; a64_run [vop, he]; rfl
  · refine ⟨by simp, by unfold Keeps; a64_out⟩

theorem clear_ok (s : S) : ∃ u, Runs [vop (.movi0 .v0), .cmpImm .x13 8] s u ∧ u.vg.v .v0 = 0 ∧
    u.vg.c = carry (s.vg.gpr .x13) (~~~(BitVec.ofNat 64 8)) true ∧ Keeps s u [.v0] [] := by
  obtain ⟨u₁, r₁, v₁, k₁⟩ : ∃ u, Runs [vop (.movi0 .v0)] s u ∧ u.vg.v .v0 = 0 ∧ Keeps s u [.v0] [] := by
    apply runOf
    · rw [execBlock_acc]; a64_run [vop]; rfl
    · unfold Keeps; a64_out
  obtain ⟨u₂, r₂, c₂, k₂⟩ := cmp_ok u₁ .x13 8 (by decide)
  exact ⟨u₂, r₁.append r₂, by rw [k₂.frame.v _ (by simp), v₁], by rw [c₂, k₁.frame.gpr _ (by simp)],
    k₁.trans (k₂.mono (by simp) (by simp))⟩

variable {n : Nat} {rk : List (BitVec 128)} {H : BitVec 128} {alen len N c m : Nat} {s u w : S}
  {l : List (BitVec 128)}

/-! ## The AAD -/

theorem count_whole {len : Nat} (h : len % 16 = 0) : count len = len / 16 := by unfold count; omega
theorem count_partial {len : Nat} (h : len % 16 ≠ 0) : count len = len / 16 + 1 := by unfold count; omega

/-- The AAD's last `t` bytes into v0, zero-padded. -/
theorem aadLoad_ok {t : Nat} (ht : t < 16) (s : S) (x13 : s.vg.gpr .x13 = BitVec.ofNat 64 t)
    (v0 : s.vg.v .v0 = 0) (r : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x4) t) :
    ∃ u, Run (if 8 ≤ t then .seq (.seq (.block [.vg (.ldr .x .x9 .x4 0), vop (.ins .d2 .v0 0 .x9),
            .vg (.addImm .x .x4 .x4 8), .vg (.subImm .x .x13 .x13 8)])
          (Rind.AArch64.AesGcmShort.loadBytes .x4)) (.block [vop (.ins .d2 .v0 1 .x15)])
        else .seq (Rind.AArch64.AesGcmShort.loadBytes .x4) (.block [vop (.ins .d2 .v0 0 .x15)])) s u ∧
      u.vg.v .v0 = (s.vg.mem.read (s.vg.gpr .x4) t).setWidth 128 ∧
      Keeps s u [.v0] [.x4, .x9, .x13, .x15, .x16, .x17] := by
  by_cases h : 8 ≤ t
  · have r8 := InRegions.sub r 0 8 (by omega)
    simp only [BitVec.add_zero] at r8
    obtain ⟨u₁, r₁, v₁, x4, y13, k₁⟩ : ∃ u, Runs [.vg (.ldr .x .x9 .x4 0), vop (.ins .d2 .v0 0 .x9),
          .vg (.addImm .x .x4 .x4 8), .vg (.subImm .x .x13 .x13 8)] s u ∧
        u.vg.v .v0 = setLane 0 64 0 (loadWord s.vg.mem (s.vg.gpr .x4) 8) ∧
        u.vg.gpr .x4 = s.vg.gpr .x4 + BitVec.ofNat 64 8 ∧
        u.vg.gpr .x13 = BitVec.ofNat 64 t - BitVec.ofNat 64 8 ∧ Keeps s u [.v0] [.x4, .x9, .x13] := by
      apply runOf
      · rw [execBlock_acc]
        a64_run [vop, VG.AArch64.addr, VG.AArch64.Size.bytes, BitVec.add_zero, v0, x13]
        rfl
      · refine ⟨by simp [loadWord], ?_, ?_, ?_⟩ <;> try unfold Keeps
        all_goals a64_out
    rw [ofNat_sub _ _ h (by omega)] at y13
    obtain ⟨u₂, r₂, x15, k₂⟩ := loadBytes_ok (s := u₁) (p := .x4) (by decide) (by omega) y13
      (by rw [k₁.frame.rd, k₁.frame.wr, x4]; exact InRegions.sub r 8 (t - 8) (by omega))
    obtain ⟨u₃, r₃, v₃, k₃⟩ := ins_ok u₂ .x15 1 (by decide)
    refine ⟨u₃, by rw [ite_eq_left h]; exact ((Runs.run r₁).seq r₂).seq (Runs.run r₃), ?_,
      ((k₁.mono (by simp) (by simp)).trans (k₂.mono (by simp) (by simp))).trans (k₃.mono (by simp) (by simp))⟩
    rw [v₃, k₂.frame.v _ (by simp), v₁, lane_low, lane_high, x15, x4, k₁.2]
    exact loadWord_high _ _ h
  · obtain ⟨u₂, r₂, x15, k₂⟩ := loadBytes_ok (s := s) (p := .x4) (by decide) (by omega) x13 r
    obtain ⟨u₃, r₃, v₃, k₃⟩ := ins_ok u₂ .x15 0 (by decide)
    refine ⟨u₃, by rw [ite_eq_right h]; exact r₂.seq (Runs.run r₃), ?_,
      (k₂.mono (by simp) (by simp)).trans (k₃.mono (by simp) (by simp))⟩
    rw [v₃, k₂.frame.v _ (by simp), v0, lane_low, x15]
    exact loadWord_low _ _ (by omega)

theorem aad_ok (p : Pre n rk H alen len s) (h : Inv n rk H N s 0 0 [] u) (x4 : u.vg.gpr .x4 = s.vg.gpr .x4)
    (x6 : u.vg.gpr .x6 = s.vg.gpr .x6) :
    ∃ w, Run aad u w ∧ Inv n rk H N s 0 0 (blocks s.vg.mem (s.vg.gpr .x4) alen (count alen)) w ∧
      w.vg.gpr .x6 = s.vg.gpr .x6 := by
  have ha := p.alen_lt
  obtain ⟨u₁, r₁, h₁, x₁, y₁⟩ := aadBlocks_ok p h x4 x6
  obtain ⟨u₂, r₂, x13, k₂⟩ : ∃ t, Runs [.andImm .x13 .x5 4 0] u₁ t ∧
      t.vg.gpr .x13 = BitVec.ofNat 64 (alen % 16) ∧ Keeps u₁ t [] [.x13] := by
    have x5 : u₁.vg.gpr .x5 = BitVec.ofNat 64 alen := by rw [h₁.frame.gpr _ (by decide), p.x5]
    have ma : BitVec.ofNat 64 alen &&& Rind.AArch64.bitMask 4 0 = BitVec.ofNat 64 (alen % 16) :=
      ofNat_mask alen 4 (by omega) (by decide)
    apply runOf
    · rw [execBlock_acc]; a64_run [x5, ma]; rfl
    · unfold Keeps; a64_out
  have h₂ := h₁.keep p.le.1 k₂ (by simp) (by decide)
  by_cases h0 : alen % 16 = 0
  · refine ⟨u₂, r₁.seq ((Runs.run r₂).seq (partialBlock_none (by rw [x13, h0]; rfl))), ?_,
      by rw [k₂.frame.gpr _ (by decide), y₁]⟩
    rw [count_whole h0]; exact h₂
  · obtain ⟨u₃, r₃, v₃, c₃, k₃⟩ := clear_ok u₂
    have x₃ : u₃.vg.gpr .x4 = s.vg.gpr .x4 + BitVec.ofNat 64 (16 * (alen / 16)) := by
      rw [k₃.frame.gpr _ (by simp), k₂.frame.gpr _ (by decide), x₁]
    have h₃ := h₂.keep p.le.1 k₃ (by decide) (by simp)
    obtain ⟨u₄, r₄, v₄, k₄⟩ := aadLoad_ok (t := alen % 16) (by omega) u₃
      (by rw [k₃.frame.gpr _ (by simp), x13]) v₃
      (by rw [h₃.frame.rd, h₃.frame.wr, x₃]; exact InRegions.sub p.aad _ _ (by omega))
    obtain ⟨w, r₅, h₅, k₅⟩ := (h₃.keep p.le.1 k₄ (by decide) (by decide)).hash_step p.le.1 (x := .v0) (by decide)
    refine ⟨w, r₁.seq ((Runs.run r₂).seq (partialBlock_run (by omega) (by omega) x13 r₃ (x13 ▸ c₃) r₄
      (r₅ _ _ (Runs.nil _)))), ?_, by
        rw [k₅.frame.gpr _ (by decide), k₄.frame.gpr _ (by decide), k₃.frame.gpr _ (by simp),
          k₂.frame.gpr _ (by decide), y₁]⟩
    rw [count_partial h0, blocks_succ, block_partial, ← x₃]
    rw [v₄, h₃.mem, after, xorInto_zero] at h₅
    exact h₅

/-! ## The message -/

theorem byteOf_lo (x : BitVec 128) {i : Nat} (h : i < 8) : byteOf (lo x) i = byteOf x i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [byteOf, lo, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, Nat.zero_add,
    show 8 * i + j < 64 by omega]

theorem byteOf_hi (x : BitVec 128) {i : Nat} (h : i < 8) : byteOf (hi x) i = byteOf x (8 + i) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [byteOf, hi, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and,
    show 8 * i + j < 64 by omega]
  congr 1; omega

/-- The message's last `t` bytes are XORed with the keystream block `K`, and
their ciphertext is left in v0, zero-padded. -/
theorem messageCrypt_ok (dec : Bool) {t : Nat} (ht : t < 16) (s : S) (K : BitVec 128)
    (x0 : s.vg.gpr .x0 = lo K) (x1 : s.vg.gpr .x1 = hi K) (x13 : s.vg.gpr .x13 = BitVec.ofNat 64 t)
    (v0 : s.vg.v .v0 = 0) (r : InRegions s.vg.wr (s.vg.gpr .x6) t) :
    ∃ u, Run (if 8 ≤ t then .seq (.seq (.block (cryptWord dec ++ [vop (.ins .d2 .v0 0 .x14),
            .vg (.addImm .x .x6 .x6 8), .vg (.subImm .x .x13 .x13 8)]))
          (cryptBytes dec .x1)) (.block [vop (.ins .d2 .v0 1 .x14)])
        else .seq (cryptBytes dec .x0) (.block [vop (.ins .d2 .v0 0 .x14)])) s u ∧
      u.vg.mem = xorInto s.vg.mem (s.vg.gpr .x6) (byteOf K) t ∧
      u.vg.v .v0 = ((if dec then s.vg.mem else u.vg.mem).read (s.vg.gpr .x6) t).setWidth 128 ∧
      Frame s u [.v0] [.x6, .x13, .x14, .x15, .x16, .x17] := by
  by_cases h : 8 ≤ t
  · have r8 := InRegions.sub r 0 8 (by omega)
    simp only [BitVec.add_zero] at r8
    obtain ⟨u₀, r₀, c₀⟩ := cryptWord_ok dec s r8
    obtain ⟨u₁, r₁, v₁, x6, y13, k₁⟩ : ∃ u, Runs [vop (.ins .d2 .v0 0 .x14),
          .vg (.addImm .x .x6 .x6 8), .vg (.subImm .x .x13 .x13 8)] u₀ u ∧
        u.vg.v .v0 = setLane (u₀.vg.v .v0) 64 0 (u₀.vg.gpr .x14) ∧
        u.vg.gpr .x6 = u₀.vg.gpr .x6 + BitVec.ofNat 64 8 ∧
        u.vg.gpr .x13 = u₀.vg.gpr .x13 - BitVec.ofNat 64 8 ∧ Keeps u₀ u [.v0] [.x6, .x13] := by
      apply runOf
      · rw [execBlock_acc]; a64_run [vop]; rfl
      · refine ⟨by simp, ?_, ?_, ?_⟩ <;> try unfold Keeps
        all_goals a64_out
    rw [c₀.frame.gpr _ (by decide), x13, ofNat_sub _ _ h (by omega)] at y13
    rw [c₀.frame.gpr _ (by decide)] at x6
    rw [c₀.frame.v _ (by simp), v0, lane_low, c₀.text] at v₁
    obtain ⟨u₂, r₂, c₂⟩ := cryptBytes_ok (s := u₁) dec (ks := .x1) (by decide) (by omega) y13
      (by rw [k₁.frame.wr, c₀.frame.wr, x6]; exact InRegions.sub r 8 (t - 8) (by omega))
    obtain ⟨u₃, r₃, v₃, k₃⟩ := ins_ok u₂ .x14 1 (by decide)
    have y1 : u₁.vg.gpr .x1 = hi K := by rw [k₁.frame.gpr _ (by decide), c₀.frame.gpr _ (by decide), x1]
    have m₂ : u₂.vg.mem = xorInto s.vg.mem (s.vg.gpr .x6) (byteOf K) t := by
      rw [c₂.mem, k₁.2, c₀.mem, x6, y1, x0,
        xorInto_append (h := byteOf K) _ _ (fun i hi => byteOf_lo K hi) (fun i hi => byteOf_hi K (by omega)) (by omega)]
      congr 1; omega
    refine ⟨u₃, by rw [ite_eq_left h]; exact ((Runs.run (r₀.append r₁)).seq r₂).seq (Runs.run r₃),
      by rw [k₃.2, m₂], ?_, ((c₀.frame.mono (by simp) (by simp)).trans (k₁.frame.mono (by simp) (by simp))).trans
        ((c₂.frame.mono (by simp) (by simp)).trans (k₃.frame.mono (by simp) (by simp)))⟩
    rw [v₃, c₂.frame.v _ (by simp), v₁, lane_high, c₂.text, x6, k₃.2, ← loadWord_high _ _ h]
    cases dec
    · simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1
      rw [loadWord, loadWord, m₂, c₀.mem, x0, xorInto_congr _ _ (fun i hi => byteOf_lo K hi)]
      have := read_xorInto_before (b := t) (k := 0) (n := 8) s.vg.mem (s.vg.gpr .x6) (byteOf K) le_rfl h (by omega)
      rw [BitVec.add_zero] at this
      rw [this]
    · simp only [↓reduceIte]
      congr 1
      rw [loadWord, loadWord, k₁.2, c₀.mem, read_xorInto_after _ _ _ le_rfl (by omega)]
  · obtain ⟨u₂, r₂, c₂⟩ := cryptBytes_ok (s := s) dec (ks := .x0) (by decide) (by omega) x13 r
    obtain ⟨u₃, r₃, v₃, k₃⟩ := ins_ok u₂ .x14 0 (by decide)
    refine ⟨u₃, by rw [ite_eq_right h]; exact r₂.seq (Runs.run r₃), ?_, ?_,
      (c₂.frame.mono (by simp) (by simp)).trans (k₃.frame.mono (by simp) (by simp))⟩
    · rw [k₃.2, c₂.mem, x0]; exact xorInto_congr _ _ fun i hi => byteOf_lo K (by omega)
    · rw [v₃, c₂.frame.v _ (by simp), v0, lane_low, c₂.text, k₃.2]
      exact loadWord_low _ _ (by omega)

theorem message_ok (dec : Bool) (p : Pre n rk H alen len s) (h : Inv n rk H N s 0 0 l u)
    (x6 : u.vg.gpr .x6 = s.vg.gpr .x6) :
    ∃ w, Run (message dec n) u w ∧
      ∃ c, Inv n rk H N s c len (l ++ blocks (cipher dec n rk s len) (s.vg.gpr .x6) len (count len)) w := by
  have hl := p.len_lt
  obtain ⟨u₁, r₁, h₁⟩ := messageBlocks_ok dec p (l := l) (u := u) ⟨by simpa [blocks] using h, by simpa using x6⟩
  obtain ⟨u₂, r₂, x13, k₂⟩ : ∃ t, Runs [.andImm .x13 .x7 4 0] u₁ t ∧
      t.vg.gpr .x13 = BitVec.ofNat 64 (len % 16) ∧ Keeps u₁ t [] [.x13] := by
    have x7 : u₁.vg.gpr .x7 = BitVec.ofNat 64 len := by rw [h₁.inv.frame.gpr _ (by decide), p.x7]
    have ma : BitVec.ofNat 64 len &&& Rind.AArch64.bitMask 4 0 = BitVec.ofNat 64 (len % 16) :=
      ofNat_mask len 4 (by omega) (by decide)
    apply runOf
    · rw [execBlock_acc]; a64_run [x7, ma]; rfl
    · unfold Keeps; a64_out
  have h₂ := h₁.keep p.le.1 k₂ (by simp) (by decide) (by decide)
  by_cases h0 : len % 16 = 0
  · refine ⟨u₂, r₁.seq ((Runs.run r₂).seq (partialBlock_none (by rw [x13, h0]; rfl))), len / 16, ?_⟩
    rw [count_whole h0]
    have := h₂.inv
    rwa [show 16 * (len / 16) = len by omega] at this
  · obtain ⟨u₃, r₃, h₃, v₃, k₃⟩ := h₂.inv.counter_step p.le.1 (r := .v0) (by decide)
    obtain ⟨u₄, r₄, h₄, v₄, k₄⟩ := h₃.encrypt_step p (by omega) (rs := [.v0]) (by decide) (by decide)
    obtain ⟨u₅, r₅, y0, y1, k₅⟩ : ∃ t, Runs [.vg (.umov .x .x0 .v0 0), .vg (.umov .x .x1 .v0 1)] u₄ t ∧
        t.vg.gpr .x0 = lo (u₄.vg.v .v0) ∧ t.vg.gpr .x1 = hi (u₄.vg.v .v0) ∧ Keeps u₄ t [] [.x0, .x1] := by
      apply runOf
      · rw [execBlock_acc]; a64_run [BitVec.add_zero]; rfl
      · unfold Keeps; a64_out
    obtain ⟨u₆, r₆, v₆, c₆, k₆⟩ := clear_ok u₅
    have e : u₄.vg.v .v0 = keystream n rk s (len / 16) := by rw [v₄ _ (by simp), v₃]; rfl
    have h₆ := (h₄.keep p.le.1 k₅ (by simp) (by decide)).keep p.le.1 k₆ (by decide) (by simp)
    have x₆ : u₆.vg.gpr .x6 = s.vg.gpr .x6 + BitVec.ofNat 64 (16 * (len / 16)) := by
      rw [k₆.frame.gpr _ (by simp), k₅.frame.gpr _ (by decide), k₄.frame.gpr _ (by simp), k₃.frame.gpr _ (by decide),
        h₂.x6]
    have x13₅ : u₅.vg.gpr .x13 = BitVec.ofNat 64 (len % 16) := by
      rw [k₅.frame.gpr _ (by decide), k₄.frame.gpr _ (by simp), k₃.frame.gpr _ (by decide), x13]
    obtain ⟨u₇, r₇, m₇, v₇, f₇⟩ := messageCrypt_ok dec (t := len % 16) (by omega) u₆ (keystream n rk s (len / 16))
      (by rw [k₆.frame.gpr _ (by simp), y0, e]) (by rw [k₆.frame.gpr _ (by simp), y1, e])
      (by rw [k₆.frame.gpr _ (by simp), x13₅]) v₆
      (by rw [h₆.frame.wr, x₆]; exact InRegions.sub p.data _ _ (by omega))
    have m : u₇.vg.mem = after n rk s len := by
      rw [m₇, h₆.mem, x₆, after,
        xorInto_append (h := stream n rk s) _ _ (fun _ _ => rfl) (fun j hj => (stream_block _ j (by omega)).symm)
          (by omega), Nat.div_add_mod]; rfl
    have h₇ := h₆.write p le_rfl f₇ (by decide) (by decide) m
    obtain ⟨w, r₈, h₈, -⟩ := h₇.hash_step p.le.1 (x := .v0) (by decide)
    refine ⟨w, r₁.seq ((Runs.run r₂).seq (partialBlock_run (by omega) (by omega) x13
      ((((r₃.append r₄).append r₅).append r₆)) (by rw [c₆, x13₅]) r₇ (r₈ _ _ (Runs.nil _)))), len / 16 + 1, ?_⟩
    rw [count_partial h0, blocks_succ, block_partial, ← x₆, ← List.append_assoc]
    rw [v₇] at h₈
    cases dec
    · simp only [Bool.false_eq_true, ↓reduceIte, m] at h₈; exact h₈
    · simp only [↓reduceIte, h₆.mem, x₆, after] at h₈
      rw [read_xorInto_after _ _ _ le_rfl (by omega), ← x₆] at h₈
      exact h₈

end rind.aarch64.gcmShort
