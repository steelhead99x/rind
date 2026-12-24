module
public import Rind.Aarch64.AesGcmShortCt
public import Rind.Aarch64.AesGcmShortPartial
@[expose] public section

/-! # rind's one-pass AES-GCM of a short message

`correct`: the routine encrypts or decrypts the message in place with AES in
counter mode, and returns SP 800-38D's GHASH of the AAD, the ciphertext, and
their lengths, plus the first counter block's keystream. `constant_time` is
in `AesGcmShortCt`. -/

open VG VG.AArch64 rind.aarch64.asm rind.vale rind.simd rind.s2n rind.aarch64.aesBlock
open Rind.AArch64.AesGcmShort hiding swap eor reduce loadBytes storeBytes

namespace rind.aarch64.gcmShort

variable {n : Nat} {rk : List (BitVec 128)} {H : BitVec 128} {alen len N c m : Nat} {s u w : S}
  {l : List (BitVec 128)}

/-! ## Setup -/

theorem key_inj : ∀ i < 14, ∀ j < 14, key i = key j → i = j := by decide

theorem keyPair_ok (u : S) (j : Nat) (hj : 2 * j + 1 < 14) {x y : BitVec 128}
    (hx : u.vg.load (u.vg.gpr .x2 + BitVec.ofNat 64 (16 * (2 * j))) 16 = some x)
    (hy : u.vg.load (u.vg.gpr .x2 + BitVec.ofNat 64 (16 * (2 * j + 1))) 16 = some y) :
    ∃ w, Runs [.ldpQ (key (2 * j)) (key (2 * j + 1)) .x2 (32 * j : Nat)] u w ∧
      w.vg.v (key (2 * j)) = x ∧ w.vg.v (key (2 * j + 1)) = y ∧ Keeps u w [key (2 * j), key (2 * j + 1)] [] := by
  have c : ((32 * j : Nat) : Int) % 16 = 0 ∧ -1024 ≤ ((32 * j : Nat) : Int) ∧ ((32 * j : Nat) : Int) < 1024 := by
    omega
  have a0 : BitVec.ofInt 64 ((32 * j : Nat) : Int) = BitVec.ofNat 64 (16 * (2 * j)) := by
    rw [BitVec.ofInt_natCast]; congr 1; omega
  have a1 : BitVec.ofInt 64 (((32 * j : Nat) : Int) + 16) = BitVec.ofNat 64 (16 * (2 * j + 1)) := by
    rw [show ((32 * j : Nat) : Int) + 16 = ((16 * (2 * j + 1) : Nat) : Int) by push_cast; ring]
    exact BitVec.ofInt_natCast _ _
  have ne : key (2 * j + 1) ≠ key (2 * j) := fun e =>
    (show 2 * j + 1 ≠ 2 * j by omega) (key_inj _ (by omega) _ (by omega) e)
  apply runOf
  · rw [execBlock_acc]
    a64_run [Rind.AArch64.ldQ, c, a0, a1, hx, hy, ne, Ne.symm ne]
    rfl
  · refine ⟨by simp [Ne.symm ne], by simp, by unfold Keeps; a64_out⟩

theorem keyPairs_ok (s : S) (hk : ∀ i ≤ n, s.vg.load (s.vg.gpr .x2 + BitVec.ofNat 64 (16 * i)) 16 = some rk[i]!) :
    ∀ k, 2 * k ≤ n → n ≤ 14 →
      ∃ u, Runs ((List.range k).map fun i => .ldpQ (key (2 * i)) (key (2 * i + 1)) .x2 (32 * i : Nat)) s u ∧
        RoundKeys (2 * k) rk u ∧ Keeps s u keyRegs []
  | 0, _, _ => ⟨s, Runs.nil s, fun i hi => absurd hi (by omega), .refl _ _ _, rfl⟩
  | k + 1, h, hn => by
    obtain ⟨u, r, hu, ku⟩ := keyPairs_ok s hk k (by omega) hn
    have ld (i) (hi : i ≤ n) : u.vg.load (u.vg.gpr .x2 + BitVec.ofNat 64 (16 * i)) 16 = some rk[i]! := by
      rw [ku.frame.gpr _ (by simp), load_congr ku.frame.rd ku.frame.wr (by rw [ku.2])]; exact hk i hi
    obtain ⟨w, r', x, y, k'⟩ := keyPair_ok u k (by omega) (ld (2 * k) (by omega)) (ld (2 * k + 1) (by omega))
    refine ⟨w, by rw [List.range_succ, List.map_append]; exact r.append r', fun i hi => ?_,
      ku.trans (k'.mono ?_ (by simp))⟩
    · by_cases e0 : i = 2 * k
      · subst e0; exact x
      by_cases e1 : i = 2 * k + 1
      · subst e1; exact y
      rw [k'.frame.v _ ?_, hu i (by omega)]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun e => e0 (key_inj _ (by omega) _ (by omega) e), fun e => e1 (key_inj _ (by omega) _ (by omega) e)⟩
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact key_mem _ (by omega)

theorem loadKeys_ok (p : Pre n rk H alen len s) :
    ∃ u, Runs (loadKeys n) s u ∧ RoundKeys n rk u ∧ Keeps s u keyRegs [] := by
  have nop (u : S) : Runs [.nop] u u := ⟨[], rfl⟩
  have k := p.keys
  rcases p.rounds with rfl | rfl | rfl
  · obtain ⟨u, r, h⟩ := keyPairs_ok s k 5 (by omega) (by omega); exact ⟨u, r.append (nop u), h⟩
  · obtain ⟨u, r, h⟩ := keyPairs_ok s k 6 (by omega) (by omega); exact ⟨u, r, h⟩
  · obtain ⟨u, r, h⟩ := keyPairs_ok s k 7 (by omega) (by omega); exact ⟨u, r.append (nop u), h⟩

theorem first_eq (a b : BitVec 64) : setLane (ofVDwords a a) 64 1 b = b ++ a := by
  rw [← lane_high]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [setLane, ofVDwords, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, BitVec.getLsbD_append, hi,
    decide_true, Bool.true_and, Nat.mul_one]
  by_cases h : i < 64
  · simp [h]
  · simp [h, show i - 64 < 64 by omega, show i - 64 < 128 by omega]

theorem setup_ok (p : Pre n rk H alen len s) :
    ∃ u, Runs (setup n) s u ∧ Inv n rk H (count alen + count len + 1) s 0 0 [] u ∧
      u.vg.gpr .x4 = s.vg.gpr .x4 ∧ u.vg.gpr .x6 = s.vg.gpr .x6 := by
  have ha := p.alen_lt; have hl := p.len_lt
  obtain ⟨u₁, r₁, hk, k₁⟩ := loadKeys_ok p
  have g (r) : u₁.vg.gpr r = s.vg.gpr r := k₁.frame.gpr r (by simp)
  have x5 : u₁.vg.gpr .x5 = BitVec.ofNat 64 alen := by rw [g, p.x5]
  have x7 : u₁.vg.gpr .x7 = BitVec.ofNat 64 len := by rw [g, p.x7]
  have ct (a : Nat) (h : a < 2 ^ 63) : (BitVec.ofNat 64 a + 15#64) >>> 4 = BitVec.ofNat 64 (count a) := by
    rw [← BitVec.ofNat_add]; exact ofNat_shr _ 4 (by omega)
  have ca : count alen < 2 ^ 60 := by unfold count; omega
  have cl : count len < 2 ^ 60 := by unfold count; omega
  have ma : (BitVec.ofNat 64 (count alen) + BitVec.ofNat 64 (count len)) &&& Rind.AArch64.bitMask 3 0 =
      BitVec.ofNat 64 ((count alen + count len) % 8) := by
    rw [← BitVec.ofNat_add]; exact ofNat_mask _ 3 (by omega) (by decide)
  obtain ⟨u, r, v4, v5, v6, v7, x8, x12, x11, x10, k⟩ : ∃ u, Runs
      [vop (.dup .d2 .v4 .x0), vop (.ins .d2 .v4 1 .x1), .vg (.lsr .x .x8 .x1 32), .vg (.rev32 .x8 .x8),
       vop (.movi0 .v5), vop (.movi0 .v6), vop (.movi0 .v7),
       .vg (.addImm .x .x9 .x5 15), .vg (.lsr .x .x9 .x9 4),
       .vg (.addImm .x .x10 .x7 15), .vg (.lsr .x .x10 .x10 4),
       .vg (.add .x .x9 .x9 .x10), .andImm .x9 .x9 3 0,
       .vg (.addImm .x .x12 .x9 1), .andImm .x11 .x9 1 0, .vg (.addImm .x .x11 .x11 1),
       .vg (.lsl .x .x11 .x11 4), .addLsl .x10 .x9 .x9 1, .vg (.addImm .x .x10 .x10 1),
       .vg (.lsr .x .x10 .x10 1), .addLsl .x10 .x3 .x10 4] u₁ u ∧
      u.vg.v .v4 = setLane (ofVDwords (u₁.vg.gpr .x0) (u₁.vg.gpr .x0)) 64 1 (u₁.vg.gpr .x1) ∧
      u.vg.v .v5 = 0 ∧ u.vg.v .v6 = 0 ∧ u.vg.v .v7 = 0 ∧
      u.vg.gpr .x8 = (rev32 ((u₁.vg.gpr .x1 >>> 32).setWidth 32)).setWidth 64 ∧
      u.vg.gpr .x12 = BitVec.ofNat 64 ((count alen + count len) % 8) + 1#64 ∧
      u.vg.gpr .x11 = ((BitVec.ofNat 64 ((count alen + count len) % 8) &&& Rind.AArch64.bitMask 1 0) + 1#64) <<< 4 ∧
      u.vg.gpr .x10 = u₁.vg.gpr .x3 + ((BitVec.ofNat 64 ((count alen + count len) % 8) +
        BitVec.ofNat 64 ((count alen + count len) % 8) <<< 1 + 1#64) >>> 1) <<< 4 ∧
      Keeps u₁ u [.v4, .v5, .v6, .v7] [.x8, .x9, .x10, .x11, .x12] := by
    apply runOf
    · rw [execBlock_acc]
      a64_run [vop, read_w, x5, x7, ct alen ha, ct len hl, ma]
      rfl
    · unfold Keeps; a64_out
  have k' : Keeps s u (.v4 :: .v5 :: .v6 :: .v7 :: keyRegs) [.x8, .x9, .x10, .x11, .x12] :=
    (k₁.mono (by simp +contextual) (by simp)).trans (k.mono (by simp +contextual) (by simp))
  have f : Frame s u vectors gprs := k'.frame.mono (by decide) (by decide)
  have m0 : u.vg.mem = after n rk s 0 := by rw [k'.2, after, xorInto_zero]
  refine ⟨u, r₁.append r, ⟨hk.keep p.le.1 k.frame (by decide), ?_, ?_, ⟨⟨v5, v7, by rw [v6]; change 0#128 = 0#128 ^^^ 0#128 ^^^ 0#128; simp⟩, ?_,
    p.tableOf f (Nat.zero_le _) m0, ?_⟩, m0, f⟩, k'.frame.gpr _ (by decide), k'.frame.gpr _ (by decide)⟩
  · rw [v4, g, g, first_eq]; rfl
  · rw [x8, g]; simp [start]
  · rw [g, ← k'.frame.gpr .x3 (by decide)] at x10
    have hq : (count alen + count len) % 8 < 8 := Nat.mod_lt _ (by decide)
    have e : ((Agg.init (count alen + count len + 1)).addAll H []).power = (count alen + count len) % 8 + 1 := rfl
    rw [e]
    generalize (count alen + count len) % 8 = q at hq x10 x11 x12 ⊢
    refine ⟨by rw [x12, BitVec.ofNat_add], fun q' hq' => ?_⟩
    obtain rfl : q' = q := by omega
    rw [x10, x11]
    interval_cases q' <;> exact ⟨congrArg _ (by decide), by decide⟩
  · change (count alen + count len + 1 - 1) % 8 + 1 ≤ 8; omega

/-! ## The tag -/

theorem halves (x : BitVec 128) : hi x ++ lo x = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [hi, lo, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 64
  · simp [h]
  · simp [h, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

theorem finish_ok (p : Pre n rk H alen len s) (hN : N = l.length + 1) (h : Inv n rk H N s c len l u) :
    ∃ w, Runs (finish n) u w ∧ w.vg.mem = after n rk s len ∧
      w.vg.gpr .x1 ++ w.vg.gpr .x0 = reverseBytesQuad32 (nistGhash H 0 (l ++ [lengths alen len])) ^^^
        result false n (first s) rk ∧ Frame s w vectors gprs := by
  have x5 : u.vg.gpr .x5 = BitVec.ofNat 64 alen := by rw [h.frame.gpr _ (by decide), p.x5]
  have x7 : u.vg.gpr .x7 = BitVec.ofNat 64 len := by rw [h.frame.gpr _ (by decide), p.x7]
  -- The last block takes H itself.
  have h1 : ((Agg.init N).addAll H l).power = 1 := by
    have inv := Agg.addAll_inv H l _ 0 1 (by
      rw [show 1 + l.length = N by omega]; exact Agg.init_inv (toPoly H) N (by omega))
    have := inv.1; have := inv.2.1; omega
  obtain ⟨r0, m0⟩ := h.hash.table 0 (by decide)
  rw [show 0 = (3 * 0 + 1) / 2 from rfl, entry H 0 (by decide)] at m0
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv, BitVec.add_zero] at r0 m0
  have sh (a : Nat) : BitVec.ofNat 64 a <<< 3 = BitVec.ofNat 64 (8 * a) := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq, Nat.mul_comm]
  obtain ⟨u₁, r₁, v0, v3, k₁⟩ : ∃ t, Runs [.vg (.lsl .x .x9 .x5 3), .vg (.lsl .x .x13 .x7 3),
        vop (.dup .d2 .v0 .x9), vop (.ins .d2 .v0 1 .x13), .vg (.ldrq .v3 .x3 0)] u t ∧
      t.vg.v .v0 = setLane (ofVDwords (BitVec.ofNat 64 (8 * alen)) (BitVec.ofNat 64 (8 * alen))) 64 1
        (BitVec.ofNat 64 (8 * len)) ∧ t.vg.v .v3 = swap (powers H 0) ∧ Keeps u t [.v0, .v3] [.x9, .x13] := by
    apply runOf
    · rw [execBlock_acc]
      a64_run [vop, x5, x7, sh, VG.AArch64.addr, BitVec.add_zero, m0]
      rfl
    · unfold Keeps; a64_out
  have v0' : u₁.vg.v .v0 = swap (lengths alen len) := by
    rw [v0, first_eq, lengths, swap, hi_append, lo_append]
  obtain ⟨u₂, r₂, s₂, k₂⟩ := accumulate_ok u₁ (x := .v0) (by decide) v0' v3 (h.hash.sums.keep k₁.frame (by decide))
  have hs : Sums u₂ (((Agg.init N).addAll H l).add (powers H) (lengths alen len)).terms := by
    have : ((Agg.init N).addAll H l).ready = (Agg.init N).addAll H l := by rw [Agg.ready, h1]; rfl
    rw [Agg.add, this, Agg.input, h1]; exact s₂
  have k₁₂ : Keeps u u₂ [.v0, .v3, .v5, .v6, .v7, .v31] [.x9, .x13] :=
    (k₁.mono (by decide) (by simp)).trans (k₂.mono (by decide) (by simp))
  have f₂ : Frame s u₂ vectors gprs := h.frame.trans (k₁₂.frame.mono (by decide) (by decide))
  have m₂ : u₂.vg.mem = after n rk s len := by rw [k₁₂.2, h.mem]
  obtain ⟨u₃, r₃, v₃, k₃⟩ := encrypt_ok (rs := [.v4]) p.le.1 p.le.2.1 p.le.2.2 (by decide) (by decide) (by decide) u₂
    (h.keys.keep p.le.1 k₁₂.frame (by decide)) (p.lastKey f₂ le_rfl m₂)
  obtain ⟨u₄, r₄, v₄, k₄⟩ := reduce_ok u₃ (hs.keep k₃.frame (by decide))
  obtain ⟨w, r₅, x0, x1, k₅⟩ : ∃ t, Runs [vop (.rev .rev64b .v0 .v7), Rind.AArch64.AesGcmShort.eor .v0 .v0 .v4,
        .vg (.umov .x .x0 .v0 0), .vg (.umov .x .x1 .v0 1)] u₄ t ∧
      t.vg.gpr .x0 = lo (VRevOp.rev64b.eval (u₄.vg.v .v7) ^^^ u₄.vg.v .v4) ∧
      t.vg.gpr .x1 = hi (VRevOp.rev64b.eval (u₄.vg.v .v7) ^^^ u₄.vg.v .v4) ∧ Keeps u₄ t [.v0] [.x0, .x1] := by
    apply runOf
    · rw [execBlock_acc]; a64_run [Rind.AArch64.AesGcmShort.eor, vop]; rfl
    · unfold Keeps; a64_out
  refine ⟨w, ((((r₁.append r₂).append r₃).append r₄).append r₅), by rw [k₅.2, k₄.2, k₃.2, m₂], ?_,
    ((f₂.trans (k₃.frame.mono (by decide) (by simp))).trans (k₄.frame.mono (by decide) (by decide))).trans
      (k₅.frame.mono (by decide) (by decide))⟩
  have fin := Agg.finish H (l ++ [lengths alen len]) (by simp)
  rw [List.length_append, List.length_singleton, ← hN, Agg.addAll_append] at fin
  have y4 : u₄.vg.v .v4 = result false n (first s) rk := by
    rw [k₄.frame.v _ (by decide), v₃ _ (by simp), k₁₂.frame.v _ (by decide), h.first]
  rw [x0, x1, v₄, gcm8x192.rev64b_swap, y4, ← fin]
  exact halves _

/-- Every call terminates, with the message encrypted or decrypted and its
tag returned. -/
theorem correct (dec : Bool) (p : Pre n rk H alen len s) :
    ∃ t tr, Exec I (prog dec n) s tr t ∧ Post dec n rk H alen len s t := by
  obtain ⟨u₁, r₁, h₁, x4, x6⟩ := setup_ok p
  obtain ⟨u₂, r₂, h₂, x6'⟩ := aad_ok p h₁ x4 x6
  obtain ⟨u₃, r₃, c, h₃⟩ := message_ok dec p h₂ x6'
  obtain ⟨t, r₄, m, tag, f⟩ := finish_ok p (by simp [blocks]) h₃
  obtain ⟨tr, e⟩ := (Runs.run r₁).seq (r₂.seq (r₃.seq (Runs.run r₄)))
  exact ⟨t, tr, e, m, tag, f⟩

end rind.aarch64.gcmShort
