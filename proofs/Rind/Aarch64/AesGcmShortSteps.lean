module
public import Rind.Aarch64.AesBlock
public import Rind.Aarch64.AesGcmShortBytes
public import Rind.Aarch64.AesGcmShortHash
public import Rind.Aarch64.GhashPmullSteps
@[expose] public section

/-! # What the steps of rind's one-pass AES-GCM compute

Each lemma is about one assembler macro of `aes_gcm_short.rs`, for any
registers that do not overlap its scratch ones. -/

open VG VG.AArch64 rind.aarch64.asm rind.vale rind.simd rind.s2n rind.aarch64.aesBlock
open Rind.AArch64.AesGcmShort hiding swap eor reduce loadBytes storeBytes
open rind.aarch64.gcm8x192 hiding swap_zero
open rind.aarch64.ghashPmull (lo_sum)

namespace rind.aarch64.gcmShort

/-! ## The hash -/

/-- The registers of the sums hold Karatsuba terms `t`, the middle one as the
products' own middle halves. -/
def Sums (s : S) (t : BitVec 128 × BitVec 128 × BitVec 128) : Prop :=
  s.vg.v .v5 = t.1 ∧ s.vg.v .v7 = t.2.2 ∧ s.vg.v .v6 = t.2.1 ^^^ t.1 ^^^ t.2.2

theorem Sums.keep {s u : S} {t vs gs} (h : Sums s t) (k : Frame s u vs gs)
    (d : ∀ r ∈ [VReg.v5, .v6, .v7], r ∉ vs) : Sums u t := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at d
  unfold Sums; rw [k.v _ d.1, k.v _ d.2.1, k.v _ d.2.2]; exact h

/-- What the hash's steps overwrite, besides the block. -/
def hashRegs : List VReg := [.v3, .v5, .v6, .v7, .v31]
def powerGprs : List Reg := [.x9, .x10, .x11, .x12]

theorem kara_mid (x p : BitVec 128) :
    clmul (lo x) (hi p) ^^^ clmul (hi x) (lo p) =
      (karaTerms x p).2.1 ^^^ (karaTerms x p).1 ^^^ (karaTerms x p).2.2 := by
  apply toPoly_inj
  simp only [karaTerms, lo_sum, toPoly_xor, toPoly_clmul]
  linear_combination (-(toPoly (lo x) * toPoly (lo p)) - toPoly (hi p) * toPoly (hi x)) * two_eq_zero_P

theorem accumulate_ok (s : S) {x : VReg} {X p : BitVec 128} {t : BitVec 128 × BitVec 128 × BitVec 128}
    (hx : x ∉ hashRegs) (vx : s.vg.v x = swap X) (v3 : s.vg.v .v3 = swap p) (h : Sums s t) :
    ∃ u, Runs (accumulate x) s u ∧ Sums u (accum t [(X, p)]) ∧ Keeps s u (x :: hashRegs) [] := by
  simp only [hashRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  obtain ⟨h5, h7, h6⟩ := h
  have hx' := And.intro (Ne.symm hx.1) (And.intro (Ne.symm hx.2.1) (And.intro (Ne.symm hx.2.2.1)
    (And.intro (Ne.symm hx.2.2.2.1) (Ne.symm hx.2.2.2.2))))
  apply runOf
  · rw [execBlock_acc]
    a64_run [accumulate, addHigh, addLow, addMiddle, addMiddle2, Rind.AArch64.AesGcmShort.swap,
      Rind.AArch64.AesGcmShort.eor, vop, hx, hx', vx, v3, h5, h6, h7, polyMul_eq, vdword_zero, vdword_one,
      ext_swap, lo_swap, hi_swap, swap_swap, List.cons_append, List.nil_append, Bool.false_eq_true]
    rfl
  · refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [v_setV, hx', ↓reduceIte, reduceCtorEq, accum, karaTerms]; ac_rfl
    · simp only [v_setV, hx', ↓reduceIte, reduceCtorEq, accum, karaTerms]; ac_rfl
    · simp only [v_setV, ↓reduceIte, accum]
      rw [show ∀ a b c d e f : BitVec 128, (a ^^^ b) ^^^ (c ^^^ d) ^^^ (e ^^^ f) =
        (a ^^^ c ^^^ e) ^^^ (b ^^^ d ^^^ f) from fun _ _ _ _ _ _ => by ac_rfl, ← kara_mid]
      ac_rfl
    · unfold Keeps hashRegs; a64_out

theorem reduce_ok (s : S) {t : BitVec 128 × BitVec 128 × BitVec 128} (h : Sums s t) :
    ∃ u, Runs Rind.AArch64.AesGcmShort.reduce s u ∧ u.vg.v .v7 = swap (reduceModel t.1 t.2.1 t.2.2) ∧
      Keeps s u hashRegs [.x9] := by
  obtain ⟨h5, h7, h6⟩ := h
  apply runOf
  · rw [execBlock_acc]
    a64_run [Rind.AArch64.AesGcmShort.reduce, Rind.AArch64.AesGcmShort.swap, Rind.AArch64.AesGcmShort.eor, vop,
      h5, h6, h7, polyMul_eq, vdword_zero, vdword_one, ext_swap]
    rfl
  · refine ⟨?_, by unfold Keeps hashRegs; a64_out⟩
    simp only [v_setV, ↓reduceIte, reduceModel]
    rw [show lo (ofVDwords (BitVec.setWidth 64 49664 <<< 48) (BitVec.setWidth 64 49664 <<< 48)) = c64 by decide,
      swap_xor (_ ^^^ swap _), swap_xor _ (swap _), swap_swap, swap_xor]
    simp only [clmul_comm c64]
    ac_rfl

/-- `k` powers of H are left before a reduction, the next at x10. -/
structure Powers (s : S) (k : Nat) : Prop where
  left : s.vg.gpr .x12 = BitVec.ofNat 64 k
  next : ∀ q, k = q + 1 → s.vg.gpr .x10 = s.vg.gpr .x3 + BitVec.ofNat 64 (16 * ((3 * q + 1) / 2)) ∧
    s.vg.gpr .x11 = BitVec.ofNat 64 (if q % 2 = 1 then 32 else 16)

theorem Powers.keep {s u : S} {k vs gs} (h : Powers s k) (f : Frame s u vs gs)
    (d : ∀ r ∈ [Reg.x3, .x10, .x11, .x12], r ∉ gs) : Powers u k := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at d
  exact ⟨by rw [f.gpr _ d.2.2.2, h.left], fun q hq => by
    rw [f.gpr _ d.1, f.gpr _ d.2.1, f.gpr _ d.2.2.1]; exact h.next q hq⟩

/-- H's table is readable at x3. -/
def Table (s : S) (H : BitVec 128) : Prop :=
  ∀ i < 12, InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x3 + BitVec.ofNat 64 (16 * i)) 16 ∧
    s.vg.mem.read (s.vg.gpr .x3 + BitVec.ofNat 64 (16 * i)) 16 = (htable8 (ghashTwist H))[i]!

theorem Table.keep {s u : S} {H vs gs} (h : Table s H) (k : Keeps s u vs gs) (d : .x3 ∉ gs) : Table u H := by
  unfold Table; rwa [k.frame.rd, k.frame.wr, k.frame.gpr _ d, k.2]

theorem entry (H : BitVec 128) (q : Nat) (hq : q < 8) :
    (htable8 (ghashTwist H))[(3 * q + 1) / 2]! = swap (powers H q) := by
  interval_cases q <;> rfl

theorem fold_ok (s : S) (d : VReg) (hd : d ∉ hashRegs) {t} (h : Sums s t) :
    ∃ u, Runs (fold d) s u ∧ u.vg.v d = s.vg.v d ^^^ swap (reduceModel t.1 t.2.1 t.2.2) ∧
      Sums u (0, 0, 0) ∧ Powers u 8 ∧ Keeps s u (d :: hashRegs) powerGprs := by
  obtain ⟨u₁, r₁, v₁, k₁⟩ := reduce_ok s h
  have hd' := hd
  simp only [hashRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd'
  obtain ⟨u₂, r₂, v₂, s₂, x10, x11, x12, k₂⟩ : ∃ u, Runs [Rind.AArch64.AesGcmShort.eor d d .v7,
      vop (.movi0 .v5), vop (.movi0 .v6), vop (.movi0 .v7), .vg (.addImm .x .x10 .x3 176),
      .vg (.movz .x .x11 32 0), .vg (.movz .x .x12 8 0)] u₁ u ∧
      u.vg.v d = u₁.vg.v d ^^^ u₁.vg.v .v7 ∧ Sums u (0, 0, 0) ∧
      u.vg.gpr .x10 = u₁.vg.gpr .x3 + 176#64 ∧ u.vg.gpr .x11 = 32 ∧ u.vg.gpr .x12 = 8 ∧
      Keeps u₁ u (d :: hashRegs) powerGprs := by
    apply runOf
    · rw [execBlock_acc]
      a64_run [Rind.AArch64.AesGcmShort.eor, vop, hd']
      rfl
    · unfold Sums Keeps hashRegs powerGprs; a64_out
  refine ⟨u₂, r₁.append r₂, by rw [v₂, v₁, k₁.frame.v _ hd], s₂, ⟨x12, fun q hq => ?_⟩,
    (k₁.mono (fun _ => List.mem_cons_of_mem _) (by simp [powerGprs])).trans k₂⟩
  obtain rfl : q = 7 := by omega
  exact ⟨by rw [x10, k₂.frame.gpr _ (by decide)], x11⟩

theorem nextPower_ok (s : S) {H : BitVec 128} {q : Nat} (hq : q < 8) (p : Powers s (q + 1)) (t : Table s H) :
    ∃ u, Runs nextPower s u ∧ u.vg.v .v3 = swap (powers H q) ∧ Powers u q ∧
      Keeps s u [.v3] powerGprs := by
  obtain ⟨x10, x11⟩ := p.next q rfl
  obtain ⟨r, m⟩ := t ((3 * q + 1) / 2) (by omega)
  rw [← x10] at r
  rw [← x10, entry H q hq] at m
  obtain ⟨u, run, v, y10, y11, y12, k⟩ : ∃ u, Runs nextPower s u ∧ u.vg.v .v3 = swap (powers H q) ∧
      u.vg.gpr .x10 = s.vg.gpr .x10 - s.vg.gpr .x11 ∧
      u.vg.gpr .x11 = s.vg.gpr .x11 ^^^ Rind.AArch64.bitMask 2 60 ∧
      u.vg.gpr .x12 = s.vg.gpr .x12 - 1#64 ∧ Keeps s u [.v3] powerGprs := by
    apply runOf
    · rw [execBlock_acc]
      a64_run [nextPower, VG.AArch64.addr, BitVec.add_zero, m]
      rfl
    · unfold Keeps powerGprs; a64_out
  refine ⟨u, run, v, ⟨?_, ?_⟩, k⟩
  · rw [y12, p.left, ofNat_sub _ 1 (by omega) (by omega)]; rfl
  · rintro r rfl
    rw [y10, y11, x10, x11, k.frame.gpr _ (by decide)]
    have e (a b c : Nat) (h : b = a + c) (x : BitVec 64) :
        x + BitVec.ofNat 64 b - BitVec.ofNat 64 c = x + BitVec.ofNat 64 a := by
      subst h; rw [← add_ofNat]; bv_omega
    have : r < 7 := by omega
    interval_cases r <;> exact ⟨e _ _ _ (by decide) _, by decide⟩

/-- The hash so far. -/
structure Hash (H : BitVec 128) (a : Agg) (s : S) : Prop where
  sums : Sums s a.terms
  powers : Powers s a.power
  table : Table s H
  small : a.power ≤ 8

/-- `gcm_power d, x` readies the block in `x`, and leaves the state before
its product. -/
theorem power_ok {H : BitVec 128} {a : Agg} (s : S) (h : Hash H a s) {d x : VReg} (hd : d ∉ hashRegs) :
    ∃ w, (∀ rest t, Runs rest w t → Run (power d x rest) s t) ∧
      w.vg.v d = swap (a.input (reverseBytesQuad32 (s.vg.v x))) ∧
      w.vg.v .v3 = swap (gcmShort.powers H (a.ready.power - 1)) ∧
      Sums w a.ready.terms ∧ Powers w (a.ready.power - 1) ∧ Keeps s w (d :: hashRegs) powerGprs := by
  obtain ⟨u₁, r₁, v₁, k₁⟩ : ∃ u, Runs [vop (.rev .rev64b d x)] s u ∧
      u.vg.v d = swap (reverseBytesQuad32 (s.vg.v x)) ∧ Keeps s u [d] [] := by
    rw [← rev64b_eq]
    apply runOf
    · rw [execBlock_acc]; a64_run [vop]; rfl
    · unfold Keeps; a64_out
  have hr (r) (h : r ∈ hashRegs) : r ∉ [d] := fun e => hd (List.mem_singleton.1 e ▸ h)
  have s₁ : Sums u₁ a.terms := h.sums.keep k₁.frame fun r h => hr r
    ((by decide : ∀ r ∈ [VReg.v5, .v6, .v7], r ∈ hashRegs) r h)
  have p₁ := h.powers.keep k₁.frame (by simp)
  obtain ⟨u₂, r₂, v₂, s₂, p₂, k₂⟩ : ∃ u, Run (.ite (.vg (.nonzero .x .x12)) (.block []) (.block (fold d))) u₁ u ∧
      u.vg.v d = swap (a.input (reverseBytesQuad32 (s.vg.v x))) ∧ Sums u a.ready.terms ∧
      Powers u a.ready.power ∧ Keeps u₁ u (d :: hashRegs) powerGprs := by
    have e : I.eval (.vg (.nonzero .x .x12)) u₁ = some (decide (a.power ≠ 0)) := by
      change some (u₁.vg.gpr .x12 != 0) = _
      rw [p₁.left]; have := h.small
      by_cases h0 : a.power = 0
      · simp [h0]
      · simp only [h0, ne_eq, not_false_eq_true, decide_true, Option.some.injEq, bne_iff_ne]; bv_omega
    by_cases h0 : a.power = 0
    · obtain ⟨u, r, v, s', p', k⟩ := fold_ok u₁ d hd s₁
      refine ⟨u, .ite _ e (by simpa [h0] using Runs.run r), ?_, ?_, ?_, k⟩
      · rw [v, v₁, ← swap_xor, Agg.input, ite_eq_left h0]; rfl
      · rwa [Agg.ready, ite_eq_left h0]
      · rwa [Agg.ready, ite_eq_left h0]
    · refine ⟨u₁, .ite _ e (by simpa [h0] using Run.nil _), ?_, ?_, ?_, .refl _ _ _, rfl⟩
      · rw [v₁, Agg.input, ite_eq_right h0]
      · rwa [Agg.ready, ite_eq_right h0]
      · rwa [Agg.ready, ite_eq_right h0]
  have hp := a.ready_power h.small
  obtain ⟨q, hq⟩ : ∃ q, a.ready.power = q + 1 := ⟨a.ready.power - 1, by omega⟩
  have k := (k₁.mono (vs' := d :: hashRegs) (gs' := powerGprs) (by simp) (by simp)).trans k₂
  obtain ⟨w, r₃, v₃, p₃, k₃⟩ := nextPower_ok u₂ (H := H) (q := q) (by omega) (hq ▸ p₂)
    (h.table.keep k (by decide))
  refine ⟨w, fun rest t r => (Runs.run r₁).seq (r₂.seq (Runs.run (r₃.append r))), ?_, ?_, ?_, ?_,
    k.trans (k₃.mono (by simp [hashRegs]) (by simp))⟩
  · rw [k₃.frame.v _ (fun e => hd (by rw [List.mem_singleton.1 e]; decide)), v₂]
  · rw [v₃, hq]; rfl
  · exact s₂.keep k₃.frame (by decide)
  · rw [hq]; exact p₃

/-- `gcm_hash x`. -/
theorem hash_ok {H : BitVec 128} {a : Agg} (s : S) (h : Hash H a s) {x : VReg} (hx : x ∉ hashRegs) :
    ∃ w, (∀ rest t, Runs rest w t → Run (hash x rest) s t) ∧
      Hash H (a.add (gcmShort.powers H) (reverseBytesQuad32 (s.vg.v x))) w ∧
      Keeps s w (x :: hashRegs) powerGprs := by
  obtain ⟨u, r, vx, v3, su, pw, k⟩ := power_ok s h (x := x) hx
  obtain ⟨w, r', su', k'⟩ := accumulate_ok u hx vx v3 su
  have k'' := k.trans (k'.mono (by simp) (by simp))
  exact ⟨w, fun rest t e => r _ _ (r'.append e), ⟨su', pw.keep k'.frame (by simp), h.table.keep k'' (by decide),
    by have := a.add_power (gcmShort.powers H) (reverseBytesQuad32 (s.vg.v x)) h.small; omega⟩, k''⟩

/-! ## The cipher -/

/-- The registers of the round keys, by round. -/
def keyRegs : List VReg :=
  [.v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v24, .v25, .v26, .v27, .v29, .v30]

theorem key_mem : ∀ i < 14, key i ∈ keyRegs := by decide

/-- Every round key but the last is in its register. -/
def RoundKeys (n : Nat) (rk : List (BitVec 128)) (s : S) : Prop := ∀ i < n, s.vg.v (key i) = rk[i]!

theorem RoundKeys.keep {n rk} {s u : S} {vs gs} (h : RoundKeys n rk s) (hn : n ≤ 14) (k : Frame s u vs gs)
    (d : ∀ r ∈ vs, r ∉ keyRegs) : RoundKeys n rk u := fun i hi => by
  rw [k.v _ fun e => d _ e (key_mem i (by omega)), h i hi]

/-- `f r` for each of `rs`, where `f` changes only its own register. -/
theorem each_ok {P : S → Prop} {f : VReg → List Ins} {g : BitVec 128 → BitVec 128} {rs : List VReg}
    (stable : ∀ u u', Keeps u u' rs [] → P u → P u')
    (piece : ∀ r ∈ rs, ∀ u, P u → ∃ u', Runs (f r) u u' ∧ u'.vg.v r = g (u.vg.v r) ∧ Keeps u u' [r] []) :
    ∀ l : List VReg, l.Nodup → (∀ r ∈ l, r ∈ rs) → ∀ s, P s →
      ∃ u, Runs (l.flatMap f) s u ∧ (∀ r ∈ l, u.vg.v r = g (s.vg.v r)) ∧ Keeps s u l []
  | [], _, _, s, _ => ⟨s, ⟨[], rfl⟩, by simp, .refl _ _ _, rfl⟩
  | r :: l, nd, sub, s, h => by
    obtain ⟨nr, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨u₁, r₁, v₁, k₁⟩ := piece r (sub r (by simp)) s h
    obtain ⟨u₂, r₂, v₂, k₂⟩ := each_ok stable piece l nd (fun x hx => sub x (by simp [hx])) u₁
      (stable _ _ (k₁.mono (by simpa using sub r (by simp)) (by simp)) h)
    refine ⟨u₂, r₁.append r₂, ?_, (k₁.mono (by simp) (by simp)).trans (k₂.mono (by simp_all) (by simp))⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [k₂.frame.v _ nr, v₁]
    · rw [v₂ x hx, k₁.frame.v _ (fun e => nr (List.mem_singleton.1 e ▸ hx))]

theorem round_ok (s : S) (r : VReg) (i : Nat) : ∃ u, Runs (round r i) s u ∧
    u.vg.v r = step false (s.vg.v r) (s.vg.v (key i)) ∧ Keeps s u [r] [] := by
  apply runOf
  · rw [execBlock_acc]; a64_run [round, vop]; rfl
  · refine ⟨?_, by unfold Keeps; a64_out⟩
    simp [step, last, gcm8x192.aese_eq, gcm8x192.aesMixColumns_eq]

theorem aese_ok (s : S) (r k : VReg) : ∃ u, Runs [vop (.aese r k)] s u ∧
    u.vg.v r = last false (s.vg.v r) (s.vg.v k) ∧ Keeps s u [r] [] := by
  apply runOf
  · rw [execBlock_acc]; a64_run [vop]; rfl
  · refine ⟨?_, by unfold Keeps; a64_out⟩
    simp [last, gcm8x192.aese_eq]

theorem eor_ok (s : S) (r k : VReg) : ∃ u, Runs [Rind.AArch64.AesGcmShort.eor r r k] s u ∧
    u.vg.v r = s.vg.v r ^^^ s.vg.v k ∧ Keeps s u [r] [] := by
  apply runOf
  · rw [execBlock_acc]; a64_run [Rind.AArch64.AesGcmShort.eor, vop]; rfl
  · unfold Keeps; a64_out

variable {n : Nat} {rk : List (BitVec 128)} {rs : List VReg}

theorem rounds_ok (hn : n ≤ 14) (nd : rs.Nodup) (d : ∀ r ∈ rs, r ∉ keyRegs) :
    ∀ m a s, RoundKeys n rk s → a + m ≤ n →
      ∃ u, Runs ((List.range' a m).flatMap fun i => rs.flatMap fun r => round r i) s u ∧
        (∀ r ∈ rs, u.vg.v r = ((List.range' a m).map (rk[·]!)).foldl (step false) (s.vg.v r)) ∧ Keeps s u rs []
  | 0, a, s, _, _ => ⟨s, ⟨[], rfl⟩, fun _ _ => rfl, .refl _ _ _, rfl⟩
  | m + 1, a, s, h, ha => by
    obtain ⟨u₁, r₁, v₁, k₁⟩ := each_ok (P := RoundKeys n rk) (f := fun r => round r a)
      (g := fun x => step false x rk[a]!) (rs := rs) (fun _ _ k h => h.keep hn k.frame d)
      (fun r _ u h => by obtain ⟨u', r', v, k⟩ := round_ok u r a; exact ⟨u', r', by rw [v, h a (by omega)], k⟩)
      rs nd (fun _ h => h) s h
    obtain ⟨u₂, r₂, v₂, k₂⟩ := rounds_ok hn nd d m (a + 1) u₁ (h.keep hn k₁.frame d) (by omega)
    refine ⟨u₂, by rw [List.range'_succ, List.flatMap_cons]; exact r₁.append r₂, fun r hr => ?_, k₁.trans k₂⟩
    rw [v₂ r hr, v₁ r hr, List.range'_succ, List.map_cons, List.foldl_cons]

/-- `x` after the first `a` rounds. -/
def rounds (rk : List (BitVec 128)) (a : Nat) (x : BitVec 128) : BitVec 128 :=
  ((List.range' 0 a).map (rk[·]!)).foldl (step false) x

theorem rounds_take (hl : n ≤ rk.length) (x : BitVec 128) :
    rounds rk n x = (rk.take n).foldl (step false) x := by
  rw [rounds]; congr 1
  apply List.ext_getElem
  · simp; omega
  · intro i h₁ h₂
    simp only [List.length_map, List.length_range'] at h₁
    simp [show i < rk.length by omega]

theorem lateRounds_ok (hn : n ≤ 14) (hn0 : 0 < n) (nd : rs.Nodup) (d : ∀ r ∈ rs, r ∉ keyRegs) {a : Nat} (ha : a < n)
    (s : S) (h : RoundKeys n rk s) (x : VReg → BitVec 128) (vx : ∀ r ∈ rs, s.vg.v r = rounds rk a (x r)) :
    ∃ u, Runs (lateRounds n a rs) s u ∧
      (∀ r ∈ rs, u.vg.v r = last false (rounds rk (n - 1) (x r)) rk[n - 1]!) ∧ Keeps s u rs [] := by
  obtain ⟨u₁, r₁, v₁, k₁⟩ := rounds_ok hn nd d (n - 1 - a) a s h (by omega)
  obtain ⟨u₂, r₂, v₂, k₂⟩ := each_ok (P := RoundKeys n rk) (f := fun r => [vop (.aese r (key (n - 1)))])
    (g := fun x => last false x rk[n - 1]!) (rs := rs) (fun _ _ k h => h.keep hn k.frame d)
    (fun r _ u h => by
      obtain ⟨u', r', v, k⟩ := aese_ok u r (key (n - 1)); exact ⟨u', r', by rw [v, h _ (by omega)], k⟩)
    rs nd (fun _ h => h) u₁ (h.keep hn k₁.frame d)
  refine ⟨u₂, by rw [lateRounds, List.map_eq_flatMap]; exact r₁.append r₂, fun r hr => ?_, k₁.trans k₂⟩
  rw [v₂ r hr, v₁ r hr, vx r hr, rounds, rounds, ← List.foldl_append, ← List.map_append]
  congr 3
  rw [show List.range' a (n - 1 - a) = List.range' (0 + a) (n - 1 - a) by rw [Nat.zero_add], List.range'_append_1]
  congr 1; omega

/-- The last round key, readable past x2. -/
def LastKey (n : Nat) (rk : List (BitVec 128)) (s : S) : Prop :=
  s.vg.load (s.vg.gpr .x2 + BitVec.ofNat 64 (16 * n)) 16 = some rk[n]!

theorem lastKey_ok (hn : n ≤ 14) (s : S) (r : VReg) (h : LastKey n rk s) :
    ∃ u, Runs [lastKey n r] s u ∧ u.vg.v r = rk[n]! ∧ Keeps s u [r] [] := by
  unfold LastKey at h
  apply runOf
  · rw [execBlock_acc]
    a64_run [lastKey, VG.AArch64.addr, Nat.mul_mod_right, show 16 * n < 4096 * 16 by omega, h]
    rfl
  · unfold Keeps; a64_out

theorem encrypt_ok (hn : n ≤ 14) (hn0 : 0 < n) (hl : n ≤ rk.length) (nd : rs.Nodup) (d : ∀ r ∈ rs, r ∉ keyRegs)
    (h3 : .v3 ∉ rs) (s : S) (h : RoundKeys n rk s) (h' : LastKey n rk s) :
    ∃ u, Runs (encrypt n rs) s u ∧ (∀ r ∈ rs, u.vg.v r = result false n (s.vg.v r) rk) ∧
      Keeps s u (.v3 :: rs) [] := by
  obtain ⟨u₁, r₁, v₁, k₁⟩ := lateRounds_ok hn hn0 nd d hn0 s h (s.vg.v ·) (fun _ _ => rfl)
  obtain ⟨u₂, r₂, v₂, k₂⟩ := lastKey_ok hn u₁ .v3 (by
    unfold LastKey
    rw [k₁.frame.gpr _ (by simp), load_congr k₁.frame.rd k₁.frame.wr (by rw [k₁.2])]; exact h')
  obtain ⟨u₃, r₃, v₃, k₃⟩ := each_ok (P := fun u => u.vg.v .v3 = rk[n]!)
    (f := fun r => [Rind.AArch64.AesGcmShort.eor r r .v3]) (g := fun x => x ^^^ rk[n]!) (rs := rs)
    (fun _ _ k h => by rw [k.frame.v _ h3, h])
    (fun r _ u h => by obtain ⟨u', r', v, k⟩ := eor_ok u r .v3; exact ⟨u', r', by rw [v, h], k⟩)
    rs nd (fun _ h => h) u₂ v₂
  refine ⟨u₃, by rw [encrypt, List.map_eq_flatMap]; exact (r₁.append r₂).append r₃, fun r hr => ?_,
    ((k₁.mono (by simp_all) (by simp)).trans (k₂.mono (by simp) (by simp))).trans (k₃.mono (by simp_all) (by simp))⟩
  rw [v₃ r hr, k₂.frame.v _ (fun e => h3 (List.mem_singleton.1 e ▸ hr)), v₁ r hr, rounds_take (by omega)]
  rfl

/-- The counter block `y` counts from, `k` on. -/
def counterBlock (y : BitVec 128) (c : BitVec 32) : BitVec 128 := setLane y 32 3 (rev32 c)

theorem counter_ok (s : S) (r : VReg) :
    ∃ u, Runs (counter r) s u ∧
      u.vg.v r = counterBlock (s.vg.v .v4) ((s.vg.gpr .x8).setWidth 32 + 1#32) ∧
      (u.vg.gpr .x8).setWidth 32 = (s.vg.gpr .x8).setWidth 32 + 1#32 ∧ Keeps s u [r] [.x8, .x9] := by
  apply runOf
  · rw [execBlock_acc]
    a64_run [counter, vop, read_w]
    rfl
  · refine ⟨by simp [counterBlock], by simp, by unfold Keeps; a64_out⟩

/-- `gcm_crypt r`: `r` keeps the block it stores. -/
theorem crypt_ok (s : S) (r : VReg) (h31 : r ≠ .v31) (h : InRegions s.vg.wr (s.vg.gpr .x6) 16) :
    ∃ u, Runs (crypt r) s u ∧ u.vg.mem = xorInto s.vg.mem (s.vg.gpr .x6) (byteOf (s.vg.v r)) 16 ∧
      u.vg.v r = u.vg.mem.read (s.vg.gpr .x6) 16 ∧ u.vg.gpr .x6 = s.vg.gpr .x6 + 16#64 ∧
      Frame s u [r, .v31] [.x6] := by
  have h' := inRead h
  obtain ⟨u, run, m, v, x6, f⟩ : ∃ u, Runs (crypt r) s u ∧
      u.vg.mem = s.vg.mem.write (s.vg.gpr .x6) 16 (s.vg.v r ^^^ s.vg.mem.read (s.vg.gpr .x6) 16) ∧
      u.vg.v r = s.vg.v r ^^^ s.vg.mem.read (s.vg.gpr .x6) 16 ∧ u.vg.gpr .x6 = s.vg.gpr .x6 + 16#64 ∧
      Frame s u [r, .v31] [.x6] := by
    apply runOf
    · rw [execBlock_acc]
      a64_run [crypt, Rind.AArch64.AesGcmShort.eor, vop, VG.AArch64.addr, BitVec.add_zero, h31]
      rfl
    · a64_out
  refine ⟨u, run, by rw [m, BitVec.xor_comm]; exact write_xor _ _ _ _, ?_, x6, f⟩
  rw [v, m]
  exact (Mem.readW_writeW_self _ _ 16 _ (by decide)).symm

end rind.aarch64.gcmShort
