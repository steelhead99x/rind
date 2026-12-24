module
public import Rind.Aarch64.AesGcmShortInv
@[expose] public section

/-! # The whole blocks of rind's one-pass AES-GCM -/

open VG VG.AArch64 rind.aarch64.asm rind.vale rind.simd rind.s2n rind.aarch64.aesBlock
open Rind.AArch64.AesGcmShort hiding swap eor reduce loadBytes storeBytes

namespace rind.aarch64.gcmShort

/-! ## Counted loops -/

theorem subs_ok (t : S) : ∃ u, Runs [.subsImm .x14 .x14 1] t u ∧ u.vg.gpr .x14 = t.vg.gpr .x14 - 1 ∧
    I.eval (.flags .ne) u = some (!decide (u.vg.gpr .x14 = 0)) ∧ Keeps t u [] [.x14] := by
  have sub (a : Addr) : adcV a (~~~1#64) true = a - 1 := by
    change a + 18446744073709551614#64 + 1#64 = _
    bv_omega
  apply runOf
  · rw [execBlock_acc]; a64_run [show (1 : Nat) < 4096 by decide]; rfl
  · refine ⟨by simp only [gpr_addWithCarry, ↓reduceIte, sub], ?_,
      ⟨⟨?_, fun _ _ => rfl, rfl, rfl, rfl⟩, rfl⟩⟩
    · simp only [gpr_addWithCarry, ↓reduceIte]; rfl
    · intro x hx; simp only [List.mem_singleton] at hx; simp [hx]

/-- `counted` takes `Q` from 0 to `m`. -/
theorem counted_ok {cnt : List Ins} {body : List Ins → Prog I} {Q : Nat → S → Prop} {m : Nat} {s t : S}
    (r : Runs cnt s t) (x : t.vg.gpr .x14 = BitVec.ofNat 64 m) (hm : m < 2 ^ 64) (q : Q 0 t)
    (stable : ∀ j v w, Q j v → Keeps v w [] [.x14] → Q j w)
    (step : ∀ j v, Q j v → j < m → ∃ w, (∀ rest t, Runs rest w t → Run (body rest) v t) ∧ Q (j + 1) w ∧
      w.vg.gpr .x14 = v.vg.gpr .x14) : ∃ u, Run (counted cnt body) s u ∧ Q m u := by
  by_cases h0 : m = 0
  · subst h0
    exact ⟨t, (Runs.run r).seq (.ite _ (cbz_ofNat x hm) (Run.nil t)), q⟩
  · obtain ⟨u, tr, e, q'⟩ := loop_run (body := body [.subsImm .x14 .x14 1]) (cnd := .flags .ne)
      (fun j v => Q j v ∧ v.vg.gpr .x14 = BitVec.ofNat 64 (m - j)) m (by
        intro j v ⟨q, x⟩ hj
        obtain ⟨w, run, q', x'⟩ := step j v q hj
        obtain ⟨w', r', sub, flag, k⟩ := subs_ok w
        obtain ⟨tr, e⟩ := run _ _ r'
        have y : w'.vg.gpr .x14 = BitVec.ofNat 64 (m - (j + 1)) := by
          rw [sub, x', x]; exact (ofNat_sub _ 1 (by omega) (by omega)).trans (by rw [Nat.sub_sub])
        refine ⟨w', tr, e, ?_, stable _ _ _ q' k, y⟩
        rw [flag, y]; congr 1
        by_cases h : j + 1 < m <;> simp [h] <;> bv_omega) (m - 1) 0 t ⟨q, x⟩ (by omega)
    exact ⟨u, (Runs.run r).seq (.ite _ (cbz_ofNat x hm) (by rw [decide_eq_false h0]; exact ⟨tr, e⟩)), q'.1⟩

theorem ofNat_shr (a k : Nat) (h : a < 2 ^ 64) : BitVec.ofNat 64 a >>> k = BitVec.ofNat 64 (a / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h)]

theorem ofNat_mask (a k : Nat) (h : a < 2 ^ 64) (e : (Rind.AArch64.bitMask k 0).toNat = 2 ^ k - 1) :
    BitVec.ofNat 64 a &&& Rind.AArch64.bitMask k 0 = BitVec.ofNat 64 (a % 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, e, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) h)]

variable {n : Nat} {rk : List (BitVec 128)} {H : BitVec 128} {alen len N c m : Nat} {s u w : S}
  {l : List (BitVec 128)}

/-! ## The AAD's whole blocks -/

theorem aadBlocks_ok (p : Pre n rk H alen len s) (h : Inv n rk H N s 0 0 [] u)
    (x4 : u.vg.gpr .x4 = s.vg.gpr .x4) (x6 : u.vg.gpr .x6 = s.vg.gpr .x6) :
    ∃ w, Run (counted [.vg (.lsr .x .x14 .x5 4)] fun next =>
        .seq (.block [.ldrQPost .v0 .x4 16]) (Rind.AArch64.AesGcmShort.hash .v0 next)) u w ∧
      Inv n rk H N s 0 0 (blocks s.vg.mem (s.vg.gpr .x4) alen (alen / 16)) w ∧
      w.vg.gpr .x4 = s.vg.gpr .x4 + BitVec.ofNat 64 (16 * (alen / 16)) ∧ w.vg.gpr .x6 = s.vg.gpr .x6 := by
  have ha := p.alen_lt
  obtain ⟨t, r, x14, k⟩ : ∃ t, Runs [.vg (.lsr .x .x14 .x5 4)] u t ∧
      t.vg.gpr .x14 = BitVec.ofNat 64 (alen / 16) ∧ Keeps u t [] [.x14] := by
    have x5 : u.vg.gpr .x5 = BitVec.ofNat 64 alen := by rw [h.frame.gpr _ (by decide), p.x5]
    apply runOf
    · rw [execBlock_acc]; a64_run [x5, ofNat_shr alen 4 (by omega)]; rfl
    · unfold Keeps; a64_out
  refine counted_ok (Q := fun j v => Inv n rk H N s 0 0 (blocks s.vg.mem (s.vg.gpr .x4) alen j) v ∧
    v.vg.gpr .x4 = s.vg.gpr .x4 + BitVec.ofNat 64 (16 * j) ∧ v.vg.gpr .x6 = s.vg.gpr .x6) r x14 (by omega)
    ⟨h.keep p.le.1 k (by simp) (by decide), by rw [k.frame.gpr _ (by decide), x4]; simp,
      by rw [k.frame.gpr _ (by decide), x6]⟩
    (fun j v w ⟨q, x, y⟩ k => ⟨q.keep p.le.1 k (by simp) (by decide), by rw [k.frame.gpr _ (by decide), x],
      by rw [k.frame.gpr _ (by decide), y]⟩) ?_
  rintro j v ⟨q, x, x6⟩ hj
  have rg : InRegions (v.vg.rd ++ v.vg.wr) (v.vg.gpr .x4) 16 := by
    rw [q.frame.rd, q.frame.wr, x]; exact InRegions.sub p.aad _ _ (by omega)
  obtain ⟨v₁, r₁, v0, y, k₁⟩ : ∃ t, Runs [.ldrQPost .v0 .x4 16] v t ∧
      t.vg.v .v0 = v.vg.mem.read (v.vg.gpr .x4) 16 ∧ t.vg.gpr .x4 = v.vg.gpr .x4 + 16#64 ∧
      Keeps v t [.v0] [.x4] := by
    apply runOf
    · rw [execBlock_acc]; a64_run [BitVec.add_zero]; rfl
    · unfold Keeps; a64_out
  obtain ⟨w, r₂, q', k₂⟩ := (q.keep p.le.1 k₁ (by decide) (by decide)).hash_step p.le.1 (x := .v0) (by decide)
  refine ⟨w, fun rest t e => (Runs.run r₁).seq (r₂ rest t e), ⟨?_, ?_,
    by rw [k₂.frame.gpr _ (by decide), k₁.frame.gpr _ (by decide), x6]⟩, ?_⟩
  · rw [blocks_succ, block_whole _ _ (by omega), ← x]
    rw [v0, q.mem, after, xorInto_zero] at q'
    exact q'
  · rw [k₂.frame.gpr _ (by decide), y, x, add_ofNat, Nat.mul_add]
  · rw [k₂.frame.gpr _ (by decide), k₁.frame.gpr _ (by decide)]

/-! ## Sealing -/

/-- `i` whole blocks of the message are done, after the blocks `l`. -/
structure At (dec : Bool) (n : Nat) (rk : List (BitVec 128)) (H : BitVec 128) (N len : Nat) (s : S)
    (l : List (BitVec 128)) (i : Nat) (u : S) : Prop where
  inv : Inv n rk H N s i (16 * i) (l ++ blocks (cipher dec n rk s len) (s.vg.gpr .x6) len i) u
  x6 : u.vg.gpr .x6 = s.vg.gpr .x6 + BitVec.ofNat 64 (16 * i)

variable {dec : Bool}

theorem At.keep {i : Nat} (h : At dec n rk H N len s l i u) (hn : n ≤ 14) {vs gs} (k : Keeps u w vs gs)
    (dv : ∀ r ∈ vs, r ∈ freeVectors) (dg : ∀ r ∈ gs, r ∈ freeGprs) (h6 : .x6 ∉ gs) :
    At dec n rk H N len s l i w :=
  ⟨h.inv.keep hn k dv dg, by rw [k.frame.gpr _ h6, h.x6]⟩

/-- The keystream of the next block, into one register. -/
theorem Inv.encrypt_step (p : Pre n rk H alen len s) (hm : m ≤ len) {rs : List VReg} (nd : rs.Nodup)
    (hr : ∀ r ∈ rs, r ∈ [VReg.v0, .v1, .v2, .v28]) (h : Inv n rk H N s c m l u) :
    ∃ w, Runs (encrypt n rs) u w ∧ Inv n rk H N s c m l w ∧
      (∀ r ∈ rs, w.vg.v r = result false n (u.vg.v r) rk) ∧ Keeps u w (.v3 :: rs) [] := by
  obtain ⟨w, r, v, k⟩ := encrypt_ok p.le.1 p.le.2.1 p.le.2.2 nd
    (fun r h => (by decide : ∀ r ∈ [VReg.v0, .v1, .v2, .v28], r ∉ keyRegs) r (hr r h))
    (fun h => absurd (hr _ h) (by decide)) u h.keys (p.lastKey h.frame hm h.mem)
  refine ⟨w, r, h.keep p.le.1 k ?_ (by simp), v, k⟩
  rw [List.forall_mem_cons]
  exact ⟨by decide, fun r h => (by decide : ∀ r ∈ [VReg.v0, .v1, .v2, .v28], r ∈ freeVectors) r (hr r h)⟩

theorem sealOne_ok (p : Pre n rk H alen len s) {i : Nat} (hi : 16 * i + 16 ≤ len)
    (h : At false n rk H N len s l i u) :
    ∃ w, (∀ rest t, Runs rest w t → Run (.seq (.block (Rind.AArch64.AesGcmShort.counter .v0 ++ encrypt n [.v0] ++
        crypt .v0)) (Rind.AArch64.AesGcmShort.hash .v0 rest)) u t) ∧
      At false n rk H N len s l (i + 1) w ∧ w.vg.gpr .x14 = u.vg.gpr .x14 := by
  obtain ⟨u₁, r₁, h₁, v₁, k₁⟩ := h.inv.counter_step p.le.1 (r := .v0) (by decide)
  obtain ⟨u₂, r₂, h₂, v₂, k₂⟩ := h₁.encrypt_step p (by omega) (rs := [.v0]) (by decide) (by decide)
  obtain ⟨u₃, r₃, h₃, v₃, x₃, f₃⟩ := h₂.crypt_step p (i := i) (r := .v0) (by decide)
    (by rw [v₂ _ (by simp), v₁]; rfl)
    (by rw [k₂.frame.gpr _ (by simp), k₁.frame.gpr _ (by decide), h.x6]) hi
  obtain ⟨w, r₄, h₄, k₄⟩ := h₃.hash_step p.le.1 (x := .v0) (by decide)
  refine ⟨w, fun rest t e => (Runs.run ((r₁.append r₂).append r₃)).seq (r₄ rest t e), ⟨?_, ?_⟩, ?_⟩
  · rw [v₃, List.append_assoc, ← blocks_succ] at h₄; exact h₄
  · rw [k₄.frame.gpr _ (by decide), x₃]
  · rw [k₄.frame.gpr _ (by decide), f₃.gpr _ (by decide), k₂.frame.gpr _ (by simp), k₁.frame.gpr _ (by decide)]

theorem Runs.nil (s : S) : Runs [] s s := ⟨[], rfl⟩

theorem sealFour_ok (p : Pre n rk H alen len s) {i : Nat} (hi : 16 * i + 64 ≤ len)
    (h : At false n rk H N len s l i u) :
    ∃ w, (∀ rest t, Runs rest w t → Run (.seq (.block ([VReg.v0, .v1, .v2, .v28].flatMap
        Rind.AArch64.AesGcmShort.counter ++ encrypt n [.v0, .v1, .v2, .v28] ++
          [VReg.v0, .v1, .v2, .v28].flatMap crypt))
        (.seq (Rind.AArch64.AesGcmShort.hash .v0) (.seq (Rind.AArch64.AesGcmShort.hash .v1)
          (.seq (Rind.AArch64.AesGcmShort.hash .v2) (Rind.AArch64.AesGcmShort.hash .v28 rest))))) u t) ∧
      At false n rk H N len s l (i + 4) w ∧ w.vg.gpr .x14 = u.vg.gpr .x14 := by
  obtain ⟨a₀, c₀, h₀, v₀, k₀⟩ := h.inv.counter_step p.le.1 (r := .v0) (by decide)
  obtain ⟨a₁, c₁, h₁, v₁, k₁⟩ := h₀.counter_step p.le.1 (r := .v1) (by decide)
  obtain ⟨a₂, c₂, h₂, v₂, k₂⟩ := h₁.counter_step p.le.1 (r := .v2) (by decide)
  obtain ⟨a₃, c₃, h₃, v₃, k₃⟩ := h₂.counter_step p.le.1 (r := .v28) (by decide)
  obtain ⟨b, r, h', v, k⟩ := h₃.encrypt_step p (by omega) (rs := [.v0, .v1, .v2, .v28]) (by decide) (by decide)
  have e₀ : b.vg.v .v0 = keystream n rk s i := by
    rw [v _ (by decide), k₃.frame.v _ (by decide), k₂.frame.v _ (by decide), k₁.frame.v _ (by decide), v₀]; rfl
  have e₁ : b.vg.v .v1 = keystream n rk s (i + 1) := by
    rw [v _ (by decide), k₃.frame.v _ (by decide), k₂.frame.v _ (by decide), v₁]; rfl
  have e₂ : b.vg.v .v2 = keystream n rk s (i + 2) := by
    rw [v _ (by decide), k₃.frame.v _ (by decide), v₂]; rfl
  have e₃ : b.vg.v .v28 = keystream n rk s (i + 3) := by rw [v _ (by decide), v₃]; rfl
  have kc : Keeps u b [.v0, .v1, .v2, .v28, .v3] [.x8, .x9] :=
    ((((k₀.mono (by decide) (by decide)).trans (k₁.mono (by decide) (by decide))).trans
      (k₂.mono (by decide) (by decide))).trans (k₃.mono (by decide) (by decide))).trans
      (k.mono (by decide) (by decide))
  obtain ⟨d₀, s₀, g₀, w₀, x₀, f₀⟩ := h'.crypt_step p (i := i) (r := .v0) (by decide) e₀
    (by rw [kc.frame.gpr _ (by decide), h.x6]) (by omega)
  obtain ⟨d₁, s₁, g₁, w₁, x₁, f₁⟩ := g₀.crypt_step p (i := i + 1) (r := .v1) (by decide)
    (by rw [f₀.v _ (by decide), e₁]) x₀ (by omega)
  obtain ⟨d₂, s₂, g₂, w₂, x₂, f₂⟩ := g₁.crypt_step p (i := i + 2) (r := .v2) (by decide)
    (by rw [f₁.v _ (by decide), f₀.v _ (by decide), e₂]) x₁ (by omega)
  obtain ⟨d₃, s₃, g₃, w₃, x₃, f₃⟩ := g₂.crypt_step p (i := i + 3) (r := .v28) (by decide)
    (by rw [f₂.v _ (by decide), f₁.v _ (by decide), f₀.v _ (by decide), e₃]) x₂ (by omega)
  obtain ⟨q₀, t₀, y₀, j₀⟩ := g₃.hash_step p.le.1 (x := .v0) (by decide)
  obtain ⟨q₁, t₁, y₁, j₁⟩ := y₀.hash_step p.le.1 (x := .v1) (by decide)
  obtain ⟨q₂, t₂, y₂, j₂⟩ := y₁.hash_step p.le.1 (x := .v2) (by decide)
  obtain ⟨q₃, t₃, y₃, j₃⟩ := y₂.hash_step p.le.1 (x := .v28) (by decide)
  refine ⟨q₃, fun rest t e => (Runs.run (show Runs _ u d₃ from ?_)).seq ((t₀ _ _ (Runs.nil _)).seq
    ((t₁ _ _ (Runs.nil _)).seq ((t₂ _ _ (Runs.nil _)).seq (t₃ rest t e)))), ⟨?_, ?_⟩, ?_⟩
  · have := (((c₀.append (c₁.append (c₂.append c₃))).append r).append (s₀.append (s₁.append (s₂.append s₃))))
    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using this
  · have z₀ : d₃.vg.v .v0 = d₀.vg.v .v0 := by
      rw [f₃.v _ (by decide), f₂.v _ (by decide), f₁.v _ (by decide)]
    have z₁ : q₀.vg.v .v1 = d₁.vg.v .v1 := by
      rw [j₀.frame.v _ (by decide), f₃.v _ (by decide), f₂.v _ (by decide)]
    have z₂ : q₁.vg.v .v2 = d₂.vg.v .v2 := by
      rw [j₁.frame.v _ (by decide), j₀.frame.v _ (by decide), f₃.v _ (by decide)]
    have z₃ : q₂.vg.v .v28 = d₃.vg.v .v28 := by
      rw [j₂.frame.v _ (by decide), j₁.frame.v _ (by decide), j₀.frame.v _ (by decide)]
    rw [z₀, z₁, z₂, z₃, w₀, w₁, w₂, w₃] at y₃
    simp only [List.append_assoc l, ← blocks_succ] at y₃
    exact y₃
  · rw [j₃.frame.gpr _ (by decide), j₂.frame.gpr _ (by decide), j₁.frame.gpr _ (by decide),
      j₀.frame.gpr _ (by decide), x₃]
  · rw [j₃.frame.gpr _ (by decide), j₂.frame.gpr _ (by decide), j₁.frame.gpr _ (by decide),
      j₀.frame.gpr _ (by decide), f₃.gpr _ (by decide), f₂.gpr _ (by decide), f₁.gpr _ (by decide),
      f₀.gpr _ (by decide), kc.frame.gpr _ (by decide)]

theorem sealBlocks_ok (p : Pre n rk H alen len s) (h : At false n rk H N len s l 0 u) :
    ∃ w, Run (sealBlocks n) u w ∧ At false n rk H N len s l (len / 16) w := by
  have hl := p.len_lt
  have x7 {v i} (h : At false n rk H N len s l i v) : v.vg.gpr .x7 = BitVec.ofNat 64 len := by
    rw [h.inv.frame.gpr _ (by decide), p.x7]
  obtain ⟨t, r, x14, k⟩ : ∃ t, Runs [.vg (.lsr .x .x14 .x7 6)] u t ∧
      t.vg.gpr .x14 = BitVec.ofNat 64 (len / 64) ∧ Keeps u t [] [.x14] := by
    have := x7 h
    apply runOf
    · rw [execBlock_acc]; a64_run [this, ofNat_shr len 6 (by omega)]; rfl
    · unfold Keeps; a64_out
  obtain ⟨u₁, r₁, h₁⟩ := counted_ok (Q := fun j => At false n rk H N len s l (4 * j)) r x14 (by omega)
    (h.keep p.le.1 k (by simp) (by decide) (by decide))
    (fun j v w q k => q.keep p.le.1 k (by simp) (by decide) (by decide))
    (fun j v q hj => sealFour_ok p (i := 4 * j) (by omega) q)
  obtain ⟨t, r, x14, k⟩ : ∃ t, Runs [.vg (.lsr .x .x14 .x7 4), .andImm .x14 .x14 2 0] u₁ t ∧
      t.vg.gpr .x14 = BitVec.ofNat 64 (len / 16 % 4) ∧ Keeps u₁ t [] [.x14] := by
    have := x7 h₁
    have sh : BitVec.ofNat 64 len >>> 4 = BitVec.ofNat 64 (len / 16) := ofNat_shr len 4 (by omega)
    have ma : BitVec.ofNat 64 (len / 16) &&& Rind.AArch64.bitMask 2 0 = BitVec.ofNat 64 (len / 16 % 4) :=
      ofNat_mask (len / 16) 2 (by omega) (by decide)
    apply runOf
    · rw [execBlock_acc]
      a64_run [this, sh, ma]
      rfl
    · unfold Keeps; a64_out
  obtain ⟨w, r₂, h₂⟩ := counted_ok (Q := fun j => At false n rk H N len s l (4 * (len / 64) + j)) r x14 (by omega)
    (h₁.keep p.le.1 k (by simp) (by decide) (by decide))
    (fun j v w q k => q.keep p.le.1 k (by simp) (by decide) (by decide))
    (fun j v q hj => sealOne_ok p (i := 4 * (len / 64) + j) (by omega) q)
  exact ⟨w, r₁.seq r₂, by rwa [show 4 * (len / 64) + len / 16 % 4 = len / 16 by omega] at h₂⟩

/-! ## Opening -/

/-- A block's products, given its power in v3, among its first five rounds. -/
theorem interleaved_ok (hn : n ≤ 14) (hn5 : 5 ≤ n) (s : S) {x P : BitVec 128}
    {t : BitVec 128 × BitVec 128 × BitVec 128} (v2 : s.vg.v .v2 = swap x) (v3 : s.vg.v .v3 = swap P)
    (h : Sums s t) (hk : RoundKeys n rk s) (hl : LastKey n rk s) :
    ∃ u, Runs (addHigh .v2 ++ round .v0 0 ++ addLow .v2 ++ round .v0 1 ++
        [Rind.AArch64.AesGcmShort.swap .v2 .v2, lastKey n .v28] ++ round .v0 2 ++ addMiddle .v2 ++ round .v0 3 ++
        addMiddle2 .v2 ++ round .v0 4) s u ∧
      Sums u (accum t [(x, P)]) ∧ u.vg.v .v0 = rounds rk 5 (s.vg.v .v0) ∧ u.vg.v .v28 = rk[n]! ∧
      Keeps s u [.v0, .v2, .v5, .v6, .v7, .v28, .v31] [] := by
  obtain ⟨h5, h7, h6⟩ := h
  have k0 : s.vg.v .v16 = rk[0]! := hk 0 (by omega)
  have k1 : s.vg.v .v17 = rk[1]! := hk 1 (by omega)
  have k2 : s.vg.v .v18 = rk[2]! := hk 2 (by omega)
  have k3 : s.vg.v .v19 = rk[3]! := hk 3 (by omega)
  have k4 : s.vg.v .v20 = rk[4]! := hk 4 (by omega)
  unfold LastKey at hl
  have ld (g : VG.AArch64.State) (r : VReg) (y : BitVec 128) (a : Addr) (m : Nat) :
      (g.setV r y).load a m = g.load a m := rfl
  apply runOf
  · rw [execBlock_acc]
    a64_run [addHigh, addLow, addMiddle, addMiddle2, Rind.AArch64.AesGcmShort.swap,
      Rind.AArch64.AesGcmShort.eor, vop, round, lastKey, VG.AArch64.addr, Nat.mul_mod_right,
      show 16 * n < 4096 * 16 by omega, ld, hl, v2, v3, h5, h6, h7, k0, k1, k2, k3, k4,
      show key 0 = .v16 from rfl, show key 1 = .v17 from rfl, show key 2 = .v18 from rfl,
      show key 3 = .v19 from rfl, show key 4 = .v20 from rfl, gcm8x192.polyMul_eq, gcm8x192.vdword_zero,
      gcm8x192.vdword_one, gcm8x192.ext_swap, gcm8x192.lo_swap, gcm8x192.hi_swap, swap_swap, Bool.false_eq_true]
    rfl
  · refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [v_setV, ↓reduceIte, reduceCtorEq, accum, karaTerms]; ac_rfl
    · simp only [v_setV, ↓reduceIte, reduceCtorEq, accum, karaTerms]; ac_rfl
    · simp only [v_setV, ↓reduceIte, reduceCtorEq, accum]
      rw [show ∀ a b c d e f : BitVec 128, (a ^^^ b) ^^^ (c ^^^ d) ^^^ (e ^^^ f) =
        (a ^^^ c ^^^ e) ^^^ (b ^^^ d ^^^ f) from fun _ _ _ _ _ _ => by ac_rfl, ← kara_mid]
      ac_rfl
    · simp only [v_setV, ↓reduceIte, gcm8x192.aese_eq, gcm8x192.aesMixColumns_eq]
      rfl
    · simp only [v_setV, ↓reduceIte, reduceCtorEq]
    · unfold Keeps; a64_out

theorem openOne_ok (p : Pre n rk H alen len s) {i : Nat} (hi : 16 * i + 16 ≤ len)
    (h : At true n rk H N len s l i u) :
    ∃ w, (∀ rest t, Runs rest w t → Run (.seq (.block (.vg (.ldrq .v1 .x6 0) ::
        Rind.AArch64.AesGcmShort.counter .v0)) (power .v2 .v1 (openBlock n ++ rest))) u t) ∧
      At true n rk H N len s l (i + 1) w ∧ w.vg.gpr .x14 = u.vg.gpr .x14 := by
  have hlt := p.len_lt
  have hn : n ≤ 14 ∧ 5 < n := by rcases p.rounds with rfl | rfl | rfl <;> decide
  have wr : InRegions u.vg.wr (u.vg.gpr .x6) 16 := by
    rw [h.inv.frame.wr, h.x6]; exact InRegions.sub p.data _ _ hi
  obtain ⟨u₁, r₁, v₁, k₁⟩ : ∃ t, Runs [.vg (.ldrq .v1 .x6 0)] u t ∧
      t.vg.v .v1 = u.vg.mem.read (u.vg.gpr .x6) 16 ∧ Keeps u t [.v1] [] := by
    have := inRead wr
    apply runOf
    · rw [execBlock_acc]; a64_run [VG.AArch64.addr, BitVec.add_zero]; rfl
    · unfold Keeps; a64_out
  obtain ⟨u₂, r₂, h₂, v₂, k₂⟩ := (h.inv.keep hn.1 k₁ (by decide) (by simp)).counter_step hn.1 (r := .v0) (by decide)
  obtain ⟨u₃, r₃, d₃, p₃, s₃, q₃, k₃⟩ := power_ok u₂ h₂.hash (d := .v2) (x := .v1) (by decide)
  have k₃' : Keeps u₂ u₃ (.v2 :: hashRegs) gprs := k₃.mono (fun _ h => h) (by decide)
  have f₃ := h₂.frame.trans (k₃'.frame.mono (by decide) (fun _ h => h))
  have m₃ : u₃.vg.mem = after n rk s (16 * i) := by rw [k₃.2, h₂.mem]
  have rk₃ := h₂.keys.keep hn.1 k₃.frame (by decide)
  obtain ⟨u₄, r₄, s₄, a₄, z₄, k₄⟩ := interleaved_ok hn.1 (by omega) u₃ d₃ p₃ s₃ rk₃
    (p.lastKey f₃ (by omega) m₃)
  obtain ⟨u₅, r₅, a₅, k₅⟩ := lateRounds_ok (rs := [.v0]) hn.1 (by omega) (by decide) (by decide) hn.2 u₄
    (rk₃.keep hn.1 k₄.frame (by decide)) (fun _ => u₃.vg.v .v0) (by simpa using a₄)
  have f₅ : Frame u₂ u₅ (.v0 :: .v2 :: .v28 :: hashRegs) gprs := (k₃'.frame.mono (by decide) (fun _ h => h)).trans
    ((k₄.frame.mono (by decide) (by simp)).trans (k₅.frame.mono (by decide) (by simp)))
  have m₅ : u₅.vg.mem = after n rk s (16 * i) := by rw [k₅.2, k₄.2, m₃]
  have m₀ : u.vg.mem = after n rk s (16 * i) := h.inv.mem
  have x₅ : u₅.vg.gpr .x6 = u.vg.gpr .x6 := by
    rw [k₅.frame.gpr _ (by simp), k₄.frame.gpr _ (by simp), k₃.frame.gpr _ (by decide), k₂.frame.gpr _ (by decide),
      k₁.frame.gpr _ (by simp)]
  have wr₅ : InRegions u₅.vg.wr (u₅.vg.gpr .x6) 16 := by
    rw [f₅.wr, k₂.frame.wr, k₁.frame.wr, x₅]; exact wr
  have c₅ : u₅.vg.v .v1 = u₅.vg.mem.read (u₅.vg.gpr .x6) 16 := by
    rw [f₅.v _ (by decide), k₂.frame.v _ (by decide), v₁, m₅, x₅, m₀]
  have e₅ : u₅.vg.v .v0 ^^^ u₅.vg.v .v28 = keystream n rk s i := by
    rw [a₅ _ (by simp), k₅.frame.v _ (by decide), z₄, k₃.frame.v _ (by decide), v₂, rounds_take (by have := p.length; omega)]
    rfl
  obtain ⟨u₆, r₆, m₆, x₆, f₆⟩ : ∃ t, Runs [Rind.AArch64.AesGcmShort.eor .v0 .v0 .v28,
      Rind.AArch64.AesGcmShort.eor .v0 .v0 .v1, .strQPost .v0 .x6 16] u₅ t ∧
      t.vg.mem = u₅.vg.mem.write (u₅.vg.gpr .x6) 16 (u₅.vg.v .v0 ^^^ u₅.vg.v .v28 ^^^ u₅.vg.v .v1) ∧
      t.vg.gpr .x6 = u₅.vg.gpr .x6 + 16#64 ∧ Frame u₅ t [.v0] [.x6] := by
    apply runOf
    · rw [execBlock_acc]; a64_run [Rind.AArch64.AesGcmShort.eor, vop]; rfl
    · a64_out
  have m₆' : u₆.vg.mem = after n rk s (16 * (i + 1)) := by
    rw [m₆, e₅, c₅, BitVec.xor_comm, show u₅.vg.mem.write (u₅.vg.gpr .x6) 16 _ = _ from write_xor _ _ 16 _, m₅, x₅,
      h.x6, after]
    exact xorInto_append _ _ (fun _ _ => rfl) (fun j hj => (stream_block i j hj).symm) (by omega)
  have g₆ : Frame u₂ u₆ (.v0 :: .v2 :: .v28 :: hashRegs) gprs := f₅.trans (f₆.mono (by decide) (by decide))
  have t₆ := h₂.frame.trans (g₆.mono (by decide) (fun _ h => h))
  have b : reverseBytesQuad32 (u₂.vg.v .v1) = block (cipher true n rk s len) (s.vg.gpr .x6) len i := by
    rw [k₂.frame.v _ (by decide), v₁, m₀, h.x6, block_whole _ _ hi]
    exact congrArg _ (read_xorInto_after _ _ _ le_rfl (by omega))
  refine ⟨u₆, fun rest t e => (Runs.run (r₁.append r₂)).seq (r₃ _ _ (((r₄.append r₅).append r₆).append e)),
    ⟨⟨h₂.keys.keep hn.1 g₆ (by decide), by rw [g₆.v _ (by decide), h₂.first], ?_, ⟨?_, ?_, p.tableOf t₆ (by omega) m₆', ?_⟩,
      m₆', t₆⟩, ?_⟩, ?_⟩
  · rw [f₆.gpr _ (by decide), k₅.frame.gpr _ (by simp), k₄.frame.gpr _ (by simp), k₃.frame.gpr _ (by decide),
      h₂.counter]
  · rw [blocks_succ, ← List.append_assoc, Agg.addAll_append, ← b]
    exact (s₄.keep k₅.frame (by decide)).keep f₆ (by decide)
  · rw [blocks_succ, ← List.append_assoc, Agg.addAll_append, ← b]
    exact ((q₃.keep k₄.frame (by simp)).keep k₅.frame (by simp)).keep f₆ (by decide)
  · exact Agg.addAll_power H _ (by simp only [Agg.init]; omega) _
  · rw [x₆, x₅, h.x6, add_ofNat, Nat.mul_add]
  · rw [f₆.gpr _ (by decide), k₅.frame.gpr _ (by simp), k₄.frame.gpr _ (by simp), k₃.frame.gpr _ (by decide),
      k₂.frame.gpr _ (by decide), k₁.frame.gpr _ (by simp)]

theorem openBlocks_ok (p : Pre n rk H alen len s) (h : At true n rk H N len s l 0 u) :
    ∃ w, Run (openBlocks n) u w ∧ At true n rk H N len s l (len / 16) w := by
  have hl := p.len_lt
  obtain ⟨t, r, x14, k⟩ : ∃ t, Runs [.vg (.lsr .x .x14 .x7 4)] u t ∧
      t.vg.gpr .x14 = BitVec.ofNat 64 (len / 16) ∧ Keeps u t [] [.x14] := by
    have : u.vg.gpr .x7 = BitVec.ofNat 64 len := by rw [h.inv.frame.gpr _ (by decide), p.x7]
    apply runOf
    · rw [execBlock_acc]; a64_run [this, ofNat_shr len 4 (by omega)]; rfl
    · unfold Keeps; a64_out
  exact counted_ok (Q := fun j => At true n rk H N len s l j) r x14 (by omega)
    (h.keep p.le.1 k (by simp) (by decide) (by decide))
    (fun j v w q k => q.keep p.le.1 k (by simp) (by decide) (by decide))
    (fun j v q hj => openOne_ok p (by omega) q)

theorem messageBlocks_ok (dec : Bool) (p : Pre n rk H alen len s) (h : At dec n rk H N len s l 0 u) :
    ∃ w, Run (if dec then openBlocks n else sealBlocks n) u w ∧ At dec n rk H N len s l (len / 16) w := by
  cases dec
  · exact sealBlocks_ok p h
  · exact openBlocks_ok p h

end rind.aarch64.gcmShort
