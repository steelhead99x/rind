module
public import Rind.Aarch64.GhashNeonBlock
public import Rind.Aarch64.GhashNeonInit
@[expose] public section

open VG VG.AArch64 Rind.AArch64.GhashNeon rind.aarch64.asm rind.vale rind.s2n

namespace rind.aarch64.ghashNeon

/-- A table containing the twisted key and the two masks in the static. -/
structure Setup (s : S) (H : BitVec 128) : Prop where
  wr : InRegions s.vg.wr (s.vg.gpr .x0) 16
  table : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x1) 16
  key : s.vg.mem.read (s.vg.gpr .x1) 16 = ghashTwist H
  static : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.syms masksName) 32
  m1 : s.vg.mem.read (s.vg.syms masksName) 16 = mask12
  m2 : s.vg.mem.read (s.vg.syms masksName + 16) 16 = mask34

/-- The Rust wrapper handles empty input before entering the assembly. -/
structure Pre (s : S) (H : BitVec 128) (xs : List (BitVec 128)) : Prop extends Setup s H where
  input : Input (s.vg.rd ++ s.vg.wr) s.vg.mem (s.vg.gpr .x2) xs
  nonempty : xs ≠ []
  count : (s.vg.gpr .x3).toNat = 16 * xs.length

def vectors : List VReg :=
  [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v24, .v25]

/-- The folded accumulator is the only change to memory. -/
def Post (s s' : S) (H : BitVec 128) (xs : List (BitVec 128)) : Prop :=
  s'.vg.mem = s.vg.mem.write (s.vg.gpr .x0) 16
    (reverseBytesQuad32 (nistGhash H (readBE s.vg.mem (s.vg.gpr .x0)) xs)) ∧
  Frame s s' vectors [.x1, .x2, .x3, .x9]

/-- One zero block, the zero key, and the exact mask words checked against
the object file. The two reads also check the byte order of the constants. -/
theorem pre_witness : ∃ s, Pre s 0 [0] := by
  let m : Mem := fun a =>
    (masks[a.toNat / 4]?.getD 0).extractLsb' (8 * (a.toNat % 4)) 8
  let g : VG.AArch64.State := {
    gpr := fun r => match r with
      | .x0 => 32
      | .x1 => 48
      | .x2 => 64
      | .x3 => 16
      | _ => 0
    sp := 4096
    mem := m
    rd := [⟨0, 32⟩, ⟨48, 32⟩]
    wr := [⟨32, 16⟩]
    syms := fun _ => 0 }
  refine ⟨⟨g, 0⟩, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, trivial⟩, ?_, ?_⟩⟩
  all_goals decide +revert

set_option maxHeartbeats 1000000 in
private theorem split_read (m : Mem) (a : Addr) : m.read a 16 = m.read (a + 8) 8 ++ m.read a 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Mem.read, BitVec.getLsbD_append, BitVec.add_assoc, BitVec.reduceAdd]
  interval_cases i <;> simp

private theorem load_ok (s : S) (H : BitVec 128) (p : Setup s H) :
    ∃ s' t, execBlock I load s = some (s', t) ∧ Tables s' H ∧
      s'.vg.v .v0 = readBE s.vg.mem (s.vg.gpr .x0) ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' vectors [.x1, .x9] := by
  have r0 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x0) 16 := by
    obtain ⟨r, hr, ha⟩ := p.wr
    exact ⟨r, List.mem_append_right _ hr, ha⟩
  have t1 := InRegions.sub p.table 0 8 (by decide)
  have t2 := InRegions.sub p.table 8 8 (by decide)
  have m1 := InRegions.sub p.static 0 16 (by decide)
  have m2 := InRegions.sub p.static 16 16 (by decide)
  simp only [BitVec.add_zero] at t1 m1
  have k := p.key
  rw [split_read] at k
  have low : s.vg.mem.read (s.vg.gpr .x1) 8 = lo (ghashTwist H) :=
    (lo_append _ _).symm.trans (congrArg lo k)
  have high : s.vg.mem.read (s.vg.gpr .x1 + 8) 8 = hi (ghashTwist H) :=
    (hi_append _ _).symm.trans (congrArg hi k)
  have run {s' : S} {t : List Leak} {P : S → Prop}
      (e : execBlock I load s = some (s', t)) (p : P s') :
      ∃ a t', execBlock I load s = some (a, t') ∧ P a := ⟨s', t, e, p⟩
  apply run
  · rw [execBlock_acc]
    a64_run [load, vop, Rind.AArch64.ldVecs, Rind.AArch64.advance, Nat.reduceLeDiff,
      VReg.succ, eq_self_iff_true, ite_true]
    rfl
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    all_goals simp only [v_setV, v_write, mem_setV, mem_write, ↓reduceIte, reduceCtorEq,
      p.m1, p.m2, low, high, gcm8x192.lo_setWidth, readBE,
      gcm8x192.ext_swap, gcm8x192.rev64b_eq, swap_swap]
    · change lo (_ ^^^ _) = _
      rw [lo_xor, gcm8x192.lo_setWidth, gcm8x192.lo_setWidth]
    · unfold vectors; a64_out

private theorem loop_correct (H : BitVec 128) (xs : List (BitVec 128)) (s : S)
    (ht : Tables s H) (hne : xs ≠ [])
    (hn : (s.vg.gpr .x3).toNat = 16 * xs.length)
    (hr : Input (s.vg.rd ++ s.vg.wr) s.vg.mem (s.vg.gpr .x2) xs) :
    ∃ s' t, Exec I (.loop (.block block) (.flags .ne)) s t s' ∧
      s'.vg.v .v0 = nistGhash H (s.vg.v .v0) xs ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' vectors [.x2, .x3] := by
  induction xs generalizing s with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨r, hx, tail⟩ := hr
    obtain ⟨s₁, e, hacc, ha, hc, hz, hm, hf⟩ := block_correct s H ht r
    have hframe : Frame s s₁ vectors [.x2, .x3] :=
      hf.mono (by decide) (fun _ h => h)
    unfold readBE at hx
    rw [hx] at hacc
    simp only [List.length_cons] at hn
    have count : (s₁.vg.gpr .x3).toNat = 16 * xs.length := by
      rw [hc, BitVec.toNat_sub]
      change (2 ^ 64 - 16 + (s.vg.gpr .x3).toNat) % 2 ^ 64 = 16 * xs.length
      have := (s.vg.gpr .x3).isLt
      omega
    have branch : I.eval (.flags .ne) s₁ = some (!decide (s₁.vg.gpr .x3 = 0)) := by
      change some (!s₁.vg.zf) = _
      rw [hz, hc]
    by_cases empty : xs = []
    · subst xs
      have z : s₁.vg.gpr .x3 = 0 := BitVec.eq_of_toNat_eq (by simpa using count)
      exact ⟨s₁, _, .loopExit (.block e) (branch.trans (by simp [z])), hacc, hm, hframe⟩
    · have nz : s₁.vg.gpr .x3 ≠ 0 := by
        intro z
        rw [z] at count
        have : 0 = 16 * xs.length := count
        exact empty (List.length_eq_zero_iff.mp (by omega))
      have ht' : Tables s₁ H := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hf.v _ (by decide)]
        exacts [ht.low, ht.high, ht.cross, ht.masks1, ht.masks2]
      obtain ⟨s₂, _, e₂, hacc₂, hm₂, hf₂⟩ := ih s₁ ht' empty count (by
        rw [hf.rd, hf.wr, hm, ha]; exact tail)
      exact ⟨s₂, _, .loopNext (.block e) (branch.trans (by rw [decide_eq_false nz, Bool.not_false])) e₂,
        by rw [hacc₂, hacc, nistGhash], hm₂.trans hm, hframe.trans hf₂⟩

private theorem store_ok (s : S) (hw : InRegions s.vg.wr (s.vg.gpr .x0) 16) :
    ∃ s', execBlock I store s = some (s', [.addr (s.vg.gpr .x0)]) ∧
      s'.vg.mem = s.vg.mem.write (s.vg.gpr .x0) 16 (reverseBytesQuad32 (s.vg.v .v0)) ∧
      Frame s s' vectors [.x1, .x2, .x3, .x9] := by
  apply ex_of_eq
  · rw [execBlock_acc]
    a64_run [store, vop, Rind.AArch64.stVecs, Rind.AArch64.advance, Nat.reduceLeDiff,
      eq_self_iff_true, ite_true, gcm8x192.ext_swap, gcm8x192.rev64b_eq, swap_swap]
    rfl
  · simp [List.range_succ]
  · unfold vectors; a64_out

/-- Every nonempty call terminates and computes SP 800-38D GHASH, in place. -/
theorem gcm_ghash_neon_correct (s : S) (H : BitVec 128) (xs : List (BitVec 128)) (p : Pre s H xs) :
    ∃ t s', Exec I prog s t s' ∧ Post s s' H xs := by
  obtain ⟨s₁, _, e₁, ht, hx, hm₁, hf₁⟩ := load_ok s H p.toSetup
  obtain ⟨s₂, _, e₂, hv, hm₂, hf₂⟩ := loop_correct H xs s₁ ht p.nonempty
    (by rw [hf₁.gpr .x3 (by decide)]; exact p.count)
    (by rw [hf₁.rd, hf₁.wr, hm₁, hf₁.gpr .x2 (by decide)]; exact p.input)
  have f : Frame s s₂ vectors [.x1, .x2, .x3, .x9] :=
    (hf₁.mono (fun _ h => h) (by decide)).trans (hf₂.mono (fun _ h => h) (by decide))
  obtain ⟨s₃, e₃, hm₃, hf₃⟩ := store_ok s₂ (by rw [f.wr, f.gpr .x0 (by decide)]; exact p.wr)
  exact ⟨_, s₃, .seq (.block e₁) (.seq e₂ (.block e₃)),
    by rw [hm₃, hm₂, hm₁, f.gpr .x0 (by decide), hv, hx], f.trans hf₃⟩

end rind.aarch64.ghashNeon

/-- info: 'rind.aarch64.ghashNeon.gcm_ghash_neon_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.ghashNeon.gcm_ghash_neon_correct
