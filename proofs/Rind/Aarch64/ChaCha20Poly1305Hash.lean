module
public import Rind.Aarch64.ChaCha20Poly1305Stream
@[expose] public section

open VG VG.AArch64 rind.aarch64.asm rind.spec.poly1305 Rind.AArch64.ChaCha20Poly1305
open VG.Spec.Poly1305 (bytesAt)

set_option linter.unusedSimpArgs false

/-!
# Hashing the buffer, and the loops' signed counters

Seal hashes its ciphertext, and open its input, from memory through `x3`
(`polyBlock`), between ChaCha20's rounds, which keep the registers the hash
uses: `polyBlock_step` is one such block, from the accumulator over the
first `h` bytes (`Hashed`) to the one over `h + 16`. The main loops count
double rounds down on `x6` and `x7` past zero, so `subs` and the branches
on its flags read them as signed numbers (`SFlags`, `subs_signed`).
`loop_until` runs a loop whose last iteration leaves another predicate
than the rest.
-/

namespace rind.aarch64.chacha20poly1305asm

/-! ## Hashing 16 bytes of memory -/

theorem leNum16 (M : Mem) (a : Addr) :
    leNum (bytesAt M a 16) = ((M.read a 8).setWidth 64).toNat + 2 ^ 64 * ((M.read (a + 8#64) 8).setWidth 64).toNat := by
  rw [show (16 : Nat) = 8 + 8 from rfl, bytesAt_add, leNum_append, bytesAt_length, word_toNat, word_toNat]
  norm_num

/-- `s` holds `c`'s keys: 1 in `x15`, and `r` in `(x16, x17)`. -/
structure Keys (c : Tc) (s : S) : Prop where
  x15 : s.vg.gpr .x15 = 1#64
  x16 : s.vg.gpr .x16 = c.r0
  x17 : s.vg.gpr .x17 = c.r1

theorem Keys.frame {c : Tc} {s s' : S} (k : Keys c s) {vs gs} (f : Frame s s' vs gs) (h15 : Reg.x15 ∉ gs)
    (h16 : Reg.x16 ∉ gs) (h17 : Reg.x17 ∉ gs) : Keys c s' :=
  ⟨(f.gpr _ h15).trans k.x15, (f.gpr _ h16).trans k.x16, (f.gpr _ h17).trans k.x17⟩

theorem Tc.Ok.keys0 {c : Tc} {s0 : S} (ok : c.Ok s0) : Keys c s0 := ⟨ok.x15, ok.x16, ok.x17⟩

/-- `polyBlock` hashes the 16 bytes of `x` from `h` on, which memory holds at `x3`. -/
theorem polyBlock_step (c : Tc) (s0 s : S) (ok : c.Ok s0) (kk : Keys c s) (x : List (BitVec 8)) (h : Nat)
    (hd : h % 16 = 0) (hx : h + 16 ≤ x.length) (hh : Hashed c x h s) (a : Addr) (h3 : s.vg.gpr .x3 = a)
    (hb : bytesAt s.vg.mem a 16 = (x.drop h).take 16) (hr : InRegions (s.vg.rd ++ s.vg.wr) a 16) :
    ∃ t s', execBlock I polyBlock s = some (s', t) ∧ Hashed c x (h + 16) s' ∧ s'.vg.gpr .x3 = a + 16#64 ∧
      s'.vg.mem = s.vg.mem ∧ Frame s s' [] (.x3 :: polyRegs) := by
  obtain ⟨k15, k16, k17⟩ := kk
  obtain ⟨s₁, x₁, a11, a12, a3, m₁, f₁⟩ := polyLoad_ok s
    (by rw [h3]; simpa using InRegions.sub hr 0 8 (by norm_num))
    (by rw [h3]; exact InRegions.sub hr 8 8 (by norm_num))
  have hpad : padBlocks c.r c.a (x.take h) < p := padBlocks_lt _ _ _ _ le_rfl ok.a
  have g : ∀ r ∈ [Reg.x8, .x9, .x10], s₁.vg.gpr r = s.vg.gpr r := by
    intro r hr; exact f₁.gpr r (by simp at hr; rcases hr with rfl | rfl | rfl <;> decide)
  obtain ⟨s₂, x₂, lt₂, acc₂, m₂, f₂⟩ := step_ok s₁ c.r0 c.r1 ok.hr0 ok.hr1
    ((f₁.gpr _ (by decide)).trans k15) ((f₁.gpr _ (by decide)).trans k16) ((f₁.gpr _ (by decide)).trans k17)
    (padBlocks c.r c.a (x.take h)) (leNum ((x.drop h).take 16))
    (by rw [g _ (by simp), g _ (by simp), g _ (by simp)]; exact hh.lt)
    (by rw [g _ (by simp), g _ (by simp), g _ (by simp), hh.acc, Nat.mod_eq_of_lt hpad])
    (by rw [a11, a12, h3, ← hb, leNum16])
  refine ⟨[Leak.addr (s.vg.gpr .x3), Leak.addr (s.vg.gpr .x3 + 8#64)] ++ [], s₂, ?_, ⟨lt₂, ?_⟩, ?_,
    by rw [m₂, m₁], ?_⟩
  · rw [polyBlock, List.append_assoc]; exact execBlock_append_of x₁ x₂
  · rw [acc₂, padBlocks_take_add16 _ _ _ _ hd hx]
  · rw [f₂.gpr _ (by decide), a3, h3]
  · exact (f₁.mono (by simp) (by decide)).trans (f₂.mono (by simp) (by decide))

/-! ## Signed counters -/

/-- The flags of a subtraction whose result, as a signed number, is `r`, with no overflow. -/
structure SFlags (g : VG.AArch64.State) (r : Int) : Prop where
  nf : g.nf = decide (r < 0)
  vf : g.vf = false
  zf : g.zf = decide (r = 0)

theorem SFlags.ge {g r} (h : SFlags g r) : CondCode.holds g .ge = decide (0 ≤ r) := by
  simp only [CondCode.holds, h.nf, h.vf]
  by_cases e : r < 0 <;> simp [e] <;> omega

theorem SFlags.lt {g r} (h : SFlags g r) : CondCode.holds g .lt = decide (r < 0) := by
  simp [CondCode.holds, h.nf, h.vf]

theorem SFlags.gt {g r} (h : SFlags g r) : CondCode.holds g .gt = decide (0 < r) := by
  simp only [CondCode.holds, h.nf, h.vf, h.zf]
  by_cases e : r < 0
  · simp [e]; omega
  · by_cases e' : r = 0 <;> simp [e, e'] <;> omega

theorem SFlags.le {g r} (h : SFlags g r) : CondCode.holds g .le = decide (r ≤ 0) := by
  simp only [CondCode.holds, h.nf, h.vf, h.zf]
  by_cases e : r < 0
  · simp [e]; omega
  · by_cases e' : r = 0 <;> simp [e, e'] <;> omega

/-- A signed number, small enough that subtracting another never overflows. -/
abbrev Small (a : Int) : Prop := -2 ^ 62 < a ∧ a < 2 ^ 62

/-- `x - y` and its flags, for small signed `x` and `y`, as SUBS and CMP leave them. -/
theorem sub_signed (x y : BitVec 64) (hx : Small x.toInt) (hy : Small y.toInt) :
    (adcV x (~~~y) true).toInt = x.toInt - y.toInt ∧
      (x + ~~~y + BitVec.ofNat 64 (true.toNat)).msb = decide (x.toInt - y.toInt < 0) ∧
      decide ((x + ~~~y + BitVec.ofNat 64 (true.toNat)).toInt ≠
        x.toInt + (~~~y).toInt + ((true.toNat : Nat) : Int)) = false ∧
      decide (x + ~~~y + BitVec.ofNat 64 (true.toNat) = 0) = decide (x.toInt - y.toInt = 0) := by
  have hX := x.isLt
  have hY := y.isLt
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [adcV, BitVec.toInt_eq_toNat_cond, BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat,
      Bool.toNat_true] at *
    split_ifs at * <;> omega
  · simp only [BitVec.msb_eq_decide, BitVec.toInt_eq_toNat_cond, BitVec.toNat_add, BitVec.toNat_not,
      BitVec.toNat_ofNat, Bool.toNat_true] at *
    split_ifs at * <;> simp only [decide_eq_decide] <;> omega
  · rw [decide_eq_false_iff_not, not_not]
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat,
      Bool.toNat_true] at *
    split_ifs at * <;> omega
  · rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, ← BitVec.toNat_inj]
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat,
      Bool.toNat_true, show (0 : BitVec 64).toNat = 0 from rfl] at *
    split_ifs at * <;> omega

theorem sflags_flagsAdd (g : VG.AArch64.State) (x y : BitVec 64) (hx : Small x.toInt) (hy : Small y.toInt) :
    SFlags (g.flagsAdd x (~~~y) true) (x.toInt - y.toInt) :=
  have h := sub_signed x y hx hy
  ⟨h.2.1, h.2.2.1, h.2.2.2⟩

theorem sflags_addWithCarry (g : VG.AArch64.State) (d : Reg) (x y : BitVec 64) (hx : Small x.toInt)
    (hy : Small y.toInt) : SFlags (g.addWithCarry .x d x (~~~y) true) (x.toInt - y.toInt) :=
  have h := sub_signed x y hx hy
  ⟨h.2.1, h.2.2.1, h.2.2.2⟩

theorem toInt_ofNat_small (n : Nat) (h : n < 2 ^ 62) : (BitVec.ofNat 64 n).toInt = n := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]

/-- `subs xd, xn, #imm` on a small signed `xn`: the difference, and its flags. -/
theorem subsImm_ok (s : S) (d n : Reg) (imm : Nat) (himm : imm < 4096) (hn : Small (s.vg.gpr n).toInt) :
    ∃ s', execBlock I [.subsImm d n imm] s = some (s', []) ∧
      (s'.vg.gpr d).toInt = (s.vg.gpr n).toInt - imm ∧ SFlags s'.vg ((s.vg.gpr n).toInt - imm) ∧
      s'.vg.mem = s.vg.mem ∧ s'.vg.v = s.vg.v ∧ Frame s s' [] [d] := by
  have hb : Small (BitVec.ofNat 64 imm).toInt := by rw [toInt_ofNat_small _ (by omega)]; constructor <;> omega
  have e := toInt_ofNat_small imm (by omega)
  refine ⟨⟨s.vg.addWithCarry .x d (s.vg.gpr n) (~~~BitVec.ofNat 64 imm) true, s.x29⟩, ?_, ?_, ?_, rfl, rfl,
    ⟨fun r hr => ?_, fun _ _ => rfl, rfl, rfl, rfl⟩⟩
  · rw [execBlock_acc]; a64_run [himm]
  · show ((s.vg.addWithCarry .x d (s.vg.gpr n) (~~~BitVec.ofNat 64 imm) true).gpr d).toInt = _
    rw [gpr_addWithCarry, if_pos rfl, (sub_signed _ _ hn hb).1, e]
  · show SFlags (s.vg.addWithCarry .x d (s.vg.gpr n) (~~~BitVec.ofNat 64 imm) true) _
    rw [← e]; exact sflags_addWithCarry _ _ _ _ hn hb
  · simp at hr; simp [hr]

/-! ## Loops whose last iteration differs -/

/-- A loop whose every iteration from `Inv k` either continues to `Inv (k + 1)`,
before iteration `n`, or leaves `Q` and exits. -/
theorem loop_until {body : Prog I} {c : Rind.AArch64.Cond} (Inv : Nat → S → Prop) (Q : S → Prop) (n : Nat)
    (hstep : ∀ k s, Inv k s → ∃ t s', Exec I body s t s' ∧
      ((I.eval c s' = some true ∧ k < n ∧ Inv (k + 1) s') ∨ (I.eval c s' = some false ∧ Q s'))) :
    ∀ k s, Inv k s → ∃ t s', Exec I (.loop body c) s t s' ∧ Q s' := by
  intro k
  induction h : n - k generalizing k with
  | zero =>
    intro s hI
    obtain ⟨t, s', hx, (⟨_, hk, _⟩ | ⟨hc, hq⟩)⟩ := hstep k s hI
    · omega
    · exact ⟨_, s', Exec.loopExit hx hc, hq⟩
  | succ m ih =>
    intro s hI
    obtain ⟨t, s₁, hx, (⟨hc, hk, hI₁⟩ | ⟨hc, hq⟩)⟩ := hstep k s hI
    · obtain ⟨t', s', hx', hq⟩ := ih (k + 1) (by omega) s₁ hI₁
      exact ⟨_, s', Exec.loopNext hx hc hx', hq⟩
    · exact ⟨_, s₁, Exec.loopExit hx hc, hq⟩

end rind.aarch64.chacha20poly1305asm
