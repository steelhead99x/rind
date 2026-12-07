module
public import Rind.Aarch64.ChaCha20Poly1305Partial
@[expose] public section

open VG VG.AArch64 rind.aarch64.asm rind.spec.poly1305 Rind.AArch64.ChaCha20Poly1305
open VG.Spec.Poly1305 (bytesAt)

set_option linter.unusedSimpArgs false

/-!
# Open's tail in rind's copy of aws-lc's aarch64 ChaCha20-Poly1305

What open runs once at most 64 bytes are left (`openTail`,
`Rind.Aarch64.ChaCha20Poly1305Named`): the 16-byte blocks, each loaded,
XORed with its row of the key stream, and stored in place; then the partial
block, composed a byte at a time, masked, hashed, XORed, and stored a byte at
a time; then `finish`. The loops before the tail hashed the input's whole
blocks, so only the partial block is hashed here.
-/

namespace rind.aarch64.chacha20poly1305asm

/-- Open after `j` bytes: `x0` and `x1` at the next, `x2` the bytes left, the
output's first `j` bytes stored, the key stream from byte `j` on in
`ksRegs`, at most 64 bytes of it, and the input's whole blocks hashed. -/
structure OInv (c : Tc) (s0 : S) (j : Nat) (s : S) : Prop where
  x0 : s.vg.gpr .x0 = c.buf + BitVec.ofNat 64 j
  x1 : s.vg.gpr .x1 = c.buf + BitVec.ofNat 64 j
  x2 : s.vg.gpr .x2 = BitVec.ofNat 64 (c.len - j)
  le : j ≤ c.len
  room : c.len ≤ j + 64
  d16 : j % 16 = 0
  mem : MemOut s.vg.mem c.Mb c.buf (c.out.take j)
  ks : KS c.ks s.vg j c.len
  frame : Frame s0 s tailV tailG
  hashed : Hashed c c.msg (16 * (c.len / 16)) s

theorem OInv.ks0 {c : Tc} {s0 s : S} {j : Nat} (inv : OInv c s0 j s) (hj : j < c.len) :
    (s.vg.v .v0).toLEBytes = (c.ks.drop j).take 16 :=
  inv.ks.row 0 .v0 rfl j (by omega) hj

theorem OInv.keep {c : Tc} {s0 s s' : S} {j : Nat} (inv : OInv c s0 j s) (m : s'.vg.mem = s.vg.mem)
    (f : Frame s s' [] []) : OInv c s0 j s' := by
  obtain ⟨hx0, hx1, hx2, hle, hroom, hd, hmem, hks, fr, hh⟩ := inv
  refine ⟨by rw [f.gpr _ (by simp), hx0], by rw [f.gpr _ (by simp), hx1], by rw [f.gpr _ (by simp), hx2], hle,
    hroom, hd, by rw [m]; exact hmem, fun q hq => by rw [f.v _ (by simp)]; exact hks q hq,
    fr.trans (f.mono (by simp) (by simp)), hh.frame f (by simp) (by simp) (by simp)⟩

/-! ## Open's whole blocks -/

/-- The block stored at `x0`, the next rows moved down, `x2` counted down, and compared with 16. -/
def openPost16 : List Ins :=
  [.st1 1 .b16 .v20 .x0 true,
   vop (.mov .v0 .v5),
   vop (.mov .v5 .v10),
   vop (.mov .v10 .v15),
   .vg (.subImm .x .x2 .x2 16),
   .cmpImm .x2 16]

theorem openPost16_ok (s : S) (h : InRegions s.vg.wr (s.vg.gpr .x0) 16)
    (h2 : (s.vg.gpr .x2 - 16#64).toNat < 2 ^ 63) :
    ∃ s' t, execBlock I openPost16 s = some (s', t) ∧
      s'.vg.mem = s.vg.mem.write (s.vg.gpr .x0) 16 (s.vg.v .v20) ∧
      s'.vg.gpr .x0 = s.vg.gpr .x0 + 16#64 ∧ s'.vg.gpr .x2 = s.vg.gpr .x2 - 16#64 ∧
      SubFlags s'.vg (s.vg.gpr .x2 - 16#64) 16 ∧
      s'.vg.v .v0 = s.vg.v .v5 ∧ s'.vg.v .v5 = s.vg.v .v10 ∧ s'.vg.v .v10 = s.vg.v .v15 ∧
      Frame s s' [.v0, .v5, .v10] [.x0, .x2] := by
  apply ex2_of_eq
  · rw [execBlock_acc]
    a64_run [openPost16, vop, Rind.AArch64.stVecs, Rind.AArch64.advance, VReg.succ, Nat.reduceLeDiff,
      eq_self_iff_true, ite_true]
    rfl
  · refine ⟨?_, ?_, ?_, subFlags_flagsAdd _ _ _ (by norm_num) h2, ?_⟩
    all_goals a64_out

theorem openTail16_eq : openTail16 = xorLoad1 ++ openPost16 := rfl

/-- One iteration of open's 16-byte loop. -/
theorem open16_step (c : Tc) (s0 : S) (ok : c.Ok s0) (j : Nat) (s : S) (inv : OInv c s0 j s)
    (hj : j + 16 ≤ c.len) :
    ∃ t s', Exec I (.block openTail16) s t s' ∧
      I.eval (.flags .ge) s' = some (decide (j + 16 + 16 ≤ c.len)) ∧ OInv c s0 (j + 16) s' := by
  obtain ⟨hx0, hx1, hx2, hle, hroom, hd, hmem, hks, fr, hh⟩ := inv
  have hl := ok.len
  obtain ⟨s₁, t₁, x₁, a20, a1, m₁, f₁⟩ := xorLoad1_ok s
    (by rw [hx1, fr.wr]; exact inRegions_rw (ok.region j 16 hj (by norm_num)))
  rw [hx1, memOut_read hmem j 16 (by rw [take_len c ok.ks j hle]) (by omega)] at a20
  have hv : (s₁.vg.v .v20).toLEBytes = (c.out.drop j).take 16 := by
    rw [a20]; exact out_chunk c j hj _ (hks.row 0 .v0 rfl j (by omega) (by omega))
  have fr₁ : Frame s0 s₁ tailV tailG := fr.trans (f₁.mono (by decide) (by decide))
  have e0 : s₁.vg.gpr .x0 = c.buf + BitVec.ofNat 64 j := by rw [f₁.gpr _ (by decide), hx0]
  have e2 : s₁.vg.gpr .x2 = BitVec.ofNat 64 (c.len - j) := by rw [f₁.gpr _ (by decide), hx2]
  have hsub : BitVec.ofNat 64 (c.len - j) - 16#64 = BitVec.ofNat 64 (c.len - (j + 16)) := by
    rw [ofNat_sub _ _ (by omega) (by omega)]
    all_goals exact congrArg _ (by omega)
  obtain ⟨s₂, t₂, x₂, m₂, a0, a2, fl₂, e0', e5', e10', f₂⟩ := openPost16_ok s₁
    (by rw [e0, fr₁.wr]; exact ok.region j 16 hj (by norm_num))
    (by rw [e2, hsub, BitVec.toNat_ofNat]; omega)
  rw [e2, hsub] at fl₂ a2
  have key : ∀ q < 3, s₂.vg.v ksRegs[q]! = s.vg.v ksRegs[q + 1]! := by
    intro q hq
    interval_cases q
    · show s₂.vg.v .v0 = s.vg.v .v5
      rw [e0', f₁.v _ (by decide)]
    · show s₂.vg.v .v5 = s.vg.v .v10
      rw [e5', f₁.v _ (by decide)]
    · show s₂.vg.v .v10 = s.vg.v .v15
      rw [e10', f₁.v _ (by decide)]
  refine ⟨t₁ ++ t₂, s₂, Exec.block ?_, ?_, ?_⟩
  · rw [openTail16_eq]; exact execBlock_append_of x₁ x₂
  · show some (CondCode.holds s₂.vg .ge) = _
    rw [fl₂.ge, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    by_cases h : j + 16 + 16 ≤ c.len <;> simp [h] <;> omega
  · refine ⟨?_, ?_, a2, by omega, by omega, by omega, ?_, ?_, fr₁.trans (f₂.mono (by decide) (by decide)),
      (hh.frame f₁ (by decide) (by decide) (by decide)).frame f₂ (by decide) (by decide) (by decide)⟩
    · rw [a0, e0, add_ofNat]
    · rw [f₂.gpr _ (by decide), a1, hx1, add_ofNat]
    · have w := memOut_write hmem j 16 (take_len c ok.ks j hle) (s₁.vg.v .v20) (by omega)
      rw [hv, ← List.take_add] at w
      rw [m₂, e0, m₁]
      exact w
    · intro q hq
      rw [key q (by omega), show j + 16 + 16 * q = j + 16 * (q + 1) by ring]
      exact hks (q + 1) (by omega)

/-- Open's 16-byte loop, skipped for fewer than 16 bytes. -/
theorem open16_ok (c : Tc) (s0 s : S) (ok : c.Ok s0) (j : Nat) (inv : OInv c s0 j s)
    (hfl : SubFlags s.vg (s.vg.gpr .x2) 16) :
    ∃ t s', Exec I (.ite (.flags .lt) (.block []) (.loop (.block openTail16) (.flags .ge))) s t s' ∧
      OInv c s0 (j + 16 * ((c.len - j) / 16)) s' := by
  have hl := ok.len
  have hle := inv.le
  have hlt : I.eval (.flags .lt) s = some (decide (c.len - j < 16)) := by
    show some (CondCode.holds s.vg .lt) = _
    rw [hfl.lt, inv.x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  by_cases h : c.len - j < 16
  · refine ⟨_, s, Exec.iteT (by rw [hlt]; simp [h]) (Exec.block rfl), ?_⟩
    rw [Nat.div_eq_of_lt h, Nat.mul_zero, Nat.add_zero]; exact inv
  · obtain ⟨t, s', x, inv'⟩ := loop_ex (OInv c s0) (fun j' => j' + 16 ≤ c.len)
      (fun j' => decide (j' + 16 + 16 ≤ c.len)) 16
      (fun j' s' inv' hR => open16_step c s0 ok j' s' inv' hR)
      ((c.len - j) / 16 - 1) j s inv (fun i hi => by omega)
      (fun i hi => by simp only [decide_eq_true_eq]; omega) (by simp only [decide_eq_false_iff_not]; omega)
    refine ⟨_, s', Exec.iteF (by rw [hlt]; simp [h]) x, ?_⟩
    rwa [show (c.len - j) / 16 - 1 + 1 = (c.len - j) / 16 by omega] at inv'

/-! ## Open's partial block -/

theorem openPartialInit_ok (s : S) :
    ∃ s', execBlock I openPartialInit s = some (s', []) ∧ s'.vg.v .v20 = 0#128 ∧ s'.vg.v .v21 = 0#128 ∧
      s'.vg.v .v22 = ~~~0#128 ∧ s'.vg.gpr .x6 = s.vg.gpr .x2 ∧ s'.vg.gpr .x7 = s.vg.gpr .x1 + s.vg.gpr .x2 ∧
      s'.vg.mem = s.vg.mem ∧ Frame s s' [.v20, .v21, .v22] [.x6, .x7] := by
  apply ex_of_eq
  · rw [execBlock_acc]
    a64_run [openPartialInit, vop, BitVec.xor_self]
    rfl
  · rfl
  · a64_out

theorem andV_ok (s : S) :
    ∃ s', execBlock I [vop (.logic .and .v20 .v20 .v21)] s = some (s', []) ∧
      s'.vg.v .v20 = s.vg.v .v20 &&& s.vg.v .v21 ∧ s'.vg.mem = s.vg.mem ∧ Frame s s' [.v20] [] := by
  apply ex_of_eq
  · rw [execBlock_acc]
    a64_run [vop]
    rfl
  · rfl
  · a64_out

theorem eorV_ok (s : S) :
    ∃ s', execBlock I [vop (.logic .eor .v20 .v20 .v0)] s = some (s', []) ∧
      s'.vg.v .v20 = s.vg.v .v20 ^^^ s.vg.v .v0 ∧ s'.vg.mem = s.vg.mem ∧ Frame s s' [.v20] [] := by
  apply ex_of_eq
  · rw [execBlock_acc]
    a64_run [vop]
    rfl
  · rfl
  · a64_out

theorem openMix_eq :
    openMix = [vop (.logic .and .v20 .v20 .v21)] ++ umovStep .v20 ++ [vop (.logic .eor .v20 .v20 .v0)] := rfl

/-- `openMix`: `v20` masked by `v21` and hashed, then XORed with `v0`. -/
theorem openMix_ok (s : S) (r0 r1 : BitVec 64) (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60)
    (h15 : s.vg.gpr .x15 = 1#64) (h16 : s.vg.gpr .x16 = r0) (h17 : s.vg.gpr .x17 = r1) (a : Nat)
    (hlt : limbs (s.vg.gpr .x8) (s.vg.gpr .x9) (s.vg.gpr .x10) < 5 * 2 ^ 128)
    (ha : limbs (s.vg.gpr .x8) (s.vg.gpr .x9) (s.vg.gpr .x10) % p = a % p) :
    ∃ s' t, execBlock I openMix s = some (s', t) ∧
      limbs (s'.vg.gpr .x8) (s'.vg.gpr .x9) (s'.vg.gpr .x10) < 5 * 2 ^ 128 ∧
      limbs (s'.vg.gpr .x8) (s'.vg.gpr .x9) (s'.vg.gpr .x10) % p =
        (a + (s.vg.v .v20 &&& s.vg.v .v21).toNat + 2 ^ 128) * (r0.toNat + 2 ^ 64 * r1.toNat) % p ∧
      s'.vg.v .v20 = (s.vg.v .v20 &&& s.vg.v .v21) ^^^ s.vg.v .v0 ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' [.v20] polyRegs := by
  obtain ⟨s₁, x₁, a20, m₁, f₁⟩ := andV_ok s
  have g₁ : ∀ r, s₁.vg.gpr r = s.vg.gpr r := fun r => f₁.gpr r (by simp)
  obtain ⟨s₂, x₂, lt₂, acc₂, m₂, f₂⟩ := umovStep_ok s₁ .v20 r0 r1 hr0 hr1 (by rw [g₁, h15]) (by rw [g₁, h16])
    (by rw [g₁, h17]) a (by rw [g₁, g₁, g₁]; exact hlt) (by rw [g₁, g₁, g₁]; exact ha)
  obtain ⟨s₃, x₃, b20, m₃, f₃⟩ := eorV_ok s₂
  have g₃ : ∀ r, s₃.vg.gpr r = s₂.vg.gpr r := fun r => f₃.gpr r (by simp)
  refine ⟨s₃, [] ++ [] ++ [], ?_, by rw [g₃, g₃, g₃]; exact lt₂, by rw [g₃, g₃, g₃, acc₂, a20], ?_,
    by rw [m₃, m₂, m₁], ?_⟩
  · rw [openMix_eq]; exact execBlock_append_of (execBlock_append_of x₁ x₂) x₃
  · rw [b20, f₂.v _ (by simp), f₂.v _ (by simp), a20, f₁.v _ (by decide)]
  · exact (f₁.mono (by simp) (by simp)).trans ((f₂.mono (by simp) (by simp)).trans (f₃.mono (by simp) (by simp)))

/-- Open's partial block XORed with the whole row of key stream: its first
bytes are the output's last. -/
theorem openMix_bytes (c : Tc) (j0 : Nat) (hj : j0 < c.len) (hr : c.len < j0 + 16)
    (v20 v0 : BitVec 128)
    (h20 : v20.toNat = leNum (bytesAt c.Mb (c.buf + BitVec.ofNat 64 j0) (c.len - j0)))
    (h0 : v0.toLEBytes = (c.ks.drop j0).take 16) :
    (v20 ^^^ v0).toLEBytes.take (c.len - j0) = c.out.drop j0 := by
  have hmp := bytesAt_length c.Mb (c.buf + BitVec.ofNat 64 j0) (c.len - j0)
  rw [toLEBytes_xor, compose_bytes c.Mb _ _ (by omega) v20 h20, h0, List.take_zipWith, List.take_left' hmp,
    List.take_take, Nat.min_eq_left (by omega : c.len - j0 ≤ 16), List.drop_zipWith, bytesAt_drop _ _ (by omega),
    zipWith_take_right' _ _ (c.ks.drop j0), hmp]

/-- Open's partial block: from fewer than 16 bytes left, but some, the input's
last bytes hashed and the output's stored. -/
theorem openPartial_ok (c : Tc) (s0 s : S) (ok : c.Ok s0) (j0 : Nat) (inv : OInv c s0 j0 s) (hj : j0 < c.len)
    (hr : c.len < j0 + 16) :
    ∃ t s', Exec I (seqs [.block openPartialInit, .loop (.block openCompose) (.flags .gt), .block openMix,
        .loop (.block tailStore) (.flags .gt)]) s t s' ∧
      MemOut s'.vg.mem c.Mb c.buf c.out ∧ Hashed c c.msg c.len s' ∧ Frame s0 s' tailV tailG := by
  have k0 := inv.ks0 hj
  obtain ⟨hx0, hx1, hx2, hle, hroom, hd, hmem, hks, fr, hh⟩ := inv
  have hl := ok.len
  have hol := c.out_length ok.ks
  have hml : c.msg.length = c.len := bytesAt_length _ _ _
  -- `openPartialInit`
  obtain ⟨s₁, x₁, b20, b21, b22, b6, b7, m₁, f₁⟩ := openPartialInit_ok s
  have fr₁ : Frame s0 s₁ tailV tailG := fr.trans (f₁.mono (by decide) (by decide))
  have hm₁ : MemOut s₁.vg.mem c.Mb c.buf (c.out.take j0) := by rw [m₁]; exact hmem
  have cinv : CInv c s₁ .x7 j0 0 s₁ := by
    refine ⟨?_, ?_, by omega, ?_, ?_, b22, rfl, Frame.refl _ _ _⟩
    · rw [b7, hx1, hx2, add_ofNat]; exact congrArg _ (congrArg _ (by omega))
    · rw [f₁.gpr _ (by decide), hx2, Nat.sub_zero]
    · rw [b20]; simp [bytesAt, leNum]
    · rw [b21]; simp
  -- the bytes, the last first
  obtain ⟨t₂, s₂, x₂, cinv₂⟩ := compose_loop c s0 s₁ ok fr₁.rd fr₁.wr j0 hj hr hm₁ .x7 (Or.inr rfl) cinv
  obtain ⟨-, -, -, h20, h21, -, hm₂, f₂⟩ := cinv₂
  rw [show c.len - (c.len - j0) = j0 by omega] at h20
  have fr₂ : Frame s0 s₂ tailV tailG := fr₁.trans (f₂.mono (by decide) (by decide))
  -- `openMix`
  obtain ⟨k15, k16, k17⟩ := ok.keys fr₂ (by decide) (by decide) (by decide)
  rw [show 16 * (c.len / 16) = j0 by omega] at hh
  have hpad : padBlocks c.r c.a (c.msg.take j0) < p := padBlocks_lt _ _ _ _ le_rfl ok.a
  have hh₂ : Hashed c c.msg j0 s₂ :=
    (hh.frame f₁ (by decide) (by decide) (by decide)).frame f₂ (by decide) (by decide) (by decide)
  obtain ⟨s₃, t₃, x₃, lt₃, acc₃, c20, m₃, f₃⟩ := openMix_ok s₂ c.r0 c.r1 ok.hr0 ok.hr1 k15 k16 k17
    (padBlocks c.r c.a (c.msg.take j0)) hh₂.lt (by rw [hh₂.acc, Nat.mod_eq_of_lt hpad])
  have fr₃ : Frame s0 s₃ tailV tailG := fr₂.trans (f₃.mono (by decide) (by decide))
  have v0₂ : s₂.vg.v .v0 = s.vg.v .v0 := by rw [f₂.v _ (by decide), f₁.v _ (by decide)]
  have hlt20 : (s₂.vg.v .v20).toNat < 2 ^ (8 * (c.len - j0)) := by
    have := leNum_lt (bytesAt c.Mb (c.buf + BitVec.ofNat 64 j0) (c.len - j0))
    rw [bytesAt_length] at this
    rw [h20, pow_mul, show (2 : Nat) ^ 8 = 256 by norm_num]; exact this
  have hmsk : s₂.vg.v .v20 &&& s₂.vg.v .v21 = s₂.vg.v .v20 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, h21, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt20]
  rw [hmsk] at acc₃ c20
  have hob := openMix_bytes c j0 hj hr (s₂.vg.v .v20) (s₂.vg.v .v0) h20 (by rw [v0₂]; exact k0)
  set w := s₂.vg.v .v20 ^^^ s₂.vg.v .v0 with hwdef
  have hw : ∀ i < c.len - j0, c.out[j0 + i]? = some (w.extractLsb' (8 * i) 8) := by
    intro i hi
    have hlt : i < w.toLEBytes.length := by rw [show w.toLEBytes.length = 16 by simp]; omega
    have e1 : w.toLEBytes[i]? = c.out[j0 + i]? := by
      rw [← List.getElem?_take_of_lt hi, hob, List.getElem?_drop]
    rw [← e1, List.getElem?_eq_getElem hlt, getElem_toLEBytes' (n := 16)]
  -- the hash
  have hh₃ : Hashed c c.msg c.len s₃ := by
    refine ⟨lt₃, ?_⟩
    have hne : c.msg.drop j0 ≠ [] := List.ne_nil_of_length_pos (by simp only [List.length_drop, hml]; omega)
    have hwn : (s₂.vg.v .v20).toNat = leNum (c.msg.drop j0) := by rw [h20, bytesAt_drop _ _ (by omega)]
    have ht : c.msg.take c.len = c.msg := List.take_of_length_le (by rw [hml])
    rw [acc₃, hwn]
    conv_rhs => rw [ht, ← List.take_append_drop j0 c.msg]
    rw [padBlocks_append _ (j0 / 16) _ _ _ (by rw [List.length_take, hml]; omega),
      padBlocks_block _ _ hne (by simp only [List.length_drop, hml]; omega)]
  -- the store
  have winv : WInv c s₃ j0 w 0 s₃ := by
    refine ⟨?_, ?_, by omega, fun i _ => by rw [c20, Nat.add_zero], by rw [m₃, hm₂, m₁, Nat.add_zero]; exact hmem,
      Frame.refl _ _ _⟩
    · rw [f₃.gpr _ (by decide), f₂.gpr _ (by decide), f₁.gpr _ (by decide), hx0, Nat.add_zero]
    · rw [f₃.gpr _ (by decide), f₂.gpr _ (by decide), b6, hx2, Nat.sub_zero]
  obtain ⟨t₄, s₄, x₄, winv₄⟩ := store_loop c s0 s₃ ok fr₃.wr j0 hj hr w hw winv
  obtain ⟨-, -, -, -, hm₄, f₄⟩ := winv₄
  rw [show j0 + (c.len - j0) = c.len by omega, List.take_of_length_le (by rw [hol])] at hm₄
  exact ⟨_, s₄, Exec.seq (Exec.block x₁) (Exec.seq x₂ (Exec.seq (Exec.block x₃) x₄)), hm₄,
    hh₃.frame f₄ (by decide) (by decide) (by decide), fr₃.trans (f₄.mono (by decide) (by decide))⟩

/-! ## Open's tail -/

/-- Open's tail: from `OInv` at `j`, the rest of the output stored, the
input's last bytes hashed, and `finish`. -/
theorem openTail_ok (c : Tc) (s0 s : S) (ok : c.Ok s0) (fin : FinOk s0) (j : Nat) (inv : OInv c s0 j s) :
    ∃ t s', Exec I openTail s t s' ∧ TailDone c c.msg s0 s' := by
  have hl := ok.len
  have hol := c.out_length ok.ks
  have hml : c.msg.length = c.len := bytesAt_length _ _ _
  have hd := inv.d16
  have hle := inv.le
  -- the 16-byte blocks
  obtain ⟨s₁, x₁, fl₁, m₁, f₁⟩ := cmpX2_ok s 16 (by norm_num) (by rw [inv.x2, BitVec.toNat_ofNat]; omega)
  have inv₁ := inv.keep m₁ f₁
  obtain ⟨t₂, s₂, x₂, inv₂⟩ := open16_ok c s0 s₁ ok j inv₁ (by rw [f₁.gpr _ (by simp)]; exact fl₁)
  set j₂ := j + 16 * ((c.len - j) / 16) with hj₂
  have hl₂ : c.len < j₂ + 16 := by omega
  have hle₂ := inv₂.le
  have hz : I.eval (.vg (.zero .x .x2)) s₂ = some (decide (c.len - j₂ = 0)) := by
    show some (s₂.vg.read .x .x2 == 0) = _
    rw [read_x, inv₂.x2, ofNat_eq_zero _ (by omega)]
  -- the partial block, if any, then `finish`
  have hpart : ∃ t s₃, Exec I (.ite (.vg (.zero .x .x2)) (.block [])
      (seqs [.block openPartialInit, .loop (.block openCompose) (.flags .gt), .block openMix,
        .loop (.block tailStore) (.flags .gt)])) s₂ t s₃ ∧
      MemOut s₃.vg.mem c.Mb c.buf c.out ∧ Hashed c c.msg c.msg.length s₃ ∧ Frame s0 s₃ tailV tailG := by
    by_cases h : c.len - j₂ = 0
    · have e : j₂ = c.len := by omega
      refine ⟨_, s₂, Exec.iteT (by rw [hz]; simp [h]) (Exec.block rfl), ?_, ?_, inv₂.frame⟩
      · have := inv₂.mem; rwa [e, List.take_of_length_le (by rw [hol])] at this
      · have := inv₂.hashed; rwa [show 16 * (c.len / 16) = c.msg.length by omega] at this
    · obtain ⟨t, s₃, x, hm, hh, fr⟩ := openPartial_ok c s0 s₂ ok j₂ inv₂ (by omega) hl₂
      exact ⟨_, s₃, Exec.iteF (by rw [hz]; simp [h]) x, hm, by rw [hml]; exact hh, fr⟩
  obtain ⟨t₃, s₃, x₃, hm₃, hh₃, fr₃⟩ := hpart
  obtain ⟨t₄, s₄, x₄, done⟩ := finish_done c s0 s₃ ok fin c.msg hm₃ hh₃ fr₃
  exact ⟨_, s₄, Exec.seq (Exec.block x₁) (Exec.seq x₂ (Exec.seq x₃ x₄)), done⟩

end rind.aarch64.chacha20poly1305asm

/-- info: 'rind.aarch64.chacha20poly1305asm.openTail_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.chacha20poly1305asm.openTail_ok
