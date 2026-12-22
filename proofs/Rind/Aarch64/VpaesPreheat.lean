module
public import Rind.Aarch64.Vpaes
@[expose] public section

/-! The three preheats read the same VPAES_CONSTS symbol, each through
a different set of ADRP/ADD pairs. The table is public and read-only. -/

open VG VG.AArch64 Rind.AArch64.Vpaes rind.aarch64.asm

namespace rind.aarch64.vpaes

set_option maxRecDepth 8000

private theorem Constants.read {s : S} (h : Constants s) (off : Addr) (ho : off.toNat ≤ 736) :
    InRegions (s.vg.rd ++ s.vg.wr) (s.vg.syms consts + off) 16 := by
  simpa using InRegions.sub h.readable off.toNat 16 (by omega)

private theorem Constants.get {s : S} (h : Constants s) (off : Addr)
    (ho : off.toNat ≤ 736) (hm : off.toNat % 16 = 0) :
    s.vg.mem.read (s.vg.syms consts + off) 16 = rows[off.toNat / 16]! := by
  have he : 16 * (off.toNat / 16) = off.toNat := by omega
  simpa only [he, BitVec.ofNat_toNat, BitVec.setWidth_eq] using h.row (off.toNat / 16) (by omega)

/-- The addresses touched by a preheat, as row indices from the public base. -/
def loads (s : S) (is : List Nat) :=
  is.map fun i => Leak.addr (s.vg.syms consts + BitVec.ofNat 64 (16 * i))

/-- The mask, inverse, input, final-round, and MixColumns tables. -/
structure EncTables (s : S) : Prop where
  mask : s.vg.v .v17 = splat 15
  inv : s.vg.v .v18 = rows[12]!
  scale : s.vg.v .v19 = rows[13]!
  ipt0 : s.vg.v .v20 = rows[14]!
  ipt1 : s.vg.v .v21 = rows[15]!
  sbou : s.vg.v .v22 = rows[16]!
  sbot : s.vg.v .v23 = rows[17]!
  sb1t : s.vg.v .v24 = rows[18]!
  sb1u : s.vg.v .v25 = rows[19]!
  sb2t : s.vg.v .v26 = rows[20]!
  sb2u : s.vg.v .v27 = rows[21]!

/-- The inverse cipher substitutes four pairs of inverse MixColumns
tables for the two pairs used by the forward direction. -/
structure DecTables (s : S) : Prop where
  mask : s.vg.v .v17 = splat 15
  inv : s.vg.v .v18 = rows[12]!
  scale : s.vg.v .v19 = rows[13]!
  dipt0 : s.vg.v .v20 = rows[22]!
  dipt1 : s.vg.v .v21 = rows[23]!
  dsbo0 : s.vg.v .v22 = rows[24]!
  dsbo1 : s.vg.v .v23 = rows[25]!
  dsb90 : s.vg.v .v24 = rows[26]!
  dsb91 : s.vg.v .v25 = rows[27]!
  dsbd0 : s.vg.v .v26 = rows[28]!
  dsbd1 : s.vg.v .v27 = rows[29]!
  dsbb0 : s.vg.v .v28 = rows[30]!
  dsbb1 : s.vg.v .v29 = rows[31]!
  dsbe0 : s.vg.v .v30 = rows[32]!
  dsbe1 : s.vg.v .v31 = rows[33]!

/-- In addition to the substitution tables the schedule uses the
MixColumns permutation and the tables for mangling decryption keys. -/
structure KeyTables (s : S) : Prop extends Tables s where
  mc : s.vg.v .v9 = rows[0]!
  ipt0 : s.vg.v .v20 = rows[14]!
  ipt1 : s.vg.v .v21 = rows[15]!
  dksd0 : s.vg.v .v24 = rows[34]!
  dksd1 : s.vg.v .v25 = rows[35]!
  dksb0 : s.vg.v .v26 = rows[36]!
  dksb1 : s.vg.v .v27 = rows[37]!
  dkse0 : s.vg.v .v28 = rows[38]!
  dkse1 : s.vg.v .v29 = rows[39]!
  dks90 : s.vg.v .v30 = rows[40]!
  dks91 : s.vg.v .v31 = rows[41]!

set_option maxHeartbeats 1500000 in
theorem encryptPreheat_correct (s : S) (h : Constants s) :
    ∃ u, execBlock I encryptPreheat s = some (u, loads s [12,13,14,15,16,17,18,19,20,21]) ∧
      EncTables u ∧ u.vg.mem = s.vg.mem ∧
      Frame s u [.v17,.v18,.v19,.v20,.v21,.v22,.v23,.v24,.v25,.v26,.v27] [.x10] := by
  apply ex_of_eq
  · rw [execBlock_acc, encryptPreheat]
    a64_run [Rind.AArch64.ldVecs, Rind.AArch64.advance, Nat.reduceLeDiff, VReg.succ,
      eq_self_iff_true, ite_true, VG.AArch64.State.load, BitVec.add_assoc, h.read, h.get]
    rfl
  · rfl
  · constructor
    · constructor <;> a64_out
    · a64_out

set_option maxHeartbeats 2000000 in
theorem decryptPreheat_correct (s : S) (h : Constants s) :
    ∃ u, execBlock I decryptPreheat s = some (u, loads s [12,13,22,23,24,25,26,27,28,29,30,31,32,33]) ∧
      DecTables u ∧ u.vg.mem = s.vg.mem ∧
      Frame s u [.v17,.v18,.v19,.v20,.v21,.v22,.v23,.v24,.v25,.v26,.v27,.v28,.v29,.v30,.v31]
        [.x10,.x11] := by
  apply ex_of_eq
  · rw [execBlock_acc, decryptPreheat]
    a64_run [Rind.AArch64.ldVecs, Rind.AArch64.advance, Nat.reduceLeDiff, VReg.succ,
      eq_self_iff_true, ite_true, VG.AArch64.State.load, BitVec.add_assoc, h.read, h.get]
    rfl
  · rfl
  · constructor
    · constructor <;> a64_out
    · a64_out

set_option maxHeartbeats 2500000 in
theorem keyPreheat_correct (s : S) (h : Constants s) :
    ∃ u, execBlock I keyPreheat s = some (u, loads s [12,13,14,15,18,19,34,35,36,37,38,39,40,41,42,0]) ∧
      KeyTables u ∧ u.vg.v .v8 = rcon 0 ∧ u.vg.mem = s.vg.mem ∧
      Frame s u [.v8,.v9,.v16,.v17,.v18,.v19,.v20,.v21,.v22,.v23,.v24,.v25,.v26,.v27,.v28,.v29,.v30,.v31]
        [.x10,.x11] := by
  have h0 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.syms consts) 16 := by simpa using h.read 0 (by decide)
  have m0 : s.vg.mem.read (s.vg.syms consts) 16 = rows[0]! := by simpa using h.row 0 (by decide)
  apply ex_of_eq
  · rw [execBlock_acc, keyPreheat]
    a64_run [Rind.AArch64.ldVecs, Rind.AArch64.advance, Nat.reduceLeDiff, VReg.succ,
      eq_self_iff_true, ite_true, VG.AArch64.State.load, BitVec.add_assoc, h.read, h.get, h0, m0]
    rfl
  · rfl
  · constructor
    · constructor
      · constructor <;> a64_out
      all_goals a64_out
    · a64_out

open rind.aarch64.taint in
/-- Even for different table contents, a common symbol address suffices.
Only x10 and, for the key and inverse helpers, x11 become public. -/
theorem preheat_constant_time :
    ∀ code ∈ [keyPreheat, encryptPreheat, decryptPreheat],
      ConstantTime I (fun _ => True) (Agree [consts] ⟨0, false⟩) (.block code) := by
  intro code hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · apply constantTime_of_check (a' := ⟨2^10 + 2^11, false⟩); decide +kernel
  · apply constantTime_of_check (a' := ⟨2^10, false⟩); decide +kernel
  · apply constantTime_of_check (a' := ⟨2^10 + 2^11, false⟩); decide +kernel

end rind.aarch64.vpaes

/-- info: 'rind.aarch64.vpaes.encryptPreheat_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.encryptPreheat_correct

/-- info: 'rind.aarch64.vpaes.decryptPreheat_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.decryptPreheat_correct

/-- info: 'rind.aarch64.vpaes.keyPreheat_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.keyPreheat_correct

/-- info: 'rind.aarch64.vpaes.preheat_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.preheat_constant_time
