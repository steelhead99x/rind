module
public import Rind.Aarch64.Asm
public import Rind.Aarch64.GhashNeonCt
public import Rind.Aarch64.GhashNeonLayout
public import Rind.S2nGcm
@[expose] public section

open VG VG.AArch64 Rind.AArch64.GhashNeon rind.aarch64.asm rind.vale rind.s2n

namespace rind.aarch64.ghashNeon

/-! `NeonTable::new` passes the high word first, each word little-endian.
The load therefore reads `swap H`. EXT swaps the words back, and SSHR
propagates the sign of the original high word to the reduction mask. -/

/-- EXT by eight bytes, taking the upper half of x and lower half of y. -/
private def ext (x y : BitVec 128) := ((y ++ x) >>> 64).extractLsb' 0 128

/-- The SHL, USHR and EXT of the repeated byte 0xe1 build the reflected
modulus for the conditional reduction, also used to isolate the carry. -/
private theorem twist (x : BitVec 128) :
    let c := ofVBytes fun _ => 0xe1
    let c₂ := VArr.d2.map2 (fun _ _ b => b <<< 57) c c
    let mask := ext (VArr.d2.map2 (fun _ _ b => b >>> 63) 0 c₂) c₂
    let h := ext x x
    let top := VArr.s4.map2 (fun w _ _ => x.extractLsb' (w * 1) w) 0 0
    let carry := VArr.d2.map2 (fun _ _ b => b >>> 63) 0 h &&& mask
    let sign := VArr.s4.map2 (fun _ _ b => b.sshiftRight 31) top top
    (VArr.d2.map2 (fun _ _ b => b <<< 1) h h ||| ext carry carry) ^^^ (mask &&& sign) =
      ghashTwist (swap x) := by
  have hc : VArr.d2.map2 (fun _ _ b => b <<< 57) (ofVBytes fun _ => 0xe1)
      (ofVBytes fun _ => 0xe1) = 0xc200000000000000c200000000000000#128 := by decide
  simp only [hc]
  have hm : ext (VArr.d2.map2 (fun _ _ b => b >>> 63) 0 0xc200000000000000c200000000000000#128)
      0xc200000000000000c200000000000000#128 = 0xc2000000000000000000000000000001#128 := by decide
  rw [hm, ghashTwist_eq]
  simp only [VArr.map2, ofVDwords, ofVWords, vdword, vword, ext, skBV, swap, lo, hi]
  by_cases hb : x.getLsbD 63 <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_append, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_extractLsb', BitVec.msb_eq_getLsbD_last] <;>
    interval_cases i <;> simp (config := { decide := true }) [hb, -BitVec.getLsbD_eq_getElem]

/-- The setup writes exactly one twisted key and clobbers only scratch vectors. -/
def InitPost (s s' : S) : Prop :=
  s'.vg.mem = s.vg.mem.write (s.vg.gpr .x0) 16
      (ghashTwist (swap (s.vg.mem.read (s.vg.gpr .x1) 16))) ∧
    Frame s s' [.v3, .v5, .v16, .v17, .v18, .v19] []

/-- The wrapper can supply the required regions for any key. -/
theorem init_pre_witness (m : Mem) : ∃ s, InitPre s ∧ s.vg.mem = m := by
  let g : VG.AArch64.State := {
    gpr := fun r => if r = .x1 then 16 else 0
    sp := 4096
    mem := m
    rd := [⟨16, 16⟩]
    wr := [⟨0, 16⟩] }
  refine ⟨⟨g, 0⟩, ?_, rfl⟩
  change InRegions [⟨16, 16⟩, ⟨0, 16⟩] 16 16 ∧ InRegions [⟨0, 16⟩] 0 16
  decide

set_option maxHeartbeats 1000000 in
theorem init_correct (s : S) (h : InitPre s) :
    ∃ s', Exec I init s [.addr (s.vg.gpr .x1), .addr (s.vg.gpr .x0)] s' ∧ InitPost s s' := by
  obtain ⟨hr, hw⟩ := h
  have run {is : List Ins} {s' : S} {t : List Leak}
      (e : execBlock I is s = some (s', t)) (p : InitPost s s') :
      ∃ out, Exec I (.block is) s t out ∧ InitPost s out := ⟨s', .block e, p⟩
  apply run
  · rw [execBlock_acc]
    a64_run [vop, Rind.AArch64.ldVecs, Rind.AArch64.stVecs, Rind.AArch64.advance,
      VArr.esize, VShiftOp.ok, VShiftOp.eval, Nat.reduceLeDiff, Bool.and_self, decide_true,
      eq_self_iff_true, ite_true, List.range_succ, List.range_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
    rfl
  · unfold InitPost
    a64_out
    rw [← twist]
    rfl

end rind.aarch64.ghashNeon

/-- info: 'rind.aarch64.ghashNeon.init_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.ghashNeon.init_correct
