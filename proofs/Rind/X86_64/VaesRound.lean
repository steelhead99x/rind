module
public import Rind.AesSbox
public import Rind.GhashSpec
public import VerifiedGarbage.TCB.X86_64.Avx512
@[expose] public section

/-!
# The x86_64 AES instruction model and Vale's AES rounds

VG and Vale lay out a state in memory order. Their S-boxes agree on all
256 bytes, their row shifts use the same indices, and VG's MixColumns'
products by 1, 2, and 3 give Vale's formula in terms of `xtime`.
The VEX and EVEX instructions use these same rounds on each lane.
-/

namespace rind.x86_64.vaes

open rind.vale

private theorem bytes_eq (f : Nat → BitVec 8) : VG.X86_64.ofBytes f = ofBytes f := by
  apply eq_of_byte_eq
  intro i hi
  rw [byte_ofBytes _ hi]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_byte _ _ hj]
  simp only [VG.X86_64.ofBytes, BitVec.getLsbD_append]
  interval_cases i <;> simp (disch := omega) only [Nat.reduceMul, ite_eq_left, ite_eq_right] <;> congr 1 <;> omega

set_option maxRecDepth 10000 in
private theorem sbox_table :
    (List.range 256).all (fun i => VG.X86_64.aesSbox (BitVec.ofNat 8 i) == sboxTree (BitVec.ofNat 8 i)) = true := by
  decide +kernel

private theorem sbox_agrees (b : BitVec 8) : VG.X86_64.aesSbox b = sbox b := by
  have hb := List.all_eq_true.mp sbox_table b.toNat (List.mem_range.mpr b.isLt)
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, beq_iff_eq, sbox_eq_tree] using hb

private theorem shift_agrees (x : BitVec 128) : VG.X86_64.aesShiftRows x = shiftRows x := by
  simp only [VG.X86_64.aesShiftRows, bytes_eq, shiftRows, VG.X86_64.byte, byte]

private theorem sub_agrees (x : BitVec 128) : VG.X86_64.aesMapBytes VG.X86_64.aesSbox x = subBytes x := by
  rw [VG.X86_64.aesMapBytes, bytes_eq, subBytes]
  congr 1
  funext i
  exact sbox_agrees _

private theorem mix_agrees (x : BitVec 128) : VG.X86_64.aesMixColumns x = mixColumns x := by
  have one (b : BitVec 8) : VG.X86_64.aesMul 0x01 b = b := by
    change 0#8 ^^^ b = b
    exact BitVec.zero_xor
  have two (b : BitVec 8) : VG.X86_64.aesMul 0x02 b = xtime b := by
    change 0#8 ^^^ xtime b = xtime b
    exact BitVec.zero_xor
  have three (b : BitVec 8) : VG.X86_64.aesMul 0x03 b = xtime b ^^^ b := by
    change (0#8 ^^^ b) ^^^ xtime b = _
    rw [BitVec.zero_xor, BitVec.xor_comm]
  rw [mixColumns_eq, fips197MixColumns, VG.X86_64.aesMixColumns, VG.X86_64.aesMixWith, bytes_eq]
  congr 1
  funext i
  simp only [one, two, three, VG.X86_64.byte, byte, BitVec.xor_assoc,
    Nat.mul_comm (i / 4) 4, Nat.add_comm (4 * (i / 4))]

/-- A middle AES round in the model used by VAES is Vale's AES round. -/
theorem aesenc_eq (x k : BitVec 128) :
    VG.X86_64.XBinOp.eval .aesenc x k = mixColumns (subBytes (shiftRows x)) ^^^ k := by
  rw [VG.X86_64.XBinOp.eval, mix_agrees, sub_agrees, shift_agrees]

/-- A final AES round in the model used by VAES is Vale's final AES round. -/
theorem aesenclast_eq (x k : BitVec 128) :
    VG.X86_64.XBinOp.eval .aesenclast x k = subBytes (shiftRows x) ^^^ k := by
  rw [VG.X86_64.XBinOp.eval, sub_agrees, shift_agrees]

/-- The shuffle with the kernels' byte-swap mask reverses each lane's bytes. -/
theorem pshufb_bswap (x : BitVec 128) :
    VG.X86_64.XBinOp.eval .pshufb x 0x000102030405060708090a0b0c0d0e0f#128 = reverseBytesQuad32 x := by
  simp only [VG.X86_64.XBinOp.eval, bytes_eq]
  apply eq_of_byte_eq
  intro i hi
  rw [byte_ofBytes _ hi]
  rw [rind.vale.byte_reverseBytes x hi]
  interval_cases i <;> rfl

/-- Adding the lane's counter step wraps in its low word. -/
theorem paddd_inc32 (x : BitVec 128) (n : Nat) :
    VG.X86_64.XBinOp.eval .paddd x (0#96 ++ BitVec.ofNat 32 n) = inc32 x n := by
  unfold inc32
  generalize BitVec.ofNat 32 n = k
  have high (i : Nat) (hi : 32 ≤ i) : (0#96 ++ k).extractLsb' i 32 = 0#32 := by
    rw [BitVec.extractLsb'_append_eq_of_le hi, BitVec.extractLsb'_zero]
  simp only [VG.X86_64.XBinOp.eval, VG.X86_64.ofDwords, VG.X86_64.dword,
    Nat.reduceMul, high _ (by decide : 32 ≤ 32), high _ (by decide : 32 ≤ 64),
    high _ (by decide : 32 ≤ 96), BitVec.add_zero, BitVec.extractLsb'_append_eq_right]
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]

end rind.x86_64.vaes

/-- info: 'rind.x86_64.vaes.aesenc_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.vaes.aesenc_eq

/-- info: 'rind.x86_64.vaes.aesenclast_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.vaes.aesenclast_eq
