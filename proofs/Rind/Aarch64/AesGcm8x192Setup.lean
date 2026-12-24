module
public import Rind.Aarch64.AesGcm8x192MainLoop
@[expose] public section

open VG VG.AArch64 VG.VectorCrypto Rind.AArch64 rind.aarch64.asm rind.vale rind.simd rind.s2n

namespace rind.aarch64.gcm8x192

set_option linter.unusedSimpArgs false

/-!
# AES-192-GCM before and after the main loop

Both prologues prepare eight blocks of keystream, still missing the last
round key. If there are more than eight blocks the first group takes that
keystream, setting up the main loop. Its last group of ciphertext is still
to be hashed. The prepretail hashes it while preparing eight blocks of
keystream for the tail, the same state as the short path.
-/

/-- The number of complete groups before the one to eight blocks of tail. -/
def groups (n : Nat) := (n - 1) / 8

theorem tail_range {n : Nat} (hn : 0 < n) : 8 * groups n < n ∧ n ≤ 8 * groups n + 8 := by
  unfold groups; omega

theorem bytes_of_bits {n : Nat} (hn : n < 2 ^ 57) :
    BitVec.ofNat 64 (128 * n) >>> 3 = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem group_bytes {n : Nat} (hn : 0 < n) (hb : n < 2 ^ 57) :
    (BitVec.ofNat 64 (16 * n) - 1#64) &&& bitMask 57 57 = BitVec.ofNat 64 (128 * groups n) := by
  have mask (x : BitVec 64) : x &&& bitMask 57 57 = (x >>> 7) <<< 7 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h7 : (bitMask 57 57).getLsbD i = decide (7 ≤ i) := by interval_cases i <;> rfl
    rw [BitVec.getLsbD_and, h7, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h : 7 ≤ i
    · simp [h, hi, show 7 + (i - 7) = i by omega]
    · simp [h]
  rw [mask]
  apply BitVec.eq_of_toNat_eq
  simp only [groups, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

/-- Eight streams up to the last key addition, along with the next counter. -/
structure Streams (s : S) (nonce : BitVec 96) (c : Nat) (k : Nat → BitVec 128) : Prop where
  lanes : ∀ i < 8, s.vg.v (ctrReg i) = aesRounds192 (ctrLane nonce (c + i)) k
  last : s.vg.v .v26 = k 12
  next : s.vg.v .v30 = VRevOp.rev32b.eval (ctrLane nonce (c + 8))
  inc : s.vg.v .v31 = ctrInc

/-- Inputs read after the frame is set up. -/
structure Initial (s : S) (n : Nat) (nonce : BitVec 96) (c : Nat) (k : Nat → BitVec 128)
    (tag : BitVec 128) : Prop where
  pos : 0 < n
  bound : n < 2 ^ 57
  bits : s.vg.gpr .x1 = BitVec.ofNat 64 (128 * n)
  bytes : s.vg.gpr .x9 = BitVec.ofNat 64 (16 * n)
  keys : ∀ i < 13, s.vg.mem.read (s.vg.gpr .x11 + BitVec.ofNat 64 (16 * i)) 16 = k i
  rkeys : ∀ i < 13, InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x11 + BitVec.ofNat 64 (16 * i)) 16
  ctr : s.vg.mem.read (s.vg.gpr .x16) 16 = ctrLane nonce c
  rctr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x16) 16
  xi : s.vg.mem.read (s.vg.gpr .x3) 16 = reverseBytesQuad32 tag
  rxi : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x3) 16

/-- Both paths compare the current pointer to the start of the tail. -/
def atTail (s : S) : Prop :=
  s.vg.c = decide ((s.vg.gpr .x5).toNat ≤ (s.vg.gpr .x0).toNat)

theorem carry_cmp (x y : BitVec 64) : carry x (~~~y) true = decide (y.toNat ≤ x.toNat) := by
  simp only [carry, BitVec.toNat_not, Bool.toNat_true, decide_eq_decide]
  omega

/-- All vector registers are scratch inside the saved frame. -/
def vectors : List VReg := .v31 :: clobbered

end rind.aarch64.gcm8x192
