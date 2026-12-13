module
-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

public import Rind.Aes
public import Rind.S2nGcm
@[expose] public section
open rind.vale rind.s2n

/-!
# AArch32 inverse AES instructions

The instruction models here follow s2n-bignum's `common/aes.ml` and
`arm/proofs/utils/aes.ml` at rind's pin (ff331f43). The kernel checks their
tables against the FIPS 197 inverse S-box and field multiplications.
-/

namespace rind.armv7

/-- `GF2_inv` in s2n-bignum's `common/aes.ml`. -/
def gf2Inv : List (BitVec 128) :=
  [0x7d0c2155631469e126d677ba7e042b17#128, 0x619953833cbbebc8b0f52aae4d3be0a0#128,
   0xef9cc9939f7ae52d0d4ab519a97f5160#128, 0x5fec8027591012b131c7078833a8dd1f#128,
   0xf45acd78fec0db9a2079d2c64b3e56fc#128, 0x1bbe18aa0e62b76f89c5291d711af147#128,
   0x6edf751ce837f9e28535ade72274ac96#128, 0x73e6b4f0cecff297eadc674f4111913a#128,
   0x6b8a130103bdafc1020f3fca8f1e2cd0#128, 0x0645b3b80558e4f70ad3bc8c00abd890#128,
   0x849d8da75746155edab9edfd5048706c#128, 0x92b6655dcc5ca4d41698688664f6f872#128,
   0x25d18b6d49a25b76b224d92866a12e08#128, 0x4ec3fa420b954cee3d23c2a632947b54#128,
   0xcbe9dec444438e3487ff2f9b8239e37c#128, 0xfbd7f3819ea340bf38a53630d56a0952#128]

/-- `FFmul_09` in s2n-bignum's `common/aes.ml`. -/
def ffmulTable09 : List (BitVec 128) :=
  [0x464f545d626b70790e071c152a233831#128, 0xd6dfc4cdf2fbe0e99e978c85bab3a8a1#128,
   0x7d746f6659504b42353c272e1118030a#128, 0xede4fff6c9c0dbd2a5acb7be8188939a#128,
   0x3039222b141d060f78716a635c554e47#128, 0xa0a9b2bb848d969fe8e1faf3ccc5ded7#128,
   0x0b0219102f263d34434a5158676e757c#128, 0x9b928980bfb6ada4d3dac1c8f7fee5ec#128,
   0xaaa3b8b18e879c95e2ebf0f9c6cfd4dd#128, 0x3a3328211e170c05727b6069565f444d#128,
   0x9198838ab5bca7aed9d0cbc2fdf4efe6#128, 0x0108131a252c373e49405b526d647f76#128,
   0xdcd5cec7f8f1eae3949d868fb0b9a2ab#128, 0x4c455e5768617a73040d161f2029323b#128,
   0xe7eef5fcc3cad1d8afa6bdb48b829990#128, 0x777e656c535a41483f362d241b120900#128]

/-- `FFmul_0B` in s2n-bignum's `common/aes.ml`. -/
def ffmulTable0B : List (BitVec 128) :=
  [0xa3a8b5be8f849992fbf0ede6d7dcc1ca#128, 0x1318050e3f3429224b405d56676c717a#128,
   0xd8d3cec5f4ffe2e9808b969daca7bab1#128, 0x68637e75444f5259303b262d1c170a01#128,
   0x555e434879726f640d061b10212a373c#128, 0xe5eef3f8c9c2dfd4bdb6aba0919a878c#128,
   0x2e2538330209141f767d606b5a514c47#128, 0x9e958883b2b9a4afc6cdd0dbeae1fcf7#128,
   0x545f424978736e650c071a11202b363d#128, 0xe4eff2f9c8c3ded5bcb7aaa1909b868d#128,
   0x2f2439320308151e777c616a5b504d46#128, 0x9f948982b3b8a5aec7ccd1daebe0fdf6#128,
   0xa2a9b4bf8e859893faf1ece7d6ddc0cb#128, 0x1219040f3e3528234a415c57666d707b#128,
   0xd9d2cfc4f5fee3e8818a979cada6bbb0#128, 0x69627f74454e5358313a272c1d160b00#128]

/-- `FFmul_0D` in s2n-bignum's `common/aes.ml`. -/
def ffmulTable0D : List (BitVec 128) :=
  [0x979a8d80a3aeb9b4fff2e5e8cbc6d1dc#128, 0x474a5d50737e69642f2235381b16010c#128,
   0x2c21363b1815020f44495e53707d6a67#128, 0xfcf1e6ebc8c5d2df94998e83a0adbab7#128,
   0xfaf7e0edcec3d4d9929f8885a6abbcb1#128, 0x2a27303d1e130409424f5855767b6c61#128,
   0x414c5b5675786f622924333e1d10070a#128, 0x919c8b86a5a8bfb2f9f4e3eecdc0d7da#128,
   0x4d40575a7974636e25283f32111c0b06#128, 0x9d90878aa9a4b3bef5f8efe2c1ccdbd6#128,
   0xf6fbece1c2cfd8d59e938489aaa7b0bd#128, 0x262b3c31121f08054e4354597a77606d#128,
   0x202d3a3714190e034845525f7c71666b#128, 0xf0fdeae7c4c9ded39895828faca1b6bb#128,
   0x9b96818cafa2b5b8f3fee9e4c7caddd0#128, 0x4b46515c7f726568232e3934171a0d00#128]

/-- `FFmul_0E` in s2n-bignum's `common/aes.ml`. -/
def ffmulTable0E : List (BitVec 128) :=
  [0x8d83919fb5bba9a7fdf3e1efc5cbd9d7#128, 0x6d63717f555b49471d13010f252b3937#128,
   0x56584a446e60727c26283a341e10020c#128, 0xb6b8aaa48e80929cc6c8dad4fef0e2ec#128,
   0x202e3c321816040a505e4c426866747a#128, 0xc0cedcd2f8f6e4eab0beaca28886949a#128,
   0xfbf5e7e9c3cddfd18b859799b3bdafa1#128, 0x1b150709232d3f316b657779535d4f41#128,
   0xccc2d0def4fae8e6bcb2a0ae848a9896#128, 0x2c22303e141a08065c52404e646a7876#128,
   0x17190b052f21333d67697b755f51434d#128, 0xf7f9ebe5cfc1d3dd87899b95bfb1a3ad#128,
   0x616f7d735957454b111f0d032927353b#128, 0x818f9d93b9b7a5abf1ffede3c9c7d5db#128,
   0xbab4a6a8828c9e90cac4d6d8f2fceee0#128, 0x5a544648626c7e702a243638121c0e00#128]

/-- `aes_inv_shift_rows`. -/
def aesInvShiftRows (op : BitVec 128) : BitVec 128 :=
  wordJoinList16x8 ([24, 48, 72, 96, 120, 16, 40, 64, 88, 112, 8, 32, 56, 80, 104, 0].map fun p => op.extractLsb' p 8)

def ffmul09 := ffmul (wordJoinList16x128 ffmulTable09)
def ffmul0B := ffmul (wordJoinList16x128 ffmulTable0B)
def ffmul0D := ffmul (wordJoinList16x128 ffmulTable0D)
def ffmul0E := ffmul (wordJoinList16x128 ffmulTable0E)

/-- `aes_inv_mix_word`. -/
def aesInvMixWord (op : BitVec 128) (a b c d : Nat) : BitVec 8 :=
  ffmul0E (op.extractLsb' a 8) ^^^ (ffmul0B (op.extractLsb' b 8) ^^^
    (ffmul0D (op.extractLsb' c 8) ^^^ ffmul09 (op.extractLsb' d 8)))

/-- `aesd`: the key XORed in, then `InvShiftRows` and `InvSubBytes`. -/
def aesd (d n : Quad32) : Quad32 :=
  aesSubBytes (wordJoinList16x128 gf2Inv) (aesInvShiftRows (d ^^^ n))

/-- `aesimc`: `aes_inv_mix_columns`. -/
def aesimc (op : Quad32) : Quad32 :=
  wordJoinList16x8
    [aesInvMixWord op 120 96 104 112, aesInvMixWord op 112 120 96 104, aesInvMixWord op 104 112 120 96,
     aesInvMixWord op 96 104 112 120, aesInvMixWord op 88 64 72 80, aesInvMixWord op 80 88 64 72,
     aesInvMixWord op 72 80 88 64, aesInvMixWord op 64 72 80 88, aesInvMixWord op 56 32 40 48,
     aesInvMixWord op 48 56 32 40, aesInvMixWord op 40 48 56 32, aesInvMixWord op 32 40 48 56,
     aesInvMixWord op 24 0 8 16, aesInvMixWord op 16 24 0 8, aesInvMixWord op 8 16 24 0, aesInvMixWord op 0 8 16 24]

private def invAffine (b : BitVec 8) : BitVec 8 :=
  b.rotateLeft 1 ^^^ b.rotateLeft 3 ^^^ b.rotateLeft 6 ^^^ 0x05

private theorem invAffine_affine (x : BitVec 8) :
    invAffine (x ^^^ x.rotateLeft 1 ^^^ x.rotateLeft 2 ^^^ x.rotateLeft 3 ^^^ x.rotateLeft 4 ^^^ 0x63) = x := by
  unfold invAffine
  bv_decide

-- The forward S-box proof has already checked the field inverse on every
-- byte. Undo its affine transformation to use those same checked values.
private theorem invSbox_eq_tree (b : BitVec 8) :
    invSbox b = invAffine (sboxTree (invAffine b)) := by
  rw [← sbox_eq_tree, sbox_eq, invSbox_eq, fips197InvSbox, fips197Sbox, invAffine_affine]
  rfl

private def inverseTablesAgree (n : Nat) : Bool :=
  let b := BitVec.ofNat 8 n
  aesSubByte (wordJoinList16x128 gf2Inv) b == invAffine (sboxTree (invAffine b)) &&
    ffmul09 b == gfMul b 0x09 && ffmul0B b == gfMul b 0x0b &&
    ffmul0D b == gfMul b 0x0d && ffmul0E b == gfMul b 0x0e

set_option maxRecDepth 20000 in
private theorem inverseTablesAgree_all : (List.range 256).all inverseTablesAgree = true := by decide +kernel

private theorem inverseTablesAgree_of (b : BitVec 8) :
    aesSubByte (wordJoinList16x128 gf2Inv) b = invSbox b ∧
      ffmul09 b = gfMul b 0x09 ∧ ffmul0B b = gfMul b 0x0b ∧
      ffmul0D b = gfMul b 0x0d ∧ ffmul0E b = gfMul b 0x0e := by
  have h := List.all_eq_true.mp inverseTablesAgree_all b.toNat (List.mem_range.mpr b.isLt)
  simpa only [inverseTablesAgree, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.and_eq_true,
    beq_iff_eq, invSbox_eq_tree, and_assoc] using h

private theorem aesInvShiftRows_eq (s : Quad32) : aesInvShiftRows s = invShiftRows s := by
  apply eq_of_byte_eq; intro i hi
  rw [aesInvShiftRows, byte_wordJoinList16x8 _ hi, byte_invShiftRows _ hi]
  interval_cases i <;> rfl

theorem aesd_eq (d n : Quad32) : aesd d n = invShiftRows (invSubBytes (d ^^^ n)) := by
  rw [← invSubBytes_invShiftRows, aesd, aesInvShiftRows_eq]
  apply eq_of_byte_eq; intro i hi
  rw [aesSubBytes, byte_wordJoinList16x8 _ hi, byte_invSubBytes _ hi,
    getElem!_range_map _ (by omega), show 15 - (15 - i) = i by omega, aesSubBytesSelect,
    (inverseTablesAgree_of _).1, byte, Nat.mul_comm]

private theorem aesInvMixWord_eq (x : Quad32) (a b c d : Nat) :
    aesInvMixWord x a b c d =
      gfMul (x.extractLsb' a 8) 0x0e ^^^ gfMul (x.extractLsb' b 8) 0x0b ^^^
        gfMul (x.extractLsb' c 8) 0x0d ^^^ gfMul (x.extractLsb' d 8) 0x09 := by
  rw [aesInvMixWord, (inverseTablesAgree_of _).2.2.2.2, (inverseTablesAgree_of _).2.2.1,
    (inverseTablesAgree_of _).2.2.2.1, (inverseTablesAgree_of _).2.1]
  ac_rfl

theorem aesimc_eq (s : Quad32) : aesimc s = invMixColumns s := by
  rw [invMixColumns_eq]
  apply eq_of_byte_eq; intro i hi
  rw [aesimc, byte_wordJoinList16x8 _ hi, fips197InvMixColumns, byte_ofBytes _ hi]
  interval_cases i <;> simp only [List.getElem!_cons_succ, List.getElem!_cons_zero, aesInvMixWord_eq] <;> rfl

end rind.armv7
