module
public import Rind.Aes
import Rind.AesSbox
public section

/-! # The equivalent inverse cipher is the inverse of Vale's AES -/

namespace rind.vale

private theorem invSbox_sbox (b : BitVec 8) : invSbox (sbox b) = b := by
  rw [invSbox_eq_invAffine, sbox_eq_tree, sbox_eq_tree]
  have all : ∀ i : Fin 256, let x := BitVec.ofNat 8 i.val
      invAffine (sboxTree (invAffine (sboxTree x))) = x := by decide +kernel
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using all ⟨b.toNat, b.isLt⟩


theorem invSubBytes_subBytes (x : Quad32) : invSubBytes (subBytes x) = x := by
  apply eq_of_byte_eq
  intro i hi
  rw [byte_invSubBytes _ hi, byte_subBytes _ hi, invSbox_sbox]

theorem invShiftRows_shiftRows (x : Quad32) : invShiftRows (shiftRows x) = x := by
  apply eq_of_byte_eq
  intro i hi
  rw [byte_invShiftRows _ hi, byte_shiftRows _ (by omega)]
  congr 1
  omega

/-- The byte `n` rows below byte `k`, in the same column. -/
@[expose] def row (k n : Nat) := k / 4 * 4 + (k % 4 + n) % 4
theorem row_lt {k : Nat} (hk : k < 16) (n : Nat) : row k n < 16 := by unfold row; omega

/-- The square of MixColumns adds four times the difference with the
opposite byte. Applying that transformation twice cancels it. -/
@[expose] def preMix (a : Quad32) : Quad32 :=
  ofBytes fun k => byte a k ^^^ xtime (xtime (byte a k ^^^ byte a (row k 2)))
theorem mix_byte (a : Quad32) {k : Nat} (hk : k < 16) :
    byte (mixColumns a) k = xtime (byte a k) ^^^ xtime (byte a (row k 1)) ^^^
      byte a (row k 1) ^^^ byte a (row k 2) ^^^ byte a (row k 3) := by
  rw [mixColumns_eq, fips197MixColumns, byte_ofBytes _ hk]
  change xtime (byte a (row k 0)) ^^^ _ ^^^ _ ^^^ _ ^^^ _ = _
  rw [show row k 0 = k by unfold row; omega]
  rfl
theorem preMix_byte (a : Quad32) {k : Nat} (hk : k < 16) :
    byte (preMix a) k = byte a k ^^^ xtime (xtime (byte a k ^^^ byte a (row k 2))) :=
  byte_ofBytes _ hk
/-- `preMix` and then MixColumns is InvMixColumns, as bsaes computes it. -/
theorem mix_preMix (a : Quad32) : mixColumns (preMix a) = invMixColumns a := by
  apply eq_of_byte_eq; intro k hk
  rw [mix_byte _ hk, preMix_byte _ hk, preMix_byte _ (row_lt hk 1),
    preMix_byte _ (row_lt hk 2), preMix_byte _ (row_lt hk 3), invMixColumns_eq,
    fips197InvMixColumns, byte_ofBytes _ hk]
  rw [show row (row k 1) 2 = row k 3 by unfold row; omega,
      show row (row k 2) 2 = k by unfold row; omega,
      show row (row k 3) 2 = row k 1 by unfold row; omega]
  simp only [row, show k / 4 * 4 + (k % 4 + 0) % 4 = k by omega, gfMul,
    show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide, List.foldl_cons, List.foldl_nil, xtime]
  bv_decide

private theorem mix_twice (a : Quad32) : mixColumns (mixColumns a) = preMix a := by
  apply eq_of_byte_eq
  intro i hi
  rw [preMix_byte _ hi, mixColumns_eq]
  simp (disch := omega) only [fips197MixColumns, byte_ofBytes]
  have square (a b c d : BitVec 8) :
      xtime (xtime a ^^^ xtime b ^^^ b ^^^ c ^^^ d) ^^^
      xtime (xtime b ^^^ xtime c ^^^ c ^^^ d ^^^ a) ^^^
      (xtime b ^^^ xtime c ^^^ c ^^^ d ^^^ a) ^^^
      (xtime c ^^^ xtime d ^^^ d ^^^ a ^^^ b) ^^^
      (xtime d ^^^ xtime a ^^^ a ^^^ b ^^^ c) = a ^^^ xtime (xtime (a ^^^ c)) := by
    unfold xtime
    bv_decide
  interval_cases i <;> apply square

theorem invMixColumns_mixColumns (x : Quad32) : invMixColumns (mixColumns x) = x := by
  rw [← mix_preMix, ← mix_twice, mix_twice (mixColumns (mixColumns x)), mix_twice]
  apply eq_of_byte_eq
  intro i hi
  rw [preMix_byte _ hi, preMix_byte _ hi, preMix_byte _ (row_lt hi 2),
    show row (row i 2) 2 = i by unfold row; omega]
  unfold xtime
  bv_decide

private theorem cancelRounds (ks : List Quad32) (x : Quad32) :
    ks.reverse.foldl invRound (ks.foldl evalRound x) = x := by
  induction ks generalizing x with
  | nil => rfl
  | cons k ks ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih (evalRound x k)]
    rw [invRound, evalRound, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero,
      invMixColumns_mixColumns, invShiftRows_shiftRows, invSubBytes_subBytes]

/-- The equivalent inverse schedule undoes Vale's encryption for all three key sizes. -/
theorem aesDecrypt_aesEncrypt (alg : Algorithm) (key : List (BitVec 32)) (x : Quad32) :
    aesDecrypt alg key (aesEncrypt alg key x) = x := by
  have len : (keyToRoundKeys alg key).length = nr alg + 1 := by simp [keyToRoundKeys_eq]
  rw [aesDecrypt, aesEncrypt, eqInvCipher_forward_keys _ _ _ len, evalCipher,
    BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, invShiftRows_shiftRows,
    invSubBytes_subBytes, evalRounds_foldl _ _ (by omega), List.drop_take,
    cancelRounds, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- On a finite block space, a left inverse also gives the right inverse. -/
theorem aesEncrypt_aesDecrypt (alg : Algorithm) (key : List (BitVec 32)) (x : Quad32) :
    aesEncrypt alg key (aesDecrypt alg key x) = x := by
  let : Finite Quad32 := Finite.of_injective (fun b : Quad32 => b.toFin)
    (fun _ _ h => BitVec.toFin_inj.mp h)
  have h : Function.LeftInverse (aesDecrypt alg key) (aesEncrypt alg key) :=
    aesDecrypt_aesEncrypt alg key
  obtain ⟨b, rfl⟩ := Finite.surjective_of_injective h.injective x
  rw [aesDecrypt_aesEncrypt]

end rind.vale
