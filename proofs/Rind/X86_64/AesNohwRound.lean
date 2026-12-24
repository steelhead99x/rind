module
public import Rind.X86_64.AesNohw
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale
set_option linter.dupNamespace false

/-! # The bitsliced AES's round steps on a lane's two blocks

Each step of a round on a lane is that step of FIPS 197 on both its blocks.
-/

namespace rind.x86_64.low.x86_64.aes_nohw
open rind.x86_64.aes.low.x86_64.aes_nohw

/-- Block `i` of a lane's planes. -/
def planeBlock (a : Lane) (i : Nat) : Quad32 := ofBytes fun k => planeByte a (pos k i)

/-- Block `i` of a lane's words, before they are planes. -/
def wordBlock (a : Lane) (i : Nat) : Quad32 :=
  mkfour a.val[i]!.bv a.val[2 + i]!.bv a.val[4 + i]!.bv a.val[6 + i]!.bv

theorem byte_planeBlock (a : Lane) (i : Nat) {k : Nat} (hk : k < 16) :
    byte (planeBlock a i) k = planeByte a (pos k i) := byte_ofBytes _ hk

theorem byte_wordBlock (a : Lane) (i : Nat) {k : Nat} (hk : k < 16) :
    byte (wordBlock a i) k = wbyte a.val[2 * (k / 4) + i]!.bv (k % 4) := by
  rw [wordBlock, byte_mkfour _ _ _ _ hk]
  by_cases h1 : k < 4
  · rw [ite_eq_left h1, show 2 * (k / 4) + i = i by omega]
  by_cases h2 : k < 8
  · rw [ite_eq_right h1, ite_eq_left h2, show 2 * (k / 4) + i = 2 + i by omega]
  by_cases h3 : k < 12
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, show 2 * (k / 4) + i = 4 + i by omega]
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, show 2 * (k / 4) + i = 6 + i by omega]

theorem transpose_block (a : Lane) :
    transpose a ⦃ r => (∀ i < 2, planeBlock r i = wordBlock a i) ∧ ∀ i < 2, wordBlock r i = planeBlock a i ⦄ := by
  apply WP.spec_mono (transpose_spec a)
  rintro r ⟨h, h'⟩
  constructor <;> intro i hi <;> apply eq_of_byte_eq <;> intro k hk
  · rw [byte_planeBlock _ _ hk, byte_wordBlock _ _ hk, ← h _ (by omega) _ (by omega), pos, Nat.add_assoc]
  · rw [byte_planeBlock _ _ hk, byte_wordBlock _ _ hk, h' _ (by omega) _ (by omega), pos, Nat.add_assoc]

theorem add_round_key_block (a k : Lane) :
    add_round_key a k ⦃ r => ∀ i < 2, planeBlock r i = planeBlock a i ^^^ planeBlock k i ⦄ := by
  apply WP.spec_mono (add_round_key_spec a k)
  intro r hr i hi
  apply eq_of_byte_eq; intro j hj
  rw [byte_xor, byte_planeBlock _ _ hj, byte_planeBlock _ _ hj, byte_planeBlock _ _ hj, hr _ (pos_lt hj hi)]

theorem sub_bytes_block (a : Lane) : sub_bytes a ⦃ r => ∀ i < 2, planeBlock r i = subBytes (planeBlock a i) ⦄ := by
  apply WP.spec_mono (sub_bytes_spec a)
  intro r hr i hi
  apply eq_of_byte_eq; intro k hk
  rw [byte_planeBlock _ _ hk, byte_subBytes _ hk, byte_planeBlock _ _ hk, hr _ (pos_lt hk hi)]

theorem inv_sub_bytes_block (a : Lane) :
    inv_sub_bytes a ⦃ r => ∀ i < 2, planeBlock r i = invSubBytes (planeBlock a i) ⦄ := by
  apply WP.spec_mono (inv_sub_bytes_spec a)
  intro r hr i hi
  apply eq_of_byte_eq; intro k hk
  rw [byte_planeBlock _ _ hk, byte_invSubBytes _ hk, byte_planeBlock _ _ hk, hr _ (pos_lt hk hi)]

theorem shift_rows_block (a : Lane) : shift_rows a ⦃ r => ∀ i < 2, planeBlock r i = shiftRows (planeBlock a i) ⦄ := by
  apply WP.spec_mono (shift_rows_spec a)
  intro r hr i hi
  apply eq_of_byte_eq; intro k hk
  rw [byte_planeBlock _ _ hk, byte_shiftRows _ hk, byte_planeBlock _ _ (by omega), hr k hk i hi]

theorem inv_shift_rows_block (a : Lane) :
    inv_shift_rows a ⦃ r => ∀ i < 2, planeBlock r i = invShiftRows (planeBlock a i) ⦄ := by
  apply WP.spec_mono (inv_shift_rows_spec a)
  intro r hr i hi
  apply eq_of_byte_eq; intro k hk
  rw [byte_planeBlock _ _ hk, byte_invShiftRows _ hk, byte_planeBlock _ _ (by omega), hr k hk i hi]

/-- The byte `n` rows below is `8 * n` positions on. -/
private theorem pos_row {k n i : Nat} (hn : n < 4) (hk : k < 16) (hi : i < 2) :
    (pos k i + 8 * n) % 32 = pos (row k n) i := by
  have : ∀ n < 4, ∀ k < 16, ∀ i < 2, (pos k i + 8 * n) % 32 = pos (row k n) i := by decide
  exact this n hn k hk i hi

theorem mix_columns_block (a : Lane) :
    mix_columns a ⦃ r => ∀ i < 2, planeBlock r i = mixColumns (planeBlock a i) ⦄ := by
  apply WP.spec_mono (mix_columns_spec a)
  intro r hr i hi
  apply eq_of_byte_eq; intro k hk
  rw [byte_planeBlock _ _ hk, mix_byte _ hk, byte_planeBlock _ _ hk, byte_planeBlock _ _ (row_lt hk 1),
    byte_planeBlock _ _ (row_lt hk 2), byte_planeBlock _ _ (row_lt hk 3), hr _ (pos_lt hk hi),
    ← pos_row (n := 1) (by decide) hk hi, ← pos_row (n := 2) (by decide) hk hi, ← pos_row (n := 3) (by decide) hk hi]

theorem inv_mix_columns_block (a : Lane) :
    inv_mix_columns a ⦃ r => ∀ i < 2, planeBlock r i = invMixColumns (planeBlock a i) ⦄ := by
  apply WP.spec_mono (inv_mix_columns_spec a)
  intro r hr i hi
  have pre : ∀ k < 16, byte (preMix (planeBlock a i)) k = preMixByte a (pos k i) := by
    intro k hk
    rw [preMix_byte _ hk, byte_planeBlock _ _ hk, byte_planeBlock _ _ (row_lt hk 2), preMixByte, ← pos_row (n := 2) (by decide) hk hi]
  rw [← mix_preMix]
  apply eq_of_byte_eq; intro k hk
  rw [byte_planeBlock _ _ hk, mix_byte _ hk, pre k hk, pre _ (row_lt hk 1), pre _ (row_lt hk 2), pre _ (row_lt hk 3),
    hr _ (pos_lt hk hi), ← pos_row (n := 1) (by decide) hk hi, ← pos_row (n := 2) (by decide) hk hi, ← pos_row (n := 3) (by decide) hk hi]

end rind.x86_64.low.x86_64.aes_nohw
