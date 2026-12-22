module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Avx2.Mixing
public import Rind.Argon2Avx2.Rounds
public import Rind.Argon2.Permutation
@[expose] public section
open Aeneas Aeneas.Std Result rind.Loop rind.simd

namespace Rind.Argon2.Avx2
local notation "V" => BitVec 256

theorem lane_pack (a b c d : U64) {i : Nat} (hi : i < 4) :
    lane64x4 (pack a b c d) i = [a, b, c, d][i]!.bv := by
  have h : pack a b c d = ofLanes64x4 fun j => [a, b, c, d][j]!.bv := rfl
  rw [h, lane64x4_ofLanes64x4 _ hi]

private theorem plus_pack (a b c d e f g h : U64) :
    plus (pack a b c d) (pack e f g h) =
      pack (modifiedAdd a e) (modifiedAdd b f) (modifiedAdd c g) (modifiedAdd d h) := by
  simp (disch := decide) only [plus, ofLanes64x4, lane_pack]
  rfl

private def turn (x y : U64) (n : Nat) : U64 := ⟨(x.bv ^^^ y.bv).rotateRight n⟩

private theorem rot_pack (a b c d e f g h : U64) (n : Nat) :
    rot (pack a b c d ^^^ pack e f g h) n =
      pack (turn a e n) (turn b f n) (turn c g n) (turn d h n) := by
  have lane_xor (x y : V) (i : Nat) :
      lane64x4 (x ^^^ y) i = lane64x4 x i ^^^ lane64x4 y i := by
    simp only [lane64x4, BitVec.extractLsb'_xor]
  simp (disch := decide) only [rot, ofLanes64x4, lane_xor, lane_pack]
  rfl

private theorem gb_pack (a b c d e f g h i j k l m n o p : U64) :
    mix4 (pack a b c d) (pack e f g h) (pack i j k l) (pack m n o p) =
      (let x := quartet a e i m
       let y := quartet b f j n
       let z := quartet c g k o
       let w := quartet d h l p
       (pack x.1 y.1 z.1 w.1, pack x.2.1 y.2.1 z.2.1 w.2.1,
         pack x.2.2.1 y.2.2.1 z.2.2.1 w.2.2.1, pack x.2.2.2 y.2.2.2 z.2.2.2 w.2.2.2)) := by
  simp only [mix4, plus_pack, rot_pack]
  rfl

private theorem shifts (a b c d : U64) :
    shift 1 (pack a b c d) = pack b c d a ∧
    shift 2 (pack a b c d) = pack c d a b ∧
    shift 3 (pack a b c d) = pack d a b c := by
  simp (disch := decide) only [shift, ofLanes64x4, lane_pack]
  exact ⟨rfl, rfl, rfl⟩

private theorem across_pack (a b c d e f g h : U64) :
    across (pack a b c d) (pack e f g h) = pack b e d g := by
  simp (disch := decide) only [across, lane_pack]
  rfl

def rows (x y : State) : Registers :=
  let group := fun (s : State) (i : Nat) =>
    pack s.val[i]! s.val[i + 1]! s.val[i + 2]! s.val[i + 3]!
  (group x 0, group y 0, group x 4, group y 4, group x 8, group y 8, group x 12, group y 12)

def columns (x y : State) : Registers :=
  let pair := fun (i : Nat) => pack x.val[i]! x.val[i + 1]! y.val[i]! y.val[i + 1]!
  (pair 0, pair 2, pair 4, pair 6, pair 8, pair 10, pair 12, pair 14)

/-- Each of the two contiguous lines runs the scalar permutation. -/
theorem runRows_spec (x y : State) :
    runRows (rows x y) = rows (permute x) (permute y) := by
  simp only [runRows, rows, gb_pack, shifts, permute_eq]
  rfl

/-- Each of the two interleaved lines runs the same scalar permutation. -/
theorem runColumns_spec (x y : State) :
    runColumns (columns x y) = columns (permute x) (permute y) := by
  simp only [runColumns, columns, gb_pack, across_pack, permute_eq]
  rfl

end Rind.Argon2.Avx2
